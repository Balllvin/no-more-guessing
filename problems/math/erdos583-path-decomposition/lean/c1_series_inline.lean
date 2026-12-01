import C5BlockExt

/-!
# Erdős Problem 583 — Compact Series-Contraction Closure of `PTree` (Coworker 1)

Ultra-compact (~22 KB), zero-sorry module importing ONLY `C5BlockExt` (reusing
`C5BlockReduction.PathPiece`, `endCount`, `IsPathListDecomp`, `PDagger`, `PTree`,
`IsTwoConnected`, `pTree_of_iso`, and `C5BlockExt.exists_split_at_internal` directly):
1. `contractDeg2` & `connected_contractDeg2` & `isTwoConnected_contractDeg2`:
   Suppressing a degree-2 vertex `w` with distinct neighbors `a, b` preserves connectivity
   and (for `|V| ≥ 4`) preserves 2-connectivity (`IsTwoConnected`).
2. `subdivide_path_edge` & `split_path_edge` → `subdivide_deg2_list` & `split_deg2_list`:
   Exact endpoint-preserving `PathPiece` list lifts (`e_w = 0` and `e_w = 2`).
3. `pTree_series_lift` (`y ≠ w`), `pTree_series_of_pDagger_w` (ALL `y : V`),
   `pTree_series_odd_full` (100% unconditional on odd order `|V|`), and `pTree_series_odd_fin`
   (ready for strong induction on `k` over 2-connected `SimpleGraph (Fin k)`).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt

namespace Erdos583.C1SeriesInline

/-! ## 1. Contracting a Degree-2 Vertex & Preserving 2-Connectivity -/

/-- Suppress vertex `w` and add edge `s(a', b')` on `{x : V // x ≠ w}`. -/
def contractDeg2 {V : Type*} (G : SimpleGraph V) (w a b : V)
    (haw : a ≠ w) (hbw : b ≠ w) (hab : a ≠ b) : SimpleGraph {x : V // x ≠ w} where
  Adj x y := G.Adj x.val y.val ∨ s(x, y) = s(⟨a, haw⟩, ⟨b, hbw⟩)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by rwa [Sym2.eq_swap]))⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact G.loopless.irrefl x.val h
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (congrArg Subtype.val (h1.symm.trans h2))
      · exact hab (congrArg Subtype.val (h2.symm.trans h1))⟩

lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (w : V) :
    Fintype.card {x : V // x ≠ w} = Fintype.card V - 1 := by
  have h1 : Fintype.card {x : V // x = w} = 1 := Fintype.card_subtype_eq w
  have h2 := Fintype.card_subtype_compl (fun x : V => x = w)
  have h3 : Fintype.card {x : V // x ≠ w} = Fintype.card {x : V // ¬x = w} := rfl
  omega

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
      q.length ≤ k → ∀ (hu : u ≠ w) (hv : v ≠ w), G'.Reachable ⟨u, hu⟩ ⟨v, hv⟩ from
    h p.length p le_rfl x.property y.property
  intro k; induction k with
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
          have hreach₂ : G'.Reachable ⟨u₂, hu₂w⟩ ⟨v, hv⟩ :=
            ih q₂ (by simp at hlen; omega) hu₂w hv
          by_cases huu₂ : u = u₂
          · subst u₂; exact hreach₂
          · have hadj : G'.Adj ⟨u, hu⟩ ⟨u₂, hu₂w⟩ := by
              right
              rcases hdeg2 u h₁.symm with rfl | rfl <;> rcases hdeg2 u₂ h₂ with rfl | rfl
              · exact absurd rfl huu₂
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl huu₂
            exact (Adj.reachable hadj).trans hreach₂
      · exact (Adj.reachable (Or.inl h₁)).trans (ih q₁ (by simp at hlen; omega) hzw hv)

/-- Contracting a degree-2 vertex `w` (neighbors `a, b`) of a 2-connected graph `B` on `n ≥ 4`
vertices preserves `IsTwoConnected`! -/
theorem isTwoConnected_contractDeg2 {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (h2c : IsTwoConnected B) (hn4 : 4 ≤ Fintype.card V)
    (w a b : V) (haw : a ≠ w) (hbw : b ≠ w) (hab : a ≠ b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b) :
    IsTwoConnected (contractDeg2 B w a b haw hbw hab) := by
  let B' := contractDeg2 B w a b haw hbw hab
  have hcard' : 3 ≤ Fintype.card {x : V // x ≠ w} := by rw [card_subtype_ne w]; omega
  refine ⟨hcard', connected_contractDeg2 B h2c.2.1 w a b haw hbw hab hdeg2, ?_⟩
  intro x
  have hne_c : Nonempty ({x}ᶜ : Set {z : V // z ≠ w}) := by
    obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card {z : V // z ≠ w}) x
    exact ⟨⟨y, hyx⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hux : u.val.val ≠ x.val := fun h => u.property (Subtype.ext h)
  have hvx : v.val.val ≠ x.val := fun h => v.property (Subtype.ext h)
  obtain ⟨p0⟩ := h2c.2.2 x.val ⟨u.val.val, hux⟩ ⟨v.val.val, hvx⟩
  let p := p0.toPath.val
  have hp_nd : p.support.Nodup := p0.toPath.property.support_nodup
  suffices h : ∀ (k : ℕ) {s t : ({x.val}ᶜ : Set V)}
      (q : (B.induce ({x.val}ᶜ : Set V)).Walk s t),
      q.length ≤ k → q.support.Nodup →
      ∀ (hs : s.val ≠ w) (ht : t.val ≠ w),
        (B'.induce ({x}ᶜ : Set {z : V // z ≠ w})).Reachable
          ⟨⟨s.val, hs⟩, fun h => s.property (congrArg Subtype.val h)⟩
          ⟨⟨t.val, ht⟩, fun h => t.property (congrArg Subtype.val h)⟩ from
    h p.length p le_rfl hp_nd u.val.property v.val.property
  intro k; induction k with
  | zero =>
    intro s t q hlen _ hs ht
    cases q with
    | nil => exact Reachable.refl _
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro s t q hlen hnd hs ht
    cases q with
    | nil => exact Reachable.refl _
    | cons h₁ q₁ =>
      rename_i z
      have hnd₁ : q₁.support.Nodup := (List.nodup_cons.mp (by rwa [Walk.support_cons] at hnd)).2
      by_cases hzw : z.val = w
      · cases q₁ with
        | nil => exact absurd hzw ht
        | cons h₂ q₂ =>
          rename_i r
          have hnd₂ : q₂.support.Nodup :=
            (List.nodup_cons.mp (by rwa [Walk.support_cons] at hnd₁)).2
          have hsr : s.val ≠ r.val := by
            intro heq
            have hsr_sub : s = r := Subtype.ext heq
            rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (by simp [hsr_sub, Walk.start_mem_support])
          have hsw : B.Adj w s.val := by have h' : B.Adj z.val s.val := h₁.symm; rwa [hzw] at h'
          have hrw : B.Adj w r.val := by have h' : B.Adj z.val r.val := h₂; rwa [hzw] at h'
          have hrw_ne : r.val ≠ w := hrw.ne.symm
          have hadj : (B'.induce ({x}ᶜ : Set {z : V // z ≠ w})).Adj
              ⟨⟨s.val, hs⟩, fun h => s.property (congrArg Subtype.val h)⟩
              ⟨⟨r.val, hrw_ne⟩, fun h => r.property (congrArg Subtype.val h)⟩ := by
            right
            change s((⟨s.val, hs⟩ : {z : V // z ≠ w}), ⟨r.val, hrw_ne⟩) = s(⟨a, haw⟩, ⟨b, hbw⟩)
            rcases hdeg2 s.val hsw with hs_eq | hs_eq <;> rcases hdeg2 r.val hrw with hr_eq | hr_eq
            · exact absurd (hs_eq.trans hr_eq.symm) hsr
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Subtype.mk.injEq]
              exact Or.inl ⟨hs_eq, hr_eq⟩
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq]
              exact Or.inr ⟨hs_eq, hr_eq⟩
            · exact absurd (hs_eq.trans hr_eq.symm) hsr
          exact (Adj.reachable hadj).trans (ih q₂ (by simp at hlen; omega) hnd₂ hrw_ne ht)
      · have hadj : (B'.induce ({x}ᶜ : Set {z : V // z ≠ w})).Adj
            ⟨⟨s.val, hs⟩, fun h => s.property (congrArg Subtype.val h)⟩
            ⟨⟨z.val, hzw⟩, fun h => z.property (congrArg Subtype.val h)⟩ := Or.inl h₁
        exact (Adj.reachable hadj).trans (ih q₁ (by simp at hlen; omega) hnd₁ hzw ht)

/-! ## 2. Walk Primitives: Lifting, Splitting at an Edge, Subdividing & Splitting -/

/-- Lift a walk in `contractDeg2 G w a b` avoiding `s(a', b')` into `G`. -/
def liftWalkAvoiding {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}} :
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) →
    s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges → G.Walk u.val v.val
  | Walk.nil, _ => Walk.nil
  | @Walk.cons _ _ x y _ hadj q, hav =>
    have hne : s(x, y) ≠ s((⟨a, haw⟩ : {z : V // z ≠ w}), ⟨b, hbw⟩) := fun heq =>
      hav (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inl heq.symm)
    have hav' : s((⟨a, haw⟩ : {z : V // z ≠ w}), ⟨b, hbw⟩) ∉ q.edges := fun h =>
      hav (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inr h)
    Walk.cons (hadj.resolve_right hne) (liftWalkAvoiding q hav')

lemma liftWalkAvoiding_support {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkAvoiding, Walk.support_cons, ih]

lemma liftWalkAvoiding_edges {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).edges = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkAvoiding, Walk.edges_cons, ih]

lemma liftWalkAvoiding_isPath {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    {p : (contractDeg2 G w a b haw hbw hab).Walk u v}
    (hp : p.IsPath) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).IsPath := by
  rw [Walk.isPath_def, liftWalkAvoiding_support]
  exact hp.support_nodup.map Subtype.val_injective

lemma liftWalkAvoiding_notMem_support {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    w ∉ (liftWalkAvoiding p hav).support := by
  rw [liftWalkAvoiding_support, List.mem_map]
  rintro ⟨x, _, hxw⟩; exact x.property hxw

lemma liftWalkAvoiding_edgeSet {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).toSubgraph.edgeSet =
      Sym2.map Subtype.val '' p.toSubgraph.edgeSet := by
  ext e; simp only [Walk.mem_edges_toSubgraph, liftWalkAvoiding_edges, List.mem_map, Set.mem_image]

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

/-- Replace edge `s(a', b')` in a simple path `p` of `contractDeg2 G w a b` with `a - w - b`. -/
theorem subdivide_path_edge {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} (hwa : G.Adj w a) (hwb : G.Adj w b)
    {u v : {x : V // x ≠ w}} (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hp : p.IsPath) (he : s(⟨a, haw⟩, ⟨b, hbw⟩) ∈ p.edges) :
    ∃ q : G.Walk u.val v.val,
      q.IsPath ∧
      q.toSubgraph.edgeSet =
        insert s(a, w) (insert s(b, w)
          (Sym2.map Subtype.val '' (p.toSubgraph.edgeSet \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))) := by
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := walk_split_at_edge p he
  have hsup_eq : (p₁.append (Walk.cons hcd p₂)).support = p₁.support ++ p₂.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have ⟨hp₁_nd, hp₂_nd, hdisj_sup⟩ := List.nodup_append.mp (hsup_eq ▸ hp.support_nodup)
  have hed_eq : (p₁.append (Walk.cons hcd p₂)).edges = p₁.edges ++ s(c, d) :: p₂.edges := by
    rw [Walk.edges_append, Walk.edges_cons]
  have hed_nd : (p₁.edges ++ s(c, d) :: p₂.edges).Nodup := hed_eq ▸ hp.isTrail.edges_nodup
  have hav₁ : s(a', b') ∉ p₁.edges := fun hm =>
    (List.nodup_append.mp hed_nd).2.2 _ (hcd_eq ▸ hm) _ (List.mem_cons_self ..) rfl
  have hav₂ : s(a', b') ∉ p₂.edges :=
    hcd_eq ▸ (List.nodup_cons.mp (List.nodup_append.mp hed_nd).2.1).1
  have hcd_cases : (c = a' ∧ d = b') ∨ (c = b' ∧ d = a') := by
    simpa [Sym2.eq, Sym2.rel_iff'] using hcd_eq
  have hcw : G.Adj c.val w := by rcases hcd_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hwa.symm, hwb.symm]
  have hwd : G.Adj w d.val := by rcases hcd_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [hwb, hwa]
  let q₁ := liftWalkAvoiding p₁ hav₁
  let q₂ := liftWalkAvoiding p₂ hav₂
  let q : G.Walk u.val v.val := q₁.append (Walk.cons hcw (Walk.cons hwd q₂))
  have hq_sup : q.support = q₁.support ++ w :: q₂.support := by
    simp [q, Walk.support_append, Walk.support_cons]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_sup, List.nodup_append]
    refine ⟨(liftWalkAvoiding_isPath ((Walk.isPath_def _).mpr hp₁_nd) hav₁).support_nodup,
      List.nodup_cons.mpr ⟨liftWalkAvoiding_notMem_support p₂ hav₂,
        (liftWalkAvoiding_isPath ((Walk.isPath_def _).mpr hp₂_nd) hav₂).support_nodup⟩, ?_⟩
    intro x hx y hy hxy; subst hxy
    rcases List.mem_cons.mp hy with rfl | hy₂
    · exact liftWalkAvoiding_notMem_support p₁ hav₁ hx
    · rw [liftWalkAvoiding_support, List.mem_map] at hx hy₂
      rcases hx with ⟨x', hx', rfl⟩; rcases hy₂ with ⟨y', hy', hyx⟩
      exact hdisj_sup x' hx' y' hy' (Subtype.val_injective hyx.symm)
  have hpair_iff : ∀ e : Sym2 V, (e = s(c.val, w) ∨ e = s(w, d.val)) ↔ (e = s(a, w) ∨ e = s(b, w)) := by
    intro e; rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (e = s(a, w) ∨ e = s(w, b)) ↔ _; rw [show s(w, b) = s(b, w) from Sym2.eq_swap]
    · change (e = s(b, w) ∨ e = s(w, a)) ↔ _; rw [show s(w, a) = s(a, w) from Sym2.eq_swap, or_comm]
  refine ⟨q, hq_path, ?_⟩
  ext e
  have hq_edges : q.edges = q₁.edges ++ s(c.val, w) :: s(w, d.val) :: q₂.edges := by
    simp [q, Walk.edges_append, Walk.edges_cons]
  rw [Walk.mem_edges_toSubgraph, hq_edges, List.mem_append, List.mem_cons, List.mem_cons,
      liftWalkAvoiding_edges, liftWalkAvoiding_edges, List.mem_map, List.mem_map]
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
    Walk.mem_edges_toSubgraph, hed_eq, List.mem_append, List.mem_cons]
  constructor
  · rintro (⟨e', he', rfl⟩ | h1 | h2 | ⟨e', he', rfl⟩)
    · exact Or.inr (Or.inr ⟨e', ⟨Or.inl he', fun h => hav₁ (h ▸ he')⟩, rfl⟩)
    · exact ((hpair_iff e).mp (Or.inl h1)).imp id Or.inl
    · exact ((hpair_iff e).mp (Or.inr h2)).imp id Or.inl
    · exact Or.inr (Or.inr ⟨e', ⟨Or.inr (Or.inr he'), fun h => hav₂ (h ▸ he')⟩, rfl⟩)
  · rintro (rfl | rfl | ⟨e', ⟨he₁ | rfl | he₂, hne⟩, rfl⟩)
    · rcases (hpair_iff _).mpr (Or.inl rfl) with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))]
    · rcases (hpair_iff _).mpr (Or.inr rfl) with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))]
    · exact Or.inl ⟨e', he₁, rfl⟩
    · exact absurd hcd_eq hne
    · exact Or.inr (Or.inr (Or.inr ⟨e', he₂, rfl⟩))

/-- Split a simple path `p` of `contractDeg2 G w a b` at `s(a', b')` into two edge-disjoint
simple paths ending at `w`. -/
theorem split_path_edge {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} (hwa : G.Adj w a) (hwb : G.Adj w b)
    {u v : {x : V // x ≠ w}} (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hp : p.IsPath) (he : s(⟨a, haw⟩, ⟨b, hbw⟩) ∈ p.edges) :
    ∃ (qL : G.Walk u.val w) (qR : G.Walk w v.val),
      qL.IsPath ∧ qR.IsPath ∧
      Disjoint qL.toSubgraph.edgeSet qR.toSubgraph.edgeSet ∧
      qL.toSubgraph.edgeSet ∪ qR.toSubgraph.edgeSet =
        insert s(a, w) (insert s(b, w)
          (Sym2.map Subtype.val '' (p.toSubgraph.edgeSet \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))) := by
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := walk_split_at_edge p he
  have hsup_eq : (p₁.append (Walk.cons hcd p₂)).support = p₁.support ++ p₂.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have ⟨hp₁_nd, hp₂_nd, _⟩ := List.nodup_append.mp (hsup_eq ▸ hp.support_nodup)
  have hed_eq : (p₁.append (Walk.cons hcd p₂)).edges = p₁.edges ++ s(c, d) :: p₂.edges := by
    rw [Walk.edges_append, Walk.edges_cons]
  have hed_nd : (p₁.edges ++ s(c, d) :: p₂.edges).Nodup := hed_eq ▸ hp.isTrail.edges_nodup
  have hav₁ : s(a', b') ∉ p₁.edges := fun hm =>
    (List.nodup_append.mp hed_nd).2.2 _ (hcd_eq ▸ hm) _ (List.mem_cons_self ..) rfl
  have hav₂ : s(a', b') ∉ p₂.edges :=
    hcd_eq ▸ (List.nodup_cons.mp (List.nodup_append.mp hed_nd).2.1).1
  have hcd_cases : (c = a' ∧ d = b') ∨ (c = b' ∧ d = a') := by
    simpa [Sym2.eq, Sym2.rel_iff'] using hcd_eq
  have hcw : G.Adj c.val w := by rcases hcd_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hwa.symm, hwb.symm]
  have hwd : G.Adj w d.val := by rcases hcd_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [hwb, hwa]
  let q₁ := liftWalkAvoiding p₁ hav₁
  let q₂ := liftWalkAvoiding p₂ hav₂
  let qL : G.Walk u.val w := q₁.concat hcw
  let qR : G.Walk w v.val := Walk.cons hwd q₂
  have hqL_edges : qL.edges = q₁.edges ++ [s(c.val, w)] := by simp [qL, Walk.edges_concat]
  have hqR_edges : qR.edges = s(w, d.val) :: q₂.edges := by simp [qR, Walk.edges_cons]
  have hcd_val_ne : c.val ≠ d.val := by rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm]
  have hcw_ne_wd : s(c.val, w) ≠ s(w, d.val) := by
    intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [c.property h1, hcd_val_ne h1]
  have hdisj : Disjoint qL.toSubgraph.edgeSet qR.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e heL heR
    rw [Walk.mem_edges_toSubgraph, hqL_edges, List.mem_append, List.mem_singleton,
        liftWalkAvoiding_edges, List.mem_map] at heL
    rw [Walk.mem_edges_toSubgraph, hqR_edges, List.mem_cons,
        liftWalkAvoiding_edges, List.mem_map] at heR
    rcases heL with ⟨e₁, he₁, rfl⟩ | rfl
    · rcases heR with hwd_e | ⟨e₂, he₂, heq⟩
      · have hw_in : w ∈ Sym2.map Subtype.val e₁ := hwd_e ▸ Sym2.mem_mk_left w d.val
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hw_in
        rcases hw_in with h | h <;> [exact x₁.property h.symm; exact y₁.property h.symm]
      · exact (List.nodup_append.mp hed_nd).2.2 e₁ he₁ e₂ (List.mem_cons_of_mem _ he₂)
          (sym2_map_injective Subtype.val_injective heq.symm)
    · rcases heR with hcw_wd | ⟨e₂, _, heq⟩
      · exact hcw_ne_wd hcw_wd
      · have hw_in : w ∈ Sym2.map Subtype.val e₂ := heq ▸ Sym2.mem_mk_right c.val w
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hw_in
        rcases hw_in with h | h <;> [exact x₂.property h.symm; exact y₂.property h.symm]
  have hpair_iff : ∀ e : Sym2 V, (e = s(c.val, w) ∨ e = s(w, d.val)) ↔ (e = s(a, w) ∨ e = s(b, w)) := by
    intro e; rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (e = s(a, w) ∨ e = s(w, b)) ↔ _; rw [show s(w, b) = s(b, w) from Sym2.eq_swap]
    · change (e = s(b, w) ∨ e = s(w, a)) ↔ _; rw [show s(w, a) = s(a, w) from Sym2.eq_swap, or_comm]
  refine ⟨qL, qR,
    isPath_concat_of_notMem (liftWalkAvoiding_isPath ((Walk.isPath_def _).mpr hp₁_nd) hav₁) hcw
      (liftWalkAvoiding_notMem_support p₁ hav₁),
    Walk.IsPath.cons (liftWalkAvoiding_isPath ((Walk.isPath_def _).mpr hp₂_nd) hav₂)
      (liftWalkAvoiding_notMem_support p₂ hav₂), hdisj, ?_⟩
  ext e
  have hmemL : e ∈ qL.toSubgraph.edgeSet ↔
      (∃ e₁ ∈ p₁.edges, Sym2.map Subtype.val e₁ = e) ∨ e = s(c.val, w) := by
    rw [Walk.mem_edges_toSubgraph, hqL_edges, List.mem_append, List.mem_singleton,
        liftWalkAvoiding_edges, List.mem_map]
  have hmemR : e ∈ qR.toSubgraph.edgeSet ↔
      e = s(w, d.val) ∨ ∃ e₂ ∈ p₂.edges, Sym2.map Subtype.val e₂ = e := by
    rw [Walk.mem_edges_toSubgraph, hqR_edges, List.mem_cons, liftWalkAvoiding_edges, List.mem_map]
  rw [Set.mem_union, hmemL, hmemR]
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
    Walk.mem_edges_toSubgraph, hed_eq, List.mem_append, List.mem_cons]
  constructor
  · rintro ((⟨e₁, he₁, rfl⟩ | h1) | (h2 | ⟨e₂, he₂, rfl⟩))
    · exact Or.inr (Or.inr ⟨e₁, ⟨Or.inl he₁, fun h => hav₁ (h ▸ he₁)⟩, rfl⟩)
    · exact ((hpair_iff e).mp (Or.inl h1)).imp id Or.inl
    · exact ((hpair_iff e).mp (Or.inr h2)).imp id Or.inl
    · exact Or.inr (Or.inr ⟨e₂, ⟨Or.inr (Or.inr he₂), fun h => hav₂ (h ▸ he₂)⟩, rfl⟩)
  · rintro (rfl | rfl | ⟨e', ⟨he₁ | rfl | he₂, hne⟩, rfl⟩)
    · rcases (hpair_iff _).mpr (Or.inl rfl) with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr (Or.inl h)]
    · rcases (hpair_iff _).mpr (Or.inr rfl) with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr (Or.inl h)]
    · exact Or.inl (Or.inl ⟨e', he₁, rfl⟩)
    · exact absurd hcd_eq hne
    · exact Or.inr (Or.inr ⟨e', he₂, rfl⟩)

/-! ## 3. `PathPiece` List Lifts (Reusing `C5BlockReduction` Directly!) -/

lemma extract_piece_with_edge {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (L : List (PathPiece H)) (hdisj : PairwiseEdgeDisj L)
    {e₀ : Sym2 W} (he : e₀ ∈ edgeUnion L) :
    ∃ (P : PathPiece H) (L' : List (PathPiece H)),
      e₀ ∈ P.walk.toSubgraph.edgeSet ∧
      PairwiseEdgeDisj L' ∧
      (∀ Q ∈ L', Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
      (∀ Q ∈ L', e₀ ∉ Q.walk.toSubgraph.edgeSet) ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∪ edgeUnion L' ∧
      (∀ v : W, endCount L v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L' v) := by
  simp only [edgeUnion, Set.mem_iUnion] at he
  rcases he with ⟨P₀, hP₀L, heP₀⟩
  have hpos : 0 < L.countP (fun P => decide (e₀ ∈ P.walk.edges)) :=
    List.countP_pos_iff.mpr ⟨P₀, hP₀L, by simpa [Walk.mem_edges_toSubgraph] using heP₀⟩
  obtain ⟨P, L', hpP, _, _, hpd_fn, hunion, _, hend⟩ := extract_piece L _ hpos
  obtain ⟨hL'_disj, hP_disj⟩ := hpd_fn hdisj
  have hPe : e₀ ∈ P.walk.toSubgraph.edgeSet := by simpa [Walk.mem_edges_toSubgraph] using hpP
  refine ⟨P, L', hPe, hL'_disj,
    fun Q hQ => Set.disjoint_left.mpr fun e heP heQ =>
      Set.disjoint_left.mp hP_disj heP (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩),
    fun Q hQ hQe => Set.disjoint_left.mp hP_disj hPe (Set.mem_iUnion₂.mpr ⟨Q, hQ, hQe⟩),
    hunion, hend⟩

def liftListAvoiding {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} :
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab))) →
    (∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) →
    List (PathPiece G)
  | [], _ => []
  | P :: rest, hav =>
    have havP : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.edges := by
      rw [← Walk.mem_edges_toSubgraph]; exact hav P (List.mem_cons_self ..)
    { fst := P.fst.val, snd := P.snd.val, walk := liftWalkAvoiding P.walk havP,
      isPath := liftWalkAvoiding_isPath P.isPath havP,
      ne_ends := Subtype.val_injective.ne P.ne_ends } ::
      liftListAvoiding rest (fun Q hQ => hav Q (List.mem_cons_of_mem _ hQ))

lemma liftListAvoiding_edgeUnion {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) :
    edgeUnion (liftListAvoiding L hav) = Sym2.map Subtype.val '' edgeUnion L := by
  induction L with
  | nil => simp [liftListAvoiding, edgeUnion]
  | cons P rest ih =>
    rw [liftListAvoiding, edgeUnion_cons, edgeUnion_cons, Set.image_union, ih]
    congr 1; exact liftWalkAvoiding_edgeSet P.walk _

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
    rw [liftListAvoiding, PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, ih hdisj.2 _⟩
    intro Q hQ; rw [Set.disjoint_left]; intro e heP heQ
    have heU : e ∈ edgeUnion (liftListAvoiding rest _) := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [liftListAvoiding_edgeUnion] at heU; rw [liftWalkAvoiding_edgeSet] at heP
    rcases heP with ⟨e₁, he₁, rfl⟩; rcases heU with ⟨e₂, he₂, heq⟩
    have := sym2_map_injective Subtype.val_injective heq.symm; subst this
    simp only [edgeUnion, Set.mem_iUnion] at he₂
    rcases he₂ with ⟨R, hR, heR⟩; exact Set.disjoint_left.mp (hdisj.1 R hR) he₁ heR

lemma liftListAvoiding_endCount_val {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) (x : {z : V // z ≠ w}) :
    endCount (liftListAvoiding L hav) x.val = endCount L x := by
  induction L with
  | nil => rfl
  | cons P rest ih => simp only [liftListAvoiding, endCount_cons, ih, Subtype.val_injective.eq_iff]

lemma liftListAvoiding_endCount_w {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) :
    endCount (liftListAvoiding L hav) w = 0 := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    simp only [liftListAvoiding, endCount_cons, ih, add_zero, P.fst.property.symm, P.snd.property.symm,
      or_self, ↓reduceIte]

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
    · induction e₀ using Sym2.ind with | _ x y => exact (hE₁_sub he₀).resolve_right hne
    · induction e₀ using Sym2.ind with | _ x y =>
        exact (hE₂_sub he₀).resolve_right (fun heq => hnot₂ (heq ▸ he₀))
  · intro heG
    induction e using Sym2.ind with | _ x y =>
    by_cases hxw : x = w
    · subst x; rcases hdeg2 y heG with rfl | rfl
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
    · by_cases hyw : y = w
      · subst y; rcases hdeg2 x heG.symm with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
      · have heG' : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ∈
            (contractDeg2 G w a b haw hbw hab).edgeSet := Or.inl heG
        have hne_ab : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ≠ s(⟨a, haw⟩, ⟨b, hbw⟩) := by
          intro heq
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq] at heq
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [ (subst hx; subst hy; exact hnab heG);
            (subst hx; subst hy; exact hnab heG.symm) ]
        rw [← hpart] at heG'
        rcases heG' with h1 | h2
        · exact Or.inl (Or.inr (Or.inr ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), ⟨h1, hne_ab⟩, rfl⟩))
        · exact Or.inr ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), h2, rfl⟩

lemma disj_subdiv_rest {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {P : PathPiece (contractDeg2 G w a b haw hbw hab)}
    {rest' : List (PathPiece (contractDeg2 G w a b haw hbw hab))}
    (hP_disj : ∀ Q ∈ rest', Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet)
    (hnot : ∀ Q ∈ rest', s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ Q.walk.toSubgraph.edgeSet)
    {E : Set (Sym2 V)}
    (hE : E = insert s(a, w) (insert s(b, w)
      (Sym2.map Subtype.val '' (P.walk.toSubgraph.edgeSet \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))))
    {R : PathPiece G} (hR : R ∈ liftListAvoiding rest' hnot) :
    Disjoint E R.walk.toSubgraph.edgeSet := by
  rw [Set.disjoint_left]; intro e heE heR
  have heU : e ∈ edgeUnion (liftListAvoiding rest' hnot) := Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩
  rw [liftListAvoiding_edgeUnion] at heU
  rcases heU with ⟨e₀, he₀, rfl⟩
  rw [hE] at heE
  rcases heE with h1 | h2 | ⟨e₁, ⟨he₁, _⟩, heq1⟩
  · induction e₀ using Sym2.ind with | _ x y =>
    have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(a, w) from h1]; simp
    simp only [Sym2.mem_iff] at hw_in
    rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
  · induction e₀ using Sym2.ind with | _ x y =>
    have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(b, w) from h2]; simp
    simp only [Sym2.mem_iff] at hw_in
    rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
  · have := sym2_map_injective Subtype.val_injective heq1; subst this
    simp only [edgeUnion, Set.mem_iUnion] at he₀
    rcases he₀ with ⟨S, hS, heS⟩
    exact Set.disjoint_left.mp (hP_disj S hS) he₁ heS

/-- Subdivide `s(a', b')` in a `PathPiece` decomposition: `endCount L w = 0`, all other `endCount` preserved. -/
theorem subdivide_deg2_list {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {L' : List (PathPiece (contractDeg2 G w a b haw hbw hab))}
    (hL' : IsPathListDecomp (contractDeg2 G w a b haw hbw hab) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ endCount L w = 0 ∧
      ∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x := by
  have he_in : s((⟨a, haw⟩ : {x : V // x ≠ w}), ⟨b, hbw⟩) ∈ edgeUnion L' := by
    rw [hL'.2]; exact Or.inr rfl
  obtain ⟨P, rest', hPe, hrest'_disj, hP_disj, hnot, hunion, hend⟩ :=
    extract_piece_with_edge L' hL'.1 he_in
  obtain ⟨q, hq_path, hq_edgeSet⟩ :=
    subdivide_path_edge hwa hwb P.walk P.isPath (by rwa [← Walk.mem_edges_toSubgraph])
  let Q : PathPiece G :=
    { fst := P.fst.val, snd := P.snd.val, walk := q, isPath := hq_path,
      ne_ends := Subtype.val_injective.ne P.ne_ends }
  refine ⟨Q :: liftListAvoiding rest' hnot, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact List.pairwise_cons.mpr
      ⟨fun R hR => disj_subdiv_rest hP_disj hnot hq_edgeSet hR,
       liftListAvoiding_pairwise rest' hrest'_disj hnot⟩
  · rw [edgeUnion_cons, show Q.walk.toSubgraph.edgeSet = _ from hq_edgeSet, liftListAvoiding_edgeUnion]
    exact edgeUnion_lift_cover (haw := haw) (hbw := hbw) (hab := hab) hwa hwb hnab hdeg2
      (hunion.symm.trans hL'.2)
      (by rw [← hL'.2, hunion]; exact Set.subset_union_left)
      (by rw [← hL'.2, hunion]; exact Set.subset_union_right)
      (by simp only [edgeUnion, Set.mem_iUnion, not_exists]; exact hnot)
  · rw [endCount_cons, liftListAvoiding_endCount_w]
    simp [Q, P.fst.property.symm, P.snd.property.symm]
  · intro x; rw [endCount_cons, liftListAvoiding_endCount_val, hend x]
    simp [Q, Subtype.val_injective.eq_iff]

/-- Split `s(a', b')` in a `PathPiece` decomposition: `endCount L w = 2`, all other `endCount` preserved. -/
theorem split_deg2_list {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {L' : List (PathPiece (contractDeg2 G w a b haw hbw hab))}
    (hL' : IsPathListDecomp (contractDeg2 G w a b haw hbw hab) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ endCount L w = 2 ∧
      ∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x := by
  have he_in : s((⟨a, haw⟩ : {x : V // x ≠ w}), ⟨b, hbw⟩) ∈ edgeUnion L' := by
    rw [hL'.2]; exact Or.inr rfl
  obtain ⟨P, rest', hPe, hrest'_disj, hP_disj, hnot, hunion, hend⟩ :=
    extract_piece_with_edge L' hL'.1 he_in
  obtain ⟨qL, qR, hqL_path, hqR_path, hqLR_disj, hqLR_union⟩ :=
    split_path_edge hwa hwb P.walk P.isPath (by rwa [← Walk.mem_edges_toSubgraph])
  let QL : PathPiece G :=
    { fst := P.fst.val, snd := w, walk := qL, isPath := hqL_path, ne_ends := P.fst.property }
  let QR : PathPiece G :=
    { fst := w, snd := P.snd.val, walk := qR, isPath := hqR_path, ne_ends := P.snd.property.symm }
  refine ⟨QL :: QR :: liftListAvoiding rest' hnot, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, liftListAvoiding_pairwise rest' hrest'_disj hnot⟩
    · intro R hR; rcases List.mem_cons.mp hR with rfl | hRL
      · exact hqLR_disj
      · exact (disj_subdiv_rest hP_disj hnot hqLR_union hRL).mono_left Set.subset_union_left
    · intro R hR
      exact (disj_subdiv_rest hP_disj hnot hqLR_union hR).mono_left Set.subset_union_right
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc]
    change (qL.toSubgraph.edgeSet ∪ qR.toSubgraph.edgeSet) ∪ edgeUnion (liftListAvoiding rest' hnot) = _
    rw [hqLR_union, liftListAvoiding_edgeUnion]
    exact edgeUnion_lift_cover (haw := haw) (hbw := hbw) (hab := hab) hwa hwb hnab hdeg2
      (hunion.symm.trans hL'.2)
      (by rw [← hL'.2, hunion]; exact Set.subset_union_left)
      (by rw [← hL'.2, hunion]; exact Set.subset_union_right)
      (by simp only [edgeUnion, Set.mem_iUnion, not_exists]; exact hnot)
  · rw [endCount_cons, endCount_cons, liftListAvoiding_endCount_w]; simp [QL, QR]
  · intro x; rw [endCount_cons, endCount_cons, liftListAvoiding_endCount_val, hend x]
    simp only [QL, QR, x.property, or_false, false_or, Subtype.val_injective.eq_iff]
    by_cases h1 : x = P.fst
    · subst h1; simp [P.ne_ends]
    · by_cases h2 : x = P.snd
      · subst h2; simp [P.ne_ends.symm]
      · simp [h1, h2]

/-! ## 4. Full `PTree` Series-Contraction Closure (`y ≠ w`, `PDagger B w`, and Odd Order!) -/

/-- `PTree` series-contraction lift for any root `y ≠ w`. -/
theorem pTree_series_lift {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hPT' : PTree (contractDeg2 B w a b haw hbw hab))
    (y : V) (hyw : y ≠ w) (t : V → ℕ) (ht : ∀ v, v ≠ y → t v ≤ 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card V ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card V + 1 := by
  let y' : {x : V // x ≠ w} := ⟨y, hyw⟩
  let t' : {x : V // x ≠ w} → ℕ := fun x => t x.val
  obtain ⟨L', hDec', hPhi', hPsi'⟩ :=
    hPT' y' t' (fun x hxy => ht x.val (fun h => hxy (Subtype.ext h)))
  have hcard_sub : Fintype.card {x : V // x ≠ w} + 1 = Fintype.card V := by
    rw [card_subtype_ne w]; have := Fintype.card_pos_iff.mpr ⟨w⟩; omega
  have hsum_split : ∀ L : List (PathPiece B),
      (∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x) →
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
        Nat.dist (endCount L w) (t w) +
          ∑ x ∈ Finset.univ.erase y', Nat.dist (endCount L' x) (t' x) := by
    intro L hL_eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hyw.symm, Finset.mem_univ w⟩)]
    congr 1
    refine (Finset.sum_bij (fun (x : {z : V // z ≠ w}) _ => x.val) ?_
      (fun _ _ _ _ h => Subtype.val_injective h) ?_ (fun x _ => by simp [t', hL_eq x])).symm
    · intro x hx; exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), Finset.mem_univ _⟩⟩
    · intro v hv
      have ⟨hvw, hv'⟩ := Finset.mem_erase.mp hv
      exact ⟨⟨v, hvw⟩, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hv').1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
  have htw_le : t w ≤ 2 := ht w hyw.symm
  by_cases htw2 : t w = 2
  · obtain ⟨L, hDec, hew, hL_eq⟩ := split_deg2_list hwa hwb hnab hdeg2 hDec'
    refine ⟨L, hDec, ?_, ?_⟩
    · rw [hsum_split L hL_eq, hew, htw2, Nat.dist_self, zero_add]; omega
    · rw [hsum_split L hL_eq, hew, htw2, Nat.dist_self, zero_add,
          show endCount L y = endCount L' y' from hL_eq y']; omega
  · obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hDec'
    have : Nat.dist 0 (t w) ≤ 1 := by rw [Nat.dist_zero_left]; omega
    refine ⟨L, hDec, ?_, ?_⟩
    · rw [hsum_split L hL_eq, hew]; omega
    · rw [hsum_split L hL_eq, hew, show endCount L y = endCount L' y' from hL_eq y']; omega

/-- Full `PTree` series-contraction closure for ALL roots `y : V` (including `y = w`!),
assuming `PTree (contractDeg2 B w a b)` and the single `t ≡ 0` case `PDagger B w`. -/
theorem pTree_series_of_pDagger_w {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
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
      rw [card_subtype_ne w]; have := Fintype.card_pos_iff.mpr ⟨w⟩; omega
    by_cases hall0 : ∀ z : V, z ≠ w → t z = 0
    · rcases hPDw with ⟨L, hDec, hlen, hend⟩
      have htot := sum_endCount_eq_two_mul_length L
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at htot
      have hsum : (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) =
          2 * L.length - endCount L w := by
        have h1 : (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) =
            ∑ v ∈ Finset.univ.erase w, endCount L v :=
          Finset.sum_congr rfl fun v hv => by rw [hall0 v (Finset.mem_erase.mp hv).1, Nat.dist_zero_right]
        omega
      refine ⟨L, hDec, ?_, ?_⟩ <;> rw [hsum] <;> omega
    · push Not at hall0
      rcases hall0 with ⟨z, hzw, htz_ne0⟩
      have htz_le : t z ≤ 2 := ht z hzw
      let z' : {x : V // x ≠ w} := ⟨z, hzw⟩
      let t' : {x : V // x ≠ w} → ℕ := fun x => t x.val
      obtain ⟨L', hDec', hPhi', hPsi'⟩ := hPT' z' t' (fun x _ => ht x.val x.property)
      have lift_from : ∀ L₀ : List (PathPiece (contractDeg2 B w a b haw hbw hab)),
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
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩)]
          congr 1
          · rw [show endCount L z = endCount L₀ z' from hL_eq z']
          · refine (Finset.sum_bij (fun (x : {u : V // u ≠ w}) _ => x.val) ?_
              (fun _ _ _ _ h => Subtype.val_injective h) ?_ (fun x _ => by simp [t', hL_eq x])).symm
            · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h),
                Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
            · intro v hv
              have ⟨hvz, hv'⟩ := Finset.mem_erase.mp hv
              exact ⟨⟨v, (Finset.mem_erase.mp hv').1⟩, Finset.mem_erase.mpr
                ⟨fun h => hvz (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
        refine ⟨L, hDec, ?_, ?_⟩
        · rw [hsum_eq]; exact hbound
        · rw [hew, zero_add, hsum_eq]; omega
      by_cases htz1 : t z = 1
      · refine lift_from L' hDec' ?_
        rw [htz1]
        rcases h : endCount L' z' with _ | m
        · rw [Nat.dist_zero_left]; omega
        · rw [show Nat.dist (m + 1) 1 = m by simp [Nat.dist]]; rw [h] at hPsi'; omega
      · have htz2 : t z = 2 := by omega
        by_cases hez0 : endCount L' z' = 0
        · obtain ⟨u, hzu⟩ := hnoiso' z'
          obtain ⟨L₀, hDec₀, hez2, hother⟩ := exists_split_at_internal hDec' hzu hez0
          refine lift_from L₀ hDec₀ ?_
          have hsame : (∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L₀ x) (t' x)) =
              ∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L' x) (t' x) :=
            Finset.sum_congr rfl fun x hx => by rw [hother x (Finset.mem_erase.mp hx).1]
          rw [hsame, hez2, htz2, Nat.dist_self, zero_add]; omega
        · refine lift_from L' hDec' ?_
          rw [htz2]
          rcases h : endCount L' z' with _ | _ | m
          · exact absurd h hez0
          · rw [show Nat.dist 1 2 = 1 by decide]; omega
          · rw [show Nat.dist (m + 1 + 1) 2 = m by simp [Nat.dist]]; rw [h] at hPsi'; omega
  · exact pTree_series_lift hwa hwb hnab hdeg2 hPT' y hyw t ht

/-- **Unconditional Full `PTree` Series-Contraction Closure on Odd Order (`|V| = 2m + 1`):**
`Odd |V|` + `PTree (contractDeg2 B w a b)` ALONE implies full `PTree B` for ALL `y : V`! -/
theorem pTree_series_odd_full {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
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
          ∑ x ∈ Finset.univ.erase a', endCount L' x :=
        Finset.sum_congr rfl fun x _ => Nat.dist_zero_right _
      rw [h1, Finset.add_sum_erase _ _ (Finset.mem_univ a'), sum_endCount_eq_two_mul_length]
    rw [hsum'] at hPsi'
    have hcard_sub : Fintype.card {x : V // x ≠ w} + 1 = Fintype.card V := by
      rw [card_subtype_ne w]; have := Fintype.card_pos_iff.mpr ⟨w⟩; omega
    obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hDec'
    have hlen_eq : 2 * L.length = 2 * L'.length := by
      rw [← sum_endCount_eq_two_mul_length L, ← sum_endCount_eq_two_mul_length L',
          ← Finset.add_sum_erase _ _ (Finset.mem_univ w), hew, zero_add]
      refine (Finset.sum_bij (fun (x : {u : V // u ≠ w}) _ => x.val)
        (fun x _ => Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.val_injective h)
        (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => (hL_eq x).symm)).symm
    rcases hodd with ⟨m, hm⟩
    refine ⟨L, hDec, ?_, ?_⟩ <;> omega
  exact pTree_series_of_pDagger_w hwa hwb hnab hdeg2 hnoiso' hPT' hPDw

/-- **Strong-Induction Ready `Fin k` Theorem:**
For ANY odd `k ≥ 5` and 2-connected `B : SimpleGraph (Fin k)` having a degree-2 vertex `w`
with non-adjacent neighbors `a, b`, if `PTree` holds for all 2-connected graphs on `Fin (k - 1)`,
then `PTree B` holds! -/
theorem pTree_series_odd_fin {k : ℕ} (hodd : Odd k) (hk5 : 5 ≤ k)
    (B : SimpleGraph (Fin k)) [DecidableRel B.Adj] (h2c : IsTwoConnected B)
    (w : Fin k) (hdeg : B.degree w = 2)
    (a b : Fin k) (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : a ≠ b) (hnab : ¬B.Adj a b)
    (hIH : ∀ B' : SimpleGraph (Fin (k - 1)), IsTwoConnected B' → PTree B') :
    PTree B := by
  have hdeg2 : ∀ z : Fin k, B.Adj w z → z = a ∨ z = b := by
    have hcard : (B.neighborFinset w).card = 2 := by rwa [B.card_neighborFinset_eq_degree]
    have hsub : ({a, b} : Finset (Fin k)) ⊆ B.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact (mem_neighborFinset B w _).mpr (by assumption)
    have hpair : ({a, b} : Finset (Fin k)).card = 2 := Finset.card_pair hab
    have heq : {a, b} = B.neighborFinset w := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro z hz
    have hmem : z ∈ ({a, b} : Finset (Fin k)) := heq ▸ (mem_neighborFinset B w z).mpr hz
    simpa using hmem
  let B' := contractDeg2 B w a b hwa.ne.symm hwb.ne.symm hab
  have h2c' : IsTwoConnected B' :=
    isTwoConnected_contractDeg2 B h2c (by simpa using (by omega : 4 ≤ k)) w a b
      hwa.ne.symm hwb.ne.symm hab hdeg2
  have hcard' : Fintype.card {x : Fin k // x ≠ w} = k - 1 := by
    rw [card_subtype_ne w, Fintype.card_fin]
  let eqv : {x : Fin k // x ≠ w} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard'
  let Bfin : SimpleGraph (Fin (k - 1)) := B'.comap eqv.symm
  let iso : B' ≃g Bfin := { toEquiv := eqv, map_rel_iff' := by intro x y; simp [Bfin] }
  have hPT' : PTree B' := pTree_of_iso iso (hIH Bfin (isTwoConnected_of_iso iso h2c'))
  have hnoiso' : ∀ z : {x : Fin k // x ≠ w}, ∃ u : {x : Fin k // x ≠ w}, B'.Adj z u := by
    intro z
    obtain ⟨y, hyz⟩ := Fintype.exists_ne_of_one_lt_card
      (by omega : 1 < Fintype.card {x : Fin k // x ≠ w}) z
    obtain ⟨p⟩ := h2c'.2.1 z y
    cases p with
    | nil => exact absurd rfl hyz.symm
    | cons hadj _ => exact ⟨_, hadj⟩
  exact pTree_series_odd_full (by simpa using hodd) hwa hwb hnab hdeg2 hnoiso' hPT'

end Erdos583.C1SeriesInline
