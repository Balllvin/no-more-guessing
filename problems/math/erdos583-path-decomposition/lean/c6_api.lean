import FormalConjectures.ErdosProblems.«583»

/-!
# Erdős Problem 583 — Core Lean 4 Formalization API (Coworker 6)

Reusable, zero-sorry infrastructure for Gallai's Path Decomposition Conjecture (`Erdos583.erdos_583`)
and Lovász's 1968 Path-and-Cycle Decomposition Theorem:
1. Ceiling bound `⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2` and `Sym2.map` injectivity.
2. Universe/isomorphism transfer (`SimpleGraph (Fin n)` ↔ arbitrary `[Fintype V]`, and `G.induce S`).
3. Path & cycle subgraph operations: concatenation (`isPath_append_of_disjoint`),
   splitting (`path_split_at_vertex`), fresh-vertex extension & cycle closure,
   cycle opening, and edge-switching (`edge_switch_path_swap`, `edge_switch_path_cycle`).
4. Parity & endpoint lemmas for path/cycle decompositions.
-/

set_option linter.style.moduleDocstring false

open SimpleGraph

namespace Erdos583.C6Api

/-! ## 1. Arithmetic & Sym2 helpers -/

theorem ceil_div_two_eq (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
  rcases n with _ | m
  · norm_num
  · rw [Nat.ceil_eq_iff (by omega : (m + 1 + 1) / 2 ≠ 0)]
    constructor
    · have hlt : 2 * ((m + 1 + 1) / 2 - 1) < m + 1 := by omega
      have hq : (2 : ℚ) * ((((m + 1 + 1) / 2 - 1 : ℕ) : ℚ)) < (m + 1 : ℕ) := by
        exact_mod_cast hlt
      linarith
    · have hle : m + 1 ≤ 2 * ((m + 1 + 1) / 2) := by omega
      have hq : ((m + 1 : ℕ) : ℚ) ≤ (2 : ℚ) * (((m + 1 + 1) / 2 : ℕ) : ℚ) := by
        exact_mod_cast hle
      linarith

theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

/-! ## 2. Cycle subgraphs & Path/Cycle union -/

/-- A subgraph `H` of `G` is a cycle subgraph if it is the subgraph traced out by a cycle in `G`. -/
def IsCycleSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ H = c.toSubgraph

/-- A subgraph `H` of `G` is either a simple path or a simple cycle. -/
def IsPathOrCycle {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  Erdos583.IsPathSubgraph H ∨ IsCycleSubgraph H

/-! ## 3. Universe, Isomorphism & Induced Subgraph Transfer -/

lemma IsPathSubgraph.map_of_injective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {H : G.Subgraph}
    (hH : Erdos583.IsPathSubgraph H) :
    Erdos583.IsPathSubgraph (H.map f) := by
  rcases hH with ⟨u, v, p, hp, rfl⟩
  exact ⟨f u, f v, p.map f, hp.map hf, (Walk.toSubgraph_map f p).symm⟩

lemma IsCycleSubgraph.map_of_injective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {H : G.Subgraph}
    (hH : IsCycleSubgraph H) :
    IsCycleSubgraph (H.map f) := by
  rcases hH with ⟨u, c, hc, rfl⟩
  exact ⟨f u, c.map f, hc.map hf, (Walk.toSubgraph_map f c).symm⟩

lemma IsPathOrCycle.map_of_injective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {H : G.Subgraph}
    (hH : IsPathOrCycle H) :
    IsPathOrCycle (H.map f) :=
  hH.elim (fun h => Or.inl (IsPathSubgraph.map_of_injective f hf h))
          (fun h => Or.inr (IsCycleSubgraph.map_of_injective f hf h))

lemma biUnion_edgeSet_image_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableEq G'.Subgraph] (f : G →g G') (D : Finset G.Subgraph) :
    (⋃ H ∈ D.image (Subgraph.map f), H.edgeSet) =
      Sym2.map f '' (⋃ H ∈ D, H.edgeSet) := by
  ext e
  simp only [Set.mem_iUnion, Finset.mem_image, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨H, hHD, rfl⟩, he⟩
    rw [Subgraph.edgeSet_map] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨H, hHD, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨H, hHD, he₀⟩, rfl⟩
    refine ⟨H.map f, ⟨H, hHD, rfl⟩, ?_⟩
    rw [Subgraph.edgeSet_map]
    exact ⟨e₀, he₀, rfl⟩

lemma subgraph_map_injective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) :
    Function.Injective (Subgraph.map f) := by
  intro H₁ H₂ h
  ext x y
  · constructor <;> intro hx
    · have : f x ∈ (H₁.map f).verts := ⟨x, hx, rfl⟩
      rw [h] at this
      rcases this with ⟨x', hx', hxx'⟩
      rwa [← hf hxx']
    · have : f x ∈ (H₂.map f).verts := ⟨x, hx, rfl⟩
      rw [← h] at this
      rcases this with ⟨x', hx', hxx'⟩
      rwa [← hf hxx']
  · constructor <;> intro hxy
    · have : (H₁.map f).Adj (f x) (f y) := ⟨x, y, hxy, rfl, rfl⟩
      rw [h] at this
      rcases this with ⟨x', y', h', hx', hy'⟩
      rwa [← hf hx', ← hf hy']
    · have : (H₂.map f).Adj (f x) (f y) := ⟨x, y, hxy, rfl, rfl⟩
      rw [← h] at this
      rcases this with ⟨x', y', h', hx', hy'⟩
      rwa [← hf hx', ← hf hy']

lemma edgeSet_iso_image {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') :
    Sym2.map e '' G.edgeSet = G'.edgeSet := by
  ext x
  induction x using Sym2.ind with | _ a b =>
  simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨y, hy, hyab⟩
    induction y using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet] at hy
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hyab
    rcases hyab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.map_rel_iff.mpr hy
    · exact (e.map_rel_iff.mpr hy).symm
  · intro hab
    refine ⟨s(e.symm a, e.symm b), ?_, ?_⟩
    · simpa using (e.symm.map_rel_iff.mpr hab)
    · simp

lemma isDecomposition_map_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableEq G'.Subgraph] (e : G ≃g G') {D : Finset G.Subgraph}
    (hD : IsDecomposition G D) :
    IsDecomposition G' (D.image (Subgraph.map e.toHom)) := by
  rcases hD with ⟨hdisj, hunion⟩
  constructor
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with ⟨K₁, hK₁, rfl⟩
    rcases hH₂ with ⟨K₂, hK₂, rfl⟩
    have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
    have hd : Disjoint K₁.edgeSet K₂.edgeSet := hdisj hK₁ hK₂ hKne
    change Disjoint (Subgraph.map e.toHom K₁).edgeSet (Subgraph.map e.toHom K₂).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (sym2_map_injective e.injective) hd
  · rw [biUnion_edgeSet_image_map, hunion]
    exact edgeSet_iso_image e

/-- Transfer `erdos_583` from `SimpleGraph (Fin n)` to arbitrary `[Fintype V]` in any universe. -/
theorem erdos_583_of_fin
    (hFin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ (n + 1) / 2) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  intro V _ G hG
  let eqv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eqv.symm
  let iso : G ≃g G' :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        simp [G'] }
  have hG' : G'.Connected := hG.map iso.toHom iso.surjective
  obtain ⟨D', hP', hDec', hCard'⟩ := hFin (Fintype.card V) G' hG'
  refine ⟨D'.image (Subgraph.map iso.symm.toHom), ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H', hH', rfl⟩
    exact IsPathSubgraph.map_of_injective iso.symm.toHom iso.symm.injective (hP' H' hH')
  · exact isDecomposition_map_iso iso.symm hDec'
  · rw [ceil_div_two_eq]
    exact le_trans Finset.card_image_le hCard'

/-- Canonical injective homomorphism from an induced subgraph `G.induce S` into `G`. -/
def indHom {V : Type*} (G : SimpleGraph V) (S : Set V) : G.induce S →g G where
  toFun := Subtype.val
  map_rel' h := h

lemma indHom_injective {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Function.Injective (indHom G S) := Subtype.val_injective

lemma IsPathSubgraph.map_induce {V : Type*} (G : SimpleGraph V) (S : Set V)
    {H : (G.induce S).Subgraph} (hH : Erdos583.IsPathSubgraph H) :
    Erdos583.IsPathSubgraph (H.map (indHom G S)) :=
  IsPathSubgraph.map_of_injective (indHom G S) (indHom_injective G S) hH

lemma IsCycleSubgraph.map_induce {V : Type*} (G : SimpleGraph V) (S : Set V)
    {H : (G.induce S).Subgraph} (hH : IsCycleSubgraph H) :
    IsCycleSubgraph (H.map (indHom G S)) :=
  IsCycleSubgraph.map_of_injective (indHom G S) (indHom_injective G S) hH

/-! ## 4. Core Path & Cycle Manipulation Primitives -/

/-- Concatenating two simple paths that share only their joining vertex yields a simple path. -/
theorem isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro a ha b hb hab
  exact hd ha (hab ▸ hb)

/-- Extending a simple path by a single edge to a fresh vertex yields a simple path. -/
theorem isPath_concat_of_notMem {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (h : G.Adj v w) (hw : w ∉ p.support) :
    (p.concat h).IsPath := by
  rw [Walk.concat_eq_append]
  apply isPath_append_of_disjoint hp (Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]))
  intro x hxp hxq
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hxq
  subst hxq
  exact hw hxp

/-- Splitting a simple path at any vertex `v ∈ p.support` produces two edge-disjoint simple paths
whose edge sets partition `p.toSubgraph.edgeSet`. -/
theorem path_split_at_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u w) (hp : p.IsPath) (hv : v ∈ p.support) :
    (p.takeUntil v hv).IsPath ∧
    (p.dropUntil v hv).IsPath ∧
    Disjoint (p.takeUntil v hv).toSubgraph.edgeSet (p.dropUntil v hv).toSubgraph.edgeSet ∧
    (p.takeUntil v hv).toSubgraph.edgeSet ∪ (p.dropUntil v hv).toSubgraph.edgeSet =
      p.toSubgraph.edgeSet := by
  refine ⟨hp.takeUntil hv, hp.dropUntil hv, ?_, ?_⟩
  · have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
    rw [← p.take_spec hv, Walk.edges_append, List.nodup_append] at hnodup
    rw [Set.disjoint_left]
    intro e he1 he2
    rw [Walk.mem_edges_toSubgraph] at he1 he2
    exact hnodup.2.2 e he1 e he2 rfl
  · ext e
    simp only [Set.mem_union, Walk.mem_edges_toSubgraph]
    conv_rhs => rw [← p.take_spec hv, Walk.edges_append, List.mem_append]

/-- Extending a simple path `p : G.Walk u v` by an edge `h : G.Adj v z` to a vertex `z ∉ p.support`
produces a simple path whose edge set is `insert s(v, z) p.toSubgraph.edgeSet`. -/
theorem extend_path_by_fresh_vertex {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.IsPath) (h : G.Adj v z) (hz : z ∉ p.support) :
    (p.concat h).IsPath ∧
    s(v, z) ∉ p.toSubgraph.edgeSet ∧
    (p.concat h).toSubgraph.edgeSet = insert s(v, z) p.toSubgraph.edgeSet := by
  refine ⟨isPath_concat_of_notMem hp h hz, ?_, ?_⟩
  · intro hmem
    rw [Walk.mem_edges_toSubgraph] at hmem
    exact hz (Walk.snd_mem_support_of_mem_edges p hmem)
  · ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    tauto

/-- Closing a non-trivial simple path `p : G.Walk u v` (`u ≠ v`) through a fresh vertex
`z ∉ p.support` adjacent to both `u` and `v` produces a simple cycle covering
`insert s(z, u) (insert s(v, z) p.toSubgraph.edgeSet)`. -/
theorem close_path_by_fresh_vertex {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.IsPath) (huv : u ≠ v) (hz : z ∉ p.support)
    (hu : G.Adj z u) (hv : G.Adj v z) :
    (Walk.cons hu (p.concat hv)).IsCycle ∧
    s(z, u) ∉ p.toSubgraph.edgeSet ∧
    s(v, z) ∉ p.toSubgraph.edgeSet ∧
    s(z, u) ≠ s(v, z) ∧
    (Walk.cons hu (p.concat hv)).toSubgraph.edgeSet =
      insert s(z, u) (insert s(v, z) p.toSubgraph.edgeSet) := by
  have hne_edge : s(z, u) ≠ s(v, z) := by
    intro h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hv.ne rfl
    · exact huv rfl
  have hzu_not : s(z, u) ∉ p.toSubgraph.edgeSet := by
    intro hm
    rw [Walk.mem_edges_toSubgraph] at hm
    exact hz (Walk.fst_mem_support_of_mem_edges p hm)
  have hvz_not : s(v, z) ∉ p.toSubgraph.edgeSet := by
    intro hm
    rw [Walk.mem_edges_toSubgraph] at hm
    exact hz (Walk.snd_mem_support_of_mem_edges p hm)
  have hcat_path : (p.concat hv).IsPath := isPath_concat_of_notMem hp hv hz
  have hcyc : (Walk.cons hu (p.concat hv)).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hcat_path, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (hm | heq)
    · exact hzu_not ((Walk.mem_edges_toSubgraph p).mpr hm)
    · exact hne_edge heq
  refine ⟨hcyc, hzu_not, hvz_not, hne_edge, ?_⟩
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_concat,
    List.mem_cons, List.concat_eq_append, List.mem_append, Set.mem_insert_iff]
  tauto

/-- Opening a cycle `c : G.Walk u u` at its first edge yields a non-trivial simple path
plus that first edge, edge-disjointly partitioning `c.toSubgraph.edgeSet`. -/
theorem cycle_open_at_first_edge {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) :
    ∃ (v : V) (_h : G.Adj u v) (p : G.Walk v u),
      p.IsPath ∧ ¬p.Nil ∧
      s(u, v) ∉ p.toSubgraph.edgeSet ∧
      c.toSubgraph.edgeSet = insert s(u, v) p.toSubgraph.edgeSet := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | cons h p =>
    rename_i v
    have hiff := (Walk.cons_isCycle_iff p h).mp hc
    refine ⟨v, h, p, hiff.1, Walk.not_nil_of_isCycle_cons hc, ?_, ?_⟩
    · rw [Walk.mem_edges_toSubgraph]; exact hiff.2
    · ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]

/-- Merging two edge-disjoint simple paths sharing only their joining vertex produces one
simple path with the exact union of their edge sets. -/
theorem path_merge_at_common_endpoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath ∧
    (p.append q).toSubgraph.edgeSet = p.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet := by
  refine ⟨isPath_append_of_disjoint hp hq hd, ?_⟩
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]

/-- Edge-switching (tail-swapping) between two edge-disjoint simple paths `p` and `q`
meeting at a vertex `x` when the crossed halves are internally vertex-disjoint. -/
theorem edge_switch_path_swap {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u₁ v₁ u₂ v₂ x : V}
    (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂)
    (hp : p.IsPath) (hq : q.IsPath)
    (hed : Disjoint p.toSubgraph.edgeSet q.toSubgraph.edgeSet)
    (hxp : x ∈ p.support) (hxq : x ∈ q.support)
    (hd₁ : (p.takeUntil x hxp).support.Disjoint (q.dropUntil x hxq).support.tail)
    (hd₂ : (q.takeUntil x hxq).support.Disjoint (p.dropUntil x hxp).support.tail) :
    let p' := (p.takeUntil x hxp).append (q.dropUntil x hxq)
    let q' := (q.takeUntil x hxq).append (p.dropUntil x hxp)
    p'.IsPath ∧ q'.IsPath ∧
    Disjoint p'.toSubgraph.edgeSet q'.toSubgraph.edgeSet ∧
    p'.toSubgraph.edgeSet ∪ q'.toSubgraph.edgeSet =
      p.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet := by
  have ⟨hp1, hp2, hpdisj, hpunion⟩ := path_split_at_vertex p hp hxp
  have ⟨hq1, hq2, hqdisj, hqunion⟩ := path_split_at_vertex q hq hxq
  have hp' := path_merge_at_common_endpoint hp1 hq2 hd₁
  have hq' := path_merge_at_common_endpoint hq1 hp2 hd₂
  refine ⟨hp'.1, hq'.1, ?_, ?_⟩
  · rw [hp'.2, hq'.2]
    have h1 : Disjoint (p.takeUntil x hxp).toSubgraph.edgeSet (q.takeUntil x hxq).toSubgraph.edgeSet :=
      hed.mono (by rw [← hpunion]; exact Set.subset_union_left)
               (by rw [← hqunion]; exact Set.subset_union_left)
    have h2 : Disjoint (q.dropUntil x hxq).toSubgraph.edgeSet (p.dropUntil x hxp).toSubgraph.edgeSet :=
      hed.symm.mono (by rw [← hqunion]; exact Set.subset_union_right)
                    (by rw [← hpunion]; exact Set.subset_union_right)
    exact Disjoint.union_left
      (Disjoint.union_right h1 hpdisj)
      (Disjoint.union_right hqdisj.symm h2)
  · rw [hp'.2, hq'.2, ← hpunion, ← hqunion]
    ext e; simp only [Set.mem_union]; tauto

/-- Switching an edge from a cycle `c : G.Walk v v` onto an edge-disjoint path `p : G.Walk u v`
when the first neighbor `w` of `v` along `c` is not on `p`: moves `s(v, w)` from `c` onto `p`,
turning `p` and `c` into two edge-disjoint simple paths `(p.concat h)` and `q` covering the
exact same edges. -/
theorem edge_switch_path_cycle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.IsPath)
    (h : G.Adj v w) (q : G.Walk w v) (hc : (Walk.cons h q).IsCycle)
    (hed : Disjoint p.toSubgraph.edgeSet (Walk.cons h q).toSubgraph.edgeSet)
    (hw : w ∉ p.support) :
    (p.concat h).IsPath ∧ q.IsPath ∧
    Disjoint (p.concat h).toSubgraph.edgeSet q.toSubgraph.edgeSet ∧
    (p.concat h).toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet =
      p.toSubgraph.edgeSet ∪ (Walk.cons h q).toSubgraph.edgeSet := by
  have hiff := (Walk.cons_isCycle_iff q h).mp hc
  have hq : q.IsPath := hiff.1
  have hvw_not_q : s(v, w) ∉ q.toSubgraph.edgeSet := by
    rw [Walk.mem_edges_toSubgraph]; exact hiff.2
  have hext := extend_path_by_fresh_vertex p hp h hw
  have hc_edges : (Walk.cons h q).toSubgraph.edgeSet = insert s(v, w) q.toSubgraph.edgeSet := by
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
  refine ⟨hext.1, hq, ?_, ?_⟩
  · rw [hext.2.2, Set.disjoint_insert_left]
    refine ⟨hvw_not_q, ?_⟩
    exact hed.mono_right (by rw [hc_edges]; exact Set.subset_insert _ _)
  · rw [hext.2.2, hc_edges]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff]; tauto

/-! ## 5. Degree & Parity Lemmas for Path/Cycle Decompositions -/

/-- The finite set of edges of subgraph `H` incident to vertex `v`. -/
noncomputable def incEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ H.edgeSet ∧ v ∈ e)

/-- The finite set of edges of `G` incident to vertex `v`. -/
noncomputable def graphIncEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ v ∈ e)

lemma card_incEdges_eq_ncard_neighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) :
    (incEdges H v).card = (H.neighborSet v).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  have hEq : (incEdges H v : Set (Sym2 V)) = (fun w => s(v, w)) '' H.neighborSet v := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [incEdges, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Subgraph.mem_edgeSet, Sym2.mem_iff, Set.mem_image, Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨w, hvw, hsw⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsw
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hvw, Or.inl rfl⟩
      · exact ⟨hvw.symm, Or.inr rfl⟩
  rw [hEq, Set.ncard_image_of_injective]
  intro w₁ w₂ h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

lemma card_graphIncEdges_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (graphIncEdges G v).card = G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_).symm
  · intro w hw
    simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeSet]
    exact ⟨(mem_neighborFinset G v w).mp hw, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff] at he
    rcases he with ⟨hab, hve⟩
    rcases hve with rfl | rfl
    · exact ⟨b, (mem_neighborFinset G v b).mpr hab, rfl⟩
    · exact ⟨a, (mem_neighborFinset G v a).mpr hab.symm, Sym2.eq_swap⟩

/-- In any decomposition `D` of `G`, the degree of `v` in `G` equals the sum of its incident
edge counts across all `H ∈ D`. -/
lemma degree_eq_sum_incEdges_of_decomposition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset G.Subgraph}
    (hD : IsDecomposition G D) (v : V) :
    G.degree v = ∑ H ∈ D, (incEdges H v).card := by
  classical
  rw [← card_graphIncEdges_eq_degree G v]
  have hbi : graphIncEdges G v = D.biUnion (fun H => incEdges H v) := by
    ext e
    simp only [graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    have hmem : e ∈ G.edgeSet ↔ ∃ H ∈ D, e ∈ H.edgeSet := by
      rw [← hD.2]
      simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨heG, hve⟩
      rcases hmem.mp heG with ⟨H, hHD, heH⟩
      exact ⟨H, hHD, heH, hve⟩
    · rintro ⟨H, hHD, heH, hve⟩
      exact ⟨hmem.mpr ⟨H, hHD, heH⟩, hve⟩
  rw [hbi, Finset.card_biUnion]
  intro H₁ hH₁ H₂ hH₂ hne
  change Disjoint (incEdges H₁ v) (incEdges H₂ v)
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  exact Set.disjoint_left.mp (hD.1 hH₁ hH₂ hne) he₁.1 he₂.1

/-- Every vertex has even degree (0 or 2) in a simple cycle subgraph. -/
lemma even_incEdges_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (v : V) :
    Even (incEdges c.toSubgraph v).card := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hv : v ∈ c.support
  · let c' := c.rotate v hv
    have hc' : c'.IsCycle := hc.rotate hv
    have hsub : c'.toSubgraph = c.toSubgraph := Walk.toSubgraph_rotate c hv
    rw [← hsub, hc'.neighborSet_toSubgraph_endpoint]
    have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
    rw [Set.ncard_pair hne]
    exact ⟨1, rfl⟩
  · have hemp : c.toSubgraph.neighborSet v = ∅ := by
      ext w
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (Walk.mem_support_of_adj_toSubgraph hadj)
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

/-- In a simple path `p : G.Walk u w`, any vertex `v ≠ u` and `v ≠ w` has even degree (0 or 2)
in `p.toSubgraph`. -/
lemma even_incEdges_of_isPath_of_ne_endpoints {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u w : V} {p : G.Walk u w} (hp : p.IsPath) {v : V} (hvu : v ≠ u) (hvw : v ≠ w) :
    Even (incEdges p.toSubgraph v).card := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hv : v ∈ p.support
  · rw [Walk.mem_support_iff_exists_getVert] at hv
    rcases hv with ⟨i, rfl, hi⟩
    have hi0 : i ≠ 0 := by
      intro h0; subst h0; simp at hvu
    have hil : i ≠ p.length := by
      intro hl; subst hl; simp at hvw
    have hi_lt : i < p.length := lt_of_le_of_ne hi hil
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hi_lt]
    exact ⟨1, rfl⟩
  · have hemp : p.toSubgraph.neighborSet v = ∅ := by
      ext x
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (Walk.mem_support_of_adj_toSubgraph hadj)
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

/-- In a path-and-cycle decomposition `D` of `G`, every odd-degree vertex `v` of `G` must be
an endpoint of some non-trivial path `p` with `p.toSubgraph ∈ D`. -/
theorem exists_path_endpoint_of_odd_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset G.Subgraph}
    (hPC : ∀ H ∈ D, IsPathOrCycle H) (hD : IsDecomposition G D)
    {v : V} (hodd : Odd (G.degree v)) :
    ∃ H ∈ D, ∃ (w : V) (p : G.Walk v w), p.IsPath ∧ v ≠ w ∧ H = p.toSubgraph := by
  by_contra hnone
  push Not at hnone
  have heven_all : ∀ H ∈ D, Even (incEdges H v).card := by
    intro H hHD
    rcases hPC H hHD with ⟨a, b, p, hp, rfl⟩ | ⟨u, c, hc, rfl⟩
    · by_cases hab : a = b
      · subst hab
        have hnil : p = Walk.nil := by
          cases p with
          | nil => rfl
          | cons h p' =>
            exfalso
            exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
        subst hnil
        rw [card_incEdges_eq_ncard_neighborSet]
        have hemp : (Walk.nil : G.Walk a a).toSubgraph.neighborSet v = ∅ := by
          ext x; simp
        rw [hemp, Set.ncard_empty]; exact ⟨0, rfl⟩
      · have hva : v ≠ a := by
          intro h; subst h
          exact hnone p.toSubgraph hHD b p hp hab rfl
        have hvb : v ≠ b := by
          intro h; subst h
          exact hnone p.toSubgraph hHD a p.reverse hp.reverse (Ne.symm hab)
            (Walk.toSubgraph_reverse p).symm
        exact even_incEdges_of_isPath_of_ne_endpoints hp hva hvb
    · exact even_incEdges_of_isCycle hc v
  have hdeg_even : Even (G.degree v) := by
    rw [degree_eq_sum_incEdges_of_decomposition hD v]
    exact Finset.sum_induction (fun H => (incEdges H v).card) Even
      (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ heven_all
  exact Nat.not_even_iff_odd.mpr hodd hdeg_even

end Erdos583.C6Api
