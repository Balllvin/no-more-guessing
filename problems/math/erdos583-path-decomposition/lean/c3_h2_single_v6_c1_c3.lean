import C3SingleV6Base

/-!
# Erdős Problem 583 — `Δ ≤ 6, |V_6| ≤ 1` `C1` & `C3` Induction Steps (`C3SingleV6C1C3`)

Defines `MaxDeg6AtMostOneV6`, `SingleV6IH`, and proves the `C1` (`singleV6Goal_of_HasC1`) and
`C3` (`singleV6Goal_of_HasC3`) induction steps for connected graphs with `Δ ≤ 6` and at most one
degree-6 vertex!
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C1SeriesInline
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.BonamyPerrett2019
open Erdos583.C3H2SingleV6Complete

namespace Erdos583.C3SingleV6C1C3

/-- `G` has maximum degree `≤ 6` and AT MOST ONE vertex of degree `6`. -/
def MaxDeg6AtMostOneV6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ w : V, G.degree w ≤ 6) ∧ ∀ u w : V, G.degree u = 6 → G.degree w = 6 → u = w

/-- Strong induction hypothesis for `SingleV6Goal` on `Fin m` (`m < n`). -/
def SingleV6IH (n : ℕ) : Prop :=
  ∀ (m : ℕ), m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.Connected → MaxDeg6AtMostOneV6 H → SingleV6Goal H

/-- Inherit `MaxDeg6AtMostOneV6` along any injection `f : W → V` that does not increase degrees. -/
lemma maxDeg6AtMostOneV6_of_inj_deg_le {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : MaxDeg6AtMostOneV6 G) (f : W → V) (hf : Function.Injective f)
    (hdeg : ∀ x : W, H.degree x ≤ G.degree (f x)) :
    MaxDeg6AtMostOneV6 H := by
  refine ⟨fun x => (hdeg x).trans (hG.1 (f x)), fun u w hu hw => ?_⟩
  have hfu : G.degree (f u) = 6 := le_antisymm (hG.1 (f u)) (hu ▸ hdeg u)
  have hfw : G.degree (f w) = 6 := le_antisymm (hG.1 (f w)) (hw ▸ hdeg w)
  exact hf (hG.2 (f u) (f w) hfu hfw)

/-- Transport `SingleV6IH n` to an arbitrary finite type `W` with `Fintype.card W < n`. -/
lemma singleV6Goal_of_ih_arb {n : ℕ} (hIH : SingleV6IH n)
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hlt : Fintype.card W < n) (hconn : H.Connected) (h6 : MaxDeg6AtMostOneV6 H) :
    SingleV6Goal H := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := SimpleGraph.comap e.symm H
  let iso : H ≃g H' := { toEquiv := e, map_rel_iff' := by intro a b; simp [H'] }
  have hconn' : H'.Connected := by
    obtain ⟨w₀⟩ := hconn.nonempty
    refine @SimpleGraph.Connected.mk _ _ ?_ ⟨e w₀⟩
    intro x y
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hdeg' : ∀ x : Fin (Fintype.card W), H'.degree x = H.degree (e.symm x) := fun x => by
    have h := iso.degree_eq (e.symm x)
    have h1 : iso (e.symm x) = x := e.apply_symm_apply x
    rw [h1] at h; exact h
  have h6' : MaxDeg6AtMostOneV6 H' :=
    maxDeg6AtMostOneV6_of_inj_deg_le h6 e.symm e.symm.injective (fun x => (hdeg' x).le)
  exact singleV6Goal_of_iso iso.symm (hIH (Fintype.card W) hlt H' hconn' h6')

/-- Helper: `card` of `{z : V // z ≠ u ∧ z ≠ v}` when `u ≠ v`. -/
private lemma card_ne_two' {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {z : V // z ≠ u ∧ z ≠ v} = Fintype.card V - 2 := by
  have h1 : Fintype.card {z : V // z ≠ u ∧ z ≠ v} = (Finset.univ \ ({u, v} : Finset V)).card := by
    rw [Fintype.card_subtype]; congr 1; ext z; simp [not_or]
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]

/-- Helper: extract 6 pairwise distinctness facts from `{a, b, c, d}.card = 4`. -/
private lemma card_four_distinct' {V : Type*} [DecidableEq V] {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle3 : ∀ x y z : V, ({x, y, z} : Finset V).card ≤ 3 := fun x y z =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; subst heq; have : ({a, a, c, d} : Finset V) = {a, c, d} := by ext z; simp
    rw [this] at h; have := hle3 a c d; omega
  · intro heq; subst heq; have : ({a, b, a, d} : Finset V) = {a, b, d} := by ext z; simp; tauto
    rw [this] at h; have := hle3 a b d; omega
  · intro heq; subst heq; have : ({a, b, c, a} : Finset V) = {a, b, c} := by ext z; simp; tauto
    rw [this] at h; have := hle3 a b c; omega
  · intro heq; subst heq; have : ({a, b, b, d} : Finset V) = {a, b, d} := by ext z; simp
    rw [this] at h; have := hle3 a b d; omega
  · intro heq; subst heq; have : ({a, b, c, b} : Finset V) = {a, b, c} := by ext z; simp; tauto
    rw [this] at h; have := hle3 a b c; omega
  · intro heq; subst heq; have : ({a, b, c, c} : Finset V) = {a, b, c} := by ext z; simp
    rw [this] at h; have := hle3 a b c; omega

/-- Helper: every vertex of `G'` (after removing `u, v`) reaches a neighbor of `u` or `v`. -/
private lemma reach_neighbor_of_remove_two' {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (G' : SimpleGraph {z : V // z ≠ u ∧ z ≠ v})
    (hG_in : ∀ a b : {z : V // z ≠ u ∧ z ≠ v}, G.Adj a.1 b.1 → G'.Adj a b)
    (x : {z : V // z ≠ u ∧ z ≠ v}) :
    ∃ y : {z : V // z ≠ u ∧ z ≠ v}, G'.Reachable x y ∧ (G.Adj u y.1 ∨ G.Adj v y.1) := by
  obtain ⟨p⟩ := hconn x.1 u
  have hrec : ∀ {a b : V} (w : G.Walk a b), (b = u ∨ b = v) → (ha : a ≠ u ∧ a ≠ v) →
      ∃ y : {z : V // z ≠ u ∧ z ≠ v}, G'.Reachable ⟨a, ha⟩ y ∧ (G.Adj u y.1 ∨ G.Adj v y.1) := by
    intro a b w; induction w with
    | nil => rintro (rfl | rfl) ha; exact absurd rfl ha.1; exact absurd rfl ha.2
    | @cons s1 s2 _ hs12 r ih =>
      intro hb hs1
      by_cases hs2 : s2 ≠ u ∧ s2 ≠ v
      · obtain ⟨y, hr, hy⟩ := ih hb hs2
        exact ⟨y, (hG_in ⟨s1, hs1⟩ ⟨s2, hs2⟩ hs12).reachable.trans hr, hy⟩
      · push Not at hs2
        refine ⟨⟨s1, hs1⟩, SimpleGraph.Reachable.refl _, ?_⟩
        by_cases h1 : s2 = u
        · exact Or.inl (h1 ▸ hs12.symm)
        · exact Or.inr ((hs2 h1) ▸ hs12.symm)
  exact hrec p (Or.inl rfl) x.2

/-- Map a simple path `p` across an injection `f : V → W` whenever every edge of `p` maps to an
edge of `G₂`. -/
lemma map_walk_of_edges {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    {a b : V} (p : G₁.Walk a b) (hp : p.IsPath)
    (hadj : ∀ x y : V, s(x, y) ∈ p.edges → G₂.Adj (f x) (f y)) :
    ∃ q : G₂.Walk (f a) (f b), q.IsPath ∧
      q.support = p.support.map f ∧
      q.toSubgraph.edgeSet = Sym2.map f '' p.toSubgraph.edgeSet := by
  induction p with
  | nil =>
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
    ext e; simp
  | @cons v₁ v₂ v₃ h12 rest ih =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hrest_p : rest.IsPath := Walk.IsPath.mk' hnd.2
    have h12' : G₂.Adj (f v₁) (f v₂) := hadj v₁ v₂ (by simp [Walk.edges_cons])
    obtain ⟨q, hq_p, hq_supp, hq_edge⟩ := ih hrest_p (fun x y hxy =>
      hadj x y (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hxy))
    have hnot : f v₁ ∉ q.support := by
      rw [hq_supp, List.mem_map]
      rintro ⟨z, hz, hfz⟩
      exact hnd.1 (hf hfz ▸ hz)
    refine ⟨Walk.cons h12' q, Walk.IsPath.cons hq_p hnot, ?_, ?_⟩
    · simp [Walk.support_cons, hq_supp]
    · ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_image]
      rw [← Walk.mem_edges_toSubgraph q, hq_edge]
      simp only [Set.mem_image, Walk.mem_edges_toSubgraph]
      constructor
      · rintro (rfl | ⟨e', he', rfl⟩)
        · exact ⟨s(v₁, v₂), Or.inl rfl, by simp [Sym2.map_mk]⟩
        · exact ⟨e', Or.inr he', rfl⟩
      · rintro ⟨e', rfl | he', rfl⟩
        · exact Or.inl (by simp [Sym2.map_mk])
        · exact Or.inr ⟨e', he', rfl⟩

/-- Map a single `PathPiece` across an injection `f`. -/
lemma map_piece_of_edges {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f) (P : PathPiece G₁)
    (hadj : ∀ x y : V, s(x, y) ∈ P.walk.edges → G₂.Adj (f x) (f y)) :
    ∃ Q : PathPiece G₂,
      Q.fst = f P.fst ∧ Q.snd = f P.snd ∧
      Q.walk.support = P.walk.support.map f ∧
      Q.walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  obtain ⟨q, hq_p, hq_supp, hq_edge⟩ := map_walk_of_edges f hf P.walk P.isPath hadj
  exact ⟨⟨f P.fst, f P.snd, q, hq_p, fun h => P.ne_ends (hf h)⟩, rfl, rfl, hq_supp, hq_edge⟩

/-- Map an entire `PairwiseEdgeDisj` path list across an injection `f`. -/
lemma map_pathList_of_edges {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    {L : List (PathPiece G₁)} (hL : PairwiseEdgeDisj L)
    (hadj : ∀ x y : V, s(x, y) ∈ edgeUnion L → G₂.Adj (f x) (f y)) :
    ∃ L' : List (PathPiece G₂),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = Sym2.map f '' edgeUnion L := by
  induction L with
  | nil => exact ⟨[], rfl, List.Pairwise.nil, by simp [edgeUnion]⟩
  | cons P rest ih =>
    have hcons := List.pairwise_cons.mp hL
    have hP_adj : ∀ x y : V, s(x, y) ∈ P.walk.edges → G₂.Adj (f x) (f y) := fun x y hxy =>
      hadj x y (Set.mem_iUnion₂.mpr ⟨P, List.mem_cons_self .., (Walk.mem_edges_toSubgraph _).mpr hxy⟩)
    obtain ⟨Q, _, _, _, hQ_edge⟩ := map_piece_of_edges f hf P hP_adj
    obtain ⟨rest', hlen', hdisj', hunion'⟩ := ih hcons.2 (fun x y hxy =>
      hadj x y (by
        rcases Set.mem_iUnion₂.mp hxy with ⟨R, hR, he⟩
        exact Set.mem_iUnion₂.mpr ⟨R, List.mem_cons_of_mem _ hR, he⟩))
    refine ⟨Q :: rest', by simp [hlen'], ?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun R hR => ?_, hdisj'⟩
      have hsub : R.walk.toSubgraph.edgeSet ⊆ edgeUnion rest' :=
        Set.subset_biUnion_of_mem (u := fun T : PathPiece G₂ => T.walk.toSubgraph.edgeSet) hR
      refine Set.disjoint_of_subset_right hsub ?_
      rw [hQ_edge, hunion']
      refine Set.disjoint_image_of_injective (Sym2.map.injective hf) ?_
      rw [Set.disjoint_left]; intro e heP heR
      rcases Set.mem_iUnion₂.mp heR with ⟨T, hT, heT⟩
      exact Set.disjoint_left.mp (hcons.1 T hT) heP heT
    · ext e
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, Set.mem_image]
      constructor
      · rintro ⟨R, rfl | hR, he⟩
        · rw [hQ_edge] at he; rcases he with ⟨e', he', rfl⟩
          exact ⟨e', ⟨P, Or.inl rfl, he'⟩, rfl⟩
        · have : e ∈ edgeUnion rest' := Set.mem_iUnion₂.mpr ⟨R, hR, he⟩
          rw [hunion'] at this; rcases this with ⟨e', he', rfl⟩
          rcases Set.mem_iUnion₂.mp he' with ⟨T, hT, heT⟩
          exact ⟨e', ⟨T, Or.inr hT, heT⟩, rfl⟩
      · rintro ⟨e', ⟨T, rfl | hT, heT⟩, rfl⟩
        · exact ⟨Q, Or.inl rfl, by rw [hQ_edge]; exact ⟨e', heT, rfl⟩⟩
        · have : Sym2.map f e' ∈ edgeUnion rest' := by
            rw [hunion']; exact ⟨e', Set.mem_iUnion₂.mpr ⟨T, hT, heT⟩, rfl⟩
          rcases Set.mem_iUnion₂.mp this with ⟨R, hR, heR⟩
          exact ⟨R, Or.inr hR, heR⟩

open scoped Classical in
/-- **Conditional Double Subdivision (`conditional_double_subdivide`):**
Subdivides `s(a₁, b₁)` via `u` if present in `edgeUnion L'`, and `s(a₂, b₂)` via `v` if present. -/
lemma conditional_double_subdivide {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v a₁ b₁ a₂ b₂ : V}
    (huv : u ≠ v) (hua₁ : G.Adj u a₁) (hub₁ : G.Adj u b₁)
    (hva₂ : G.Adj v a₂) (hvb₂ : G.Adj v b₂)
    (ha₂b₂ : a₂ ≠ b₂) (he12 : s(a₁, b₁) ≠ s(a₂, b₂))
    (ha₁_ne : a₁ ≠ u ∧ a₁ ≠ v) (hb₁_ne : b₁ ≠ u ∧ b₁ ≠ v)
    (ha₂_ne : a₂ ≠ u ∧ a₂ ≠ v) (hb₂_ne : b₂ ≠ u ∧ b₂ ≠ v)
    (G' : SimpleGraph {z : V // z ≠ u ∧ z ≠ v})
    (hG'_adj : ∀ x y : {z : V // z ≠ u ∧ z ≠ v},
      G'.Adj x y → G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a₁, b₁) ∨ s(x.1, y.1) = s(a₂, b₂))
    {L' : List (PathPiece G')} (hL' : PairwiseEdgeDisj L') :
    ∃ L : List (PathPiece G),
      L.length = L'.length ∧
      PairwiseEdgeDisj L ∧
      edgeUnion L =
        ((Sym2.map Subtype.val '' edgeUnion L') \ {s(a₁, b₁), s(a₂, b₂)}) ∪
        (if s(a₁, b₁) ∈ Sym2.map Subtype.val '' edgeUnion L' then {s(a₁, u), s(u, b₁)} else ∅) ∪
        (if s(a₂, b₂) ∈ Sym2.map Subtype.val '' edgeUnion L' then {s(a₂, v), s(v, b₂)} else ∅) := by
  classical
  let G₁ : SimpleGraph {z : V // z ≠ v} := {
    Adj := fun x y => G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a₂, b₂)
    symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (Sym2.eq_swap.trans h2))⟩
    loopless := ⟨fun x h => h.elim (G.loopless.irrefl x.1) (fun h2 => by
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h2 : (x.1 = a₂ ∧ x.1 = b₂) ∨ (x.1 = b₂ ∧ x.1 = a₂))
        with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ha₂b₂ (h1.symm.trans h2)
      · exact ha₂b₂ (h2.symm.trans h1))⟩
  }
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
  have hf₁ : Function.Injective f₁ := fun x y h => Subtype.ext (congrArg (fun a : {z : V // z ≠ v} => a.1) h)
  have hstep1 : ∃ L₁ : List (PathPiece G₁),
      L₁.length = L'.length ∧
      PairwiseEdgeDisj L₁ ∧
      Sym2.map Subtype.val '' edgeUnion L₁ =
        ((Sym2.map Subtype.val '' edgeUnion L') \ {s(a₁, b₁)}) ∪
        (if s(a₁, b₁) ∈ Sym2.map Subtype.val '' edgeUnion L' then {s(a₁, u), s(u, b₁)} else ∅) := by
    by_cases h1 : s(a₁, b₁) ∈ Sym2.map Subtype.val '' edgeUnion L'
    · have h1' : s(⟨a₁, ha₁_ne.2⟩, ⟨b₁, hb₁_ne.2⟩) ∈ Sym2.map f₁ '' edgeUnion L' := by
        rcases h1 with ⟨e', he', heq⟩
        refine ⟨e', he', Sym2.map.injective Subtype.val_injective ?_⟩
        induction e' using Sym2.ind with | _ x y =>
        simpa [f₁, Sym2.map_mk] using heq
      obtain ⟨L₁, hlen₁, hdisj₁, hunion₁, _, _⟩ :=
        single_subdivide_pathList (G := G₁) (G' := G') f₁ hf₁
          ⟨u, huv⟩ ⟨a₁, ha₁_ne.2⟩ ⟨b₁, hb₁_ne.2⟩
          (fun z hz => z.2.1 (congrArg Subtype.val hz))
          (Or.inl hua₁) (Or.inl hub₁)
          (fun x y hxy hne => by
            rcases hG'_adj x y hxy with hG | he1 | he2
            · exact Or.inl hG
            · exfalso; apply hne
              exact Sym2.map.injective Subtype.val_injective (by simpa [f₁, Sym2.map_mk] using he1)
            · exact Or.inr he2)
          hL' h1'
      refine ⟨L₁, hlen₁, hdisj₁, ?_⟩
      rw [hunion₁, if_pos h1]
      ext e
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨e₁, ⟨⟨e', he', rfl⟩, hne⟩ | rfl | rfl, rfl⟩
        · left; refine ⟨⟨e', he', ?_⟩, fun heq => hne (Sym2.map.injective Subtype.val_injective ?_)⟩
          · induction e' using Sym2.ind with | _ x y => simp [f₁, Sym2.map_mk]
          · induction e' using Sym2.ind with | _ x y => simpa [f₁, Sym2.map_mk] using heq
        · right; left; simp [Sym2.map_mk]
        · right; right; simp [Sym2.map_mk]
      · rintro (⟨⟨e', he', rfl⟩, hne⟩ | rfl | rfl)
        · refine ⟨Sym2.map f₁ e', Or.inl ⟨⟨e', he', rfl⟩, fun heq => hne ?_⟩, ?_⟩
          · have := congrArg (Sym2.map Subtype.val) heq
            induction e' using Sym2.ind with | _ x y => simpa [f₁, Sym2.map_mk] using this
          · induction e' using Sym2.ind with | _ x y => simp [f₁, Sym2.map_mk]
        · exact ⟨s(⟨a₁, ha₁_ne.2⟩, ⟨u, huv⟩), Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩
        · exact ⟨s(⟨u, huv⟩, ⟨b₁, hb₁_ne.2⟩), Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩
    · obtain ⟨L₁, hlen₁, hdisj₁, hunion₁⟩ := map_pathList_of_edges (G₂ := G₁) f₁ hf₁ hL' (fun x y hxy => by
        have hG' : G'.Adj x y := by
          rcases Set.mem_iUnion₂.mp hxy with ⟨P, _, he⟩
          exact P.walk.toSubgraph.edgeSet_subset he
        rcases hG'_adj x y hG' with hG | he1 | he2
        · exact Or.inl hG
        · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ h1
        · exact Or.inr he2)
      refine ⟨L₁, hlen₁, hdisj₁, ?_⟩
      rw [hunion₁, if_neg h1, Set.union_empty]
      ext e
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        refine ⟨⟨e', he', by induction e' using Sym2.ind with | _ x y => simp [f₁, Sym2.map_mk]⟩,
          fun heq => h1 ⟨e', he', by induction e' using Sym2.ind with | _ x y => simpa [f₁, Sym2.map_mk] using heq⟩⟩
      · rintro ⟨⟨e', he', rfl⟩, _⟩
        exact ⟨Sym2.map f₁ e', ⟨e', he', rfl⟩, by induction e' using Sym2.ind with | _ x y => simp [f₁, Sym2.map_mk]⟩
  obtain ⟨L₁, hlen₁, hdisj₁, hunion₁⟩ := hstep1
  have h2_iff : s(a₂, b₂) ∈ Sym2.map Subtype.val '' edgeUnion L₁ ↔
      s(a₂, b₂) ∈ Sym2.map Subtype.val '' edgeUnion L' := by
    rw [hunion₁]
    have hnot_u : s(a₂, b₂) ≠ s(a₁, u) ∧ s(a₂, b₂) ≠ s(u, b₁) := by
      constructor <;> intro h
      · have hu : u ∈ s(a₂, b₂) := h ▸ Sym2.mem_mk_right a₁ u
        rcases Sym2.mem_iff.mp hu with h' | h'
        · exact ha₂_ne.1 h'.symm
        · exact hb₂_ne.1 h'.symm
      · have hu : u ∈ s(a₂, b₂) := h ▸ Sym2.mem_mk_left u b₁
        rcases Sym2.mem_iff.mp hu with h' | h'
        · exact ha₂_ne.1 h'.symm
        · exact hb₂_ne.1 h'.symm
    by_cases h1 : s(a₁, b₁) ∈ Sym2.map Subtype.val '' edgeUnion L'
    · simp [h1, he12.symm, hnot_u.1, hnot_u.2]
    · simp [h1]
  by_cases h2 : s(a₂, b₂) ∈ Sym2.map Subtype.val '' edgeUnion L'
  · obtain ⟨L, hlen₂, hdisj₂, hunion₂, _, _⟩ :=
      single_subdivide_pathList (G := G) (G' := G₁) Subtype.val Subtype.val_injective
        v a₂ b₂ (fun z hz => z.2 hz) hva₂ hvb₂
        (fun x y hxy hne => hxy.resolve_right hne)
        hdisj₁ (h2_iff.mpr h2)
    refine ⟨L, hlen₂.trans hlen₁, hdisj₂, ?_⟩
    rw [hunion₂, hunion₁, if_pos h2]
    have hnot_a2b2 : s(a₁, u) ≠ s(a₂, b₂) ∧ s(u, b₁) ≠ s(a₂, b₂) := by
      constructor <;> intro h
      · have hu : u ∈ s(a₂, b₂) := h ▸ Sym2.mem_mk_right a₁ u
        rcases Sym2.mem_iff.mp hu with h' | h'
        · exact ha₂_ne.1 h'.symm
        · exact hb₂_ne.1 h'.symm
      · have hu : u ∈ s(a₂, b₂) := h ▸ Sym2.mem_mk_left u b₁
        rcases Sym2.mem_iff.mp hu with h' | h'
        · exact ha₂_ne.1 h'.symm
        · exact hb₂_ne.1 h'.symm
    by_cases h1 : s(a₁, b₁) ∈ Sym2.map Subtype.val '' edgeUnion L'
    · ext e
      simp only [h1, ↓reduceIte, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      constructor
      · rintro (⟨⟨he, hne1⟩ | rfl | rfl, hne2⟩ | rfl | rfl)
        · exact Or.inl (Or.inl ⟨he, hne1, hne2⟩)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro ((⟨he, hne1, hne2⟩ | rfl | rfl) | rfl | rfl)
        · exact Or.inl ⟨Or.inl ⟨he, hne1⟩, hne2⟩
        · exact Or.inl ⟨Or.inr (Or.inl rfl), hnot_a2b2.1⟩
        · exact Or.inl ⟨Or.inr (Or.inr rfl), hnot_a2b2.2⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · ext e
      simp only [h1, ↓reduceIte, Set.union_empty, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      constructor
      · rintro (⟨⟨he, hne1⟩, hne2⟩ | rfl | rfl)
        · exact Or.inl ⟨he, hne1, hne2⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨he, hne1, hne2⟩ | rfl | rfl)
        · exact Or.inl ⟨⟨he, hne1⟩, hne2⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
  · have h2' : s(a₂, b₂) ∉ Sym2.map Subtype.val '' edgeUnion L₁ := fun h => h2 (h2_iff.mp h)
    obtain ⟨L, hlen₂, hdisj₂, hunion₂⟩ := map_pathList_of_edges Subtype.val Subtype.val_injective hdisj₁
      (fun x y hxy => by
        have hG₁ : G₁.Adj x y := by
          rcases Set.mem_iUnion₂.mp hxy with ⟨P, _, he⟩
          exact P.walk.toSubgraph.edgeSet_subset he
        rcases hG₁ with hG | he2
        · exact hG
        · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ h2')
    refine ⟨L, hlen₂.trans hlen₁, hdisj₂, ?_⟩
    rw [hunion₂, hunion₁, if_neg h2, Set.union_empty]
    by_cases h1 : s(a₁, b₁) ∈ Sym2.map Subtype.val '' edgeUnion L'
    · ext e
      simp only [h1, ↓reduceIte, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      constructor
      · rintro (⟨he, hne1⟩ | rfl | rfl)
        · exact Or.inl ⟨he, hne1, fun heq => h2 (heq ▸ he)⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨he, hne1, _⟩ | rfl | rfl)
        · exact Or.inl ⟨he, hne1⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · ext e
      simp only [h1, ↓reduceIte, Set.union_empty, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨fun ⟨he, hne1⟩ => ⟨he, hne1, fun heq => h2 (heq ▸ he)⟩, fun ⟨he, hne1, _⟩ => ⟨he, hne1⟩⟩

/- ## Section 1: Exact `C1` Step (`singleV6Goal_of_HasC1`) -/

theorem singleV6Goal_of_HasC1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (h6 : MaxDeg6AtMostOneV6 G) (hC1 : HasC1 G)
    (hIH : SingleV6IH (Fintype.card V)) :
    SingleV6Goal G := by
  classical
  obtain ⟨w, a, b, hdw2, hwa, hwb, hab, hnab⟩ := hC1
  have haw : a ≠ w := hwa.ne.symm
  have hbw : b ≠ w := hwb.ne.symm
  have hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b := by
    intro z hwz
    have hNw : G.neighborFinset w = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h
        · rw [h]; exact (mem_neighborFinset G w a).mpr hwa
        · rw [h]; exact (mem_neighborFinset G w b).mpr hwb
      · rw [G.card_neighborFinset_eq_degree, hdw2, Finset.card_pair hab]
    have hz : z ∈ ({a, b} : Finset V) := hNw ▸ (mem_neighborFinset G w z).mpr hwz
    simpa using hz
  let G' := contractDeg2 G w a b haw hbw hab
  have hcard' : Fintype.card {z : V // z ≠ w} = Fintype.card V - 1 := by
    rw [show Fintype.card {z : V // z ≠ w} = Fintype.card {z : V // ¬ z = w} from rfl,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hlt : Fintype.card {z : V // z ≠ w} < Fintype.card V := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    omega
  have hconn' : G'.Connected := connected_contractDeg2 hwa hwb hdeg2 hconn
  have h6' : MaxDeg6AtMostOneV6 G' :=
    maxDeg6AtMostOneV6_of_inj_deg_le h6 Subtype.val Subtype.val_injective
      (fun x => (Erdos583.C5CleanPair.degree_contractDeg2 hwa hwb hnab hdeg2 x).le)
  obtain ⟨L', hL', hlen1', _⟩ := singleV6Goal_of_ih_arb hIH G' hlt hconn' h6'
  have hab_mem : s(a, b) ∈ Sym2.map Subtype.val '' edgeUnion L' := by
    rw [hL'.2]
    refine ⟨s(⟨a, haw⟩, ⟨b, hbw⟩), Or.inr rfl, by simp [Sym2.map_mk]⟩
  obtain ⟨L, hL_len, hL_disj, hL_union, _, _⟩ :=
    single_subdivide_pathList (G := G) (G' := G') Subtype.val Subtype.val_injective
      w a b (fun z h => z.2 h) hwa hwb
      (fun x y hxy hne => hxy.resolve_right (fun hsym => hne (by
        have := congrArg (Sym2.map Subtype.val) hsym
        simpa [Sym2.map_mk] using this)))
      hL'.1 hab_mem
  have hL_cov : edgeUnion L = G.edgeSet := by
    rw [hL_union, hL'.2]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨⟨e', he', rfl⟩, hne⟩ | rfl | rfl)
      · induction e' using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk] at hne ⊢
        exact he'.resolve_right (fun hsym => hne (by
          have := congrArg (Sym2.map Subtype.val) hsym
          simpa [Sym2.map_mk] using this))
      · exact hwa.symm
      · exact hwb
    · intro heG
      induction e using Sym2.ind with | _ x y =>
      by_cases hxw : x = w
      · subst hxw
        rcases hdeg2 y heG with rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr rfl)
      · by_cases hyw : y = w
        · subst hyw
          rcases hdeg2 x heG.symm with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr Sym2.eq_swap)
        · refine Or.inl ⟨⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), Or.inl heG, by simp [Sym2.map_mk]⟩, ?_⟩
          intro heq
          rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq : (x = a ∧ y = b) ∨ (x = b ∧ y = a))
            with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnab heG
          · exact hnab heG.symm
  have hle : L.length ≤ Fintype.card V / 2 := by rw [hL_len]; omega
  exact ⟨L, ⟨hL_disj, hL_cov⟩, hle.trans (by omega), fun _ => hle⟩

/- ## Section 2: Exact `C3` Step (`singleV6Goal_of_HasC3`, `8 ≤ |V|`) -/

theorem singleV6Goal_of_HasC3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (h6 : MaxDeg6AtMostOneV6 G)
    (h8 : 8 ≤ Fintype.card V) (hC3 : HasC3 G)
    (hIH : SingleV6IH (Fintype.card V)) :
    SingleV6Goal G := by
  classical
  obtain ⟨u, v, c₁, c₂, t₃, w₃, huv, hdu4, hdv4, hc₁₂, htw, hNu, hNv⟩ := hC3
  have hNu_card : ({v, c₁, c₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu4]
  have hNv_card : ({u, c₁, c₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdv4]
  have hdu := card_four_distinct' hNu_card
  have hdv := card_four_distinct' hNv_card
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have huc₁ : G.Adj u c₁ := hu_adj c₁ (by simp)
  have huc₂ : G.Adj u c₂ := hu_adj c₂ (by simp)
  have hut₃ : G.Adj u t₃ := hu_adj t₃ (by simp)
  have hvc₁ : G.Adj v c₁ := hv_adj c₁ (by simp)
  have hvc₂ : G.Adj v c₂ := hv_adj c₂ (by simp)
  have hvw₃ : G.Adj v w₃ := hv_adj w₃ (by simp)
  have hc₁_ne : c₁ ≠ u ∧ c₁ ≠ v := ⟨huc₁.ne.symm, hvc₁.ne.symm⟩
  have hc₂_ne : c₂ ≠ u ∧ c₂ ≠ v := ⟨huc₂.ne.symm, hvc₂.ne.symm⟩
  have ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v := ⟨hut₃.ne.symm, hdu.2.2.1.symm⟩
  have hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v := ⟨hdv.2.2.1.symm, hvw₃.ne.symm⟩
  have ht₃c₂ : t₃ ≠ c₂ := hdu.2.2.2.2.2.symm
  have hc₁w₃ : c₁ ≠ w₃ := hdv.2.2.2.2.1
  have he12 : s(t₃, c₂) ≠ s(c₁, w₃) := fun h => by
    rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (t₃ = c₁ ∧ c₂ = w₃) ∨ (t₃ = w₃ ∧ c₂ = c₁))
      with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hdu.2.2.2.2.1 h1.symm
    · exact htw h1
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  have hcard' : Fintype.card {z : V // z ≠ u ∧ z ≠ v} = Fintype.card V - 2 := card_ne_two' huv.ne
  have hG'_deg_le : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, G'.degree x ≤ G.degree x.1 :=
    bpC3Graph_degree_le huv hdu4 hdv4 hNu hNv htw ht₃c₂ hc₁w₃
  have h6' : MaxDeg6AtMostOneV6 G' :=
    maxDeg6AtMostOneV6_of_inj_deg_le h6 Subtype.val Subtype.val_injective hG'_deg_le
  let t₃' : {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃, ht₃_ne⟩
  let c₂' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₂, hc₂_ne⟩
  let c₁' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₁, hc₁_ne⟩
  let w₃' : {z : V // z ≠ u ∧ z ≠ v} := ⟨w₃, hw₃_ne⟩
  let comp₁ : G'.ConnectedComponent := G'.connectedComponentMk t₃'
  let comp₂ : G'.ConnectedComponent := G'.connectedComponentMk c₁'
  have hc₂_comp : G'.connectedComponentMk c₂' = comp₁ :=
    (ConnectedComponent.sound (show G'.Adj t₃' c₂' from Or.inr (Or.inl rfl)).reachable).symm
  have hw₃_comp : G'.connectedComponentMk w₃' = comp₂ :=
    (ConnectedComponent.sound (show G'.Adj c₁' w₃' from Or.inr (Or.inr rfl)).reachable).symm
  have hcomp_two : ∀ x : {z : V // z ≠ u ∧ z ≠ v},
      G'.connectedComponentMk x = comp₁ ∨ G'.connectedComponentMk x = comp₂ := by
    intro x
    obtain ⟨y, hr, hy⟩ := reach_neighbor_of_remove_two' hconn G' (fun _ _ h => Or.inl h) x
    have hxy : G'.connectedComponentMk x = G'.connectedComponentMk y := ConnectedComponent.sound hr
    rw [hxy]
    rcases hy with huy | hvy
    · have hy_mem : y.1 ∈ ({v, c₁, c₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u y.1).mpr huy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h | h | h | h
      · exact absurd h y.2.2
      · exact Or.inr (by congr 1; exact Subtype.ext h)
      · exact Or.inl (by rw [show y = c₂' from Subtype.ext h]; exact hc₂_comp)
      · exact Or.inl (by congr 1; exact Subtype.ext h)
    · have hy_mem : y.1 ∈ ({u, c₁, c₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v y.1).mpr hvy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h | h | h | h
      · exact absurd h y.2.1
      · exact Or.inr (by congr 1; exact Subtype.ext h)
      · exact Or.inl (by rw [show y = c₂' from Subtype.ext h]; exact hc₂_comp)
      · exact Or.inr (by rw [show y = w₃' from Subtype.ext h]; exact hw₃_comp)
  by_cases hsame : comp₁ = comp₂
  · -- **Case 1: `G'` is connected (`|V'| = n - 2 ≥ 6`)!**
    have hconn' : G'.Connected := by
      refine @SimpleGraph.Connected.mk _ _ ?_ ⟨t₃'⟩
      intro a b
      have ha : G'.connectedComponentMk a = comp₁ := (hcomp_two a).elim id (fun h => h.trans hsame.symm)
      have hb : G'.connectedComponentMk b = comp₁ := (hcomp_two b).elim id (fun h => h.trans hsame.symm)
      exact ConnectedComponent.exact (ha.trans hb.symm)
    obtain ⟨L', hL', hlen1', hlen2'⟩ := singleV6Goal_of_ih_arb hIH G' (by omega) hconn' h6'
    obtain ⟨Q, L_sub, hQL, hlen_sub, _, _, _, _, _⟩ :=
      bp_C3_deg4_edge_two_common_lift huv hdu4 hdv4 hNu hNv htw ht₃c₂ hc₁w₃ hL'
    refine ⟨Q :: L_sub, hQL, ?_, ?_⟩
    · simp only [List.length_cons, hlen_sub]; omega
    · intro hev
      have hev' : Even (Fintype.card {z : V // z ≠ u ∧ z ≠ v}) := by
        rw [hcard']; rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have := hlen2' hev'
      simp only [List.length_cons, hlen_sub]; omega
  · -- **Case 2: `G'` has 2 disjoint components `S₁, S₂` (`|S₁| + |S₂| = n - 2`)!**
    let S₁ : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = comp₁}
    let S₂ : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = comp₂}
    let H₁ := G'.induce S₁
    let H₂ := G'.induce S₂
    have hconn1 : H₁.Connected := connected_induce_component comp₁
    have hconn2 : H₂.Connected := connected_induce_component comp₂
    have h6_1 : MaxDeg6AtMostOneV6 H₁ :=
      maxDeg6AtMostOneV6_of_inj_deg_le h6' Subtype.val Subtype.val_injective
        (fun x => (degree_induce_component comp₁ x).le)
    have h6_2 : MaxDeg6AtMostOneV6 H₂ :=
      maxDeg6AtMostOneV6_of_inj_deg_le h6' Subtype.val Subtype.val_injective
        (fun x => (degree_induce_component comp₂ x).le)
    have hcard_sum : Fintype.card S₁ + Fintype.card S₂ = Fintype.card V - 2 := by
      have h1 : Fintype.card S₁ = (Finset.univ.filter (fun x : {z : V // z ≠ u ∧ z ≠ v} =>
          G'.connectedComponentMk x = comp₁)).card := Fintype.card_subtype (· ∈ S₁)
      have h2 : Fintype.card S₂ = (Finset.univ.filter (fun x : {z : V // z ≠ u ∧ z ≠ v} =>
          G'.connectedComponentMk x = comp₂)).card := Fintype.card_subtype (· ∈ S₂)
      rw [h1, h2, ← Finset.card_union_of_disjoint]
      · have hunion : Finset.univ.filter (fun x : {z : V // z ≠ u ∧ z ≠ v} => G'.connectedComponentMk x = comp₁) ∪
            Finset.univ.filter (fun x : {z : V // z ≠ u ∧ z ≠ v} => G'.connectedComponentMk x = comp₂) = Finset.univ := by
          ext x; simp [hcomp_two x]
        rw [hunion, Finset.card_univ, hcard']
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hsame (hx1.symm.trans hx2)
    have hcard1_lt : Fintype.card S₁ < Fintype.card V := by omega
    have hcard2_lt : Fintype.card S₂ < Fintype.card V := by omega
    -- At least ONE of `H₁, H₂` has `Δ ≤ 5` (since `G'` has at most one degree-6 vertex)!
    have hat_least_one_le5 : (∀ x : S₁, H₁.degree x ≤ 5) ∨ (∀ x : S₂, H₂.degree x ≤ 5) := by
      by_contra hnot; push Not at hnot
      obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hnot
      have h1 : G'.degree x₁.1 = 6 := by
        have hd : H₁.degree x₁ = G'.degree x₁.1 := degree_induce_component comp₁ x₁
        have hle := h6'.1 x₁.1; omega
      have h2 : G'.degree x₂.1 = 6 := by
        have hd : H₂.degree x₂ = G'.degree x₂.1 := degree_induce_component comp₂ x₂
        have hle := h6'.1 x₂.1; omega
      have heq : x₁.1 = x₂.1 := h6'.2 x₁.1 x₂.1 h1 h2
      exact hsame (x₁.2.symm.trans (heq ▸ x₂.2))
    -- Central path `Q₀` of `C3`:
    let q₁ : V := if G.Adj t₃ c₂ then t₃ else c₂
    let o₁ : V := if G.Adj t₃ c₂ then c₂ else t₃
    let q₂ : V := if G.Adj c₁ w₃ then w₃ else c₁
    let o₂ : V := if G.Adj c₁ w₃ then c₁ else w₃
    have hq₁_in : (⟨q₁, by dsimp [q₁]; split_ifs <;> assumption⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S₁ := by
      dsimp [q₁, S₁]; split_ifs; rfl; exact hc₂_comp
    have ho₁_in : (⟨o₁, by dsimp [o₁]; split_ifs <;> assumption⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S₁ := by
      dsimp [o₁, S₁]; split_ifs; exact hc₂_comp; rfl
    have hq₂_in : (⟨q₂, by dsimp [q₂]; split_ifs <;> assumption⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S₂ := by
      dsimp [q₂, S₂]; split_ifs; exact hw₃_comp; rfl
    have ho₂_in : (⟨o₂, by dsimp [o₂]; split_ifs <;> assumption⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S₂ := by
      dsimp [o₂, S₂]; split_ifs; rfl; exact hw₃_comp
    have hq₁o₁_ne : q₁ ≠ o₁ := by dsimp [q₁, o₁]; split_ifs; exact ht₃c₂; exact ht₃c₂.symm
    have hq₂o₂_ne : q₂ ≠ o₂ := by dsimp [q₂, o₂]; split_ifs; exact hc₁w₃.symm; exact hc₁w₃
    have hpair1 : s(q₁, o₁) = s(t₃, c₂) := by dsimp [q₁, o₁]; split_ifs; rfl; exact Sym2.eq_swap
    have hpair2 : s(q₂, o₂) = s(c₁, w₃) := by dsimp [q₂, o₂]; split_ifs; exact Sym2.eq_swap; rfl
    have hQ₀_ex : ∃ Q₀ : PathPiece G,
        Q₀.fst = q₁ ∧ Q₀.snd = q₂ ∧
        Q₀.walk.toSubgraph.edgeSet =
          {s(c₂, v), s(v, u), s(u, c₁)} ∪
            (if G.Adj t₃ c₂ then {s(t₃, c₂)} else ∅) ∪
            (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) ∧
        (∀ z ∈ Q₀.walk.support, z = u ∨ z = v ∨ z = c₁ ∨ z = c₂ ∨ z = t₃ ∨ z = w₃) := by
      have hc2v : G.Adj c₂ v := hvc₂.symm
      have hvu : G.Adj v u := huv.symm
      have hbase_ne : c₂ ≠ v ∧ c₂ ≠ u ∧ c₂ ≠ c₁ ∧ v ≠ u ∧ v ≠ c₁ ∧ u ≠ c₁ :=
        ⟨hc₂_ne.2, hc₂_ne.1, hc₁₂.symm, huv.ne.symm, hc₁_ne.2.symm, hc₁_ne.1.symm⟩
      by_cases h1 : G.Adj t₃ c₂ <;> by_cases h2 : G.Adj c₁ w₃
      · let w : G.Walk t₃ w₃ :=
          Walk.cons h1 (Walk.cons hc2v (Walk.cons hvu (Walk.cons huc₁ (Walk.cons h2 Walk.nil))))
        have hp : w.IsPath := Walk.IsPath.mk' (by
          simp [w, Walk.support_cons, ht₃c₂, ht₃_ne.2, ht₃_ne.1, hdu.2.2.2.2.1.symm, htw,
            hbase_ne.1, hbase_ne.2.1, hbase_ne.2.2.1, hdv.2.2.2.2.2,
            hbase_ne.2.2.2.1, hbase_ne.2.2.2.2.1, hw₃_ne.2.symm,
            hbase_ne.2.2.2.2.2, hw₃_ne.1.symm, hc₁w₃])
        refine ⟨⟨t₃, w₃, w, hp, htw⟩, by simp [q₁, h1], by simp [q₂, h2], ?_, ?_⟩
        · ext e; simp only [w, h1, h2, ↓reduceIte, Walk.mem_edges_toSubgraph, Walk.edges_cons,
            Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inl (Or.inl (Or.inl rfl))
            · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
            · exact Or.inr rfl
          · rintro (((rfl | rfl | rfl) | rfl) | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · intro z hz; simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · let w : G.Walk t₃ c₁ :=
          Walk.cons h1 (Walk.cons hc2v (Walk.cons hvu (Walk.cons huc₁ Walk.nil)))
        have hp : w.IsPath := Walk.IsPath.mk' (by
          simp [w, Walk.support_cons, ht₃c₂, ht₃_ne.2, ht₃_ne.1, hdu.2.2.2.2.1.symm,
            hbase_ne.1, hbase_ne.2.1, hbase_ne.2.2.1, hbase_ne.2.2.2.1, hbase_ne.2.2.2.2.1, hbase_ne.2.2.2.2.2])
        refine ⟨⟨t₃, c₁, w, hp, hdu.2.2.2.2.1.symm⟩, by simp [q₁, h1], by simp [q₂, h2], ?_, ?_⟩
        · ext e; simp only [w, h1, h2, ↓reduceIte, Set.union_empty, Walk.mem_edges_toSubgraph, Walk.edges_cons,
            Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inr rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
          · rintro ((rfl | rfl | rfl) | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inl rfl
        · intro z hz; simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
      · let w : G.Walk c₂ w₃ :=
          Walk.cons hc2v (Walk.cons hvu (Walk.cons huc₁ (Walk.cons h2 Walk.nil)))
        have hp : w.IsPath := Walk.IsPath.mk' (by
          simp [w, Walk.support_cons, hbase_ne.1, hbase_ne.2.1, hbase_ne.2.2.1, hdv.2.2.2.2.2,
            hbase_ne.2.2.2.1, hbase_ne.2.2.2.2.1, hw₃_ne.2.symm, hbase_ne.2.2.2.2.2, hw₃_ne.1.symm, hc₁w₃])
        refine ⟨⟨c₂, w₃, w, hp, hdv.2.2.2.2.2⟩, by simp [q₁, h1], by simp [q₂, h2], ?_, ?_⟩
        · ext e; simp only [w, h1, h2, ↓reduceIte, Set.union_empty, Walk.mem_edges_toSubgraph, Walk.edges_cons,
            Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inr rfl
          · rintro ((rfl | rfl | rfl) | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
        · intro z hz; simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
      · let w : G.Walk c₂ c₁ :=
          Walk.cons hc2v (Walk.cons hvu (Walk.cons huc₁ Walk.nil))
        have hp : w.IsPath := Walk.IsPath.mk' (by
          simp [w, Walk.support_cons, hbase_ne.1, hbase_ne.2.1, hbase_ne.2.2.1,
            hbase_ne.2.2.2.1, hbase_ne.2.2.2.2.1, hbase_ne.2.2.2.2.2])
        refine ⟨⟨c₂, c₁, w, hp, hc₁₂.symm⟩, by simp [q₁, h1], by simp [q₂, h2], ?_, ?_⟩
        · ext e; simp only [w, h1, h2, ↓reduceIte, Set.union_empty, Walk.mem_edges_toSubgraph, Walk.edges_cons,
            Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        · intro z hz; simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨Q₀, hQ₀_fst, hQ₀_snd, hQ₀_edge, hQ₀_supp⟩ := hQ₀_ex
    -- Extract `(optP₁, rest₁)` from `H₁` (with `rest₁.length ≤ |S₁| / 2` if `Δ(H₁) ≤ 5`, else `SingleV6Goal` bound)!
    have hex1 : ∃ (optP₁ : Option (PathPiece G)) (rest₁ : List (PathPiece H₁)),
        ((∀ x : S₁, H₁.degree x ≤ 5) → rest₁.length ≤ Fintype.card S₁ / 2) ∧
        (rest₁.length ≤ (Fintype.card S₁ + 1) / 2) ∧
        (Even (Fintype.card S₁) → rest₁.length ≤ Fintype.card S₁ / 2) ∧
        PairwiseEdgeDisj rest₁ ∧
        (match optP₁ with
         | none => edgeUnion rest₁ = H₁.edgeSet
         | some P₁ =>
           P₁.fst = q₁ ∧
           (∀ z ∈ P₁.walk.support, z ≠ o₁ ∧ ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S₁) ∧
           s(t₃, c₂) ∉ P₁.walk.toSubgraph.edgeSet ∧
           Disjoint P₁.walk.toSubgraph.edgeSet
             (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₁)) ∧
           P₁.walk.toSubgraph.edgeSet ∪
             (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₁)) =
             Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet)) := by
      by_cases hΔ1 : ∀ x : S₁, H₁.degree x ≤ 5
      · by_cases hexc1 : IsBPException H₁
        · let q₁H : S₁ := ⟨⟨q₁, by dsimp [q₁]; split_ifs <;> assumption⟩, hq₁_in⟩
          let o₁H : S₁ := ⟨⟨o₁, by dsimp [o₁]; split_ifs <;> assumption⟩, ho₁_in⟩
          have hdeg_q1 : 2 ≤ H₁.degree q₁H := (degree_ge_of_isBPException hexc1 q₁H).2.2.2
          have hfree : ∃ y : S₁, H₁.Adj q₁H y ∧ y ∉ ({o₁H} : Finset S₁) ∧
              s(q₁H, y) ∉ ({s(q₁H, o₁H)} : Finset (Sym2 S₁)) := by
            have hcard_gt : 1 < (H₁.neighborFinset q₁H).card := by rw [H₁.card_neighborFinset_eq_degree]; omega
            have hne_em : ((H₁.neighborFinset q₁H).erase o₁H).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]; intro hem
              have hsub : H₁.neighborFinset q₁H ⊆ {o₁H} := fun z hz => by
                by_contra hzo; exact (Finset.notMem_empty z) (hem ▸ Finset.mem_erase.mpr ⟨by simpa using hzo, hz⟩)
              have := Finset.card_le_card hsub; simp at this; omega
            obtain ⟨y, hy⟩ := hne_em
            rw [Finset.mem_erase, mem_neighborFinset] at hy
            refine ⟨y, hy.2, by simp [hy.1], ?_⟩
            simp only [Finset.mem_singleton]; intro hsym
            rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hsym :
                (q₁H = q₁H ∧ y = o₁H) ∨ (q₁H = o₁H ∧ y = q₁H)) with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hy.1 h'
            · exact hq₁o₁_ne (congrArg (fun a : S₁ => a.1.1) h')
          obtain ⟨P₁', rest₁, hdec₁, hlen₁, hfst₁, hnoV₁, hnoE₁⟩ :=
            endAvoid_of_hyp endAvoidHyp_proved hexc1 q₁H {o₁H} {s(q₁H, o₁H)} (by simp)
              (by simp; intro h; exact hq₁o₁_ne (congrArg (fun a : S₁ => a.1.1) h))
              (by simp) hfree
          have hrest_le : rest₁.length ≤ Fintype.card S₁ / 2 := by
            simp only [List.length_cons] at hlen₁
            rcases card_of_isBPException hexc1 with h3 | h5 <;> omega
          have hpw₁ := List.pairwise_cons.mp hdec₁.1
          let f : S₁ → V := fun x => x.1.1
          have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
          have hP₁'_no_e1 : ∀ x y : S₁, s(x, y) ∈ P₁'.walk.edges → s(x.1.1, y.1.1) ≠ s(t₃, c₂) := by
            intro x y hxy heq
            apply hnoE₁ s(x, y) ((Walk.mem_edges_toSubgraph _).mpr hxy)
            rw [Finset.mem_singleton]
            exact Sym2.map.injective hf (by rw [Sym2.map_mk, Sym2.map_mk]; exact heq.trans hpair1.symm)
          have hP₁'_no_e2 : ∀ x y : S₁, s(x, y) ∈ P₁'.walk.edges → s(x.1.1, y.1.1) ≠ s(c₁, w₃) := by
            intro x y _ heq
            have hc1_in : c₁ ∈ s(x.1.1, y.1.1) := heq ▸ Sym2.mem_mk_left c₁ w₃
            rcases Sym2.mem_iff.mp hc1_in with h | h
            · exact hsame ((x.2).symm.trans (by congr 1; exact Subtype.ext h.symm))
            · exact hsame ((y.2).symm.trans (by congr 1; exact Subtype.ext h.symm))
          obtain ⟨P₁, hP₁_fst, _, hP₁_supp, hP₁_edge⟩ := map_piece_of_edges f hf P₁' (fun x y hxy => by
            have hG' : G'.Adj x.1 y.1 := P₁'.walk.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph _).mpr hxy)
            rcases hG' with hG | he1 | he2
            · exact hG
            · exact absurd he1 (hP₁'_no_e1 x y hxy)
            · exact absurd he2 (hP₁'_no_e2 x y hxy))
          have hf_img : ∀ E : Set (Sym2 S₁),
              Sym2.map f '' E = Sym2.map Subtype.val '' (Sym2.map Subtype.val '' E) := by
            intro E; ext e; simp only [Set.mem_image]
            constructor
            · rintro ⟨e', he', rfl⟩
              exact ⟨Sym2.map Subtype.val e', ⟨e', he', rfl⟩,
                by induction e' using Sym2.ind with | _ x y => simp [f, Sym2.map_mk]⟩
            · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
              exact ⟨e', he', by induction e' using Sym2.ind with | _ x y => simp [f, Sym2.map_mk]⟩
          refine ⟨some P₁, rest₁, fun _ => hrest_le, hrest_le.trans (by omega), fun _ => hrest_le, hpw₁.2, ?_⟩
          refine ⟨by rw [hP₁_fst, hfst₁], ?_, ?_, ?_, ?_⟩
          · intro z hz
            rw [hP₁_supp, List.mem_map] at hz; rcases hz with ⟨w, hw, rfl⟩
            exact ⟨fun heq => hnoV₁ w hw (Finset.mem_singleton.mpr (hf heq)), w.1.2, w.2⟩
          · intro he; rw [hP₁_edge] at he; rcases he with ⟨e', he', heq⟩
            induction e' using Sym2.ind with | _ x y =>
            exact hP₁'_no_e1 x y ((Walk.mem_edges_toSubgraph _).mp he') (by simpa [f, Sym2.map_mk] using heq)
          · rw [hP₁_edge, ← hf_img]
            refine Set.disjoint_image_of_injective (Sym2.map.injective hf) ?_
            rw [Set.disjoint_left]; intro e he1 he2
            rcases Set.mem_iUnion₂.mp he2 with ⟨R, hR, heR⟩
            exact Set.disjoint_left.mp (hpw₁.1 R hR) he1 heR
          · rw [hP₁_edge, ← hf_img, ← hf_img, ← Set.image_union]; congr 1; rw [← hdec₁.2]; ext e; simp [edgeUnion]
        · obtain ⟨L₁, hL₁, _, hlen₁⟩ := bonamy_perrett_2019_strong H₁ hconn1 hΔ1
          have hl := hlen₁ hexc1
          exact ⟨none, L₁, fun _ => hl, hl.trans (by omega), fun _ => hl, hL₁.1, hL₁.2⟩
      · obtain ⟨L₁, hL₁, hlen1, hlen2⟩ := singleV6Goal_of_ih_arb hIH H₁ hcard1_lt hconn1 h6_1
        exact ⟨none, L₁, fun h => absurd h hΔ1, hlen1, hlen2, hL₁.1, hL₁.2⟩
    have hex2 : ∃ (optP₂ : Option (PathPiece G)) (rest₂ : List (PathPiece H₂)),
        ((∀ x : S₂, H₂.degree x ≤ 5) → rest₂.length ≤ Fintype.card S₂ / 2) ∧
        (rest₂.length ≤ (Fintype.card S₂ + 1) / 2) ∧
        (Even (Fintype.card S₂) → rest₂.length ≤ Fintype.card S₂ / 2) ∧
        PairwiseEdgeDisj rest₂ ∧
        (match optP₂ with
         | none => edgeUnion rest₂ = H₂.edgeSet
         | some P₂ =>
           P₂.fst = q₂ ∧
           (∀ z ∈ P₂.walk.support, z ≠ o₂ ∧ ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S₂) ∧
           s(c₁, w₃) ∉ P₂.walk.toSubgraph.edgeSet ∧
           Disjoint P₂.walk.toSubgraph.edgeSet
             (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₂)) ∧
           P₂.walk.toSubgraph.edgeSet ∪
             (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₂)) =
             Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet)) := by
      by_cases hΔ2 : ∀ x : S₂, H₂.degree x ≤ 5
      · by_cases hexc2 : IsBPException H₂
        · let q₂H : S₂ := ⟨⟨q₂, by dsimp [q₂]; split_ifs <;> assumption⟩, hq₂_in⟩
          let o₂H : S₂ := ⟨⟨o₂, by dsimp [o₂]; split_ifs <;> assumption⟩, ho₂_in⟩
          have hdeg_q2 : 2 ≤ H₂.degree q₂H := (degree_ge_of_isBPException hexc2 q₂H).2.2.2
          have hfree : ∃ y : S₂, H₂.Adj q₂H y ∧ y ∉ ({o₂H} : Finset S₂) ∧
              s(q₂H, y) ∉ ({s(q₂H, o₂H)} : Finset (Sym2 S₂)) := by
            have hcard_gt : 1 < (H₂.neighborFinset q₂H).card := by rw [H₂.card_neighborFinset_eq_degree]; omega
            have hne_em : ((H₂.neighborFinset q₂H).erase o₂H).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]; intro hem
              have hsub : H₂.neighborFinset q₂H ⊆ {o₂H} := fun z hz => by
                by_contra hzo; exact (Finset.notMem_empty z) (hem ▸ Finset.mem_erase.mpr ⟨by simpa using hzo, hz⟩)
              have := Finset.card_le_card hsub; simp at this; omega
            obtain ⟨y, hy⟩ := hne_em
            rw [Finset.mem_erase, mem_neighborFinset] at hy
            refine ⟨y, hy.2, by simp [hy.1], ?_⟩
            simp only [Finset.mem_singleton]; intro hsym
            rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hsym :
                (q₂H = q₂H ∧ y = o₂H) ∨ (q₂H = o₂H ∧ y = q₂H)) with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hy.1 h'
            · exact hq₂o₂_ne (congrArg (fun a : S₂ => a.1.1) h')
          obtain ⟨P₂', rest₂, hdec₂, hlen₂, hfst₂, hnoV₂, hnoE₂⟩ :=
            endAvoid_of_hyp endAvoidHyp_proved hexc2 q₂H {o₂H} {s(q₂H, o₂H)} (by simp)
              (by simp; intro h; exact hq₂o₂_ne (congrArg (fun a : S₂ => a.1.1) h))
              (by simp) hfree
          have hrest_le : rest₂.length ≤ Fintype.card S₂ / 2 := by
            simp only [List.length_cons] at hlen₂
            rcases card_of_isBPException hexc2 with h3 | h5 <;> omega
          have hpw₂ := List.pairwise_cons.mp hdec₂.1
          let f : S₂ → V := fun x => x.1.1
          have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
          have hP₂'_no_e2 : ∀ x y : S₂, s(x, y) ∈ P₂'.walk.edges → s(x.1.1, y.1.1) ≠ s(c₁, w₃) := by
            intro x y hxy heq
            apply hnoE₂ s(x, y) ((Walk.mem_edges_toSubgraph _).mpr hxy)
            rw [Finset.mem_singleton]
            exact Sym2.map.injective hf (by rw [Sym2.map_mk, Sym2.map_mk]; exact heq.trans hpair2.symm)
          have hP₂'_no_e1 : ∀ x y : S₂, s(x, y) ∈ P₂'.walk.edges → s(x.1.1, y.1.1) ≠ s(t₃, c₂) := by
            intro x y _ heq
            have ht3_in : t₃ ∈ s(x.1.1, y.1.1) := heq ▸ Sym2.mem_mk_left t₃ c₂
            rcases Sym2.mem_iff.mp ht3_in with h | h
            · exact hsame ((by congr 1; exact Subtype.ext h.symm : G'.connectedComponentMk x.1 = comp₁).symm.trans x.2)
            · exact hsame ((by congr 1; exact Subtype.ext h.symm : G'.connectedComponentMk y.1 = comp₁).symm.trans y.2)
          obtain ⟨P₂, hP₂_fst, _, hP₂_supp, hP₂_edge⟩ := map_piece_of_edges f hf P₂' (fun x y hxy => by
            have hG' : G'.Adj x.1 y.1 := P₂'.walk.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph _).mpr hxy)
            rcases hG' with hG | he1 | he2
            · exact hG
            · exact absurd he1 (hP₂'_no_e1 x y hxy)
            · exact absurd he2 (hP₂'_no_e2 x y hxy))
          have hf_img : ∀ E : Set (Sym2 S₂),
              Sym2.map f '' E = Sym2.map Subtype.val '' (Sym2.map Subtype.val '' E) := by
            intro E; ext e; simp only [Set.mem_image]
            constructor
            · rintro ⟨e', he', rfl⟩
              exact ⟨Sym2.map Subtype.val e', ⟨e', he', rfl⟩,
                by induction e' using Sym2.ind with | _ x y => simp [f, Sym2.map_mk]⟩
            · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
              exact ⟨e', he', by induction e' using Sym2.ind with | _ x y => simp [f, Sym2.map_mk]⟩
          refine ⟨some P₂, rest₂, fun _ => hrest_le, hrest_le.trans (by omega), fun _ => hrest_le, hpw₂.2, ?_⟩
          refine ⟨by rw [hP₂_fst, hfst₂], ?_, ?_, ?_, ?_⟩
          · intro z hz
            rw [hP₂_supp, List.mem_map] at hz; rcases hz with ⟨w, hw, rfl⟩
            exact ⟨fun heq => hnoV₂ w hw (Finset.mem_singleton.mpr (hf heq)), w.1.2, w.2⟩
          · intro he; rw [hP₂_edge] at he; rcases he with ⟨e', he', heq⟩
            induction e' using Sym2.ind with | _ x y =>
            exact hP₂'_no_e2 x y ((Walk.mem_edges_toSubgraph _).mp he') (by simpa [f, Sym2.map_mk] using heq)
          · rw [hP₂_edge, ← hf_img]
            refine Set.disjoint_image_of_injective (Sym2.map.injective hf) ?_
            rw [Set.disjoint_left]; intro e he1 he2
            rcases Set.mem_iUnion₂.mp he2 with ⟨R, hR, heR⟩
            exact Set.disjoint_left.mp (hpw₂.1 R hR) he1 heR
          · rw [hP₂_edge, ← hf_img, ← hf_img, ← Set.image_union]; congr 1; rw [← hdec₂.2]; ext e; simp [edgeUnion]
        · obtain ⟨L₂, hL₂, _, hlen₂⟩ := bonamy_perrett_2019_strong H₂ hconn2 hΔ2
          have hl := hlen₂ hexc2
          exact ⟨none, L₂, fun _ => hl, hl.trans (by omega), fun _ => hl, hL₂.1, hL₂.2⟩
      · obtain ⟨L₂, hL₂, hlen1, hlen2⟩ := singleV6Goal_of_ih_arb hIH H₂ hcard2_lt hconn2 h6_2
        exact ⟨none, L₂, fun h => absurd h hΔ2, hlen1, hlen2, hL₂.1, hL₂.2⟩
    obtain ⟨optP₁, rest₁, hlen1_le5, hlen1_ceil, hlen1_ev, hdisj1, hspec1⟩ := hex1
    obtain ⟨optP₂, rest₂, hlen2_le5, hlen2_ceil, hlen2_ev, hdisj2, hspec2⟩ := hex2
    let R : List (PathPiece G') := rest₁.map liftInduce ++ rest₂.map liftInduce
    have hS12_disj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact hsame (hx1.symm.trans hx2)
    have hR_disj : PairwiseEdgeDisj R := by
      rw [PairwiseEdgeDisj, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine hdisj1.imp_of_mem (fun {A B} _ _ hAB => by
          rw [liftInduce_edgeSet, liftInduce_edgeSet]
          exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB)
      · rw [List.pairwise_map]
        refine hdisj2.imp_of_mem (fun {A B} _ _ hAB => by
          rw [liftInduce_edgeSet, liftInduce_edgeSet]
          exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB)
      · intro A hA B hB
        rcases List.mem_map.mp hA with ⟨A', _, rfl⟩
        rcases List.mem_map.mp hB with ⟨B', _, rfl⟩
        exact liftInduce_disjoint_of_disjoint_sets hS12_disj A' B'
    have hR_union : Sym2.map Subtype.val '' edgeUnion R =
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₁)) ∪
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₂)) := by
      ext e
      simp only [R, edgeUnion, Set.mem_image, Set.mem_iUnion, List.mem_append, List.mem_map, Set.mem_union]
      constructor
      · rintro ⟨e', ⟨_, ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩, he'⟩, rfl⟩
        · rw [liftInduce_edgeSet] at he'; rcases he' with ⟨e₁, he₁, rfl⟩
          exact Or.inl ⟨Sym2.map Subtype.val e₁, ⟨e₁, ⟨A, hA, he₁⟩, rfl⟩, rfl⟩
        · rw [liftInduce_edgeSet] at he'; rcases he' with ⟨e₂, he₂, rfl⟩
          exact Or.inr ⟨Sym2.map Subtype.val e₂, ⟨e₂, ⟨B, hB, he₂⟩, rfl⟩, rfl⟩
      · rintro (⟨_, ⟨e₁, ⟨A, hA, he₁⟩, rfl⟩, rfl⟩ | ⟨_, ⟨e₂, ⟨B, hB, he₂⟩, rfl⟩, rfl⟩)
        · exact ⟨Sym2.map Subtype.val e₁, ⟨liftInduce A, Or.inl ⟨A, hA, rfl⟩,
            by rw [liftInduce_edgeSet]; exact ⟨e₁, he₁, rfl⟩⟩, rfl⟩
        · exact ⟨Sym2.map Subtype.val e₂, ⟨liftInduce B, Or.inr ⟨B, hB, rfl⟩,
            by rw [liftInduce_edgeSet]; exact ⟨e₂, he₂, rfl⟩⟩, rfl⟩
    have he1_in_H1 : s(t₃, c₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet) :=
      ⟨s(t₃', c₂'), ⟨s(⟨t₃', rfl⟩, ⟨c₂', hc₂_comp⟩), Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩,
        by simp [Sym2.map_mk, t₃', c₂']⟩
    have he2_in_H2 : s(c₁, w₃) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet) :=
      ⟨s(c₁', w₃'), ⟨s(⟨c₁', rfl⟩, ⟨w₃', hw₃_comp⟩), Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩,
        by simp [Sym2.map_mk, c₁', w₃']⟩
    have he1_in_R : s(t₃, c₂) ∈ Sym2.map Subtype.val '' edgeUnion R := by
      rw [hR_union]; left
      cases optP₁ with
      | none => rw [hspec1]; exact he1_in_H1
      | some P₁ => exact (hspec1.2.2.2.2 ▸ he1_in_H1).resolve_left hspec1.2.2.1
    have he2_in_R : s(c₁, w₃) ∈ Sym2.map Subtype.val '' edgeUnion R := by
      rw [hR_union]; right
      cases optP₂ with
      | none => rw [hspec2]; exact he2_in_H2
      | some P₂ => exact (hspec2.2.2.2.2 ▸ he2_in_H2).resolve_left hspec2.2.2.1
    obtain ⟨R_G, hRG_len, hRG_disj, hRG_union⟩ :=
      conditional_double_subdivide huv.ne hut₃ huc₂ hvc₁ hvw₃ hc₁w₃ he12
        ht₃_ne hc₂_ne hc₁_ne hw₃_ne G' (fun _ _ h => h) hR_disj
    rw [if_pos he1_in_R, if_pos he2_in_R] at hRG_union
    let EP₁ : Set (Sym2 V) := optP₁.elim ∅ (fun P => P.walk.toSubgraph.edgeSet)
    let EP₂ : Set (Sym2 V) := optP₂.elim ∅ (fun P => P.walk.toSubgraph.edgeSet)
    have hQ₁_ex : ∃ Q₁ : PathPiece G,
        Q₁.snd = q₂ ∧
        Q₁.walk.toSubgraph.edgeSet = EP₁ ∪ Q₀.walk.toSubgraph.edgeSet ∧
        (∀ z ∈ Q₁.walk.support, z ∈ Q₀.walk.support ∨ ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S₁) := by
      cases optP₁ with
      | none => exact ⟨Q₀, hQ₀_snd, by simp [EP₁], fun z hz => Or.inl hz⟩
      | some P₁ =>
        obtain ⟨hP₁_fst, hP₁_supp, _, _, _⟩ := hspec1
        obtain ⟨Q₁, _, hQ₁_snd, hQ₁_edge, hQ₁_supp⟩ := merge_piece_start P₁ Q₀ (hP₁_fst.trans hQ₀_fst.symm)
          (fun z hzP hzQ => by
            obtain ⟨hz_no1, hz_ne, hz_S1⟩ := hP₁_supp z hzP
            rw [hQ₀_fst]
            rcases hQ₀_supp z hzQ with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hz_ne.1
            · exact absurd rfl hz_ne.2
            · exact absurd (hz_S1.symm.trans (show G'.connectedComponentMk ⟨z, hz_ne⟩ = comp₂ from rfl)) hsame
            · dsimp [q₁, o₁] at hz_no1 ⊢; split_ifs at hz_no1 ⊢; exact absurd rfl hz_no1; rfl
            · dsimp [q₁, o₁] at hz_no1 ⊢; split_ifs at hz_no1 ⊢; rfl; exact absurd rfl hz_no1
            · exact absurd (hz_S1.symm.trans (by
                rw [show (⟨z, hz_ne⟩ : {x : V // x ≠ u ∧ x ≠ v}) = w₃' from Subtype.ext rfl]; exact hw₃_comp)) hsame)
        exact ⟨Q₁, hQ₁_snd.trans hQ₀_snd, hQ₁_edge, fun z hz =>
          ((hQ₁_supp z).mp hz).elim (fun h => Or.inr (hP₁_supp z h).2) Or.inl⟩
    obtain ⟨Q₁, hQ₁_snd, hQ₁_edge, hQ₁_supp⟩ := hQ₁_ex
    have hQ₂_ex : ∃ Q₂ : PathPiece G,
        Q₂.walk.toSubgraph.edgeSet = EP₁ ∪ Q₀.walk.toSubgraph.edgeSet ∪ EP₂ := by
      cases optP₂ with
      | none => exact ⟨Q₁, by simp [EP₂, hQ₁_edge]⟩
      | some P₂ =>
        obtain ⟨hP₂_fst, hP₂_supp, _, _, _⟩ := hspec2
        obtain ⟨Q₂, _, _, hQ₂_edge, _⟩ := merge_piece_end Q₁ P₂ (hP₂_fst.trans hQ₁_snd.symm)
          (fun z hzP hzQ => by
            obtain ⟨hz_no2, hz_ne, hz_S2⟩ := hP₂_supp z hzP
            rw [hQ₁_snd]
            rcases hQ₁_supp z hzQ with hzQ₀ | ⟨_, hz_S1⟩
            · rcases hQ₀_supp z hzQ₀ with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hz_ne.1
              · exact absurd rfl hz_ne.2
              · dsimp [q₂, o₂] at hz_no2 ⊢; split_ifs at hz_no2 ⊢; exact absurd rfl hz_no2; rfl
              · exact absurd ((by rw [show (⟨z, hz_ne⟩ : {x : V // x ≠ u ∧ x ≠ v}) = c₂' from Subtype.ext rfl]; exact hc₂_comp : G'.connectedComponentMk ⟨z, hz_ne⟩ = comp₁).symm.trans hz_S2) hsame
              · exact absurd ((show G'.connectedComponentMk ⟨z, hz_ne⟩ = comp₁ from rfl).symm.trans hz_S2) hsame
              · dsimp [q₂, o₂] at hz_no2 ⊢; split_ifs at hz_no2 ⊢; rfl; exact absurd rfl hz_no2
            · exact absurd (hz_S1.symm.trans hz_S2) hsame)
        exact ⟨Q₂, by rw [hQ₂_edge, hQ₁_edge]; rfl⟩
    obtain ⟨Q₂, hQ₂_edge⟩ := hQ₂_ex
    have hH12_disj : Disjoint (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet))
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet)) := by
      rw [Set.disjoint_left]
      rintro e ⟨_, ⟨e₁, _, rfl⟩, rfl⟩ ⟨_, ⟨e₂, _, heq⟩, heq2⟩
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      have hx : x₁.1.1 ∈ Sym2.map Subtype.val (Sym2.map Subtype.val s(x₁, y₁)) := by simp [Sym2.map_mk]
      rw [← heq2, ← heq] at hx
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hx
      rcases hx with hx | hx
      · exact hsame (x₁.2.symm.trans ((Subtype.ext hx : x₁.1 = x₂.1) ▸ x₂.2))
      · exact hsame (x₁.2.symm.trans ((Subtype.ext hx : x₁.1 = y₂.1) ▸ y₂.2))
    have hH12_union :
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet)) ∪
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet)) =
        Sym2.map Subtype.val '' G'.edgeSet := by
      ext e; simp only [Set.mem_union, Set.mem_image]
      constructor
      · rintro (⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩ | ⟨_, ⟨e₂, he₂, rfl⟩, rfl⟩)
        · refine ⟨Sym2.map Subtype.val e₁, ?_, rfl⟩; induction e₁ using Sym2.ind with | _ x y => exact he₁
        · refine ⟨Sym2.map Subtype.val e₂, ?_, rfl⟩; induction e₂ using Sym2.ind with | _ x y => exact he₂
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ x y =>
        have hxy : G'.connectedComponentMk x = G'.connectedComponentMk y :=
          ConnectedComponent.sound (show G'.Adj x y from he').reachable
        rcases hcomp_two x with hx1 | hx2
        · left; exact ⟨s(x, y), ⟨s(⟨x, hx1⟩, ⟨y, hxy.symm.trans hx1⟩), he', by simp [Sym2.map_mk]⟩, rfl⟩
        · right; exact ⟨s(x, y), ⟨s(⟨x, hx2⟩, ⟨y, hxy.symm.trans hx2⟩), he', by simp [Sym2.map_mk]⟩, rfl⟩
    have hEP1_sub : EP₁ ⊆ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet) := by
      cases optP₁ with
      | none => exact Set.empty_subset _
      | some P₁ => rw [← hspec1.2.2.2.2]; exact Set.subset_union_left
    have hEP2_sub : EP₂ ⊆ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet) := by
      cases optP₂ with
      | none => exact Set.empty_subset _
      | some P₂ => rw [← hspec2.2.2.2.2]; exact Set.subset_union_left
    have hEP_disj_R : Disjoint (EP₁ ∪ EP₂) (Sym2.map Subtype.val '' edgeUnion R) := by
      rw [hR_union, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      have hsub1 : Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₁) ⊆
          Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet) := by
        cases optP₁ with
        | none => rw [hspec1]
        | some P₁ => rw [← hspec1.2.2.2.2]; exact Set.subset_union_right
      have hsub2 : Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₂) ⊆
          Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet) := by
        cases optP₂ with
        | none => rw [hspec2]
        | some P₂ => rw [← hspec2.2.2.2.2]; exact Set.subset_union_right
      refine ⟨⟨?_, Set.disjoint_of_subset hEP1_sub hsub2 hH12_disj⟩,
              ⟨Set.disjoint_of_subset hEP2_sub hsub1 hH12_disj.symm, ?_⟩⟩
      · cases optP₁ with | none => exact Set.empty_disjoint _ | some P₁ => exact hspec1.2.2.2.1
      · cases optP₂ with | none => exact Set.empty_disjoint _ | some P₂ => exact hspec2.2.2.2.1
    have hEP_union_R : (EP₁ ∪ EP₂) ∪ (Sym2.map Subtype.val '' edgeUnion R) =
        Sym2.map Subtype.val '' G'.edgeSet := by
      rw [hR_union, ← hH12_union]
      have h1 : EP₁ ∪ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₁) =
          Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet) := by
        cases optP₁ with | none => simp [EP₁, hspec1] | some P₁ => exact hspec1.2.2.2.2
      have h2 : EP₂ ∪ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₂) =
          Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet) := by
        cases optP₂ with | none => simp [EP₂, hspec2] | some P₂ => exact hspec2.2.2.2.2
      rw [← h1, ← h2]; ext e; simp only [Set.mem_union]
      exact ⟨fun h => by rcases h with (h | h) | (h | h); exact Or.inl (Or.inl h); exact Or.inr (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr (Or.inr h),
             fun h => by rcases h with (h | h) | (h | h); exact Or.inl (Or.inl h); exact Or.inr (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)⟩
    have hno_uv_G' : ∀ e ∈ Sym2.map Subtype.val '' G'.edgeSet, u ∉ e ∧ v ∉ e := by
      rintro e ⟨e', _, rfl⟩; induction e' using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
      exact ⟨⟨x.2.1.symm, y.2.1.symm⟩, ⟨x.2.2.symm, y.2.2.symm⟩⟩
    have hQ₂_disj_RG : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion R_G) := by
      rw [hQ₂_edge, hRG_union, Set.disjoint_left]; intro e heQ heR
      have hnot_uv_EP : ∀ x ∈ EP₁ ∪ EP₂, u ∉ x ∧ v ∉ x := fun x hx => hno_uv_G' x (hEP_union_R ▸ Or.inl hx)
      have hmem_EP_or_Q0 : e ∈ (EP₁ ∪ EP₂) ∨ e ∈ Q₀.walk.toSubgraph.edgeSet := by
        rcases heQ with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
        · exact Or.inl (Or.inr h3)
      rcases hmem_EP_or_Q0 with hEP | hQ0
      · rcases heR with (⟨heR', _⟩ | (rfl | rfl)) | (rfl | rfl)
        · exact Set.disjoint_left.mp hEP_disj_R hEP heR'
        · exact (hnot_uv_EP _ hEP).1 (Sym2.mem_mk_right t₃ u)
        · exact (hnot_uv_EP _ hEP).1 (Sym2.mem_mk_left u c₂)
        · exact (hnot_uv_EP _ hEP).2 (Sym2.mem_mk_right c₁ v)
        · exact (hnot_uv_EP _ hEP).2 (Sym2.mem_mk_left v w₃)
      · rw [hQ₀_edge] at hQ0
        rcases heR with (⟨heR', hne12⟩ | hsub1) | hsub2
        · have hne_uv : u ∉ e ∧ v ∉ e := hno_uv_G' e (hEP_union_R ▸ Or.inr heR')
          rcases hQ0 with ((rfl | rfl | rfl) | h1) | h2
          · exact hne_uv.2 (Sym2.mem_mk_right c₂ v)
          · exact hne_uv.2 (Sym2.mem_mk_left v u)
          · exact hne_uv.1 (Sym2.mem_mk_left u c₁)
          · split_ifs at h1 with ha; exact hne12 (Or.inl h1); exact h1
          · split_ifs at h2 with ha; exact hne12 (Or.inr h2); exact h2
        · rcases hsub1 with rfl | rfl
          · rcases hQ0 with ((h | h | h) | h1) | h2
            · have : u ∈ s(c₂, v) := h ▸ Sym2.mem_mk_right t₃ u
              rcases Sym2.mem_iff.mp this with h' | h'; exact hc₂_ne.1 h'.symm; exact huv.ne h'
            · have : t₃ ∈ s(v, u) := h ▸ Sym2.mem_mk_left t₃ u
              rcases Sym2.mem_iff.mp this with h' | h'; exact ht₃_ne.2 h'; exact ht₃_ne.1 h'
            · have : t₃ ∈ s(u, c₁) := h ▸ Sym2.mem_mk_left t₃ u
              rcases Sym2.mem_iff.mp this with h' | h'; exact ht₃_ne.1 h'; exact hdu.2.2.2.2.1 h'.symm
            · split_ifs at h1 with ha
              · have : u ∈ s(t₃, c₂) := h1 ▸ Sym2.mem_mk_right t₃ u
                rcases Sym2.mem_iff.mp this with h' | h'; exact ht₃_ne.1 h'.symm; exact hc₂_ne.1 h'.symm
              · exact h1
            · split_ifs at h2 with ha
              · have : u ∈ s(c₁, w₃) := h2 ▸ Sym2.mem_mk_right t₃ u
                rcases Sym2.mem_iff.mp this with h' | h'; exact hc₁_ne.1 h'.symm; exact hw₃_ne.1 h'.symm
              · exact h2
          · rcases hQ0 with ((h | h | h) | h1) | h2
            · have : u ∈ s(c₂, v) := h ▸ Sym2.mem_mk_left u c₂
              rcases Sym2.mem_iff.mp this with h' | h'; exact hc₂_ne.1 h'.symm; exact huv.ne h'
            · have : c₂ ∈ s(v, u) := h ▸ Sym2.mem_mk_right u c₂
              rcases Sym2.mem_iff.mp this with h' | h'; exact hc₂_ne.2 h'; exact hc₂_ne.1 h'
            · have : c₂ ∈ s(u, c₁) := h ▸ Sym2.mem_mk_right u c₂
              rcases Sym2.mem_iff.mp this with h' | h'; exact hc₂_ne.1 h'; exact hc₁₂ h'.symm
            · split_ifs at h1 with ha
              · have : u ∈ s(t₃, c₂) := h1 ▸ Sym2.mem_mk_left u c₂
                rcases Sym2.mem_iff.mp this with h' | h'; exact ht₃_ne.1 h'.symm; exact hc₂_ne.1 h'.symm
              · exact h1
            · split_ifs at h2 with ha
              · have : u ∈ s(c₁, w₃) := h2 ▸ Sym2.mem_mk_left u c₂
                rcases Sym2.mem_iff.mp this with h' | h'; exact hc₁_ne.1 h'.symm; exact hw₃_ne.1 h'.symm
              · exact h2
        · rcases hsub2 with rfl | rfl
          · rcases hQ0 with ((h | h | h) | h1) | h2
            · have : c₁ ∈ s(c₂, v) := h ▸ Sym2.mem_mk_left c₁ v
              rcases Sym2.mem_iff.mp this with h' | h'; exact hc₁₂ h'; exact hc₁_ne.2 h'
            · have : c₁ ∈ s(v, u) := h ▸ Sym2.mem_mk_left c₁ v
              rcases Sym2.mem_iff.mp this with h' | h'; exact hc₁_ne.2 h'; exact hc₁_ne.1 h'
            · have : v ∈ s(u, c₁) := h ▸ Sym2.mem_mk_right c₁ v
              rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne.symm h'; exact hc₁_ne.2 h'.symm
            · split_ifs at h1 with ha
              · have : v ∈ s(t₃, c₂) := h1 ▸ Sym2.mem_mk_right c₁ v
                rcases Sym2.mem_iff.mp this with h' | h'; exact ht₃_ne.2 h'.symm; exact hc₂_ne.2 h'.symm
              · exact h1
            · split_ifs at h2 with ha
              · have : v ∈ s(c₁, w₃) := h2 ▸ Sym2.mem_mk_right c₁ v
                rcases Sym2.mem_iff.mp this with h' | h'; exact hc₁_ne.2 h'.symm; exact hw₃_ne.2 h'.symm
              · exact h2
          · rcases hQ0 with ((h | h | h) | h1) | h2
            · have : w₃ ∈ s(c₂, v) := h ▸ Sym2.mem_mk_right v w₃
              rcases Sym2.mem_iff.mp this with h' | h'; exact hdv.2.2.2.2.2 h'.symm; exact hw₃_ne.2 h'
            · have : w₃ ∈ s(v, u) := h ▸ Sym2.mem_mk_right v w₃
              rcases Sym2.mem_iff.mp this with h' | h'; exact hw₃_ne.2 h'; exact hw₃_ne.1 h'
            · have : v ∈ s(u, c₁) := h ▸ Sym2.mem_mk_left v w₃
              rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne.symm h'; exact hc₁_ne.2 h'.symm
            · split_ifs at h1 with ha
              · have : v ∈ s(t₃, c₂) := h1 ▸ Sym2.mem_mk_left v w₃
                rcases Sym2.mem_iff.mp this with h' | h'; exact ht₃_ne.2 h'.symm; exact hc₂_ne.2 h'.symm
              · exact h1
            · split_ifs at h2 with ha
              · have : v ∈ s(c₁, w₃) := h2 ▸ Sym2.mem_mk_left v w₃
                rcases Sym2.mem_iff.mp this with h' | h'; exact hc₁_ne.2 h'.symm; exact hw₃_ne.2 h'.symm
              · exact h2
    have hcov : edgeUnion (Q₂ :: R_G) = G.edgeSet := by
      have hcons : edgeUnion (Q₂ :: R_G) = Q₂.walk.toSubgraph.edgeSet ∪ edgeUnion R_G := by
        ext e; simp [edgeUnion]
      rw [hcons]; ext e; constructor
      · rintro (heQ | heR)
        · exact Q₂.walk.toSubgraph.edgeSet_subset heQ
        · rcases Set.mem_iUnion₂.mp heR with ⟨P, _, hPe⟩; exact P.walk.toSubgraph.edgeSet_subset hPe
      · intro heG
        rw [hQ₂_edge, hRG_union]
        by_cases huv_in : u ∈ e ∨ v ∈ e
        · rcases huv_in with hu_in | hv_in
          · induction e using Sym2.ind with | _ x y =>
            have hinc : ∀ a b, G.Adj a b → a = u →
                s(a, b) ∈ (EP₁ ∪ Q₀.walk.toSubgraph.edgeSet ∪ EP₂) ∪
                  ((Sym2.map Subtype.val '' edgeUnion R \ {s(t₃, c₂), s(c₁, w₃)}) ∪
                    {s(t₃, u), s(u, c₂)} ∪ {s(c₁, v), s(v, w₃)}) := by
              intro a b hab ha; subst a
              have hb : b ∈ ({v, c₁, c₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u b).mpr hab
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl
              · exact Or.inl (Or.inl (Or.inr (by rw [hQ₀_edge]; exact Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))))
              · exact Or.inl (Or.inl (Or.inr (by rw [hQ₀_edge]; exact Or.inl (Or.inl (Or.inr (Or.inr rfl))))))
              · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
              · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
            rcases Sym2.mem_iff.mp hu_in with hu_x | hu_y
            · exact hinc x y heG hu_x.symm
            · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x heG.symm hu_y.symm
          · induction e using Sym2.ind with | _ x y =>
            have hinc : ∀ a b, G.Adj a b → a = v →
                s(a, b) ∈ (EP₁ ∪ Q₀.walk.toSubgraph.edgeSet ∪ EP₂) ∪
                  ((Sym2.map Subtype.val '' edgeUnion R \ {s(t₃, c₂), s(c₁, w₃)}) ∪
                    {s(t₃, u), s(u, c₂)} ∪ {s(c₁, v), s(v, w₃)}) := by
              intro a b hab ha; subst a
              have hb : b ∈ ({u, c₁, c₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v b).mpr hab
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl
              · exact Or.inl (Or.inl (Or.inr (by rw [hQ₀_edge]; exact Or.inl (Or.inl (Or.inr (Or.inl rfl))))))
              · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
              · exact Or.inl (Or.inl (Or.inr (by rw [hQ₀_edge]; exact Or.inl (Or.inl (Or.inl Sym2.eq_swap)))))
              · exact Or.inr (Or.inr (Or.inr rfl))
            rcases Sym2.mem_iff.mp hv_in with hv_x | hv_y
            · exact hinc x y heG hv_x.symm
            · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x heG.symm hv_y.symm
        · by_cases he1 : e = s(t₃, c₂)
          · subst he1; left; left; right; rw [hQ₀_edge]; left; right
            have h1 : G.Adj t₃ c₂ := heG; simp [h1]
          · by_cases he2 : e = s(c₁, w₃)
            · subst he2; left; left; right; rw [hQ₀_edge]; right
              have h2 : G.Adj c₁ w₃ := heG; simp [h2]
            · have heG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := by
                induction e using Sym2.ind with | _ x y =>
                have hx : x ≠ u ∧ x ≠ v := ⟨fun h => huv_in (Or.inl (h ▸ Sym2.mem_mk_left x y)),
                  fun h => huv_in (Or.inr (h ▸ Sym2.mem_mk_left x y))⟩
                have hy : y ≠ u ∧ y ≠ v := ⟨fun h => huv_in (Or.inl (h ▸ Sym2.mem_mk_right x y)),
                  fun h => huv_in (Or.inr (h ▸ Sym2.mem_mk_right x y))⟩
                exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), Or.inl heG, by simp [Sym2.map_mk]⟩
              rw [← hEP_union_R] at heG'
              rcases heG' with (h1 | h2) | hR
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inr h2)
              · exact Or.inr (Or.inl (Or.inl ⟨hR, by simp [he1, he2]⟩))
    have hdisj_all : PairwiseEdgeDisj (Q₂ :: R_G) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      exact ⟨fun P hP => Set.disjoint_of_subset_right
        (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hP)
        hQ₂_disj_RG, hRG_disj⟩
    have hlen_eq : (Q₂ :: R_G).length = rest₁.length + rest₂.length + 1 := by
      rw [List.length_cons, hRG_len]
      change (rest₁.map liftInduce ++ rest₂.map liftInduce).length + 1 = _
      rw [List.length_append, List.length_map, List.length_map]
    refine ⟨Q₂ :: R_G, ⟨hdisj_all, hcov⟩, ?_, ?_⟩
    · rw [hlen_eq]
      rcases hat_least_one_le5 with h1 | h2
      · have := hlen1_le5 h1; omega
      · have := hlen2_le5 h2; omega
    · intro hev
      rw [hlen_eq]
      rcases hev with ⟨m, hm⟩
      rcases hat_least_one_le5 with h1 | h2
      · have hle1 := hlen1_le5 h1
        rcases Nat.even_or_odd (Fintype.card S₂) with hev2 | hodd2
        · have hle2 := hlen2_ev hev2; omega
        · rcases hodd2 with ⟨k, hk⟩; omega
      · have hle2 := hlen2_le5 h2
        rcases Nat.even_or_odd (Fintype.card S₁) with hev1 | hodd1
        · have hle1 := hlen1_ev hev1; omega
        · rcases hodd1 with ⟨k, hk⟩; omega

end Erdos583.C3SingleV6C1C3
