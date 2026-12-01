import C5R2H1BridgeBase

/-! Prototype for Section 4.4 of `c5_r2_h1_bridge.lean`. -/

namespace Erdos583.C5R2H1Bridge

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C5HalfCleanCore

/- ### Section 4.4: Subdivide-and-Merge Lifts for `C4` (`exc_full` Cases 3 & 4) -/

private lemma perm_pairwiseEdgeDisj_c {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) (hd : PairwiseEdgeDisj L₁) :
    PairwiseEdgeDisj L₂ :=
  h.pairwise_iff (fun hdisj => hdisj.symm) |>.mp hd

private lemma perm_edgeUnion_c {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) :
    edgeUnion L₁ = edgeUnion L₂ := by
  ext e; simp only [edgeUnion, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨P, hP, he⟩ => ⟨P, h.subset hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P, h.symm.subset hP, he⟩⟩

private lemma edgeUnion_cons {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (P :: L) = P.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e; simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨Q, rfl | hQ, he⟩; exact Or.inl he; exact Or.inr ⟨Q, hQ, he⟩
  · rintro (he | ⟨Q, hQ, he⟩); exact ⟨P, Or.inl rfl, he⟩; exact ⟨Q, Or.inr hQ, he⟩

private lemma perm_endCount_c {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) (v : V) :
    endCount L₁ v = endCount L₂ v := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [endCount_cons_add, ih]
  | swap x y l => simp only [endCount_cons_add]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma endCount_singleton_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (z : V) :
    endCount [P] z = (if P.fst = z then 1 else 0) + (if P.snd = z then 1 else 0) := by
  rw [endCount_cons_add, endCount_nil, add_zero]

/-- Extend a `PathPiece G` ending at `x` by a simple walk `q : G.Walk x y` whose support intersects
`P.walk.support` ONLY at `x`. Produces `Q : PathPiece G` with `Q.snd = y`,
`Q.support = P.support ∪ q.support`, `Q.edgeSet = P.edgeSet ∪ q.edgeSet`, and exact `endCount`. -/
private lemma extendPieceByWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {x y : V}
    (hx : P.fst = x ∨ P.snd = x)
    (q : G.Walk x y) (hq : q.IsPath)
    (hdisj_supp : ∀ z, z ∈ P.walk.support → z ∈ q.support → z = x) :
    ∃ Q : PathPiece G,
      Q.snd = y ∧
      (∀ z, z ∈ Q.walk.support ↔ z ∈ P.walk.support ∨ z ∈ q.support) ∧
      Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet ∧
      (∀ z, endCount [Q] z + (if z = x then 1 else 0) = endCount [P] z + (if z = y then 1 else 0)) := by
  have helper : ∀ {a : V} (p : G.Walk a x),
      p.IsPath → a ≠ x →
      p.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet →
      (∀ z, z ∈ p.support ↔ z ∈ P.walk.support) →
      (∀ z, (if a = z then 1 else 0) + (if x = z then 1 else 0) = endCount [P] z) →
      ∃ Q : PathPiece G,
        Q.snd = y ∧
        (∀ z, z ∈ Q.walk.support ↔ z ∈ P.walk.support ∨ z ∈ q.support) ∧
        Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet ∧
        (∀ z, endCount [Q] z + (if z = x then 1 else 0) = endCount [P] z + (if z = y then 1 else 0)) := by
    intro a p hp_path hax hp_edges hp_supp hp_ec
    have hay : a ≠ y := fun h => hax (hdisj_supp a ((hp_supp a).mp p.start_mem_support) (h ▸ q.end_mem_support))
    let w : G.Walk a y := p.append q
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hp_path.support_nodup, hq.support_nodup.tail, fun z hzp z' hzq hzz => ?_⟩
      subst hzz
      have hzx : z = x := hdisj_supp z ((hp_supp z).mp hzp) (List.mem_of_mem_tail hzq)
      subst hzx
      have hcons : q.support = z :: q.support.tail := by cases q <;> rfl
      have hnd := hq.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hzq
    let Q : PathPiece G := ⟨a, y, w, hw_path, hay⟩
    refine ⟨Q, rfl, ?_, ?_, ?_⟩
    · intro z
      have hsupp : w.support = p.support ++ q.support.tail := Walk.support_append p q
      simp only [Q, hsupp, List.mem_append]
      constructor
      · rintro (h | h)
        · exact Or.inl ((hp_supp z).mp h)
        · exact Or.inr (List.mem_of_mem_tail h)
      · rintro (h | h)
        · exact Or.inl ((hp_supp z).mpr h)
        · have hcons : q.support = x :: q.support.tail := by cases q <;> rfl
          rw [hcons, List.mem_cons] at h
          rcases h with rfl | ht
          · exact Or.inl p.end_mem_support
          · exact Or.inr ht
    · ext e
      simp only [Q, w, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
      have hp_mem : e ∈ p.edges ↔ e ∈ P.walk.edges := by
        simpa only [Walk.mem_edges_toSubgraph] using Set.ext_iff.mp hp_edges e
      rw [hp_mem]
    · intro z
      have h1 := endCount_singleton_eq Q z
      have h2 := hp_ec z
      simp only [Q] at h1
      rw [h1, ← h2]
      have hzx_eq : (if z = x then (1 : ℕ) else 0) = if x = z then 1 else 0 := by
        by_cases h : z = x; simp [h]; simp [h, Ne.symm h]
      have hzy_eq : (if z = y then (1 : ℕ) else 0) = if y = z then 1 else 0 := by
        by_cases h : z = y; simp [h]; simp [h, Ne.symm h]
      omega
  by_cases h2 : P.snd = x
  · subst h2
    exact helper P.walk P.isPath P.ne_ends rfl (fun _ => Iff.rfl) (fun z => (endCount_singleton_eq P z).symm)
  · have h1 : P.fst = x := hx.resolve_right h2
    subst h1
    refine helper P.walk.reverse P.isPath.reverse P.ne_ends.symm
      (by ext e; simp)
      (fun z => by simp [Walk.support_reverse])
      (fun z => ?_)
    rw [endCount_singleton_eq]; omega

/-- Lift a single `PathPiece` along an injective map `f : V' → V` when every edge of the piece
maps to a genuine edge of `G`. -/
private lemma liftPieceOfEdges {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f)
    (P : PathPiece G')
    (hlift : ∀ x y : V', s(x, y) ∈ P.walk.toSubgraph.edgeSet → G.Adj (f x) (f y)) :
    ∃ Q : PathPiece G,
      Q.fst = f P.fst ∧ Q.snd = f P.snd ∧
      (∀ z : V, z ∈ Q.walk.support ↔ ∃ w ∈ P.walk.support, f w = z) ∧
      Q.walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  have liftWalk : ∀ {a b : V'} (w : G'.Walk a b),
      (∀ x y : V', s(x, y) ∈ w.toSubgraph.edgeSet → G.Adj (f x) (f y)) →
      ∃ wG : G.Walk (f a) (f b),
        wG.support = w.support.map f ∧
        wG.edges = w.edges.map (Sym2.map f) := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
    | @cons a b c hab w' ih =>
      intro hl
      have hadj : G.Adj (f a) (f b) := hl a b (by simp)
      obtain ⟨wG', hsupp', hedges'⟩ := ih (fun x y hxy => hl x y (by
        rw [Walk.mem_edges_toSubgraph] at hxy ⊢; exact List.mem_cons_of_mem _ hxy))
      exact ⟨Walk.cons hadj wG', by simp [hsupp'], by simp [hedges', Sym2.map_mk]⟩
  obtain ⟨wG, hsupp, hedges⟩ := liftWalk P.walk hlift
  have hwG_path : wG.IsPath := by
    rw [Walk.isPath_def, hsupp]; exact P.isPath.support_nodup.map hf
  let Q : PathPiece G := ⟨f P.fst, f P.snd, wG, hwG_path, fun h => P.ne_ends (hf h)⟩
  refine ⟨Q, rfl, rfl, fun z => by simp [Q, hsupp], ?_⟩
  ext e; simp only [Q, Walk.mem_edges_toSubgraph, hedges, List.mem_map, Set.mem_image]

/-- Basic distinctness facts for the 8 vertices of a `C4` configuration. -/
private lemma c4_distinct_facts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (_huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃}) :
    G.Adj u t₁ ∧ G.Adj u t₂ ∧ G.Adj u t₃ ∧
    G.Adj v w₁ ∧ G.Adj v w₂ ∧ G.Adj v w₃ ∧
    (t₁ ≠ u ∧ t₁ ≠ v) ∧ (t₂ ≠ u ∧ t₂ ≠ v) ∧ (t₃ ≠ u ∧ t₃ ≠ v) ∧
    (w₁ ≠ u ∧ w₁ ≠ v) ∧ (w₂ ≠ u ∧ w₂ ≠ v) ∧ (w₃ ≠ u ∧ w₃ ≠ v) ∧
    t₃ ≠ t₁ ∧ t₃ ≠ t₂ ∧ w₃ ≠ w₁ ∧ w₃ ≠ w₂ := by
  have hNu_adj : ∀ z ∈ ({v, t₁, t₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (G.mem_neighborFinset u z).mp (hNu ▸ hz)
  have hNv_adj : ∀ z ∈ ({u, w₁, w₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (G.mem_neighborFinset v z).mp (hNv ▸ hz)
  have hut₁ := hNu_adj t₁ (by simp)
  have hut₂ := hNu_adj t₂ (by simp)
  have hut₃ := hNu_adj t₃ (by simp)
  have hvw₁ := hNv_adj w₁ (by simp)
  have hvw₂ := hNv_adj w₂ (by simp)
  have hvw₃ := hNv_adj w₃ (by simp)
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hcard4_ne : ∀ {a b c d : V}, ({a, b, c, d} : Finset V).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d hc
    have hle3 : ∀ {x y z : V}, ({x, y, z} : Finset V).card ≤ 3 := fun {x y z} => Finset.card_le_three
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have : ({a, a, c, d} : Finset V) = {a, c, d} := by ext z; simp
      rw [this] at hc; have := @hle3 a c d; omega
    · rintro rfl; have : ({a, b, a, d} : Finset V) = {a, b, d} := by ext z; simp; tauto
      rw [this] at hc; have := @hle3 a b d; omega
    · rintro rfl; have : ({a, b, c, a} : Finset V) = {a, b, c} := by ext z; simp; tauto
      rw [this] at hc; have := @hle3 a b c; omega
    · rintro rfl; have : ({a, b, b, d} : Finset V) = {a, b, d} := by ext z; simp
      rw [this] at hc; have := @hle3 a b d; omega
    · rintro rfl; have : ({a, b, c, b} : Finset V) = {a, b, c} := by ext z; simp; tauto
      rw [this] at hc; have := @hle3 a b c; omega
    · rintro rfl; have : ({a, b, c, c} : Finset V) = {a, b, c} := by ext z; simp
      rw [this] at hc; have := @hle3 a b c; omega
  have hdu := hcard4_ne hNu_card
  have hdv := hcard4_ne hNv_card
  exact ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃,
    ⟨hut₁.ne.symm, hdu.1.symm⟩, ⟨hut₂.ne.symm, hdu.2.1.symm⟩, ⟨hut₃.ne.symm, hdu.2.2.1.symm⟩,
    ⟨hdv.1.symm, hvw₁.ne.symm⟩, ⟨hdv.2.1.symm, hvw₂.ne.symm⟩, ⟨hdv.2.2.1.symm, hvw₃.ne.symm⟩,
    hdu.2.2.2.2.1.symm, hdu.2.2.2.2.2.symm, hdv.2.2.2.2.1.symm, hdv.2.2.2.2.2.symm⟩

/-- Exact edge-set decomposition of `G` in terms of `bpC4Graph`. -/
private lemma c4_edgeSet_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂) (e : Sym2 V) :
    e ∈ G.edgeSet ↔
      (e ∈ Sym2.map Subtype.val '' (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).edgeSet ∧
        e ≠ s(t₁, t₂) ∧ e ≠ s(w₁, w₂)) ∨
      e ∈ ({s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂), s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)) := by
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, _⟩ := c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeSet, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hab
    by_cases hau : a = u
    · rw [hau] at hab ⊢
      have hb : b ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u b).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h | h <;> rw [h]
      · right; right; right; right; right; right; left; rfl
      · right; left; exact Sym2.eq_swap
      · right; right; left; rfl
      · right; right; right; right; right; left; exact Sym2.eq_swap
    by_cases hbu : b = u
    · rw [hbu] at hab ⊢
      have ha : a ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u a).mpr hab.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h | h | h <;> rw [h]
      · right; right; right; right; right; right; left; exact Sym2.eq_swap
      · right; left; rfl
      · right; right; left; exact Sym2.eq_swap
      · right; right; right; right; right; left; rfl
    by_cases hav : a = v
    · rw [hav] at hab ⊢
      have hb : b ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v b).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h | h
      · exact absurd h hbu
      · rw [h]; right; right; right; left; exact Sym2.eq_swap
      · rw [h]; right; right; right; right; left; rfl
      · rw [h]; right; right; right; right; right; right; right; rfl
    by_cases hbv : b = v
    · rw [hbv] at hab ⊢
      have ha : a ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v a).mpr hab.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h | h | h
      · exact absurd h hau
      · rw [h]; right; right; right; left; rfl
      · rw [h]; right; right; right; right; left; exact Sym2.eq_swap
      · rw [h]; right; right; right; right; right; right; right; exact Sym2.eq_swap
    left
    refine ⟨⟨s(⟨a, hau, hav⟩, ⟨b, hbu, hbv⟩), Or.inl hab, by simp [Sym2.map_mk]⟩, ?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnt hab; exact hnt hab.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnw hab; exact hnw hab.symm
  · rintro (⟨⟨e', he', heq⟩, hne1, hne2⟩ | (h | h | h | h | h | h | h))
    · induction e' using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk] at heq
      rcases he' with hG | h1 | h2
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hG; exact hG.symm
      · exact absurd (heq.symm.trans h1) hne1
      · exact absurd (heq.symm.trans h2) hne2
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₁.symm; exact hut₁
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₂; exact hut₂.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₁.symm; exact hvw₁
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₂; exact hvw₂.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₃.symm; exact hut₃
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₃; exact hvw₃.symm

/-- Common cleanliness wrap-up for ALL `C4` subdivide-merge lifts (Cases A, B, double-merge). -/
private lemma c4_finish_clean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (ht3_odd : Odd (G.degree t₃))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    {L : List (PathPiece G)}
    (hd : PairwiseEdgeDisj L) (hcov : edgeUnion L = G.edgeSet)
    (hu0 : endCount L u = 0)
    (hv_or : endCount L v = 0 ∨ endCount L v = 2)
    (hz_eq : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z) :
    IsCleanDecomp G L := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hdeg' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  refine ⟨⟨hd, hcov⟩, ?_, ?_⟩
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu, hdeg_u] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
    by_cases hxv : x = v
    · rw [hxv, hdeg_v] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
    have hec := hz_eq ⟨x, hxu, hxv⟩; dsimp only at hec
    by_cases hxt : x = t₃
    · rw [if_pos hxt, if_pos ht3_odd] at hec; exact hec
    · rw [if_neg hxt] at hec
      by_cases hxw : x = w₃
      · rw [if_pos hxw, if_pos (hxw ▸ hx)] at hec; exact hec
      · rw [if_neg hxw] at hec
        have hdx := hdeg' ⟨x, hxu, hxv⟩
        change ((G'.degree ⟨x, hxu, hxv⟩ + if x = t₃ then 1 else 0) + if x = w₃ then 1 else 0) = G.degree x at hdx
        rw [if_neg hxt, if_neg hxw] at hdx
        rw [hec]; exact hcl'.2.1 ⟨x, hxu, hxv⟩ (by rw [show G'.degree ⟨x, hxu, hxv⟩ = G.degree x by omega]; exact hx)
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu]; exact Or.inl hu0
    by_cases hxv : x = v
    · rw [hxv]; exact hv_or
    have hec := hz_eq ⟨x, hxu, hxv⟩; dsimp only at hec
    by_cases hxt : x = t₃
    · rw [hxt] at hx; exact absurd hx (Nat.not_even_iff_odd.mpr ht3_odd)
    · rw [if_neg hxt] at hec
      by_cases hxw : x = w₃
      · rw [if_pos hxw, if_neg (Nat.not_odd_iff_even.mpr (hxw ▸ hx))] at hec
        have hdx := hdeg' ⟨x, hxu, hxv⟩
        change ((G'.degree ⟨x, hxu, hxv⟩ + if x = t₃ then 1 else 0) + if x = w₃ then 1 else 0) = G.degree x at hdx
        rw [if_neg hxt, if_pos hxw] at hdx
        have hodd' : Odd (G'.degree ⟨x, hxu, hxv⟩) := by
          obtain ⟨k, hk⟩ := hx
          have h1 : 1 ≤ G.degree x := by rw [← hdx]; omega
          exact ⟨k - 1, by omega⟩
        have hec1 : endCount L' ⟨x, hxu, hxv⟩ = 1 := hcl'.2.1 ⟨x, hxu, hxv⟩ hodd'
        right; omega
      · rw [if_neg hxw] at hec
        have hdx := hdeg' ⟨x, hxu, hxv⟩
        change ((G'.degree ⟨x, hxu, hxv⟩ + if x = t₃ then 1 else 0) + if x = w₃ then 1 else 0) = G.degree x at hdx
        rw [if_neg hxt, if_neg hxw] at hdx
        rw [hec]; exact hcl'.2.2 ⟨x, hxu, hxv⟩ (by rw [show G'.degree ⟨x, hxu, hxv⟩ = G.degree x by omega]; exact hx)

/-- Intermediate graph on `{z : V // z ≠ v}` with ONLY virtual edge `s(w₁, w₂)`. -/
private def c4MidGraph {V : Type*} (G : SimpleGraph V) (v w₁ w₂ : V) (hw₁₂ : w₁ ≠ w₂) :
    SimpleGraph {z : V // z ≠ v} where
  Adj x y := G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(w₁, w₂)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (by rw [Sym2.eq_swap]; exact h2))⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x.1) (fun h2 => by
    rcases Sym2.eq_iff.mp h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hw₁₂ (h1.symm.trans h2)
    · exact hw₁₂ (h2.symm.trans h1))⟩

/-- Double-subdivide ANY edge-disjoint sublist `L_rest` of `bpC4Graph` that contains both virtual
edges `s(t₁, t₂)` and `s(w₁, w₂)`. -/
private lemma double_subdivide_sublist {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (huv : G.Adj u v)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂)
    (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    {L_rest : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hdisj : PairwiseEdgeDisj L_rest)
    (he1_mem : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest)
    (he2_mem : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest) :
    ∃ L_sub : List (PathPiece G),
      PairwiseEdgeDisj L_sub ∧
      edgeUnion L_sub =
        (Sym2.map Subtype.val '' edgeUnion L_rest \ {s(t₁, t₂), s(w₁, w₂)}) ∪
          {s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)} ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount L_sub z.1 = endCount L_rest z) ∧
      endCount L_sub u = 0 ∧
      endCount L_sub v = 0 := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let G_mid := c4MidGraph G v w₁ w₂ hw₁₂
  have hu_ne_v : u ≠ v := huv.ne
  have ht1_ne_v : t₁ ≠ v := by
    rcases he1_mem with ⟨e, _, he⟩; induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ a.2.2
    · exact h2 ▸ b.2.2
  have ht2_ne_v : t₂ ≠ v := by
    rcases he1_mem with ⟨e, _, he⟩; induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ b.2.2
    · exact h1 ▸ a.2.2
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
  have hf₁ : Function.Injective f₁ := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ≠ v} → V) h)
  have he1_mid : s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩) ∈ Sym2.map f₁ '' edgeUnion L_rest := by
    rcases he1_mem with ⟨e, heL, heq⟩; refine ⟨e, heL, ?_⟩
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at heq ⊢
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
  obtain ⟨L_mid, _, hdisj_mid, hun_mid, hec_mid, hec_mid_u⟩ :=
    single_subdivide_pathList (G := G_mid) (G' := G') f₁ hf₁
      ⟨u, hu_ne_v⟩ ⟨t₁, ht1_ne_v⟩ ⟨t₂, ht2_ne_v⟩
      (fun w h => w.2.1 (congrArg Subtype.val h))
      (Or.inl hut₁) (Or.inl hut₂)
      (fun x y hxy hne => by
        rcases hxy with hG | he1 | he2
        · exact Or.inl hG
        · exact absurd (by
            rcases Sym2.eq_iff.mp he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)) hne
        · exact Or.inr he2)
      hdisj he1_mid
  have he2_mid : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_mid := by
    rcases he2_mem with ⟨e, heL, heq⟩
    refine ⟨Sym2.map f₁ e, ?_, by induction e using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq⟩
    rw [hun_mid]; left; refine ⟨⟨e, heL, rfl⟩, fun h => ?_⟩
    have hval := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
    have hcomp : Sym2.map Subtype.val (Sym2.map f₁ e) = Sym2.map Subtype.val e := by
      induction e using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]
    rw [hcomp, heq] at hval; exact he12 (by simpa [Sym2.map_mk] using hval.symm)
  obtain ⟨L_sub, _, hdisj_sub, hun_sub, hec_sub, hec_sub_v⟩ :=
    single_subdivide_pathList (G := G) (G' := G_mid) Subtype.val Subtype.val_injective
      v w₁ w₂ (fun w => w.2) hvw₁ hvw₂
      (fun x y hxy hne => hxy.elim id (fun h => absurd h hne))
      hdisj_mid he2_mid
  refine ⟨L_sub, hdisj_sub, ?_, ?_, ?_, ?_⟩
  · rw [hun_sub, hun_mid]
    have hu_not_e2 : ∀ z : V, s(u, z) ≠ s(w₁, w₂) := by
      intro z h; rcases he2_mem with ⟨e, _, he⟩
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk] at he
      have hu_in : u ∈ s(w₁, w₂) := by rw [← h]; simp
      rw [← he] at hu_in
      rcases Sym2.mem_iff.mp hu_in with h1 | h2
      · exact a.2.1 h1.symm
      · exact b.2.1 h2.symm
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (⟨⟨e', (⟨⟨e0, he0, rfl⟩, hne1⟩ | (rfl | rfl)), rfl⟩, hne2⟩ | (rfl | rfl))
      · left
        refine ⟨⟨e0, he0, by induction e0 using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]⟩, ?_⟩
        rintro (h1 | h2)
        · apply hne1; induction e0 using Sym2.ind with | _ a b =>
          simp only [f₁, Sym2.map_mk] at h1 ⊢
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
        · exact hne2 h2
      · right; left; simp [Sym2.map_mk]
      · right; right; left; simp [Sym2.map_mk]
      · right; right; right; left; rfl
      · right; right; right; right; rfl
    · rintro (⟨⟨e0, he0, rfl⟩, hne⟩ | (rfl | rfl | rfl | rfl))
      · push Not at hne; left
        refine ⟨⟨Sym2.map f₁ e0, Or.inl ⟨⟨e0, he0, rfl⟩, ?_⟩,
          by induction e0 using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]⟩, hne.2⟩
        intro h; apply hne.1
        have hval := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
        induction e0 using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using hval
      · left
        refine ⟨⟨s(⟨t₁, ht1_ne_v⟩, ⟨u, hu_ne_v⟩), Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩, ?_⟩
        rw [Sym2.eq_swap]; exact hu_not_e2 t₁
      · left
        refine ⟨⟨s(⟨u, hu_ne_v⟩, ⟨t₂, ht2_ne_v⟩), Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩,
          hu_not_e2 t₂⟩
      · right; left; rfl
      · right; right; rfl
  · intro z; exact (hec_sub (f₁ z)).trans (hec_mid z)
  · exact (hec_sub ⟨u, hu_ne_v⟩).trans (hec_mid_u ⟨u, hu_ne_v⟩ (fun z h => z.2.1 (congrArg Subtype.val h)))
  · exact hec_sub_v v (fun z => z.2)

/-- Helper: the 3 crossing/bridge edges `{s(t₃, u), s(u, v), s(v, w₃)}` are disjoint from
`(Sym2.map Subtype.val '' S) ∪ {s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)}`. -/
private lemma c4_bridge_edges_disj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (S : Set (Sym2 {z : V // z ≠ u ∧ z ≠ v}))
    {e : Sym2 V} (he1 : e ∈ ({s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)))
    (he2 : e ∈ Sym2.map Subtype.val '' S ∨ e ∈ ({s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)} : Set (Sym2 V))) :
    False := by
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1, ht2, ht3, hw1, hw2, hw3, ht31, ht32, hw31, hw32⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
  rcases he2 with ⟨e', _, rfl⟩ | (h | h | h | h)
  · induction e' using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at he1
    rcases he1 with h | h | h
    · have : u ∈ s(a.1, b.1) := by rw [h]; simp
      rcases Sym2.mem_iff.mp this with h1 | h2; exact a.2.1 h1.symm; exact b.2.1 h2.symm
    · have : u ∈ s(a.1, b.1) := by rw [h]; simp
      rcases Sym2.mem_iff.mp this with h1 | h2; exact a.2.1 h1.symm; exact b.2.1 h2.symm
    · have : v ∈ s(a.1, b.1) := by rw [h]; simp
      rcases Sym2.mem_iff.mp this with h1 | h2; exact a.2.2 h1.symm; exact b.2.2 h2.symm
  · rcases he1 with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact ht31 h1 | exact ht3.1 h1 | exact ht1.1 h1.symm | exact ht1.2 h2.symm |
        exact huv.ne.symm h2 | exact huv.ne.symm h1 | exact ht1.2 h1.symm
  · rcases he1 with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact ht3.1 h1 | exact ht32 h1 | exact ht2.2 h2.symm | exact ht2.1 h1.symm |
        exact huv.ne.symm h1 | exact huv.ne.symm h2 | exact ht2.2 h1.symm
  · rcases he1 with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact huv.ne h2 | exact huv.ne h1 | exact hw1.1 h1.symm | exact hw1.2 h2.symm |
        exact hw1.2 h1.symm | exact hw31 h2 | exact ht3.2 h1
  · rcases he1 with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact huv.ne h1 | exact huv.ne h2 | exact hw2.2 h2.symm | exact hw2.1 h1.symm |
        exact hw32 h2 | exact hw2.2 h1.symm | exact ht3.2 h1

/-- **Single-Merge `C4` Lift — Subcase (A):** `P_t` avoids `e₁, e₂, w₃`, and either `Even (G.degree w₃)`
or `endCount L' ⟨w₃⟩ = 0`. Extends `P_t` by `t₃ — u — v — w₃`, giving `endCount L u = 0` and
`endCount L v = 0`! -/
private lemma c4_subdivide_lift_merge_u_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v)
    (ht3_odd : Odd (G.degree t₃))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    (ht3_ec : endCount L' ⟨t₃, ht3⟩ = 2)
    (P_t : PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))
    (L_rest : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)))
    (hperm : L'.Perm (P_t :: L_rest))
    (hPt_end : P_t.fst = ⟨t₃, ht3⟩ ∨ P_t.snd = ⟨t₃, ht3⟩)
    (hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hw_or : Even (G.degree w₃) ∨ endCount L' ⟨w₃, hw3⟩ = 0)
    (hPt_not_w3 : ⟨w₃, hw3⟩ ∉ P_t.walk.support) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L u = 0 ∧
      endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
          else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
          else endCount L' z) := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, _, hw1_ne, hw2_ne, _, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have hdisj_t : PairwiseEdgeDisj (P_t :: L_rest) := perm_pairwiseEdgeDisj_c hperm hcl'.1.1
  have hPt_disj_rest := (List.pairwise_cons.mp hdisj_t).1
  have hdisj_rest := (List.pairwise_cons.mp hdisj_t).2
  have hun_t : edgeUnion L' = P_t.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
    rw [perm_edgeUnion_c hperm, edgeUnion_cons]
  have hec_t : ∀ z, endCount L' z = endCount [P_t] z + endCount L_rest z := fun z => by
    rw [perm_endCount_c hperm z, endCount_cons_add, endCount_singleton_eq]
  have he1_rest : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest := by
    have hm : s(⟨t₁, ht1_ne⟩, ⟨t₂, ht2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inl rfl)
    rw [hun_t] at hm
    rcases hm with hP | hR
    · exact absurd ⟨_, hP, by simp [Sym2.map_mk]⟩ hPt_no_e1
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  have he2_rest : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest := by
    have hm : s(⟨w₁, hw1_ne⟩, ⟨w₂, hw2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inr rfl)
    rw [hun_t] at hm
    rcases hm with hP | hR
    · exact absurd ⟨_, hP, by simp [Sym2.map_mk]⟩ hPt_no_e2
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  obtain ⟨L_sub, hdisj_sub, hun_sub, hec_sub, hec_sub_u, hec_sub_v⟩ :=
    double_subdivide_sublist huv hut₁ hut₂ hvw₁ hvw₂ he12 ht₁₂ hw₁₂ hdisj_rest he1_rest he2_rest
  obtain ⟨P_tG, hPtG_fst, hPtG_snd, hPtG_supp, hPtG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := G') Subtype.val Subtype.val_injective P_t (fun x y hxy => by
      rcases P_t.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPt_no_e1
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPt_no_e2)
  have hPtG_end : P_tG.fst = t₃ ∨ P_tG.snd = t₃ := by
    rcases hPt_end with h | h; left; rw [hPtG_fst, h]; right; rw [hPtG_snd, h]
  let q : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]; simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, ht3.1, ht3.2, htw, huv.ne,
      hw3.1.symm, hw3.2.symm, not_false_eq_true, and_self]
  have hq_edges : q.toSubgraph.edgeSet = {s(t₃, u), s(u, v), s(v, w₃)} := by
    ext e; simp only [q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨P_m, _, _, hPm_edge, hPm_ec⟩ := extendPieceByWalk P_tG hPtG_end q hq_path (fun z hzP hzq => by
    simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with h | h | h | h
    · exact h
    · rw [h] at hzP; rcases (hPtG_supp u).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.1
    · rw [h] at hzP; rcases (hPtG_supp v).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.2
    · rw [h] at hzP; rcases (hPtG_supp w₃).mp hzP with ⟨w, hwP, hww⟩
      exact absurd ((Subtype.ext hww : w = ⟨w₃, hw3⟩) ▸ hwP) hPt_not_w3)
  rw [hq_edges] at hPm_edge
  let L : List (PathPiece G) := P_m :: L_sub
  have hdisj_L : PairwiseEdgeDisj L := by
    refine List.Pairwise.cons (fun Q hQ => ?_) hdisj_sub
    rw [Set.disjoint_left]; intro e hePm heQ
    have heSub : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hun_sub] at heSub; rw [hPm_edge] at hePm
    rcases hePm with hePt | heq
    · rcases heSub with ⟨⟨e2, he2R, he2q⟩, _⟩ | (rfl | rfl | rfl | rfl)
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, he1P, he1q⟩
        have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPt_disj_rest R hR) he1P (this ▸ heR)
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
    · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (edgeUnion L_rest) heq
        (heSub.imp (fun h => h.1) id)
  have hcov_L : edgeUnion L = G.edgeSet := by
    ext e; rw [c4_edgeSet_eq huv hdeg_u hdeg_v hNu hNv hnt hnw ht₁₂ hw₁₂ e]
    have hL_un : edgeUnion L = P_m.walk.toSubgraph.edgeSet ∪ edgeUnion L_sub := by ext x; simp [L, edgeUnion]
    rw [hL_un, hPm_edge, hPtG_edge, hun_sub, ← hcl'.1.2, hun_t]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨e', he', rfl⟩ | (rfl | rfl | rfl)) | (⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl | rfl | rfl)))
      · left; exact ⟨⟨e', Or.inl he', rfl⟩, fun h => hPt_no_e1 ⟨e', he', h⟩, fun h => hPt_no_e2 ⟨e', he', h⟩⟩
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; rfl
      · push Not at hne; left; exact ⟨⟨e', Or.inr he', rfl⟩, hne.1, hne.2⟩
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
    · rintro (⟨⟨e', heP | heR, rfl⟩, hne1, hne2⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      · left; left; exact ⟨e', heP, rfl⟩
      · right; left; exact ⟨⟨e', heR, rfl⟩, by rintro (h | h); exact hne1 h; exact hne2 h⟩
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; rfl
      · left; right; left; rfl
      · left; right; right; left; rfl
      · left; right; right; right; rfl
  have hec_L_val : ∀ z : V, endCount L z = endCount [P_m] z + endCount L_sub z := fun z => by
    rw [endCount_cons_add, endCount_singleton_eq]
  have hPtG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_tG] z.1 = endCount [P_t] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [Subtype.val_injective.eq_iff]
  have hPtG_u : endCount [P_tG] u = 0 := by
    rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.1, P_t.snd.2.1]
  have hPtG_v : endCount [P_tG] v = 0 := by
    rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.2, P_t.snd.2.2]
  have hu0 : endCount L u = 0 := by
    have h1 := hPm_ec u; rw [if_neg ht3.1.symm, if_neg hw3.1.symm, hPtG_u] at h1
    rw [hec_L_val u, hec_sub_u]; omega
  have hv0 : endCount L v = 0 := by
    have h1 := hPm_ec v; rw [if_neg ht3.2.symm, if_neg hw3.2.symm, hPtG_v] at h1
    rw [hec_L_val v, hec_sub_v]; omega
  have hz_eq : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z := by
    intro z
    have h1 := hPm_ec z.1; have h2 := hec_t z; have h3 := hec_sub z; have h4 := hPtG_ec z
    rw [hec_L_val z.1, h3]
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt, if_pos ht3_odd]; rw [if_pos hzt, if_neg hzw] at h1
      have hzt' : z = ⟨t₃, ht3⟩ := Subtype.ext hzt
      subst hzt'; omega
    · rw [if_neg hzt]
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw]; rw [if_neg hzt, if_pos hzw] at h1
        have hzw' : z = ⟨w₃, hw3⟩ := Subtype.ext hzw
        by_cases hwo : Odd (G.degree w₃)
        · rw [if_pos hwo]
          have hw0 : endCount L' ⟨w₃, hw3⟩ = 0 := hw_or.resolve_left (Nat.not_even_iff_odd.mpr hwo)
          subst hzw'; omega
        · rw [if_neg hwo]; omega
      · rw [if_neg hzw]; rw [if_neg hzt, if_neg hzw] at h1; omega
  exact ⟨L, c4_finish_clean huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ ht3_odd hcl'
    hdisj_L hcov_L hu0 (Or.inl hv0) hz_eq, hu0, hv0, hz_eq⟩

/-- Helper for Subcase (B): subdivide `s(t₁, t₂)` on `P_w :: L_rest2` into `P_wM :: L_mid2`
while preserving `s(w₁, w₂) ∉ P_wM`! -/
private lemma c4_mid_split_subdivide {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (huv : G.Adj u v)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂)
    (ht1_ne_v : t₁ ≠ v) (ht2_ne_v : t₂ ≠ v)
    (hw1_ne_u : w₁ ≠ u) (hw2_ne_u : w₂ ≠ u)
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    {P_w : PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)}
    {L_rest2 : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hdisj : PairwiseEdgeDisj (P_w :: L_rest2))
    (he1_mem : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2))
    (hPw_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet) :
    let G_mid := c4MidGraph G v w₁ w₂ hw₁₂
    let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
    ∃ (P_wM : PathPiece G_mid) (L_mid2 : List (PathPiece G_mid)),
      PairwiseEdgeDisj (P_wM :: L_mid2) ∧
      edgeUnion (P_wM :: L_mid2) =
        (Sym2.map f₁ '' edgeUnion (P_w :: L_rest2) \ {s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩)}) ∪
          {s(⟨t₁, ht1_ne_v⟩, ⟨u, huv.ne⟩), s(⟨u, huv.ne⟩, ⟨t₂, ht2_ne_v⟩)} ∧
      P_wM.fst = f₁ P_w.fst ∧ P_wM.snd = f₁ P_w.snd ∧
      s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_wM.walk.toSubgraph.edgeSet ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount L_mid2 (f₁ z) = endCount L_rest2 z) ∧
      endCount L_mid2 ⟨u, huv.ne⟩ = 0 := by
  classical
  intro G_mid f₁
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hf₁ : Function.Injective f₁ := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ≠ v} → V) h)
  have hPw_disj_r2 := (List.pairwise_cons.mp hdisj).1
  have hdisj_r2 := (List.pairwise_cons.mp hdisj).2
  have hun_w : edgeUnion (P_w :: L_rest2) = P_w.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest2 := by
    ext e; simp [edgeUnion]
  have hu_not_e2 : ∀ z : V, s(u, z) ≠ s(w₁, w₂) := fun z h => by
    have hu_in : u ∈ s(w₁, w₂) := by rw [← h]; simp
    rcases Sym2.mem_iff.mp hu_in with h1 | h2; exact hw1_ne_u h1.symm; exact hw2_ne_u h2.symm
  by_cases hPw_e1 : s(t₁, t₂) ∈ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet
  · have he1_Pw : s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩) ∈ Sym2.map f₁ '' edgeUnion [P_w] := by
      rcases hPw_e1 with ⟨e, heP, heq⟩; refine ⟨e, Set.mem_iUnion₂.mpr ⟨P_w, List.mem_cons_self, heP⟩, ?_⟩
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk] at heq ⊢
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
    obtain ⟨L_PwM, hlen1, _, hun1, hec1, _⟩ :=
      single_subdivide_pathList (G := G_mid) (G' := G') f₁ hf₁
        ⟨u, huv.ne⟩ ⟨t₁, ht1_ne_v⟩ ⟨t₂, ht2_ne_v⟩
        (fun w h => w.2.1 (congrArg Subtype.val h))
        (Or.inl hut₁) (Or.inl hut₂)
        (fun x y hxy hne => by
          rcases hxy with hG | he1 | he2
          · exact Or.inl hG
          · exact absurd (by
              rcases Sym2.eq_iff.mp he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)) hne
          · exact Or.inr he2)
        (List.pairwise_singleton _ _) he1_Pw
    rcases List.length_eq_one_iff.mp hlen1 with ⟨P_wM, rfl⟩
    have hr2_no_e1 : ∀ Q ∈ L_rest2, s(t₁, t₂) ∉ Sym2.map Subtype.val '' Q.walk.toSubgraph.edgeSet := by
      intro Q hQ ⟨e2, he2, he2q⟩; rcases hPw_e1 with ⟨e1, he1, he1q⟩
      have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
      exact Set.disjoint_left.mp (hPw_disj_r2 Q hQ) he1 (this ▸ he2)
    have hlist_r2 : ∀ M : List (PathPiece G'),
        PairwiseEdgeDisj M →
        (∀ Q ∈ M, s(t₁, t₂) ∉ Sym2.map Subtype.val '' Q.walk.toSubgraph.edgeSet) →
        ∃ MM : List (PathPiece G_mid),
          PairwiseEdgeDisj MM ∧
          edgeUnion MM = Sym2.map f₁ '' edgeUnion M ∧
          (∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount MM (f₁ z) = endCount M z) ∧
          endCount MM ⟨u, huv.ne⟩ = 0 := by
      intro M; induction M with
      | nil => intro _ _; exact ⟨[], List.Pairwise.nil, by simp [edgeUnion], fun _ => rfl, rfl⟩
      | cons Q rest ih =>
        intro hM hno
        obtain ⟨QM, hQf, hQs, _, hQe⟩ := liftPieceOfEdges (G := G_mid) (G' := G') f₁ hf₁ Q (fun x y hxy => by
          rcases Q.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
          · exact Or.inl hG
          · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ (hno Q List.mem_cons_self)
          · exact Or.inr he2)
        obtain ⟨MM, hMMd, hMMu, hMMec, hMMu0⟩ :=
          ih (List.pairwise_cons.mp hM).2 (fun R hR => hno R (List.mem_cons_of_mem _ hR))
        refine ⟨QM :: MM, List.Pairwise.cons (fun R hR => ?_) hMMd, ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro e heQM heR
          have heMM : e ∈ edgeUnion MM := Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩
          rw [hMMu] at heMM; rw [hQe] at heQM
          rcases heQM with ⟨e1, he1, rfl⟩; rcases heMM with ⟨e2, he2, heq⟩
          have : e1 = e2 := Sym2.map.injective hf₁ heq.symm
          rcases Set.mem_iUnion₂.mp he2 with ⟨R', hR', heR'⟩
          exact Set.disjoint_left.mp ((List.pairwise_cons.mp hM).1 R' hR') he1 (this ▸ heR')
        · ext e; simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_image]
          constructor
          · rintro ⟨R, rfl | hR, he⟩
            · rw [hQe] at he; rcases he with ⟨e', he', rfl⟩; exact ⟨e', ⟨Q, Or.inl rfl, he'⟩, rfl⟩
            · have : e ∈ edgeUnion MM := Set.mem_iUnion₂.mpr ⟨R, hR, he⟩
              rw [hMMu] at this; rcases this with ⟨e', he', rfl⟩
              rcases Set.mem_iUnion₂.mp he' with ⟨R', hR', heR'⟩
              exact ⟨e', ⟨R', Or.inr hR', heR'⟩, rfl⟩
          · rintro ⟨e', ⟨R, rfl | hR, he'⟩, rfl⟩
            · exact ⟨QM, Or.inl rfl, hQe ▸ ⟨e', he', rfl⟩⟩
            · have : Sym2.map f₁ e' ∈ edgeUnion MM := by
                rw [hMMu]; exact ⟨e', Set.mem_iUnion₂.mpr ⟨R, hR, he'⟩, rfl⟩
              rcases Set.mem_iUnion₂.mp this with ⟨R', hR', heR'⟩
              exact ⟨R', Or.inr hR', heR'⟩
        · intro z; simp only [endCount_cons_add, hMMec z, hQf, hQs, hf₁.eq_iff]
        · simp only [endCount_cons_add, hMMu0, hQf, hQs]
          have h1 : f₁ Q.fst ≠ ⟨u, huv.ne⟩ := fun h => Q.fst.2.1 (congrArg Subtype.val h)
          have h2 : f₁ Q.snd ≠ ⟨u, huv.ne⟩ := fun h => Q.snd.2.1 (congrArg Subtype.val h)
          simp [h1, h2]
    obtain ⟨L_mid2, hdisj_m2, hun_m2, hec_m2, hec_m2u⟩ := hlist_r2 L_rest2 hdisj_r2 hr2_no_e1
    have hPwM_ends : (P_wM.fst = f₁ P_w.fst ∧ P_wM.snd = f₁ P_w.snd) ∨
        (P_wM.fst = f₁ P_w.snd ∧ P_wM.snd = f₁ P_w.fst) := by
      have h1 := hec1 P_w.fst; have h2 := hec1 P_w.snd
      rw [endCount_singleton_eq, endCount_singleton_eq] at h1 h2
      simp only [P_w.ne_ends, P_w.ne_ends.symm, ↓reduceIte] at h1 h2
      by_cases ha : P_wM.fst = f₁ P_w.fst
      · left; refine ⟨ha, ?_⟩
        by_contra hb
        have h1' : P_wM.fst ≠ f₁ P_w.snd := by rw [ha]; exact fun h => P_w.ne_ends (hf₁ h)
        simp [h1', hb] at h2
      · right
        have hb : P_wM.snd = f₁ P_w.fst := by by_contra hb; simp [ha, hb] at h1
        refine ⟨?_, hb⟩
        by_contra ha2
        have h2' : P_wM.snd ≠ f₁ P_w.snd := by rw [hb]; exact fun h => P_w.ne_ends (hf₁ h)
        simp [ha2, h2'] at h2
    let P_wM' : PathPiece G_mid :=
      if P_wM.fst = f₁ P_w.fst then P_wM
      else ⟨P_wM.snd, P_wM.fst, P_wM.walk.reverse, P_wM.isPath.reverse, P_wM.ne_ends.symm⟩
    have hPwM'_edge : P_wM'.walk.toSubgraph.edgeSet = P_wM.walk.toSubgraph.edgeSet := by
      by_cases h : P_wM.fst = f₁ P_w.fst
      · have heq : P_wM' = P_wM := if_pos h
        rw [heq]
      · have heq : P_wM' = ⟨P_wM.snd, P_wM.fst, P_wM.walk.reverse, P_wM.isPath.reverse, P_wM.ne_ends.symm⟩ := if_neg h
        rw [heq]; ext e; simp
    have hPwM'_fst : P_wM'.fst = f₁ P_w.fst := by
      by_cases h : P_wM.fst = f₁ P_w.fst
      · simp [P_wM', h]
      · simp only [P_wM', if_neg h]; exact (hPwM_ends.resolve_left (fun hc => h hc.1)).2
    have hPwM'_snd : P_wM'.snd = f₁ P_w.snd := by
      by_cases h : P_wM.fst = f₁ P_w.fst
      · simp only [P_wM', if_pos h]
        rcases hPwM_ends with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd (hf₁ (h.symm.trans h1)) P_w.ne_ends
      · simp only [P_wM', if_neg h]; exact (hPwM_ends.resolve_left (fun hc => h hc.1)).1
    have hPwM'_un : P_wM'.walk.toSubgraph.edgeSet =
        (Sym2.map f₁ '' P_w.walk.toSubgraph.edgeSet \ {s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩)}) ∪
          {s(⟨t₁, ht1_ne_v⟩, ⟨u, huv.ne⟩), s(⟨u, huv.ne⟩, ⟨t₂, ht2_ne_v⟩)} := by
      rw [hPwM'_edge]; simpa [edgeUnion] using hun1
    refine ⟨P_wM', L_mid2, ?_, ?_, hPwM'_fst, hPwM'_snd, ?_, hec_m2, hec_m2u⟩
    · refine List.Pairwise.cons (fun Q hQ => ?_) hdisj_m2
      rw [Set.disjoint_left]; intro e heP heQ
      have he2 : e ∈ edgeUnion L_mid2 := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hun_m2] at he2; rw [hPwM'_un] at heP
      rcases he2 with ⟨e2, he2R, rfl⟩
      rcases heP with ⟨⟨e1, he1P, heq⟩, _⟩ | (h | h)
      · have : e1 = e2 := Sym2.map.injective hf₁ heq
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPw_disj_r2 R hR) he1P (this ▸ heR)
      · have hu_in : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) ∈ Sym2.map f₁ e2 := by rw [h]; simp
        rw [Sym2.mem_map] at hu_in; rcases hu_in with ⟨w, _, hw⟩; exact w.2.1 (congrArg Subtype.val hw)
      · simp only [Set.mem_singleton_iff] at h
        have hu_in : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) ∈ Sym2.map f₁ e2 := by rw [h]; simp
        rw [Sym2.mem_map] at hu_in; rcases hu_in with ⟨w, _, hw⟩; exact w.2.1 (congrArg Subtype.val hw)
    · rw [edgeUnion_cons, hPwM'_un, hun_m2, hun_w]
      ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl)) | ⟨e', he', rfl⟩)
        · left; exact ⟨⟨e', Or.inl he', rfl⟩, hne⟩
        · right; left; rfl
        · right; right; rfl
        · left; refine ⟨⟨e', Or.inr he', rfl⟩, fun h => ?_⟩
          rcases Set.mem_iUnion₂.mp he' with ⟨Q, hQ, heQ⟩
          apply hr2_no_e1 Q hQ; refine ⟨e', heQ, ?_⟩
          have := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
          induction e' using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using this
      · rintro (⟨⟨e', heP | heR, rfl⟩, hne⟩ | (rfl | rfl))
        · left; left; exact ⟨⟨e', heP, rfl⟩, hne⟩
        · right; exact ⟨e', heR, rfl⟩
        · left; right; left; rfl
        · left; right; right; rfl
    · intro ⟨e, heP, heq⟩
      rw [hPwM'_un] at heP
      rcases heP with ⟨⟨e', he', rfl⟩, _⟩ | (rfl | rfl)
      · apply hPw_no_e2; refine ⟨e', he', ?_⟩
        induction e' using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq
      · simp only [Sym2.map_mk] at heq; rw [Sym2.eq_swap] at heq; exact hu_not_e2 t₁ heq
      · simp only [Sym2.map_mk] at heq; exact hu_not_e2 t₂ heq
  · obtain ⟨P_wM, hPwM_fst, hPwM_snd, _, hPwM_edge⟩ :=
      liftPieceOfEdges (G := G_mid) (G' := G') f₁ hf₁ P_w (fun x y hxy => by
        rcases P_w.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
        · exact Or.inl hG
        · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPw_e1
        · exact Or.inr he2)
    have he1_r2 : s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩) ∈ Sym2.map f₁ '' edgeUnion L_rest2 := by
      rcases he1_mem with ⟨e, heL, heq⟩
      rw [hun_w] at heL
      rcases heL with heP | heR2
      · exact absurd ⟨e, heP, heq⟩ hPw_e1
      · refine ⟨e, heR2, ?_⟩
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.map_mk] at heq ⊢
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
    obtain ⟨L_mid2, _, hdisj_m2, hun_m2, hec_m2, hec_m2u⟩ :=
      single_subdivide_pathList (G := G_mid) (G' := G') f₁ hf₁
        ⟨u, huv.ne⟩ ⟨t₁, ht1_ne_v⟩ ⟨t₂, ht2_ne_v⟩
        (fun w h => w.2.1 (congrArg Subtype.val h))
        (Or.inl hut₁) (Or.inl hut₂)
        (fun x y hxy hne => by
          rcases hxy with hG | he1 | he2
          · exact Or.inl hG
          · exact absurd (by
              rcases Sym2.eq_iff.mp he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)) hne
          · exact Or.inr he2)
        hdisj_r2 he1_r2
    refine ⟨P_wM, L_mid2, ?_, ?_, hPwM_fst, hPwM_snd, ?_, hec_m2,
      hec_m2u ⟨u, huv.ne⟩ (fun z h => z.2.1 (congrArg Subtype.val h))⟩
    · refine List.Pairwise.cons (fun Q hQ => ?_) hdisj_m2
      rw [Set.disjoint_left]; intro e heP heQ
      have he2 : e ∈ edgeUnion L_mid2 := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hun_m2] at he2; rw [hPwM_edge] at heP
      rcases heP with ⟨e1, he1P, rfl⟩
      rcases he2 with ⟨⟨e2, he2R, heq⟩, _⟩ | (h | h)
      · have : e1 = e2 := Sym2.map.injective hf₁ heq.symm
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPw_disj_r2 R hR) he1P (this ▸ heR)
      · have hu_in : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) ∈ Sym2.map f₁ e1 := by rw [h]; simp
        rw [Sym2.mem_map] at hu_in; rcases hu_in with ⟨w, _, hw⟩; exact w.2.1 (congrArg Subtype.val hw)
      · simp only [Set.mem_singleton_iff] at h
        have hu_in : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) ∈ Sym2.map f₁ e1 := by rw [h]; simp
        rw [Sym2.mem_map] at hu_in; rcases hu_in with ⟨w, _, hw⟩; exact w.2.1 (congrArg Subtype.val hw)
    · rw [edgeUnion_cons, hPwM_edge, hun_m2, hun_w]
      ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨e', he', rfl⟩ | (⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl)))
        · left; refine ⟨⟨e', Or.inl he', rfl⟩, fun h => ?_⟩
          apply hPw_e1; refine ⟨e', he', ?_⟩
          have := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
          induction e' using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using this
        · left; exact ⟨⟨e', Or.inr he', rfl⟩, hne⟩
        · right; left; rfl
        · right; right; rfl
      · rintro (⟨⟨e', heP | heR, rfl⟩, hne⟩ | (rfl | rfl))
        · left; exact ⟨e', heP, rfl⟩
        · right; left; exact ⟨⟨e', heR, rfl⟩, hne⟩
        · right; right; left; rfl
        · right; right; right; rfl
    · intro ⟨e, heP, heq⟩
      rw [hPwM_edge] at heP; rcases heP with ⟨e', he', rfl⟩
      apply hPw_no_e2; refine ⟨e', he', ?_⟩
      induction e' using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq

/-- Helper for Subcase (B): lifted image of `P_wM` plus `L_mid2 \ {e₂}`. -/
private lemma c4_mid_img_eq {V : Type*} [DecidableEq V]
    {u v t₁ t₂ w₁ w₂ : V}
    (hu_ne_v : u ≠ v) (ht1_ne_v : t₁ ≠ v) (ht2_ne_v : t₂ ≠ v)
    (hw1_ne_u : w₁ ≠ u) (hw2_ne_u : w₂ ≠ u)
    {P_set M2_set : Set (Sym2 {z : V // z ≠ v})}
    {R_set : Set (Sym2 {z : V // z ≠ u ∧ z ≠ v})}
    (hun_all : P_set ∪ M2_set =
      (Sym2.map (fun z : {z : V // z ≠ u ∧ z ≠ v} => (⟨z.1, z.2.2⟩ : {z : V // z ≠ v})) '' R_set \
        {s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩)}) ∪
        {s(⟨t₁, ht1_ne_v⟩, ⟨u, hu_ne_v⟩), s(⟨u, hu_ne_v⟩, ⟨t₂, ht2_ne_v⟩)})
    (hP_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_set) :
    Sym2.map Subtype.val '' P_set ∪ (Sym2.map Subtype.val '' M2_set \ {s(w₁, w₂)}) =
      (Sym2.map Subtype.val '' R_set \ {s(t₁, t₂), s(w₁, w₂)}) ∪ {s(t₁, u), s(u, t₂)} := by
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
  have hcomp_img : ∀ e0 : Sym2 {z : V // z ≠ u ∧ z ≠ v},
      Sym2.map Subtype.val (Sym2.map f₁ e0) = Sym2.map Subtype.val e0 := fun e0 => by
    induction e0 using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]
  have hu_ne_e2 : ∀ z : V, s(u, z) ≠ s(w₁, w₂) := fun z h => by
    have hu_in : u ∈ s(w₁, w₂) := by rw [← h]; simp
    rcases Sym2.mem_iff.mp hu_in with h1 | h2; exact hw1_ne_u h1.symm; exact hw2_ne_u h2.symm
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨eM, heP, rfl⟩ | ⟨⟨eM, heM2, rfl⟩, hne2⟩)
    · have he_all : eM ∈ P_set ∪ M2_set := Or.inl heP
      rw [hun_all] at he_all
      rcases he_all with ⟨⟨e0, he0, rfl⟩, hne1⟩ | (rfl | rfl)
      · left; refine ⟨⟨e0, he0, (hcomp_img e0).symm⟩, ?_⟩
        rintro (h1 | h2)
        · apply hne1; induction e0 using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk] at h1 ⊢
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
        · exact hP_no_e2 ⟨Sym2.map f₁ e0, heP, h2⟩
      · right; left; simp [Sym2.map_mk]
      · right; right; simp [Sym2.map_mk]
    · have he_all : eM ∈ P_set ∪ M2_set := Or.inr heM2
      rw [hun_all] at he_all
      rcases he_all with ⟨⟨e0, he0, rfl⟩, hne1⟩ | (rfl | rfl)
      · left; refine ⟨⟨e0, he0, (hcomp_img e0).symm⟩, ?_⟩
        rintro (h1 | h2)
        · apply hne1; induction e0 using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk] at h1 ⊢
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
        · exact hne2 h2
      · right; left; simp [Sym2.map_mk]
      · right; right; simp [Sym2.map_mk]
  · rintro (⟨⟨e0, he0, rfl⟩, hne⟩ | (rfl | rfl))
    · push Not at hne
      have he_all : Sym2.map f₁ e0 ∈ P_set ∪ M2_set := by
        rw [hun_all]; left; refine ⟨⟨e0, he0, rfl⟩, fun h => hne.1 ?_⟩
        have := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
        rw [hcomp_img] at this; simpa [Sym2.map_mk] using this
      rcases he_all with hP | hM2
      · left; exact ⟨Sym2.map f₁ e0, hP, hcomp_img e0⟩
      · right; exact ⟨⟨Sym2.map f₁ e0, hM2, hcomp_img e0⟩, hne.2⟩
    · have he_all : s(⟨t₁, ht1_ne_v⟩, ⟨u, hu_ne_v⟩) ∈ P_set ∪ M2_set := by
        rw [hun_all]; right; left; rfl
      rcases he_all with hP | hM2
      · left; exact ⟨_, hP, by simp [Sym2.map_mk]⟩
      · right; exact ⟨⟨_, hM2, by simp [Sym2.map_mk]⟩, by rw [Sym2.eq_swap]; exact hu_ne_e2 t₁⟩
    · have he_all : s(⟨u, hu_ne_v⟩, ⟨t₂, ht2_ne_v⟩) ∈ P_set ∪ M2_set := by
        rw [hun_all]; right; right; rfl
      rcases he_all with hP | hM2
      · left; exact ⟨_, hP, by simp [Sym2.map_mk]⟩
      · right; exact ⟨⟨_, hM2, by simp [Sym2.map_mk]⟩, hu_ne_e2 t₂⟩

/-- **Single-Merge `C4` Lift — Subcase (B):** `Odd (G.degree w₃)`, `endCount L' ⟨w₃⟩ = 2`, and
`L' ~ P_t :: P_w :: L_rest2` where `P_t` avoids `e₁, e₂` and `P_w` avoids `e₂`. Extends `P_t` by
`t₃ — u — v` and `P_w` by `w₃ — v`, giving `endCount L u = 0` and `endCount L v = 2`! -/
private lemma c4_subdivide_lift_merge_u_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v)
    (ht3_odd : Odd (G.degree t₃)) (hw3_odd : Odd (G.degree w₃))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    (ht3_ec : endCount L' ⟨t₃, ht3⟩ = 2) (hw3_ec : endCount L' ⟨w₃, hw3⟩ = 2)
    (P_t P_w : PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))
    (L_rest2 : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)))
    (hperm : L'.Perm (P_t :: P_w :: L_rest2))
    (hPt_end : P_t.fst = ⟨t₃, ht3⟩ ∨ P_t.snd = ⟨t₃, ht3⟩)
    (hPw_end : P_w.fst = ⟨w₃, hw3⟩ ∨ P_w.snd = ⟨w₃, hw3⟩)
    (hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPw_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L u = 0 ∧
      endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
          else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
          else endCount L' z) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, _, hw1_ne, hw2_ne, _, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have hdisj_all : PairwiseEdgeDisj (P_t :: P_w :: L_rest2) := perm_pairwiseEdgeDisj_c hperm hcl'.1.1
  have hPt_disj_rest := (List.pairwise_cons.mp hdisj_all).1
  have hdisj_rest := (List.pairwise_cons.mp hdisj_all).2
  have hun_t : edgeUnion L' = P_t.walk.toSubgraph.edgeSet ∪ edgeUnion (P_w :: L_rest2) := by
    rw [perm_edgeUnion_c hperm, edgeUnion_cons]
  have hec_all : ∀ z, endCount L' z = endCount [P_t] z + endCount [P_w] z + endCount L_rest2 z := fun z => by
    rw [perm_endCount_c hperm z, endCount_cons_add, endCount_cons_add, endCount_singleton_eq, endCount_singleton_eq]; omega
  have he1_rest : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2) := by
    have hm : s(⟨t₁, ht1_ne⟩, ⟨t₂, ht2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inl rfl)
    rw [hun_t] at hm
    rcases hm with hP | hR
    · exact absurd ⟨_, hP, by simp [Sym2.map_mk]⟩ hPt_no_e1
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  have he2_rest : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2) := by
    have hm : s(⟨w₁, hw1_ne⟩, ⟨w₂, hw2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inr rfl)
    rw [hun_t] at hm
    rcases hm with hP | hR
    · exact absurd ⟨_, hP, by simp [Sym2.map_mk]⟩ hPt_no_e2
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  obtain ⟨P_wM, L_mid2, hdisj_mid_all, hun_mid_all, hPwM_fst, hPwM_snd, hPwM_no_e2, hec_m2, hec_m2u⟩ :=
    c4_mid_split_subdivide huv hut₁ hut₂ ht1_ne.2 ht2_ne.2 hw1_ne.1 hw2_ne.1 ht₁₂ hw₁₂
      hdisj_rest he1_rest hPw_no_e2
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
  have hPwM_disj_m2 := (List.pairwise_cons.mp hdisj_mid_all).1
  have hdisj_m2 := (List.pairwise_cons.mp hdisj_mid_all).2
  have he2_m2 : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_mid2 := by
    rcases he2_rest with ⟨e, heR, heq⟩
    have hm : Sym2.map f₁ e ∈ edgeUnion (P_wM :: L_mid2) := by
      rw [hun_mid_all]; left; refine ⟨⟨e, heR, rfl⟩, fun h => ?_⟩
      have hval := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
      have hcomp : Sym2.map Subtype.val (Sym2.map f₁ e) = Sym2.map Subtype.val e := by
        induction e using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]
      rw [hcomp, heq] at hval; exact he12 (by simpa [Sym2.map_mk] using hval.symm)
    rw [edgeUnion_cons] at hm
    rcases hm with hP | hM2
    · exact absurd ⟨Sym2.map f₁ e, hP, by induction e using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq⟩ hPwM_no_e2
    · exact ⟨Sym2.map f₁ e, hM2, by induction e using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq⟩
  obtain ⟨L_sub2, _, hdisj_sub2, hun_sub2, hec_sub2, hec_sub2_v⟩ :=
    single_subdivide_pathList (G := G) (G' := c4MidGraph G v w₁ w₂ hw₁₂) Subtype.val Subtype.val_injective
      v w₁ w₂ (fun w => w.2) hvw₁ hvw₂
      (fun x y hxy hne => hxy.elim id (fun h => absurd h hne))
      hdisj_m2 he2_m2
  obtain ⟨P_tG, hPtG_fst, hPtG_snd, hPtG_supp, hPtG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := G') Subtype.val Subtype.val_injective P_t (fun x y hxy => by
      rcases P_t.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPt_no_e1
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPt_no_e2)
  obtain ⟨P_wG, hPwG_fst, hPwG_snd, hPwG_supp, hPwG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := c4MidGraph G v w₁ w₂ hw₁₂) Subtype.val Subtype.val_injective P_wM (fun x y hxy => by
      rcases P_wM.walk.toSubgraph.edgeSet_subset hxy with hG | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPwM_no_e2)
  have hPtG_end : P_tG.fst = t₃ ∨ P_tG.snd = t₃ := by
    rcases hPt_end with h | h; left; rw [hPtG_fst, h]; right; rw [hPtG_snd, h]
  have hPwG_end : P_wG.fst = w₃ ∨ P_wG.snd = w₃ := by
    rcases hPw_end with h | h; left; rw [hPwG_fst, hPwM_fst, h]; right; rw [hPwG_snd, hPwM_snd, h]
  let qt : G.Walk t₃ v := Walk.cons hut₃.symm (Walk.cons huv Walk.nil)
  have hqt_path : qt.IsPath := by
    rw [Walk.isPath_def]; simp only [qt, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, ht3.1, ht3.2, huv.ne,
      not_false_eq_true, and_self]
  have hqt_edges : qt.toSubgraph.edgeSet = {s(t₃, u), s(u, v)} := by
    ext e; simp only [qt, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨P_tm, _, _, hPtm_edge, hPtm_ec⟩ := extendPieceByWalk P_tG hPtG_end qt hqt_path (fun z hzP hzq => by
    simp only [qt, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with h | h | h
    · exact h
    · rw [h] at hzP; rcases (hPtG_supp u).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.1
    · rw [h] at hzP; rcases (hPtG_supp v).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.2)
  rw [hqt_edges] at hPtm_edge
  let qw : G.Walk w₃ v := Walk.cons hvw₃.symm Walk.nil
  have hqw_path : qw.IsPath := by
    rw [Walk.isPath_def]; simp only [qw, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, hw3.2, not_false_eq_true, and_self]
  have hqw_edges : qw.toSubgraph.edgeSet = {s(w₃, v)} := by
    ext e; simp only [qw, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_singleton_iff]
  obtain ⟨P_wm, _, _, hPwm_edge, hPwm_ec⟩ := extendPieceByWalk P_wG hPwG_end qw hqw_path (fun z hzP hzq => by
    simp only [qw, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with h | h
    · exact h
    · rw [h] at hzP; rcases (hPwG_supp v).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2)
  rw [hqw_edges] at hPwm_edge
  let L : List (PathPiece G) := P_tm :: P_wm :: L_sub2
  -- Key set identity for the lifted middle edges:
  have hmid_img_sub : ∀ e ∈ Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2),
      e ∈ Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2) ∨ e = s(t₁, u) ∨ e = s(u, t₂) := by
    rintro e ⟨eM, heM, rfl⟩
    rw [hun_mid_all] at heM
    rcases heM with ⟨⟨e0, he0, rfl⟩, _⟩ | (rfl | rfl)
    · left; exact ⟨e0, he0, by induction e0 using Sym2.ind with | _ a b => simp [Sym2.map_mk]⟩
    · right; left; simp [Sym2.map_mk]
    · right; right; simp [Sym2.map_mk]
  have hmid_no_br : ∀ e ∈ Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2),
      e ∉ ({s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)) := fun e he hbr =>
    c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (edgeUnion (P_w :: L_rest2)) hbr
      ((hmid_img_sub e he).imp id (by rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)))
  have hPtG_no_u : ∀ z : V, s(u, z) ∉ P_tG.walk.toSubgraph.edgeSet := fun z he => by
    rw [hPtG_edge] at he; rcases he with ⟨e1, _, he1q⟩
    have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
    rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
  have hPtG_no_v : ∀ z : V, s(v, z) ∉ P_tG.walk.toSubgraph.edgeSet := fun z he => by
    rw [hPtG_edge] at he; rcases he with ⟨e1, _, he1q⟩
    have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
    rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
  have hPt_disj_mid : Disjoint P_tG.walk.toSubgraph.edgeSet (Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2)) := by
    rw [Set.disjoint_left]; intro e hePt heM
    rcases hmid_img_sub e heM with ⟨e2, he2R, he2q⟩ | (rfl | rfl)
    · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, he1P, he1q⟩
      have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
      rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
      exact Set.disjoint_left.mp (hPt_disj_rest R hR) he1P (this ▸ heR)
    · exact hPtG_no_u t₁ (by rw [Sym2.eq_swap]; exact hePt)
    · exact hPtG_no_u t₂ hePt
  have hdisj_L : PairwiseEdgeDisj L := by
    have hdisj_Pw_sub2 : ∀ Q ∈ L_sub2, Disjoint P_wm.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro Q hQ; rw [Set.disjoint_left]; intro e hePwm heQ
      have heS2 : e ∈ edgeUnion L_sub2 := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hun_sub2] at heS2; rw [hPwm_edge, hPwG_edge] at hePwm
      rcases hePwm with ⟨e1, he1P, rfl⟩ | rfl
      · rcases heS2 with ⟨⟨e2, he2M, heq⟩, _⟩ | (h | h)
        · have : e1 = e2 := Sym2.map.injective Subtype.val_injective heq.symm
          rcases Set.mem_iUnion₂.mp he2M with ⟨R, hR, heR⟩
          exact Set.disjoint_left.mp (hPwM_disj_m2 R hR) he1P (this ▸ heR)
        · have : v ∈ Sym2.map Subtype.val e1 := by rw [h]; simp
          rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2 hw
        · have : v ∈ Sym2.map Subtype.val e1 := by rw [h]; simp
          rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2 hw
      · rcases heS2 with ⟨⟨e2, he2M, heq⟩, _⟩ | (h | h)
        · rcases Set.mem_iUnion₂.mp he2M with ⟨R, hR, heR⟩
          exact hmid_no_br s(v, w₃) ⟨e2, Set.mem_iUnion₂.mpr ⟨R, List.mem_cons_of_mem _ hR, heR⟩, heq.trans Sym2.eq_swap⟩
            (Or.inr (Or.inr rfl))
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inr (Or.inr rfl))
            (Or.inr (Or.inr (Or.inr (Or.inl (Sym2.eq_swap.trans h)))))
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inr (Or.inr rfl))
            (Or.inr (Or.inr (Or.inr (Or.inr (Sym2.eq_swap.trans h)))))
    have hdisj_Pt_Pw : Disjoint P_tm.walk.toSubgraph.edgeSet P_wm.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hePtm hePwm
      rw [hPtm_edge] at hePtm; rw [hPwm_edge, hPwG_edge] at hePwm
      rcases hePwm with ⟨e2, he2P, rfl⟩ | rfl
      · have he2_all : Sym2.map Subtype.val e2 ∈ Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2) :=
          ⟨e2, Set.mem_iUnion₂.mpr ⟨P_wM, List.mem_cons_self, he2P⟩, rfl⟩
        rcases hePtm with hePt | (h | h)
        · exact Set.disjoint_left.mp hPt_disj_mid hePt he2_all
        · exact hmid_no_br _ he2_all (Or.inl h)
        · exact hmid_no_br _ he2_all (Or.inr (Or.inl h))
      · rcases hePtm with hePt | (h | h)
        · exact hPtG_no_v w₃ (by rw [Sym2.eq_swap]; exact hePt)
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact huv.ne.symm h2; exact hw3.1 h1
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hw3.1 h1; exact huv.ne.symm h2
    have hdisj_Pt_sub2 : ∀ Q ∈ L_sub2, Disjoint P_tm.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro Q hQ; rw [Set.disjoint_left]; intro e hePtm heQ
      have heS2 : e ∈ edgeUnion L_sub2 := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hun_sub2] at heS2; rw [hPtm_edge] at hePtm
      rcases heS2 with ⟨⟨e2, he2M, rfl⟩, _⟩ | (rfl | rfl)
      · rcases Set.mem_iUnion₂.mp he2M with ⟨R, hR, heR⟩
        have he2_all : Sym2.map Subtype.val e2 ∈ Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2) :=
          ⟨e2, Set.mem_iUnion₂.mpr ⟨R, List.mem_cons_of_mem _ hR, heR⟩, rfl⟩
        rcases hePtm with hePt | (h | h)
        · exact Set.disjoint_left.mp hPt_disj_mid hePt he2_all
        · exact hmid_no_br _ he2_all (Or.inl h)
        · exact hmid_no_br _ he2_all (Or.inr (Or.inl h))
      · rcases hePtm with hePt | (h | h)
        · exact hPtG_no_v w₁ (by rw [Sym2.eq_swap]; exact hePt)
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inl h)
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inr (Or.inl h))
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases hePtm with hePt | (h | h)
        · exact hPtG_no_v w₂ hePt
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inl h)
            (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inr (Or.inl h))
            (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    exact List.Pairwise.cons (fun Q hQ => by
      rcases List.mem_cons.mp hQ with rfl | hQ2; exact hdisj_Pt_Pw; exact hdisj_Pt_sub2 Q hQ2)
      (List.Pairwise.cons hdisj_Pw_sub2 hdisj_sub2)
  have hmid_img_eq : Sym2.map Subtype.val '' P_wM.walk.toSubgraph.edgeSet ∪
      (Sym2.map Subtype.val '' edgeUnion L_mid2 \ {s(w₁, w₂)}) =
      (Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2) \ {s(t₁, t₂), s(w₁, w₂)}) ∪
        {s(t₁, u), s(u, t₂)} :=
    c4_mid_img_eq huv.ne ht1_ne.2 ht2_ne.2 hw1_ne.1 hw2_ne.1
      (by rw [← edgeUnion_cons]; exact hun_mid_all) hPwM_no_e2
  have hcov_L : edgeUnion L = G.edgeSet := by
    ext e; rw [c4_edgeSet_eq huv hdeg_u hdeg_v hNu hNv hnt hnw ht₁₂ hw₁₂ e]
    have hL_un : edgeUnion L =
        P_tG.walk.toSubgraph.edgeSet ∪
          (Sym2.map Subtype.val '' P_wM.walk.toSubgraph.edgeSet ∪
            (Sym2.map Subtype.val '' edgeUnion L_mid2 \ {s(w₁, w₂)})) ∪
          {s(t₃, u), s(u, v), s(w₃, v), s(w₁, v), s(v, w₂)} := by
      have h0 : edgeUnion L = P_tm.walk.toSubgraph.edgeSet ∪ P_wm.walk.toSubgraph.edgeSet ∪ edgeUnion L_sub2 := by
        rw [show edgeUnion L = _ from edgeUnion_cons P_tm (P_wm :: L_sub2), edgeUnion_cons, Set.union_assoc]
      rw [h0, hPtm_edge, hPwm_edge, hPwG_edge, hun_sub2]
      have hrearr : ∀ (A B C : Set (Sym2 V)) (a b c d f : Sym2 V),
          ((A ∪ {a, b}) ∪ (B ∪ {c})) ∪ (C ∪ {d, f}) = A ∪ (B ∪ C) ∪ {a, b, c, d, f} := by
        intro A B C a b c d f; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (((hA | h1 | h2) | (hB | h3)) | (hC | h4 | h5))
          · exact Or.inl (Or.inl hA)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inl (Or.inr (Or.inr hC))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
        · rintro ((hA | hB | hC) | (h1 | h2 | h3 | h4 | h5))
          · exact Or.inl (Or.inl (Or.inl hA))
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inr (Or.inl hC)
          · exact Or.inl (Or.inl (Or.inr (Or.inl h1)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr h2)))
          · exact Or.inl (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inr (Or.inl h4))
          · exact Or.inr (Or.inr (Or.inr h5))
      exact hrearr _ _ _ _ _ _ _ _
    rw [hL_un, hPtG_edge, hmid_img_eq, ← hcl'.1.2, hun_t]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨e', he', rfl⟩ | (⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl))) | (rfl | rfl | rfl | rfl | rfl))
      · left; exact ⟨⟨e', Or.inl he', rfl⟩, fun h => hPt_no_e1 ⟨e', he', h⟩, fun h => hPt_no_e2 ⟨e', he', h⟩⟩
      · push Not at hne; left; exact ⟨⟨e', Or.inr he', rfl⟩, hne.1, hne.2⟩
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; exact Sym2.eq_swap
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
    · rintro (⟨⟨e', heP | heR, rfl⟩, hne1, hne2⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      · left; left; exact ⟨e', heP, rfl⟩
      · left; right; left; exact ⟨⟨e', heR, rfl⟩, by rintro (h | h); exact hne1 h; exact hne2 h⟩
      · left; right; right; left; rfl
      · left; right; right; right; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; exact Sym2.eq_swap
  have hec_L_val : ∀ z : V, endCount L z = endCount [P_tm] z + endCount [P_wm] z + endCount L_sub2 z :=
    fun z => by rw [endCount_cons_add, endCount_cons_add, endCount_singleton_eq, endCount_singleton_eq]; omega
  have hPtG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_tG] z.1 = endCount [P_t] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [Subtype.val_injective.eq_iff]
  have hPwG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_wG] z.1 = endCount [P_w] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPwG_fst, hPwG_snd, hPwM_fst, hPwM_snd]
    simp [Subtype.val_injective.eq_iff]
  have hPtG_u : endCount [P_tG] u = 0 := by rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.1, P_t.snd.2.1]
  have hPtG_v : endCount [P_tG] v = 0 := by rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.2, P_t.snd.2.2]
  have hPwG_u : endCount [P_wG] u = 0 := by rw [endCount_singleton_eq, hPwG_fst, hPwG_snd, hPwM_fst, hPwM_snd]; simp [P_w.fst.2.1, P_w.snd.2.1]
  have hPwG_v : endCount [P_wG] v = 0 := by rw [endCount_singleton_eq, hPwG_fst, hPwG_snd, hPwM_fst, hPwM_snd]; simp [P_w.fst.2.2, P_w.snd.2.2]
  have hu0 : endCount L u = 0 := by
    have h1 := hPtm_ec u; rw [if_neg ht3.1.symm, if_neg huv.ne, hPtG_u] at h1
    have h2 := hPwm_ec u; rw [if_neg hw3.1.symm, if_neg huv.ne, hPwG_u] at h2
    have h3 : endCount L_sub2 u = 0 := (hec_sub2 ⟨u, huv.ne⟩).trans hec_m2u
    rw [hec_L_val u, h3]; omega
  have hv2 : endCount L v = 2 := by
    have h1 := hPtm_ec v; rw [if_neg ht3.2.symm, if_pos rfl, hPtG_v] at h1
    have h2 := hPwm_ec v; rw [if_neg hw3.2.symm, if_pos rfl, hPwG_v] at h2
    have h3 : endCount L_sub2 v = 0 := hec_sub2_v v (fun z => z.2)
    rw [hec_L_val v, h3]; omega
  have hz_eq : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z := by
    intro z
    have h1 := hPtm_ec z.1; rw [if_neg z.2.2] at h1
    have h2 := hPwm_ec z.1; rw [if_neg z.2.2] at h2
    have h3 : endCount L_sub2 z.1 = endCount L_rest2 z := (hec_sub2 (f₁ z)).trans (hec_m2 z)
    have h4 := hec_all z; have h6 := hPtG_ec z; have h7 := hPwG_ec z
    rw [hec_L_val z.1, h3]
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt, if_pos ht3_odd]; rw [if_pos hzt] at h1; rw [if_neg hzw] at h2
      have hzt' : z = ⟨t₃, ht3⟩ := Subtype.ext hzt
      subst hzt'; omega
    · rw [if_neg hzt]
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw, if_pos hw3_odd]; rw [if_neg hzt] at h1; rw [if_pos hzw] at h2
        have hzw' : z = ⟨w₃, hw3⟩ := Subtype.ext hzw
        subst hzw'; omega
      · rw [if_neg hzw]; rw [if_neg hzt] at h1; rw [if_neg hzw] at h2; omega
  exact ⟨L, c4_finish_clean huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ ht3_odd hcl'
    hdisj_L hcov_L hu0 (Or.inr hv2) hz_eq, hu0, hv2, hz_eq⟩

/-- **Double-Merge `C4` Lift (`c4_subdivide_lift_double_merge`)** for Case 3 (`E_full.card = 3`). -/
private lemma c4_subdivide_lift_double_merge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v)
    (ht3_odd : Odd (G.degree t₃)) (hw3_odd : Odd (G.degree w₃))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    (ht3_ec : endCount L' ⟨t₃, ht3⟩ = 2) (hw3_ec : endCount L' ⟨w₃, hw3⟩ = 2)
    (P_t P_w : PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))
    (L_rest : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)))
    (hperm : L'.Perm (P_t :: P_w :: L_rest))
    (hPt_end : P_t.fst = ⟨t₃, ht3⟩ ∨ P_t.snd = ⟨t₃, ht3⟩)
    (hPw_end : P_w.fst = ⟨w₃, hw3⟩ ∨ P_w.snd = ⟨w₃, hw3⟩)
    (hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPw_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet)
    (hPw_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet)
    (hvdisj : ∀ z, z ∈ P_t.walk.support → z ∉ P_w.walk.support) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L u = 0 ∧
      endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
          else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
          else endCount L' z) := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, _, hw1_ne, hw2_ne, _, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have hdisj_all : PairwiseEdgeDisj (P_t :: P_w :: L_rest) := perm_pairwiseEdgeDisj_c hperm hcl'.1.1
  have hPt_disj_rest : ∀ Q ∈ L_rest, Disjoint P_t.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet :=
    fun Q hQ => (List.pairwise_cons.mp hdisj_all).1 Q (List.mem_cons_of_mem _ hQ)
  have hPw_disj_rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_all).2).1
  have hdisj_rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_all).2).2
  have hun_all : edgeUnion L' = P_t.walk.toSubgraph.edgeSet ∪ P_w.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
    rw [perm_edgeUnion_c hperm, edgeUnion_cons, edgeUnion_cons, Set.union_assoc]
  have hec_all : ∀ z, endCount L' z = endCount [P_t] z + endCount [P_w] z + endCount L_rest z := fun z => by
    rw [perm_endCount_c hperm z, endCount_cons_add, endCount_cons_add, endCount_singleton_eq, endCount_singleton_eq]; omega
  have he1_rest : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest := by
    have hm : s(⟨t₁, ht1_ne⟩, ⟨t₂, ht2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inl rfl)
    rw [hun_all] at hm
    rcases hm with (h1 | h2) | hR
    · exact absurd ⟨_, h1, by simp [Sym2.map_mk]⟩ hPt_no_e1
    · exact absurd ⟨_, h2, by simp [Sym2.map_mk]⟩ hPw_no_e1
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  have he2_rest : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest := by
    have hm : s(⟨w₁, hw1_ne⟩, ⟨w₂, hw2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inr rfl)
    rw [hun_all] at hm
    rcases hm with (h1 | h2) | hR
    · exact absurd ⟨_, h1, by simp [Sym2.map_mk]⟩ hPt_no_e2
    · exact absurd ⟨_, h2, by simp [Sym2.map_mk]⟩ hPw_no_e2
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  obtain ⟨L_sub, hdisj_sub, hun_sub, hec_sub, hec_sub_u, hec_sub_v⟩ :=
    double_subdivide_sublist huv hut₁ hut₂ hvw₁ hvw₂ he12 ht₁₂ hw₁₂ hdisj_rest he1_rest he2_rest
  obtain ⟨P_tG, hPtG_fst, hPtG_snd, hPtG_supp, hPtG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := G') Subtype.val Subtype.val_injective P_t (fun x y hxy => by
      rcases P_t.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPt_no_e1
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPt_no_e2)
  obtain ⟨P_wG, hPwG_fst, hPwG_snd, hPwG_supp, hPwG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := G') Subtype.val Subtype.val_injective P_w (fun x y hxy => by
      rcases P_w.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPw_no_e1
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPw_no_e2)
  have hPtG_end : P_tG.fst = t₃ ∨ P_tG.snd = t₃ := by
    rcases hPt_end with h | h; left; rw [hPtG_fst, h]; right; rw [hPtG_snd, h]
  have hPwG_end : P_wG.fst = w₃ ∨ P_wG.snd = w₃ := by
    rcases hPw_end with h | h; left; rw [hPwG_fst, h]; right; rw [hPwG_snd, h]
  have hvdisj_G : ∀ z, z ∈ P_tG.walk.support → z ∉ P_wG.walk.support := fun z h1 h2 => by
    rcases (hPtG_supp z).mp h1 with ⟨w1, hw1, rfl⟩
    rcases (hPwG_supp w1.1).mp h2 with ⟨w2, hw2, hw12⟩
    exact hvdisj w1 hw1 (Subtype.ext hw12.symm ▸ hw2)
  let q : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]; simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, ht3.1, ht3.2, htw, huv.ne,
      hw3.1.symm, hw3.2.symm, not_false_eq_true, and_self]
  have hq_edges : q.toSubgraph.edgeSet = {s(t₃, u), s(u, v), s(v, w₃)} := by
    ext e; simp only [q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨P_mid, hPmid_snd, hPmid_supp, hPmid_edge, hPmid_ec⟩ :=
    extendPieceByWalk P_tG hPtG_end q hq_path (fun z hzP hzq => by
      simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
      rcases hzq with h | h | h | h
      · exact h
      · rw [h] at hzP; rcases (hPtG_supp u).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.1
      · rw [h] at hzP; rcases (hPtG_supp v).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.2
      · rw [h] at hzP; exact absurd (by rcases hPwG_end with h1 | h2; exact h1 ▸ P_wG.walk.start_mem_support; exact h2 ▸ P_wG.walk.end_mem_support)
          (hvdisj_G w₃ hzP))
  rw [hq_edges] at hPmid_edge
  -- Extend `P_mid` by `P_wG` oriented from `w₃`:
  have hPtw_ex : ∃ P_tw : PathPiece G,
      P_tw.walk.toSubgraph.edgeSet = P_mid.walk.toSubgraph.edgeSet ∪ P_wG.walk.toSubgraph.edgeSet ∧
      (∀ z : V, endCount [P_tw] z + (if z = t₃ then 1 else 0) + (if z = w₃ then 1 else 0) =
        endCount [P_tG] z + endCount [P_wG] z) := by
    have step : ∀ {b_w : V} (qw : G.Walk w₃ b_w), qw.IsPath →
        qw.toSubgraph.edgeSet = P_wG.walk.toSubgraph.edgeSet →
        (∀ z, z ∈ qw.support ↔ z ∈ P_wG.walk.support) →
        (∀ z, (if z = b_w then 1 else 0) + (if z = w₃ then 1 else 0) = endCount [P_wG] z) →
        ∃ P_tw : PathPiece G,
          P_tw.walk.toSubgraph.edgeSet = P_mid.walk.toSubgraph.edgeSet ∪ P_wG.walk.toSubgraph.edgeSet ∧
          (∀ z : V, endCount [P_tw] z + (if z = t₃ then 1 else 0) + (if z = w₃ then 1 else 0) =
            endCount [P_tG] z + endCount [P_wG] z) := by
      intro b_w qw hqw_p hqw_e hqw_s hqw_ec
      obtain ⟨P_tw, _, _, hPtw_e, hPtw_ec⟩ :=
        extendPieceByWalk P_mid (Or.inr hPmid_snd) qw hqw_p (fun z hzM hzq => by
          have hzPw := (hqw_s z).mp hzq
          rcases (hPmid_supp z).mp hzM with hzPt | hzq1
          · exact absurd hzPw (hvdisj_G z hzPt)
          · simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq1
            rcases hzq1 with h | h | h | h
            · rw [h] at hzPw; exact absurd hzPw (hvdisj_G t₃ (by rcases hPtG_end with h1 | h2; exact h1 ▸ P_tG.walk.start_mem_support; exact h2 ▸ P_tG.walk.end_mem_support))
            · rw [h] at hzPw; rcases (hPwG_supp u).mp hzPw with ⟨w, _, hw⟩; exact absurd hw w.2.1
            · rw [h] at hzPw; rcases (hPwG_supp v).mp hzPw with ⟨w, _, hw⟩; exact absurd hw w.2.2
            · exact h)
      rw [hqw_e] at hPtw_e
      refine ⟨P_tw, hPtw_e, fun z => ?_⟩
      have h1 := hPmid_ec z; have h2 := hPtw_ec z; have h3 := hqw_ec z; omega
    by_cases h1 : P_wG.fst = w₃
    · subst h1
      refine step P_wG.walk P_wG.isPath rfl (fun _ => Iff.rfl) (fun z => ?_)
      rw [endCount_singleton_eq]
      have hA : (if z = P_wG.snd then (1 : ℕ) else 0) = if P_wG.snd = z then 1 else 0 := by
        by_cases h : z = P_wG.snd; simp [h]; simp [h, Ne.symm h]
      have hB : (if z = P_wG.fst then (1 : ℕ) else 0) = if P_wG.fst = z then 1 else 0 := by
        by_cases h : z = P_wG.fst; simp [h]; simp [h, Ne.symm h]
      omega
    · have h2 : P_wG.snd = w₃ := hPwG_end.resolve_left h1
      subst h2
      refine step P_wG.walk.reverse P_wG.isPath.reverse
        (by ext e; simp)
        (fun z => by simp [Walk.support_reverse]) (fun z => ?_)
      rw [endCount_singleton_eq]
      have hA : (if z = P_wG.fst then (1 : ℕ) else 0) = if P_wG.fst = z then 1 else 0 := by
        by_cases h : z = P_wG.fst; simp [h]; simp [h, Ne.symm h]
      have hB : (if z = P_wG.snd then (1 : ℕ) else 0) = if P_wG.snd = z then 1 else 0 := by
        by_cases h : z = P_wG.snd; simp [h]; simp [h, Ne.symm h]
      omega
  obtain ⟨P_tw, hPtw_edge, hPtw_ec_comb⟩ := hPtw_ex
  rw [hPmid_edge] at hPtw_edge
  let L : List (PathPiece G) := P_tw :: L_sub
  have hdisj_L : PairwiseEdgeDisj L := by
    refine List.Pairwise.cons (fun Q hQ => ?_) hdisj_sub
    rw [Set.disjoint_left]; intro e hePtw heQ
    have heS : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hun_sub] at heS; rw [hPtw_edge] at hePtw
    rcases hePtw with (hePt | heq) | hePw
    · rcases heS with ⟨⟨e2, he2R, he2q⟩, _⟩ | (rfl | rfl | rfl | rfl)
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, he1P, he1q⟩
        have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPt_disj_rest R hR) he1P (this ▸ heR)
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
    · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (edgeUnion L_rest) heq (heS.imp (fun h => h.1) id)
    · rcases heS with ⟨⟨e2, he2R, he2q⟩, _⟩ | (rfl | rfl | rfl | rfl)
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, he1P, he1q⟩
        have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPw_disj_rest R hR) he1P (this ▸ heR)
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
  have hcov_L : edgeUnion L = G.edgeSet := by
    ext e; rw [c4_edgeSet_eq huv hdeg_u hdeg_v hNu hNv hnt hnw ht₁₂ hw₁₂ e]
    have hL_un : edgeUnion L = P_tw.walk.toSubgraph.edgeSet ∪ edgeUnion L_sub := by ext x; simp [L, edgeUnion]
    rw [hL_un, hPtw_edge, hPtG_edge, hPwG_edge, hun_sub, ← hcl'.1.2, hun_all]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((⟨e', he', rfl⟩ | (rfl | rfl | rfl)) | ⟨e', he', rfl⟩) | (⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl | rfl | rfl)))
      · left; exact ⟨⟨e', Or.inl (Or.inl he'), rfl⟩, fun h => hPt_no_e1 ⟨e', he', h⟩, fun h => hPt_no_e2 ⟨e', he', h⟩⟩
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; rfl
      · left; exact ⟨⟨e', Or.inl (Or.inr he'), rfl⟩, fun h => hPw_no_e1 ⟨e', he', h⟩, fun h => hPw_no_e2 ⟨e', he', h⟩⟩
      · push Not at hne; left; exact ⟨⟨e', Or.inr he', rfl⟩, hne.1, hne.2⟩
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
    · rintro (⟨⟨e', (he1 | he2) | heR, rfl⟩, hne1, hne2⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      · left; left; left; exact ⟨e', he1, rfl⟩
      · left; right; exact ⟨e', he2, rfl⟩
      · right; left; exact ⟨⟨e', heR, rfl⟩, by rintro (h | h); exact hne1 h; exact hne2 h⟩
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; rfl
      · left; left; right; left; rfl
      · left; left; right; right; left; rfl
      · left; left; right; right; right; rfl
  have hec_L_val : ∀ z : V, endCount L z = endCount [P_tw] z + endCount L_sub z := fun z => by
    rw [endCount_cons_add, endCount_singleton_eq]
  have hPtG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_tG] z.1 = endCount [P_t] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [Subtype.val_injective.eq_iff]
  have hPwG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_wG] z.1 = endCount [P_w] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPwG_fst, hPwG_snd]; simp [Subtype.val_injective.eq_iff]
  have hPtG_u : endCount [P_tG] u = 0 := by rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.1, P_t.snd.2.1]
  have hPtG_v : endCount [P_tG] v = 0 := by rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.2, P_t.snd.2.2]
  have hPwG_u : endCount [P_wG] u = 0 := by rw [endCount_singleton_eq, hPwG_fst, hPwG_snd]; simp [P_w.fst.2.1, P_w.snd.2.1]
  have hPwG_v : endCount [P_wG] v = 0 := by rw [endCount_singleton_eq, hPwG_fst, hPwG_snd]; simp [P_w.fst.2.2, P_w.snd.2.2]
  have hu0 : endCount L u = 0 := by
    have h1 := hPtw_ec_comb u; rw [if_neg ht3.1.symm, if_neg hw3.1.symm, hPtG_u, hPwG_u] at h1
    rw [hec_L_val u, hec_sub_u]; omega
  have hv0 : endCount L v = 0 := by
    have h1 := hPtw_ec_comb v; rw [if_neg ht3.2.symm, if_neg hw3.2.symm, hPtG_v, hPwG_v] at h1
    rw [hec_L_val v, hec_sub_v]; omega
  have hz_eq : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z := by
    intro z
    have h1 := hPtw_ec_comb z.1; have h2 := hec_all z; have h3 := hec_sub z
    have h4 := hPtG_ec z; have h5 := hPwG_ec z
    rw [hec_L_val z.1, h3]
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt, if_pos ht3_odd]; rw [if_pos hzt, if_neg hzw] at h1
      have hzt' : z = ⟨t₃, ht3⟩ := Subtype.ext hzt
      subst hzt'; omega
    · rw [if_neg hzt]
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw, if_pos hw3_odd]; rw [if_neg hzt, if_pos hzw] at h1
        have hzw' : z = ⟨w₃, hw3⟩ := Subtype.ext hzw
        subst hzw'; omega
      · rw [if_neg hzw]; rw [if_neg hzt, if_neg hzw] at h1; omega
  exact ⟨L, c4_finish_clean huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ ht3_odd hcl'
    hdisj_L hcov_L hu0 (Or.inl hv0) hz_eq, hu0, hv0, hz_eq⟩

end Erdos583.C5R2H1Bridge
