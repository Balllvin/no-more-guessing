import C5ForestCleanPair

/-!
# Erdős Problem 583 — Bonamy–Perrett (2019) `Δ ≤ 5` Local Reduction Engine (`C3BPReductions`)

Formalizes the complete local reduction engine and structural dichotomy of **Bonamy & Perrett
(2019)** (*Gallai's path decomposition conjecture for graphs of small maximum degree*, Discrete
Math. 2019) on top of `C5ForestCleanPair` (`hasCleanPair_of_evenForest`, `pTree_of_evenForest`),
closing all of `H1` (`Δ(G) ≤ 5`):

1. **Generic Single-Edge & Double-Edge Subdivision Engine** (`single_subdivide_pathList`,
   `double_subdivide_pathList`): subdivides one or two distinct edges by inserting fresh vertices
   `u, v ∉ V(G')` (uniformly handling both same-path and distinct-path occurrences), preserving
   `PairwiseEdgeDisj`, `L.length`, and exact `endCount` at every vertex.
2. **`C2` — Even-Degree Cut-Edge (Bridge) Lift** (`bp_C2_bridge_lift`,
   `hasCleanPair_bp_C2_bridge_lift`): merges path decompositions across any cut-edge `u - v` with
   `Even (G.degree u)` and `Even (G.degree v)` into `|L₁| + |L₂| - 1` simple paths with exact
   `endCount` tracking and an unconditional `HasCleanPair` lift.
3. **`C3` — Adjacent Degree-4 Edge with Two Common Neighbors** (`bpC3Graph_degree_le`,
   `bp_C3_deg4_edge_two_common_lift`): reduces `n → n - 2` (preserving `Δ(G') ≤ Δ(G)`) and lifts
   any decomposition of `G'` to `G` in `|L'| + 1` paths with explicit new path `Q` and exact
   `endCount` accounting across all 4 edge-presence cases.
4. **`C4` — Adjacent Degree-4 Edge with Non-Adjacent Neighbor Pairs** (`bpC4Graph_degree_eq`,
   `bp_C4_deg4_edge_nonadj_lift`): reduces `n → n - 2` (exact degree formulas, `Δ(G') ≤ Δ(G)`) and
   lifts any decomposition of `G'` to `G` in `|L'| + 1` paths with explicit `Q = (t₃ → u → v → w₃)`
   and exact `endCount` accounting.
5. **Bonamy–Perrett Lemma 3.2 Structural Dichotomy** (`bp_lemma_3_2_dichotomy`): every connected
   finite simple graph `G` with `Δ(G) ≤ 5` satisfies at least one of
   `IsEvenForest G`, `IsK3 G`, `HasC1 G`, `HasC3 G`, `HasC4 G`, `HasC5 G`.
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5PyberClean
open Erdos583.C5ForestCleanPair

namespace Erdos583.C3BPReductions

/- ### Section 0: Small Walk & List Helpers -/

private lemma endCount_cons_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst then 1 else 0) + (if v = P.snd then 1 else 0) + endCount L v := by
  rw [endCount_cons]
  have hne := P.ne_ends
  by_cases h1 : v = P.fst <;> by_cases h2 : v = P.snd
  · exact absurd (h1.symm.trans h2) hne
  · simp [h1, hne]
  · simp [h2, hne.symm]
  · simp [h1, h2]

private lemma endCount_map_of_endpoints {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (f : V' → V) (hf : Function.Injective f)
    (g : PathPiece G' → PathPiece G)
    (hg : ∀ P : PathPiece G', (g P).fst = f P.fst ∧ (g P).snd = f P.snd)
    (L : List (PathPiece G')) (z : V') :
    endCount (L.map g) (f z) = endCount L z := by
  induction L with
  | nil => simp
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons, endCount_cons, (hg P).1, (hg P).2, ih]
    simp [hf.eq_iff]

private lemma endCount_map_zero_of_not_range {V V' : Type*} [DecidableEq V]
    {G : SimpleGraph V} {G' : SimpleGraph V'} (f : V' → V)
    (g : PathPiece G' → PathPiece G)
    (hg : ∀ P : PathPiece G', (g P).fst = f P.fst ∧ (g P).snd = f P.snd)
    (L : List (PathPiece G')) (v : V) (hv : ∀ z : V', f z ≠ v) :
    endCount (L.map g) v = 0 := by
  induction L with
  | nil => simp
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons, (hg P).1, (hg P).2, ih]
    simp [(hv P.fst).symm, (hv P.snd).symm]

private lemma edgeSet_cons_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).toSubgraph.edgeSet = insert s(u, v) p.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]

private lemma edgeSet_append_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).toSubgraph.edgeSet = p.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]

private lemma edgeSet_nil_eq {V : Type*} {G : SimpleGraph V} {u : V} :
    (Walk.nil : G.Walk u u).toSubgraph.edgeSet = ∅ := by
  ext e; simp

private lemma edgeSet_reverse_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.reverse.toSubgraph.edgeSet = p.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]

private lemma isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z, z ∈ p.support → z ∈ q.support.tail → False) :
    (p.append q).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩

private lemma pair_eq_iff {V : Type*} {a b x y : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

private lemma card_four_finset_distinct {V : Type*} [DecidableEq V] {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hab; subst hab
    have hle : ({a, a, c, d} : Finset V).card ≤ 3 := by
      have : ({a, a, c, d} : Finset V) = {a, c, d} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le c ({d} : Finset V); simp at this; omega)
    omega
  · intro hac; subst hac
    have hle : ({a, b, a, d} : Finset V).card ≤ 3 := by
      have : ({a, b, a, d} : Finset V) = {a, b, d} := by ext x; simp; tauto
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({d} : Finset V); simp at this; omega)
    omega
  · intro had; subst had
    have hle : ({a, b, c, a} : Finset V).card ≤ 3 := by
      have : ({a, b, c, a} : Finset V) = {a, b, c} := by ext x; simp; tauto
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega
  · intro hbc; subst hbc
    have hle : ({a, b, b, d} : Finset V).card ≤ 3 := by
      have : ({a, b, b, d} : Finset V) = {a, b, d} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({d} : Finset V); simp at this; omega)
    omega
  · intro hbd; subst hbd
    have hle : ({a, b, c, b} : Finset V).card ≤ 3 := by
      have : ({a, b, c, b} : Finset V) = {a, b, c} := by ext x; simp; tauto
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega
  · intro hcd; subst hcd
    have hle : ({a, b, c, c} : Finset V).card ≤ 3 := by
      have : ({a, b, c, c} : Finset V) = {a, b, c} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega

private lemma card_three_finset_decomp {V : Type*} [DecidableEq V] {s : Finset V}
    (hs : s.card = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : (s.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have h2 : ((s.erase a).erase b).card = 1 := by rw [Finset.card_erase_of_mem hb, h1]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h2
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbs : b ∈ s := (Finset.mem_erase.mp hb).2
  have hc_mem : c ∈ (s.erase a).erase b := hc ▸ Finset.mem_singleton_self c
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
  have hcs : c ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2
  refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have hxc : x ∈ (s.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hc, Finset.mem_singleton] at hxc
        exact Or.inr (Or.inr hxc)
  · rintro (rfl | rfl | rfl) <;> assumption

private lemma card_two_finset_decomp {V : Type*} [DecidableEq V] {s : Finset V}
    (hs : s.card = 2) :
    ∃ a b : V, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : (s.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
  have hb_mem : b ∈ s.erase a := hb ▸ Finset.mem_singleton_self b
  have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
  have hbs : b ∈ s := (Finset.mem_erase.mp hb_mem).2
  refine ⟨a, b, hba.symm, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · have hxb : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [hb, Finset.mem_singleton] at hxb
      exact Or.inr hxb
  · rintro (rfl | rfl) <;> assumption

/- ### Section 1: Generic Single-Edge & Double-Edge Subdivision Engine -/

/-- Subdivide every step of a walk `p : G'.Walk x y` whose lifted edge equals `s(a, b)` into the
2-edge detour through a fresh vertex `u ∉ range f`. -/
private noncomputable def subdivideWalk {V V' : Type*} [DecidableEq V]
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (u a b : V)
    (hua : G.Adj u a) (hub : G.Adj u b)
    (hlift : ∀ x y : V', G'.Adj x y → s(f x, f y) ≠ s(a, b) → G.Adj (f x) (f y)) :
    ∀ {x y : V'}, G'.Walk x y → G.Walk (f x) (f y)
  | _, _, Walk.nil => Walk.nil
  | x, _, Walk.cons h rest =>
    if heq : s(f x, f _) = s(a, b) then
      if hxa : f x = a then
        have h1 : G.Adj (f x) u := hxa ▸ hua.symm
        have hyb : f _ = b := by
          rcases pair_eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1', h2'⟩
          · exact h2
          · rw [hxa] at h1'; exact h2'.trans h1'
        have h2 : G.Adj u (f _) := hyb ▸ hub
        Walk.cons h1 (Walk.cons h2 (subdivideWalk f u a b hua hub hlift rest))
      else
        have hxb : f x = b := by
          rcases pair_eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
          · exact absurd h1' hxa
          · exact h1'
        have hya : f _ = a := by
          rcases pair_eq_iff.mp heq with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact absurd h1' hxa
          · exact h2'
        have h1 : G.Adj (f x) u := hxb ▸ hub.symm
        have h2 : G.Adj u (f _) := hya ▸ hua
        Walk.cons h1 (Walk.cons h2 (subdivideWalk f u a b hua hub hlift rest))
    else
      Walk.cons (hlift _ _ h heq) (subdivideWalk f u a b hua hub hlift rest)

/-- Support membership of `subdivideWalk`: every vertex is either `f z` for `z ∈ p.support`, or
`u` (and `u` appears iff `s(a, b)` appears in `p.edges.map (Sym2.map f)`). -/
private lemma mem_support_subdivideWalk {V V' : Type*} [DecidableEq V]
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (u a b : V)
    (hua : G.Adj u a) (hub : G.Adj u b)
    (hlift : ∀ x y : V', G'.Adj x y → s(f x, f y) ≠ s(a, b) → G.Adj (f x) (f y))
    {x y : V'} (p : G'.Walk x y) (z : V) :
    z ∈ (subdivideWalk f u a b hua hub hlift p).support ↔
      (∃ w ∈ p.support, f w = z) ∨ (z = u ∧ s(a, b) ∈ p.edges.map (Sym2.map f)) := by
  induction p with
  | nil =>
    simp [subdivideWalk, eq_comm]
  | @cons x₁ y₁ z₁ h rest ih =>
    unfold subdivideWalk
    split_ifs with heq hxa
    · simp only [Walk.support_cons, List.mem_cons, Walk.edges_cons, List.map_cons, Sym2.map_mk]
      rw [ih]
      constructor
      · rintro (rfl | rfl | ⟨w, hw, rfl⟩ | ⟨rfl, hm⟩)
        · exact Or.inl ⟨x₁, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨rfl, Or.inl heq.symm⟩
        · exact Or.inl ⟨w, Or.inr hw, rfl⟩
        · exact Or.inr ⟨rfl, Or.inr hm⟩
      · rintro (⟨w, rfl | hw, rfl⟩ | ⟨rfl, h1 | h2⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨w, hw, rfl⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · simp only [Walk.support_cons, List.mem_cons, Walk.edges_cons, List.map_cons, Sym2.map_mk]
      rw [ih]
      constructor
      · rintro (rfl | rfl | ⟨w, hw, rfl⟩ | ⟨rfl, hm⟩)
        · exact Or.inl ⟨x₁, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨rfl, Or.inl heq.symm⟩
        · exact Or.inl ⟨w, Or.inr hw, rfl⟩
        · exact Or.inr ⟨rfl, Or.inr hm⟩
      · rintro (⟨w, rfl | hw, rfl⟩ | ⟨rfl, h1 | h2⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨w, hw, rfl⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · simp only [Walk.support_cons, List.mem_cons, Walk.edges_cons, List.map_cons, Sym2.map_mk]
      rw [ih]
      constructor
      · rintro (rfl | ⟨w, hw, rfl⟩ | ⟨rfl, hm⟩)
        · exact Or.inl ⟨x₁, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨w, Or.inr hw, rfl⟩
        · exact Or.inr ⟨rfl, Or.inr hm⟩
      · rintro (⟨w, rfl | hw, rfl⟩ | ⟨rfl, h1 | h2⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
        · exact absurd h1.symm heq
        · exact Or.inr (Or.inr ⟨rfl, h2⟩)

/-- `subdivideWalk` preserves `IsPath` whenever `f` is injective and `u ∉ range f`. -/
private lemma isPath_subdivideWalk {V V' : Type*} [DecidableEq V]
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f) (u a b : V)
    (hu_not : ∀ w : V', f w ≠ u)
    (hua : G.Adj u a) (hub : G.Adj u b)
    (hlift : ∀ x y : V', G'.Adj x y → s(f x, f y) ≠ s(a, b) → G.Adj (f x) (f y))
    {x y : V'} {p : G'.Walk x y} (hp : p.IsPath) :
    (subdivideWalk f u a b hua hub hlift p).IsPath := by
  induction p with
  | nil =>
    simp [subdivideWalk]
  | @cons x₁ y₁ z₁ h rest ih =>
    have hrest_path : rest.IsPath := hp.of_cons
    have hih := ih hrest_path
    have hx₁_not_rest : x₁ ∉ rest.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hfx₁_not : f x₁ ∉ (subdivideWalk f u a b hua hub hlift rest).support := by
      rw [mem_support_subdivideWalk]
      rintro (⟨w, hw, hfw⟩ | ⟨hfu, _⟩)
      · exact hx₁_not_rest (hf hfw ▸ hw)
      · exact hu_not x₁ hfu
    unfold subdivideWalk
    split_ifs with heq hxa
    · have hab_not_rest : s(a, b) ∉ rest.edges.map (Sym2.map f) := by
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨e, he_rest, he_eq⟩ := hm
        have hnd_e := hp.isTrail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd_e
        have he_eq' : e = s(x₁, y₁) := by
          apply Sym2.map.injective hf
          rw [he_eq, Sym2.map_mk, heq]
        exact hnd_e.1 (he_eq' ▸ he_rest)
      have hu_not_rest : u ∉ (subdivideWalk f u a b hua hub hlift rest).support := by
        rw [mem_support_subdivideWalk]
        rintro (⟨w, _, hfw⟩ | ⟨_, hm⟩)
        · exact hu_not w hfw
        · exact hab_not_rest hm
      refine Walk.IsPath.cons (Walk.IsPath.cons hih hu_not_rest) ?_
      rw [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hu_not x₁, hfx₁_not⟩
    · have hab_not_rest : s(a, b) ∉ rest.edges.map (Sym2.map f) := by
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨e, he_rest, he_eq⟩ := hm
        have hnd_e := hp.isTrail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd_e
        have he_eq' : e = s(x₁, y₁) := by
          apply Sym2.map.injective hf
          rw [he_eq, Sym2.map_mk, heq]
        exact hnd_e.1 (he_eq' ▸ he_rest)
      have hu_not_rest : u ∉ (subdivideWalk f u a b hua hub hlift rest).support := by
        rw [mem_support_subdivideWalk]
        rintro (⟨w, _, hfw⟩ | ⟨_, hm⟩)
        · exact hu_not w hfw
        · exact hab_not_rest hm
      refine Walk.IsPath.cons (Walk.IsPath.cons hih hu_not_rest) ?_
      rw [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hu_not x₁, hfx₁_not⟩
    · exact Walk.IsPath.cons hih hfx₁_not

/-- Exact edge set of `subdivideWalk` on any walk `p`. -/
private lemma edgeSet_subdivideWalk {V V' : Type*} [DecidableEq V]
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (u a b : V)
    (hua : G.Adj u a) (hub : G.Adj u b)
    (hlift : ∀ x y : V', G'.Adj x y → s(f x, f y) ≠ s(a, b) → G.Adj (f x) (f y))
    {x y : V'} (p : G'.Walk x y) :
    (subdivideWalk f u a b hua hub hlift p).toSubgraph.edgeSet =
      if s(a, b) ∈ p.edges.map (Sym2.map f) then
        (Sym2.map f '' p.toSubgraph.edgeSet \ {s(a, b)}) ∪ {s(a, u), s(u, b)}
      else
        Sym2.map f '' p.toSubgraph.edgeSet := by
  induction p with
  | nil =>
    simp [subdivideWalk]
  | @cons x₁ y₁ z₁ h rest ih =>
    have himg_cons : Sym2.map f '' (Walk.cons h rest).toSubgraph.edgeSet =
        insert s(f x₁, f y₁) (Sym2.map f '' rest.toSubgraph.edgeSet) := by
      rw [edgeSet_cons_eq, Set.image_insert_eq, Sym2.map_mk]
    unfold subdivideWalk
    by_cases heq : s(f x₁, f y₁) = s(a, b)
    · rw [dif_pos heq]
      by_cases hxa : f x₁ = a
      · rw [dif_pos hxa]
        have hyb : f y₁ = b := by
          rcases pair_eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1', h2'⟩
          · exact h2
          · rw [hxa] at h1'; exact h2'.trans h1'
        have hmem : s(a, b) ∈ (Walk.cons h rest).edges.map (Sym2.map f) := by
          simp [heq]
        rw [if_pos hmem, edgeSet_cons_eq, edgeSet_cons_eq, ih, himg_cons, heq]
        by_cases hr : s(a, b) ∈ rest.edges.map (Sym2.map f)
        · rw [if_pos hr]
          ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          rw [hxa, hyb]; tauto
        · rw [if_neg hr]
          have hnot_img : s(a, b) ∉ Sym2.map f '' rest.toSubgraph.edgeSet := by
            rintro ⟨e', he', heq'⟩
            exact hr (List.mem_map.mpr ⟨e', (Walk.mem_edges_toSubgraph rest).mp he', heq'⟩)
          ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          rw [hxa, hyb]
          constructor
          · rintro (rfl | rfl | hm)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl ⟨Or.inr hm, fun h' => hnot_img (h' ▸ hm)⟩
          · rintro ((⟨rfl | hm, hne⟩) | rfl | rfl)
            · exact absurd rfl hne
            · exact Or.inr (Or.inr hm)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
      · rw [dif_neg hxa]
        have hxb : f x₁ = b := by
          rcases pair_eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
          · exact absurd h1' hxa
          · exact h1'
        have hya : f y₁ = a := by
          rcases pair_eq_iff.mp heq with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact absurd h1' hxa
          · exact h2'
        have hmem : s(a, b) ∈ (Walk.cons h rest).edges.map (Sym2.map f) := by
          simp [heq]
        rw [if_pos hmem, edgeSet_cons_eq, edgeSet_cons_eq, ih, himg_cons, heq]
        by_cases hr : s(a, b) ∈ rest.edges.map (Sym2.map f)
        · rw [if_pos hr]
          ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          rw [hxb, hya, Sym2.eq_swap (a := b) (b := u), Sym2.eq_swap (a := u) (b := a)]; tauto
        · rw [if_neg hr]
          have hnot_img : s(a, b) ∉ Sym2.map f '' rest.toSubgraph.edgeSet := by
            rintro ⟨e', he', heq'⟩
            exact hr (List.mem_map.mpr ⟨e', (Walk.mem_edges_toSubgraph rest).mp he', heq'⟩)
          ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          rw [hxb, hya, Sym2.eq_swap (a := b) (b := u), Sym2.eq_swap (a := u) (b := a)]
          constructor
          · rintro (rfl | rfl | hm)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl ⟨Or.inr hm, fun h' => hnot_img (h' ▸ hm)⟩
          · rintro ((⟨rfl | hm, hne⟩) | rfl | rfl)
            · exact absurd rfl hne
            · exact Or.inr (Or.inr hm)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
    · rw [dif_neg heq]
      have hmem_iff : s(a, b) ∈ (Walk.cons h rest).edges.map (Sym2.map f) ↔
          s(a, b) ∈ rest.edges.map (Sym2.map f) := by
        simp only [Walk.edges_cons, List.map_cons, Sym2.map_mk, List.mem_cons]
        exact ⟨fun h1 => h1.resolve_left (Ne.symm heq), Or.inr⟩
      rw [edgeSet_cons_eq, ih, himg_cons]
      by_cases hr : s(a, b) ∈ rest.edges.map (Sym2.map f)
      · rw [if_pos (hmem_iff.mpr hr), if_pos hr]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hm, hne⟩ | h2)
          · exact Or.inl ⟨Or.inl rfl, heq⟩
          · exact Or.inl ⟨Or.inr hm, hne⟩
          · exact Or.inr h2
        · rintro (⟨rfl | hm, hne⟩ | h2)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hm, hne⟩)
          · exact Or.inr (Or.inr h2)
      · rw [if_neg (mt hmem_iff.mp hr), if_neg hr]

/-- Lift a single `PathPiece G'` through `subdivideWalk` preserving endpoints `f P.fst, f P.snd`. -/
private noncomputable def subdividePathPiece {V V' : Type*} [DecidableEq V]
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f) (u a b : V)
    (hu_not : ∀ w : V', f w ≠ u)
    (hua : G.Adj u a) (hub : G.Adj u b)
    (hlift : ∀ x y : V', G'.Adj x y → s(f x, f y) ≠ s(a, b) → G.Adj (f x) (f y))
    (P : PathPiece G') : PathPiece G :=
  ⟨f P.fst, f P.snd,
    subdivideWalk f u a b hua hub hlift P.walk,
    isPath_subdivideWalk f hf u a b hu_not hua hub hlift P.isPath,
    fun h => P.ne_ends (hf h)⟩

/-- **Single-Edge Subdivision on a Path-List Decomposition:**
Given an injective vertex embedding `f : V' → V` omitting a fresh vertex `u ∉ range f`, and a
target edge `s(a, b)` present in `edgeUnion L'`, subdividing `s(a, b) ↦ (a → u → b)` maps any
edge-disjoint path list `L'` in `G'` to an edge-disjoint path list `L` in `G` of the exact same
length, exact same `endCount` at every `f z`, `endCount L u = 0`, and updated edge union
`(Sym2.map f '' edgeUnion L' \ {s(a, b)}) ∪ {s(a, u), s(u, b)}`. -/
theorem single_subdivide_pathList {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f) (u a b : V)
    (hu_not : ∀ w : V', f w ≠ u)
    (hua : G.Adj u a) (hub : G.Adj u b)
    (hlift : ∀ x y : V', G'.Adj x y → s(f x, f y) ≠ s(a, b) → G.Adj (f x) (f y))
    {L' : List (PathPiece G')} (hdisj' : PairwiseEdgeDisj L')
    (hab_mem : s(a, b) ∈ Sym2.map f '' edgeUnion L') :
    ∃ L : List (PathPiece G),
      L.length = L'.length ∧
      PairwiseEdgeDisj L ∧
      edgeUnion L = (Sym2.map f '' edgeUnion L' \ {s(a, b)}) ∪ {s(a, u), s(u, b)} ∧
      (∀ z : V', endCount L (f z) = endCount L' z) ∧
      (∀ v : V, (∀ z : V', f z ≠ v) → endCount L v = 0) := by
  let g : PathPiece G' → PathPiece G := subdividePathPiece f hf u a b hu_not hua hub hlift
  let L : List (PathPiece G) := L'.map g
  have hu_not_img : ∀ (S : Set (Sym2 V')) (w : V), s(u, w) ∉ Sym2.map f '' S := by
    rintro S w ⟨e, _, he⟩
    have hu_in : u ∈ s(u, w) := by simp
    rw [← he, Sym2.mem_map] at hu_in
    rcases hu_in with ⟨x, _, hfx⟩
    exact hu_not x hfx
  have hg_edge : ∀ P : PathPiece G', (g P).walk.toSubgraph.edgeSet =
      if s(a, b) ∈ P.walk.edges.map (Sym2.map f) then
        (Sym2.map f '' P.walk.toSubgraph.edgeSet \ {s(a, b)}) ∪ {s(a, u), s(u, b)}
      else
        Sym2.map f '' P.walk.toSubgraph.edgeSet :=
    fun P => edgeSet_subdivideWalk f u a b hua hub hlift P.walk
  have hmem_iff : ∀ P : PathPiece G',
      s(a, b) ∈ P.walk.edges.map (Sym2.map f) ↔ s(a, b) ∈ Sym2.map f '' P.walk.toSubgraph.edgeSet := by
    intro P
    simp only [List.mem_map, Set.mem_image, Walk.mem_edges_toSubgraph]
  have hdisj : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hdisj'.imp_of_mem ?_
    intro P Q _ _ hPQ
    rw [hg_edge P, hg_edge Q, Set.disjoint_left]
    intro e heP heQ
    have hPQ_img : Disjoint (Sym2.map f '' P.walk.toSubgraph.edgeSet)
        (Sym2.map f '' Q.walk.toSubgraph.edgeSet) :=
      Set.disjoint_image_of_injective (Sym2.map.injective hf) hPQ
    have hab_not_both : ¬ (s(a, b) ∈ P.walk.edges.map (Sym2.map f) ∧
        s(a, b) ∈ Q.walk.edges.map (Sym2.map f)) := by
      rintro ⟨h1, h2⟩
      exact Set.disjoint_left.mp hPQ_img ((hmem_iff P).mp h1) ((hmem_iff Q).mp h2)
    by_cases hP : s(a, b) ∈ P.walk.edges.map (Sym2.map f)
    · have hQ : s(a, b) ∉ Q.walk.edges.map (Sym2.map f) := fun h => hab_not_both ⟨hP, h⟩
      rw [if_pos hP] at heP; rw [if_neg hQ] at heQ
      rcases heP with ⟨heP1, _⟩ | (rfl | rfl)
      · exact Set.disjoint_left.mp hPQ_img heP1 heQ
      · exact hu_not_img _ a (Sym2.eq_swap ▸ heQ)
      · exact hu_not_img _ b heQ
    · rw [if_neg hP] at heP
      by_cases hQ : s(a, b) ∈ Q.walk.edges.map (Sym2.map f)
      · rw [if_pos hQ] at heQ
        rcases heQ with ⟨heQ1, _⟩ | (rfl | rfl)
        · exact Set.disjoint_left.mp hPQ_img heP heQ1
        · exact hu_not_img _ a (Sym2.eq_swap ▸ heP)
        · exact hu_not_img _ b heP
      · rw [if_neg hQ] at heQ
        exact Set.disjoint_left.mp hPQ_img heP heQ
  have hunion : edgeUnion L = (Sym2.map f '' edgeUnion L' \ {s(a, b)}) ∪ {s(a, u), s(u, b)} := by
    ext e
    simp only [edgeUnion, L, Set.mem_iUnion, List.mem_map, Set.mem_union, Set.mem_sdiff,
      Set.mem_image, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨_, ⟨P, hPL', rfl⟩, heP⟩
      rw [hg_edge P] at heP
      by_cases hP : s(a, b) ∈ P.walk.edges.map (Sym2.map f)
      · rw [if_pos hP] at heP
        rcases heP with ⟨⟨e', he', rfl⟩, hne⟩ | hnew
        · exact Or.inl ⟨⟨e', ⟨P, hPL', he'⟩, rfl⟩, hne⟩
        · exact Or.inr hnew
      · rw [if_neg hP] at heP
        rcases heP with ⟨e', he', rfl⟩
        refine Or.inl ⟨⟨e', ⟨P, hPL', he'⟩, rfl⟩, ?_⟩
        intro heq
        exact hP ((hmem_iff P).mpr ⟨e', he', heq⟩)
    · rintro (⟨⟨e', ⟨P, hPL', hPe'⟩, rfl⟩, hne⟩ | hnew)
      · refine ⟨g P, ⟨P, hPL', rfl⟩, ?_⟩
        rw [hg_edge P]
        by_cases hP : s(a, b) ∈ P.walk.edges.map (Sym2.map f)
        · rw [if_pos hP]; exact Or.inl ⟨⟨e', hPe', rfl⟩, hne⟩
        · rw [if_neg hP]; exact ⟨e', hPe', rfl⟩
      · rcases hab_mem with ⟨e', he', heq'⟩
        rcases Set.mem_iUnion₂.mp he' with ⟨P, hPL', hPe'⟩
        have hP : s(a, b) ∈ P.walk.edges.map (Sym2.map f) :=
          (hmem_iff P).mpr ⟨e', hPe', heq'⟩
        refine ⟨g P, ⟨P, hPL', rfl⟩, ?_⟩
        rw [hg_edge P, if_pos hP]
        exact Or.inr hnew
  have hend : ∀ z : V', endCount L (f z) = endCount L' z :=
    fun z => endCount_map_of_endpoints f hf g (fun _ => ⟨rfl, rfl⟩) L' z
  have hend_out : ∀ v : V, (∀ z : V', f z ≠ v) → endCount L v = 0 :=
    fun v hv => endCount_map_zero_of_not_range f g (fun _ => ⟨rfl, rfl⟩) L' v hv
  exact ⟨L, List.length_map g, hdisj, hunion, hend, hend_out⟩

/-- **Double-Edge Subdivision on `G'` (`V' = {z // z ≠ u ∧ z ≠ v}`):**
Composes `single_subdivide_pathList` twice (first inserting `u` along `s(a₁, b₁)` into the
intermediate graph on `{z // z ≠ v}`, then inserting `v` along `s(a₂, b₂)` into `G`).
Handles same-path and distinct-path occurrences of `s(a₁, b₁)` and `s(a₂, b₂)` uniformly! -/
theorem double_subdivide_pathList {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v a₁ b₁ a₂ b₂ : V}
    (huv : u ≠ v)
    (hua₁ : G.Adj u a₁) (hub₁ : G.Adj u b₁)
    (hva₂ : G.Adj v a₂) (hvb₂ : G.Adj v b₂)
    (_ha₁b₁ : a₁ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂) (he12 : s(a₁, b₁) ≠ s(a₂, b₂))
    (ha₁_ne : a₁ ≠ u ∧ a₁ ≠ v) (hb₁_ne : b₁ ≠ u ∧ b₁ ≠ v)
    (ha₂_ne : a₂ ≠ u ∧ a₂ ≠ v) (hb₂_ne : b₂ ≠ u ∧ b₂ ≠ v)
    (G' : SimpleGraph {z : V // z ≠ u ∧ z ≠ v})
    (hG'_adj : ∀ x y : {z : V // z ≠ u ∧ z ≠ v},
      G'.Adj x y ↔ G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a₁, b₁) ∨ s(x.1, y.1) = s(a₂, b₂))
    {L' : List (PathPiece G')} (hL' : IsPathListDecomp G' L') :
    ∃ L_sub : List (PathPiece G),
      L_sub.length = L'.length ∧
      PairwiseEdgeDisj L_sub ∧
      edgeUnion L_sub =
        ((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) \ {s(a₁, b₁), s(a₂, b₂)}) ∪
          {s(a₁, u), s(u, b₁), s(a₂, v), s(v, b₂)} ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount L_sub z.1 = endCount L' z) ∧
      endCount L_sub u = 0 ∧ endCount L_sub v = 0 := by
  let V₁ := {z : V // z ≠ v}
  let G₁ : SimpleGraph V₁ := {
    Adj := fun x y => G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a₂, b₂)
    symm := ⟨by
      intro x y h
      rcases h with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr (Sym2.eq_swap.trans h2)⟩
    loopless := ⟨by
      intro x h
      rcases h with h1 | h2
      · exact G.loopless.irrefl x.1 h1
      · rcases pair_eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact ha₂b₂ (h1'.symm.trans h2')
        · exact ha₂b₂ (h2'.symm.trans h1')⟩
  }
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → V₁ := fun z => ⟨z.1, z.2.2⟩
  have hf₁ : Function.Injective f₁ := fun x y h =>
    Subtype.ext (by simpa [f₁] using congrArg Subtype.val h)
  let u₁ : V₁ := ⟨u, huv⟩
  let a₁' : V₁ := ⟨a₁, ha₁_ne.2⟩
  let b₁' : V₁ := ⟨b₁, hb₁_ne.2⟩
  have he₁_in_L' : s(a₁', b₁') ∈ Sym2.map f₁ '' edgeUnion L' := by
    rw [hL'.2]
    refine ⟨s(⟨a₁, ha₁_ne⟩, ⟨b₁, hb₁_ne⟩), ?_, by simp [f₁, a₁', b₁']⟩
    show G'.Adj ⟨a₁, ha₁_ne⟩ ⟨b₁, hb₁_ne⟩
    rw [hG'_adj]; exact Or.inr (Or.inl rfl)
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_union, hL₁_end, hL₁_end_out⟩ :=
    single_subdivide_pathList (G := G₁) (G' := G') f₁ hf₁ u₁ a₁' b₁'
      (fun w h => w.2.1 (congrArg Subtype.val h))
      (Or.inl hua₁) (Or.inl hub₁)
      (fun x y hxy hne => by
        rcases (hG'_adj x y).mp hxy with hG | h1 | h2
        · exact Or.inl hG
        · exfalso; apply hne
          apply Sym2.map.injective Subtype.val_injective
          simpa [f₁, a₁', b₁'] using h1
        · exact Or.inr h2)
      hL'.1 he₁_in_L'
  have he₂_in_L₁ : s(a₂, b₂) ∈ Sym2.map Subtype.val '' edgeUnion L₁ := by
    rw [hL₁_union]
    refine ⟨s(⟨a₂, ha₂_ne.2⟩, ⟨b₂, hb₂_ne.2⟩), Or.inl ⟨?_, ?_⟩, by simp⟩
    · rw [hL'.2]
      refine ⟨s(⟨a₂, ha₂_ne⟩, ⟨b₂, hb₂_ne⟩), ?_, by simp [f₁]⟩
      show G'.Adj ⟨a₂, ha₂_ne⟩ ⟨b₂, hb₂_ne⟩
      rw [hG'_adj]; exact Or.inr (Or.inr rfl)
    · intro h
      have := congrArg (Sym2.map Subtype.val) h
      simp only [Sym2.map_mk, a₁', b₁'] at this
      exact he12 this.symm
  obtain ⟨L_sub, hL_len, hL_disj, hL_union, hL_end, hL_end_out⟩ :=
    single_subdivide_pathList (G := G) (G' := G₁) (Subtype.val : V₁ → V) Subtype.val_injective
      v a₂ b₂ (fun w h => w.2 h) hva₂ hvb₂
      (fun x y hxy hne => Or.resolve_right hxy hne)
      hL₁_disj he₂_in_L₁
  refine ⟨L_sub, hL_len.trans hL₁_len, hL_disj, ?_, ?_, ?_, ?_⟩
  · -- Compute exact edge union of `L_sub`
    have hu_not_a₂b₂ : s(a₁, u) ≠ s(a₂, b₂) ∧ s(u, b₁) ≠ s(a₂, b₂) := by
      constructor <;> intro h
      · rcases pair_eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hb₂_ne.1 rfl
        · exact ha₂_ne.1 rfl
      · rcases pair_eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ha₂_ne.1 rfl
        · exact hb₂_ne.1 rfl
    have hL₁_img : Sym2.map Subtype.val '' edgeUnion L₁ =
        (((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) ∪ {s(a₂, b₂)}) \ {s(a₁, b₁)}) ∪
          {s(a₁, u), s(u, b₁)} := by
      rw [hL₁_union, hL'.2]
      ext e
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e₁, (⟨⟨e', he', rfl⟩, hne₁⟩ | rfl | rfl), rfl⟩
        · induction e' using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk] at hne₁ ⊢
          have hxy : G'.Adj x y := he'
          have hne_ab : s(x.1, y.1) ≠ s(a₁, b₁) := fun h => hne₁ (by
            apply Sym2.map.injective Subtype.val_injective
            simpa [f₁, a₁', b₁'] using h)
          rcases (hG'_adj x y).mp hxy with hG | h1 | h2
          · refine Or.inl ⟨Or.inl ⟨hG, ?_⟩, hne_ab⟩
            rintro (hu | hv)
            · rcases Sym2.mem_iff.mp hu with h1 | h2
              · exact x.2.1 h1.symm
              · exact y.2.1 h2.symm
            · rcases Sym2.mem_iff.mp hv with h1 | h2
              · exact x.2.2 h1.symm
              · exact y.2.2 h2.symm
          · exact absurd h1 hne_ab
          · exact Or.inl ⟨Or.inr h2, hne_ab⟩
        · exact Or.inr (Or.inl (by simp [a₁', u₁]))
        · exact Or.inr (Or.inr (by simp [b₁', u₁]))
      · rintro (⟨hG_or, hne_ab⟩ | rfl | rfl)
        · rcases hG_or with ⟨heG, hnotuv⟩ | rfl
          · induction e using Sym2.ind with | _ x y =>
            have hx_ne : x ≠ u ∧ x ≠ v :=
              ⟨fun h => hnotuv (Or.inl (h ▸ Sym2.mem_mk_left x y)),
               fun h => hnotuv (Or.inr (h ▸ Sym2.mem_mk_left x y))⟩
            have hy_ne : y ≠ u ∧ y ≠ v :=
              ⟨fun h => hnotuv (Or.inl (h ▸ Sym2.mem_mk_right x y)),
               fun h => hnotuv (Or.inr (h ▸ Sym2.mem_mk_right x y))⟩
            refine ⟨s(⟨x, hx_ne.2⟩, ⟨y, hy_ne.2⟩), Or.inl ⟨⟨s(⟨x, hx_ne⟩, ⟨y, hy_ne⟩), ?_, by simp [f₁]⟩, ?_⟩, by simp⟩
            · show G'.Adj ⟨x, hx_ne⟩ ⟨y, hy_ne⟩; rw [hG'_adj]; exact Or.inl heG
            · intro h; apply hne_ab
              have := congrArg (Sym2.map Subtype.val) h
              simpa [a₁', b₁'] using this
          · refine ⟨s(⟨a₂, ha₂_ne.2⟩, ⟨b₂, hb₂_ne.2⟩), Or.inl ⟨⟨s(⟨a₂, ha₂_ne⟩, ⟨b₂, hb₂_ne⟩), ?_, by simp [f₁]⟩, ?_⟩, by simp⟩
            · show G'.Adj ⟨a₂, ha₂_ne⟩ ⟨b₂, hb₂_ne⟩; rw [hG'_adj]; exact Or.inr (Or.inr rfl)
            · intro h; apply hne_ab
              have := congrArg (Sym2.map Subtype.val) h
              simpa [a₁', b₁'] using this
        · exact ⟨s(a₁', u₁), Or.inr (Or.inl rfl), by simp [a₁', u₁]⟩
        · exact ⟨s(u₁, b₁'), Or.inr (Or.inr rfl), by simp [b₁', u₁]⟩
    rw [hL_union, hL₁_img]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (⟨(⟨hG | rfl, hne1⟩ | rfl | rfl), hne2⟩ | rfl | rfl)
      · exact Or.inl ⟨hG, hne1, hne2⟩
      · exact absurd rfl hne2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (⟨hG, hne1, hne2⟩ | rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨Or.inl ⟨Or.inl hG, hne1⟩, hne2⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), hu_not_a₂b₂.1⟩
      · exact Or.inl ⟨Or.inr (Or.inr rfl), hu_not_a₂b₂.2⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · intro z
    rw [show z.1 = (f₁ z).1 from rfl, hL_end (f₁ z), hL₁_end z]
  · rw [show u = u₁.1 from rfl, hL_end u₁]
    exact hL₁_end_out u₁ (fun z h => z.2.1 (congrArg Subtype.val h))
  · exact hL_end_out v (fun z h => z.2 h)

/- ### Section 2: `C2` — Even-Degree Cut-Edge (Bridge) Lift -/

/-- `IsEvenBridge G u v` holds when `s(u, v)` is a cut-edge of `G` with both endpoints even. -/
def IsEvenBridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Prop :=
  G.Adj u v ∧ Even (G.degree u) ∧ Even (G.degree v) ∧
    ¬ (G.deleteEdges {s(u, v)}).Reachable u v

/-- A cut-edge `s(u, v)` partitions `V` via `P x := (G.deleteEdges {s(u, v)}).Reachable u x`
so that `s(u, v)` is the UNIQUE edge of `G` crossing between `{x | P x}` and `{x | ¬ P x}`. -/
lemma bridge_partition {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hbr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    let P : V → Prop := fun x => (G.deleteEdges {s(u, v)}).Reachable u x
    P u ∧ ¬ P v ∧ ∀ x y : V, G.Adj x y → P x → ¬ P y → x = u ∧ y = v := by
  refine ⟨SimpleGraph.Reachable.refl u, hbr, ?_⟩
  intro x y hxy hPx hnPy
  have heq : s(x, y) = s(u, v) := by
    by_contra hne
    have hadj' : (G.deleteEdges {s(u, v)}).Adj x y := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hxy, Set.notMem_singleton_iff.mpr hne⟩
    exact hnPy (hPx.trans hadj'.reachable)
  rcases pair_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd hPx hbr

private lemma induce_degree_of_bridge_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (P : V → Prop) [DecidablePred P]
    (huv : G.Adj u v) (hu : P u) (hv : ¬ P v)
    (hsep : ∀ x y : V, G.Adj x y → P x → ¬ P y → x = u ∧ y = v)
    [DecidableRel (G.induce {x : V | P x}).Adj] :
    (G.induce {x : V | P x}).degree ⟨u, hu⟩ + 1 = G.degree u ∧
    ∀ x : {x : V // P x}, x.1 ≠ u → (G.induce {x : V | P x}).degree x = G.degree x.1 := by
  have hcard : ∀ s : Finset {x : V // P x}, s.card = (s.image Subtype.val).card :=
    fun s => (Finset.card_image_of_injective s Subtype.val_injective).symm
  constructor
  · rw [← (G.induce {x : V | P x}).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hcard]
    have hv_in : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
    refine Eq.trans (congrArg (· + 1) (congrArg Finset.card (a₂ := (G.neighborFinset u).erase v) ?_)) ?_
    · ext z
      simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase, Subtype.exists]
      constructor
      · rintro ⟨z', hz', huz', rfl⟩
        exact ⟨fun h => hv (h ▸ hz'), huz'⟩
      · rintro ⟨hzv, huz⟩
        have hzP : P z := by
          by_contra hnot
          exact hzv (hsep u z huz hu hnot).2
        exact ⟨z, hzP, huz, rfl⟩
    · rw [Finset.card_erase_of_mem hv_in]
      have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv_in⟩
      omega
  · intro x hxu
    rw [← (G.induce {x : V | P x}).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hcard]
    refine congrArg Finset.card ?_
    ext z
    simp only [Finset.mem_image, mem_neighborFinset, Subtype.exists]
    constructor
    · rintro ⟨z', _, hxz', rfl⟩; exact hxz'
    · intro hxz
      have hzP : P z := by
        by_contra hnot
        exact hxu (hsep x.1 z hxz x.2 hnot).1
      exact ⟨z, hzP, hxz, rfl⟩

private lemma induce_degree_of_bridge_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (P : V → Prop) [DecidablePred P]
    (huv : G.Adj u v) (hu : P u) (hv : ¬ P v)
    (hsep : ∀ x y : V, G.Adj x y → P x → ¬ P y → x = u ∧ y = v)
    [DecidableRel (G.induce {x : V | ¬ P x}).Adj] :
    (G.induce {x : V | ¬ P x}).degree ⟨v, hv⟩ + 1 = G.degree v ∧
    ∀ x : {x : V // ¬ P x}, x.1 ≠ v → (G.induce {x : V | ¬ P x}).degree x = G.degree x.1 := by
  have hsep' : ∀ x y : V, G.Adj x y → ¬ P x → ¬ (¬ P y) → x = v ∧ y = u := by
    intro x y hxy hnPx hPy
    have h1 := hsep y x hxy.symm (not_not.mp hPy) hnPx
    exact ⟨h1.2, h1.1⟩
  exact induce_degree_of_bridge_left (fun x => ¬ P x) huv.symm hv (not_not.mpr hu) hsep'

/-- Lift a `PathPiece` from an induced subgraph `G.induce S` to `G`. -/
private def liftInducePiece {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) : PathPiece G :=
  PathPiece.map (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective P

private lemma liftInducePiece_support_mem {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) {z : V} (hz : z ∈ (liftInducePiece P).walk.support) : z ∈ S := by
  simp only [liftInducePiece, PathPiece.map, Walk.support_map, List.mem_map] at hz
  rcases hz with ⟨w, _, rfl⟩
  exact w.2

private lemma liftInducePiece_edgeSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) :
    (liftInducePiece P).walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [liftInducePiece, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map,
    List.mem_map, Set.mem_image]
  rfl

private lemma endCount_map_liftInduce {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    [DecidablePred (· ∈ S)] (L : List (PathPiece (G.induce S))) (z : V) :
    endCount (L.map liftInducePiece) z =
      if hz : z ∈ S then endCount L ⟨z, hz⟩ else 0 := by
  by_cases hz : z ∈ S
  · rw [dif_pos hz]
    exact endCount_map_of_endpoints (Subtype.val : S → V) Subtype.val_injective
      liftInducePiece (fun _ => ⟨rfl, rfl⟩) L ⟨z, hz⟩
  · rw [dif_neg hz]
    exact endCount_map_zero_of_not_range (Subtype.val : S → V)
      liftInducePiece (fun _ => ⟨rfl, rfl⟩) L z (fun w h => hz (h ▸ w.2))

private lemma exists_piece_ending_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {u : V} (hpos : 0 < endCount L u) :
    ∃ (P : PathPiece G) (L₁ L₂ : List (PathPiece G)),
      L = L₁ ++ P :: L₂ ∧ (P.fst = u ∨ P.snd = u) := by
  induction L with
  | nil => simp at hpos
  | cons P rest ih =>
    by_cases hP : P.fst = u ∨ P.snd = u
    · exact ⟨P, [], rest, rfl, hP⟩
    · push Not at hP
      have hrest : 0 < endCount rest u := by
        rw [endCount_cons] at hpos
        have hnot : ¬ (u = P.fst ∨ u = P.snd) := by
          rintro (h | h)
          · exact hP.1 h.symm
          · exact hP.2 h.symm
        simp [hnot] at hpos
        exact hpos
      obtain ⟨Q, A, B, hreq, hQ⟩ := ih hrest
      exact ⟨Q, P :: A, B, by rw [hreq]; rfl, hQ⟩

private def reversePiece {V : Type*} {G : SimpleGraph V} (P : PathPiece G) : PathPiece G :=
  ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩

private lemma reversePiece_edgeSet {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    (reversePiece P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet :=
  edgeSet_reverse_eq P.walk

/-- **Theorem (`bp_C2_bridge_lift`):**
If `s(u, v)` is an even-degree cut-edge (`IsEvenBridge G u v`), partitioning `V` into the two
sides `S₁ = {x | P x}` (`G₁`) and `S₂ = {x | ¬ P x}` (`G₂`), then ANY path decompositions `L₁`
of `G₁` and `L₂` of `G₂` merge across `s(u, v)` into a path decomposition `L` of `G` with:
- `L.length = L₁.length + L₂.length - 1`,
- `endCount L u + 1 = endCount L₁ ⟨u, _⟩` and `endCount L v + 1 = endCount L₂ ⟨v, _⟩`,
- `endCount L x = endCount Lᵢ x` at every other vertex! -/
theorem bp_C2_bridge_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hbr : IsEvenBridge G u v)
    (P : V → Prop) [DecidablePred P]
    (hu : P u) (hv : ¬ P v)
    (hsep : ∀ x y : V, G.Adj x y → P x → ¬ P y → x = u ∧ y = v)
    {L₁ : List (PathPiece (G.induce {x : V | P x}))}
    {L₂ : List (PathPiece (G.induce {x : V | ¬ P x}))}
    (hL₁ : IsPathListDecomp (G.induce {x : V | P x}) L₁)
    (hL₂ : IsPathListDecomp (G.induce {x : V | ¬ P x}) L₂) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = L₁.length + L₂.length - 1 ∧
      endCount L u + 1 = endCount L₁ ⟨u, hu⟩ ∧
      endCount L v + 1 = endCount L₂ ⟨v, hv⟩ ∧
      (∀ x : {x : V // P x}, x.1 ≠ u → endCount L x.1 = endCount L₁ x) ∧
      (∀ x : {x : V // ¬ P x}, x.1 ≠ v → endCount L x.1 = endCount L₂ x) := by
  classical
  have hdeg₁ := (induce_degree_of_bridge_left P hbr.1 hu hv hsep).1
  have hdeg₂ := (induce_degree_of_bridge_right P hbr.1 hu hv hsep).1
  have hu_odd : Odd ((G.induce {x : V | P x}).degree ⟨u, hu⟩) := by
    obtain ⟨k, hk⟩ := hbr.2.1
    exact ⟨k - 1, by omega⟩
  have hv_odd : Odd ((G.induce {x : V | ¬ P x}).degree ⟨v, hv⟩) := by
    obtain ⟨k, hk⟩ := hbr.2.2.1
    exact ⟨k - 1, by omega⟩
  have hu_pos : 0 < endCount L₁ ⟨u, hu⟩ :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (C5BlockExt.one_le_endCount_of_odd_degree hL₁ hu_odd)
  have hv_pos : 0 < endCount L₂ ⟨v, hv⟩ :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (C5BlockExt.one_le_endCount_of_odd_degree hL₂ hv_odd)
  obtain ⟨P₁, A₁, B₁, hL₁_eq, hP₁_end⟩ := exists_piece_ending_at hu_pos
  obtain ⟨P₂, A₂, B₂, hL₂_eq, hP₂_end⟩ := exists_piece_ending_at hv_pos
  -- Lift `L₁` and `L₂` into `G`
  let Q₁ : PathPiece G :=
    if (liftInducePiece P₁).snd = u then liftInducePiece P₁ else reversePiece (liftInducePiece P₁)
  let Q₂ : PathPiece G :=
    if (liftInducePiece P₂).fst = v then liftInducePiece P₂ else reversePiece (liftInducePiece P₂)
  have hQ₁_snd : Q₁.snd = u := by
    by_cases h : (liftInducePiece P₁).snd = u
    · simp [Q₁, h]
    · simp only [Q₁, if_neg h, reversePiece]
      rcases hP₁_end with h1 | h2
      · simp [liftInducePiece, PathPiece.map, h1]
      · exact absurd (by simp [liftInducePiece, PathPiece.map, h2]) h
  have hQ₂_fst : Q₂.fst = v := by
    by_cases h : (liftInducePiece P₂).fst = v
    · simp [Q₂, h]
    · simp only [Q₂, if_neg h, reversePiece]
      rcases hP₂_end with h1 | h2
      · exact absurd (by simp [liftInducePiece, PathPiece.map, h1]) h
      · simp [liftInducePiece, PathPiece.map, h2]
  have hQ₁_edge : Q₁.walk.toSubgraph.edgeSet = (liftInducePiece P₁).walk.toSubgraph.edgeSet := by
    by_cases h : (liftInducePiece P₁).snd = u
    · have hQ : Q₁ = liftInducePiece P₁ := by simp [Q₁, h]
      rw [hQ]
    · have hQ : Q₁ = reversePiece (liftInducePiece P₁) := by simp [Q₁, h]
      rw [hQ, reversePiece_edgeSet]
  have hQ₂_edge : Q₂.walk.toSubgraph.edgeSet = (liftInducePiece P₂).walk.toSubgraph.edgeSet := by
    by_cases h : (liftInducePiece P₂).fst = v
    · have hQ : Q₂ = liftInducePiece P₂ := by simp [Q₂, h]
      rw [hQ]
    · have hQ : Q₂ = reversePiece (liftInducePiece P₂) := by simp [Q₂, h]
      rw [hQ, reversePiece_edgeSet]
  have hQ₁_supp : ∀ z ∈ Q₁.walk.support, P z := by
    intro z hz
    by_cases h : (liftInducePiece P₁).snd = u
    · have hQ : Q₁ = liftInducePiece P₁ := by simp [Q₁, h]
      rw [hQ] at hz; exact liftInducePiece_support_mem P₁ hz
    · have hQ : Q₁ = reversePiece (liftInducePiece P₁) := by simp [Q₁, h]
      rw [hQ] at hz
      simp only [reversePiece, Walk.support_reverse, List.mem_reverse] at hz
      exact liftInducePiece_support_mem P₁ hz
  have hQ₂_supp : ∀ z ∈ Q₂.walk.support, ¬ P z := by
    intro z hz
    by_cases h : (liftInducePiece P₂).fst = v
    · have hQ : Q₂ = liftInducePiece P₂ := by simp [Q₂, h]
      rw [hQ] at hz; exact liftInducePiece_support_mem P₂ hz
    · have hQ : Q₂ = reversePiece (liftInducePiece P₂) := by simp [Q₂, h]
      rw [hQ] at hz
      simp only [reversePiece, Walk.support_reverse, List.mem_reverse] at hz
      exact liftInducePiece_support_mem P₂ hz
  -- Build merged path `M := Q₁ ++ (u → v) ++ Q₂`!
  let wM : G.Walk Q₁.fst Q₂.snd :=
    Q₁.walk.append (Walk.cons (hQ₁_snd.symm ▸ hQ₂_fst.symm ▸ hbr.1) Q₂.walk)
  have hwM_path : wM.IsPath := by
    have hstep : (Walk.cons (hQ₁_snd.symm ▸ hQ₂_fst.symm ▸ hbr.1) Q₂.walk).IsPath :=
      Walk.IsPath.cons Q₂.isPath (fun hm => hQ₂_supp _ hm (hQ₁_snd ▸ hu))
    refine isPath_append_of_disjoint Q₁.isPath hstep ?_
    intro z hz1 hz2
    rw [Walk.support_cons, List.tail_cons] at hz2
    exact hQ₂_supp z hz2 (hQ₁_supp z hz1)
  have hwM_ne : Q₁.fst ≠ Q₂.snd := fun h =>
    hQ₂_supp Q₂.snd (Walk.end_mem_support Q₂.walk) (h ▸ hQ₁_supp Q₁.fst (Walk.start_mem_support Q₁.walk))
  let M : PathPiece G := ⟨Q₁.fst, Q₂.snd, wM, hwM_path, hwM_ne⟩
  have hM_edge : M.walk.toSubgraph.edgeSet =
      insert s(u, v) ((liftInducePiece P₁).walk.toSubgraph.edgeSet ∪
        (liftInducePiece P₂).walk.toSubgraph.edgeSet) := by
    show wM.toSubgraph.edgeSet = _
    rw [edgeSet_append_eq, edgeSet_cons_eq, hQ₁_edge, hQ₂_edge, hQ₁_snd, hQ₂_fst]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
  let R₁ : List (PathPiece G) := (A₁ ++ B₁).map liftInducePiece
  let R₂ : List (PathPiece G) := (A₂ ++ B₂).map liftInducePiece
  let L : List (PathPiece G) := M :: (R₁ ++ R₂)
  -- Helper: any edge in a lifted `S₁`-piece has both endpoints in `P`, and `S₂`-piece in `¬ P`
  have hedge_P : ∀ X : PathPiece (G.induce {x : V | P x}), ∀ e ∈ (liftInducePiece X).walk.toSubgraph.edgeSet,
      ∀ z ∈ e, P z := by
    intro X e he z hz
    rw [liftInducePiece_edgeSet] at he
    rcases he with ⟨e', _, rfl⟩
    rw [Sym2.mem_map] at hz
    rcases hz with ⟨w, _, rfl⟩
    exact w.2
  have hedge_nP : ∀ X : PathPiece (G.induce {x : V | ¬ P x}), ∀ e ∈ (liftInducePiece X).walk.toSubgraph.edgeSet,
      ∀ z ∈ e, ¬ P z := by
    intro X e he z hz
    rw [liftInducePiece_edgeSet] at he
    rcases he with ⟨e', _, rfl⟩
    rw [Sym2.mem_map] at hz
    rcases hz with ⟨w, _, rfl⟩
    exact w.2
  have hdisj_12 : ∀ (X : PathPiece (G.induce {x : V | P x})) (Y : PathPiece (G.induce {x : V | ¬ P x})),
      Disjoint (liftInducePiece X).walk.toSubgraph.edgeSet (liftInducePiece Y).walk.toSubgraph.edgeSet := by
    intro X Y
    rw [Set.disjoint_left]
    intro e heX heY
    induction e using Sym2.ind with | _ a b =>
    exact hedge_nP Y _ heY a (Sym2.mem_mk_left a b) (hedge_P X _ heX a (Sym2.mem_mk_left a b))
  have huv_not_1 : ∀ X : PathPiece (G.induce {x : V | P x}),
      s(u, v) ∉ (liftInducePiece X).walk.toSubgraph.edgeSet :=
    fun X h => hv (hedge_P X _ h v (Sym2.mem_mk_right u v))
  have huv_not_2 : ∀ Y : PathPiece (G.induce {x : V | ¬ P x}),
      s(u, v) ∉ (liftInducePiece Y).walk.toSubgraph.edgeSet :=
    fun Y h => hedge_nP Y _ h u (Sym2.mem_mk_left u v) hu
  have hL₁_pw := hL₁.1; rw [PairwiseEdgeDisj, hL₁_eq] at hL₁_pw
  have hL₂_pw := hL₂.1; rw [PairwiseEdgeDisj, hL₂_eq] at hL₂_pw
  have hR₁_pw : PairwiseEdgeDisj R₁ := by
    have hAB : PairwiseEdgeDisj (A₁ ++ B₁) := by
      rw [PairwiseEdgeDisj, List.pairwise_append]
      rw [List.pairwise_append] at hL₁_pw
      exact ⟨hL₁_pw.1, (List.pairwise_cons.mp hL₁_pw.2.1).2,
        fun a ha b hb => hL₁_pw.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hAB.imp_of_mem (fun {X Y} _ _ hXY => ?_)
    rw [liftInducePiece_edgeSet, liftInducePiece_edgeSet]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hXY
  have hR₂_pw : PairwiseEdgeDisj R₂ := by
    have hAB : PairwiseEdgeDisj (A₂ ++ B₂) := by
      rw [PairwiseEdgeDisj, List.pairwise_append]
      rw [List.pairwise_append] at hL₂_pw
      exact ⟨hL₂_pw.1, (List.pairwise_cons.mp hL₂_pw.2.1).2,
        fun a ha b hb => hL₂_pw.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hAB.imp_of_mem (fun {X Y} _ _ hXY => ?_)
    rw [liftInducePiece_edgeSet, liftInducePiece_edgeSet]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hXY
  have hP₁_disj_R₁ : ∀ X ∈ A₁ ++ B₁,
      Disjoint (liftInducePiece P₁).walk.toSubgraph.edgeSet (liftInducePiece X).walk.toSubgraph.edgeSet := by
    intro X hX
    rw [List.pairwise_append] at hL₁_pw
    have hdisjX : Disjoint P₁.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
      rcases List.mem_append.mp hX with hA | hB
      · exact (hL₁_pw.2.2 X hA P₁ (List.mem_cons_self ..)).symm
      · exact (List.pairwise_cons.mp hL₁_pw.2.1).1 X hB
    rw [liftInducePiece_edgeSet, liftInducePiece_edgeSet]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hdisjX
  have hP₂_disj_R₂ : ∀ Y ∈ A₂ ++ B₂,
      Disjoint (liftInducePiece P₂).walk.toSubgraph.edgeSet (liftInducePiece Y).walk.toSubgraph.edgeSet := by
    intro Y hY
    rw [List.pairwise_append] at hL₂_pw
    have hdisjY : Disjoint P₂.walk.toSubgraph.edgeSet Y.walk.toSubgraph.edgeSet := by
      rcases List.mem_append.mp hY with hA | hB
      · exact (hL₂_pw.2.2 Y hA P₂ (List.mem_cons_self ..)).symm
      · exact (List.pairwise_cons.mp hL₂_pw.2.1).1 Y hB
    rw [liftInducePiece_edgeSet, liftInducePiece_edgeSet]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hdisjY
  have hL_disj : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro Z hZ
      rw [hM_edge, Set.disjoint_insert_left, Set.disjoint_union_left]
      rcases List.mem_append.mp hZ with hZ1 | hZ2
      · rcases List.mem_map.mp hZ1 with ⟨X, hX, rfl⟩
        exact ⟨huv_not_1 X, hP₁_disj_R₁ X hX, (hdisj_12 X P₂).symm⟩
      · rcases List.mem_map.mp hZ2 with ⟨Y, hY, rfl⟩
        exact ⟨huv_not_2 Y, hdisj_12 P₁ Y, hP₂_disj_R₂ Y hY⟩
    · rw [List.pairwise_append]
      refine ⟨hR₁_pw, hR₂_pw, fun Z₁ hZ₁ Z₂ hZ₂ => ?_⟩
      rcases List.mem_map.mp hZ₁ with ⟨X, _, rfl⟩
      rcases List.mem_map.mp hZ₂ with ⟨Y, _, rfl⟩
      exact hdisj_12 X Y
  have hL_union : edgeUnion L = G.edgeSet := by
    ext e
    simp only [edgeUnion, L, R₁, R₂, Set.mem_iUnion, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨Z, hZ, heZ⟩
      exact Z.walk.toSubgraph.edgeSet_subset heZ
    · intro heG
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := heG
      by_cases ha : P a
      · by_cases hb : P b
        · have he₁ : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ edgeUnion L₁ := by rw [hL₁.2]; exact hab
          rcases Set.mem_iUnion₂.mp he₁ with ⟨X, hX, heX⟩
          rw [hL₁_eq, List.mem_append, List.mem_cons] at hX
          rcases hX with hA | rfl | hB
          · exact ⟨liftInducePiece X, Or.inr (Or.inl ⟨X, Or.inl hA, rfl⟩),
              by rw [liftInducePiece_edgeSet]; exact ⟨_, heX, rfl⟩⟩
          · exact ⟨M, Or.inl rfl, by
              rw [hM_edge]; exact Or.inr (Or.inl (by rw [liftInducePiece_edgeSet]; exact ⟨_, heX, rfl⟩))⟩
          · exact ⟨liftInducePiece X, Or.inr (Or.inl ⟨X, Or.inr hB, rfl⟩),
              by rw [liftInducePiece_edgeSet]; exact ⟨_, heX, rfl⟩⟩
        · obtain ⟨rfl, rfl⟩ := hsep a b hab ha hb
          exact ⟨M, Or.inl rfl, by rw [hM_edge]; exact Or.inl rfl⟩
      · by_cases hb : P b
        · obtain ⟨rfl, rfl⟩ := hsep b a hab.symm hb ha
          exact ⟨M, Or.inl rfl, by rw [hM_edge, Sym2.eq_swap]; exact Or.inl rfl⟩
        · have he₂ : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ edgeUnion L₂ := by rw [hL₂.2]; exact hab
          rcases Set.mem_iUnion₂.mp he₂ with ⟨Y, hY, heY⟩
          rw [hL₂_eq, List.mem_append, List.mem_cons] at hY
          rcases hY with hA | rfl | hB
          · exact ⟨liftInducePiece Y, Or.inr (Or.inr ⟨Y, Or.inl hA, rfl⟩),
              by rw [liftInducePiece_edgeSet]; exact ⟨_, heY, rfl⟩⟩
          · exact ⟨M, Or.inl rfl, by
              rw [hM_edge]; exact Or.inr (Or.inr (by rw [liftInducePiece_edgeSet]; exact ⟨_, heY, rfl⟩))⟩
          · exact ⟨liftInducePiece Y, Or.inr (Or.inr ⟨Y, Or.inr hB, rfl⟩),
              by rw [liftInducePiece_edgeSet]; exact ⟨_, heY, rfl⟩⟩
  -- Length and `endCount` accounting
  have hlen : L.length = L₁.length + L₂.length - 1 := by
    simp only [L, R₁, R₂, hL₁_eq, hL₂_eq, List.length_cons, List.length_append, List.length_map]
    omega
  have hend_formula : ∀ z : V,
      endCount L z + (if z = u then 1 else 0) + (if z = v then 1 else 0) =
        (if hz : P z then endCount L₁ ⟨z, hz⟩ else 0) +
        (if hz : ¬ P z then endCount L₂ ⟨z, hz⟩ else 0) := by
    intro z
    have hL_ec : endCount L z =
        (if z = Q₁.fst then 1 else 0) + (if z = Q₂.snd then 1 else 0) +
        endCount R₁ z + endCount R₂ z := by
      dsimp only [L]
      rw [endCount_cons_split, endCount_append]
      change (if z = Q₁.fst then 1 else 0) + (if z = Q₂.snd then 1 else 0) +
        (endCount R₁ z + endCount R₂ z) = _
      omega
    have hQ₁_ec : (if z = Q₁.fst then (1 : ℕ) else 0) + (if z = u then 1 else 0) =
        (if z = (liftInducePiece P₁).fst then 1 else 0) +
        (if z = (liftInducePiece P₁).snd then 1 else 0) := by
      have h1 : (if z = Q₁.fst then (1 : ℕ) else 0) + (if z = Q₁.snd then 1 else 0) =
          (if z = (liftInducePiece P₁).fst then 1 else 0) +
          (if z = (liftInducePiece P₁).snd then 1 else 0) := by
        by_cases h : (liftInducePiece P₁).snd = u
        · simp [Q₁, h]
        · simp only [Q₁, if_neg h, reversePiece]; omega
      rw [hQ₁_snd] at h1; exact h1
    have hQ₂_ec : (if z = Q₂.snd then (1 : ℕ) else 0) + (if z = v then 1 else 0) =
        (if z = (liftInducePiece P₂).fst then 1 else 0) +
        (if z = (liftInducePiece P₂).snd then 1 else 0) := by
      have h2 : (if z = Q₂.fst then (1 : ℕ) else 0) + (if z = Q₂.snd then 1 else 0) =
          (if z = (liftInducePiece P₂).fst then 1 else 0) +
          (if z = (liftInducePiece P₂).snd then 1 else 0) := by
        by_cases h : (liftInducePiece P₂).fst = v
        · simp [Q₂, h]
        · simp only [Q₂, if_neg h, reversePiece]; omega
      rw [hQ₂_fst] at h2; omega
    have h1_tot : (if z = (liftInducePiece P₁).fst then (1 : ℕ) else 0) +
        (if z = (liftInducePiece P₁).snd then 1 else 0) + endCount R₁ z =
        if hz : P z then endCount L₁ ⟨z, hz⟩ else 0 := by
      have hmap : endCount (L₁.map liftInducePiece) z =
          if hz : P z then endCount L₁ ⟨z, hz⟩ else 0 :=
        endCount_map_liftInduce (S := {x : V | P x}) L₁ z
      conv_lhs at hmap =>
        rw [hL₁_eq, List.map_append, List.map_cons, endCount_append, endCount_cons_split]
      have hR₁ : endCount R₁ z =
          endCount (A₁.map liftInducePiece) z + endCount (B₁.map liftInducePiece) z := by
        simp only [R₁, List.map_append, endCount_append]
      omega
    have h2_tot : (if z = (liftInducePiece P₂).fst then (1 : ℕ) else 0) +
        (if z = (liftInducePiece P₂).snd then 1 else 0) + endCount R₂ z =
        if hz : ¬ P z then endCount L₂ ⟨z, hz⟩ else 0 := by
      have hmap : endCount (L₂.map liftInducePiece) z =
          if hz : ¬ P z then endCount L₂ ⟨z, hz⟩ else 0 :=
        endCount_map_liftInduce (S := {x : V | ¬ P x}) L₂ z
      conv_lhs at hmap =>
        rw [hL₂_eq, List.map_append, List.map_cons, endCount_append, endCount_cons_split]
      have hR₂ : endCount R₂ z =
          endCount (A₂.map liftInducePiece) z + endCount (B₂.map liftInducePiece) z := by
        simp only [R₂, List.map_append, endCount_append]
      omega
    omega
  refine ⟨L, ⟨hL_disj, hL_union⟩, hlen, ?_, ?_, ?_, ?_⟩
  · have h := hend_formula u
    have huv_ne : u ≠ v := hbr.1.ne
    simp [hu, huv_ne] at h; exact h
  · have h := hend_formula v
    have hvu_ne : v ≠ u := hbr.1.ne.symm
    simp [hv, hvu_ne] at h; exact h
  · intro x hxu
    have h := hend_formula x.1
    have hxv : x.1 ≠ v := fun heq => hv (heq ▸ x.2)
    simp [x.2, hxu, hxv] at h; exact h
  · intro x hxv
    have h := hend_formula x.1
    have hxu : x.1 ≠ u := fun heq => x.2 (heq ▸ hu)
    simp [x.2, hxu, hxv] at h; exact h

/-- **Unconditional `HasCleanPair` Lift across an Even-Degree Cut-Edge (`C2`):** -/
theorem hasCleanPair_bp_C2_bridge_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hbr : IsEvenBridge G u v)
    (P : V → Prop) [DecidablePred P]
    (hu : P u) (hv : ¬ P v)
    (hsep : ∀ x y : V, G.Adj x y → P x → ¬ P y → x = u ∧ y = v)
    [DecidableRel (G.induce {x : V | P x}).Adj]
    [DecidableRel (G.induce {x : V | ¬ P x}).Adj]
    (hcp₁ : HasCleanPair (G.induce {x : V | P x}))
    (hcp₂ : HasCleanPair (G.induce {x : V | ¬ P x})) :
    HasCleanPair G := by
  let G₁ := G.induce {x : V | P x}
  let G₂ := G.induce {x : V | ¬ P x}
  have hdeg₁ := induce_degree_of_bridge_left P hbr.1 hu hv hsep
  have hdeg₂ := induce_degree_of_bridge_right P hbr.1 hu hv hsep
  have hu_odd : Odd (G₁.degree ⟨u, hu⟩) := by
    have h1 : G₁.degree ⟨u, hu⟩ + 1 = G.degree u := hdeg₁.1
    obtain ⟨k, hk⟩ := hbr.2.1; exact ⟨k - 1, by omega⟩
  have hv_odd : Odd (G₂.degree ⟨v, hv⟩) := by
    have h2 : G₂.degree ⟨v, hv⟩ + 1 = G.degree v := hdeg₂.1
    obtain ⟨k, hk⟩ := hbr.2.2.1; exact ⟨k - 1, by omega⟩
  have lift_clean : ∀ {L₁ L₂}, IsCleanDecomp G₁ L₁ → IsCleanDecomp G₂ L₂ →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
        (∀ z : V, z ∈ evenSupport G L →
          (∃ hx : P z, ⟨z, hx⟩ ∈ evenSupport G₁ L₁) ∨
          (∃ hx : ¬ P z, ⟨z, hx⟩ ∈ evenSupport G₂ L₂)) := by
    intro L₁ L₂ h1 h2
    obtain ⟨L, hL, _, heu, hev, hrest₁, hrest₂⟩ :=
      bp_C2_bridge_lift hbr P hu hv hsep h1.1 h2.1
    have hL_u0 : endCount L u = 0 := by have := h1.2.1 ⟨u, hu⟩ hu_odd; omega
    have hL_v0 : endCount L v = 0 := by have := h2.2.1 ⟨v, hv⟩ hv_odd; omega
    have hclean : IsCleanDecomp G L := by
      refine ⟨hL, ?_, ?_⟩
      · intro z hz_odd
        by_cases hz : P z
        · have hzu : z ≠ u := fun h => Nat.not_even_iff_odd.mpr hz_odd (h ▸ hbr.2.1)
          rw [hrest₁ ⟨z, hz⟩ hzu]
          exact h1.2.1 ⟨z, hz⟩ (by rw [hdeg₁.2 ⟨z, hz⟩ hzu]; exact hz_odd)
        · have hzv : z ≠ v := fun h => Nat.not_even_iff_odd.mpr hz_odd (h ▸ hbr.2.2.1)
          rw [hrest₂ ⟨z, hz⟩ hzv]
          exact h2.2.1 ⟨z, hz⟩ (by rw [hdeg₂.2 ⟨z, hz⟩ hzv]; exact hz_odd)
      · intro z hz_ev
        by_cases hzu : z = u
        · subst hzu; exact Or.inl hL_u0
        · by_cases hzv : z = v
          · subst hzv; exact Or.inl hL_v0
          · by_cases hz : P z
            · rw [hrest₁ ⟨z, hz⟩ hzu]
              exact h1.2.2 ⟨z, hz⟩ (by rw [hdeg₁.2 ⟨z, hz⟩ hzu]; exact hz_ev)
            · rw [hrest₂ ⟨z, hz⟩ hzv]
              exact h2.2.2 ⟨z, hz⟩ (by rw [hdeg₂.2 ⟨z, hz⟩ hzv]; exact hz_ev)
    refine ⟨L, hclean, ?_⟩
    intro z hz_es
    rw [mem_evenSupport] at hz_es
    have hzu : z ≠ u := fun h => by rw [h, hL_u0] at hz_es; omega
    have hzv : z ≠ v := fun h => by rw [h, hL_v0] at hz_es; omega
    by_cases hz : P z
    · refine Or.inl ⟨hz, mem_evenSupport.mpr ⟨?_, ?_⟩⟩
      · rw [hdeg₁.2 ⟨z, hz⟩ hzu]; exact hz_es.1
      · rw [← hrest₁ ⟨z, hz⟩ hzu]; exact hz_es.2
    · refine Or.inr ⟨hz, mem_evenSupport.mpr ⟨?_, ?_⟩⟩
      · rw [hdeg₂.2 ⟨z, hz⟩ hzv]; exact hz_es.1
      · rw [← hrest₂ ⟨z, hz⟩ hzv]; exact hz_es.2
  obtain ⟨L₁a, L₁b, h1a, h1b, hdisj₁⟩ := hcp₁
  obtain ⟨L₂a, L₂b, h2a, h2b, hdisj₂⟩ := hcp₂
  obtain ⟨La, hca, hsub_a⟩ := lift_clean h1a h2a
  obtain ⟨Lb, hcb, hsub_b⟩ := lift_clean h1b h2b
  refine ⟨La, Lb, hca, hcb, Finset.disjoint_left.mpr ?_⟩
  intro z hza hzb
  rcases hsub_a z hza with ⟨hz, h1⟩ | ⟨hz, h2⟩
  · rcases hsub_b z hzb with ⟨hz', h1'⟩ | ⟨hz', _⟩
    · exact Finset.disjoint_left.mp hdisj₁ h1 h1'
    · exact hz' hz
  · rcases hsub_b z hzb with ⟨hz', _⟩ | ⟨hz', h2'⟩
    · exact hz hz'
    · exact Finset.disjoint_left.mp hdisj₂ h2 h2'

/- ### Section 3: `C3` — Adjacent Degree-4 Edge with Two Common Neighbors -/

/-- The reduced graph on `V \ {u, v}` for Configuration `C3` (adding `s(t₃, c₂)` and `s(c₁, w₃)`). -/
def bpC3Graph {V : Type*} (G : SimpleGraph V) (u v c₁ c₂ t₃ w₃ : V)
    (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃) : SimpleGraph {z : V // z ≠ u ∧ z ≠ v} where
  Adj x y := G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(t₃, c₂) ∨ s(x.1, y.1) = s(c₁, w₃)
  symm := ⟨by
    intro x y h
    rcases h with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h2))
    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h3))⟩
  loopless := ⟨by
    intro x h
    rcases h with h1 | h2 | h3
    · exact G.loopless.irrefl x.1 h1
    · rcases pair_eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ht₃c₂ (h1'.symm.trans h2')
      · exact ht₃c₂ (h2'.symm.trans h1')
    · rcases pair_eq_iff.mp h3 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hc₁w₃ (h1'.symm.trans h2')
      · exact hc₁w₃ (h2'.symm.trans h1')⟩

/-- `bpC3Graph` NEVER increases vertex degrees (`Δ(G') ≤ Δ(G)`)! -/
theorem bpC3Graph_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃)
    (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    [DecidableRel (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Adj]
    (x : {z : V // z ≠ u ∧ z ≠ v}) :
    (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).degree x ≤ G.degree x.1 := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  have hNu_card : ({v, c₁, c₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, c₁, c₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hdu := card_four_finset_distinct hNu_card
  have hdv := card_four_finset_distinct hNv_card
  have hcard : (G'.neighborFinset x).card = ((G'.neighborFinset x).image Subtype.val).card :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hcard]
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hsub_base : ∀ (extra : Finset V),
      (∀ z ∈ (G'.neighborFinset x).image Subtype.val,
        z ∈ ((G.neighborFinset x.1).erase u).erase v ∪ extra) →
      ((G'.neighborFinset x).image Subtype.val).card ≤
        (((G.neighborFinset x.1).erase u).erase v).card + extra.card := fun extra h =>
    (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have hmem_core : ∀ z ∈ (G'.neighborFinset x).image Subtype.val,
      z ∈ ((G.neighborFinset x.1).erase u).erase v ∨
      s(x.1, z) = s(t₃, c₂) ∨ s(x.1, z) = s(c₁, w₃) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hy' : G'.Adj x y := (mem_neighborFinset G' x y).mp hy
    rcases hy' with hG | h1 | h2
    · exact Or.inl (Finset.mem_erase.mpr ⟨y.2.2, Finset.mem_erase.mpr ⟨y.2.1,
        (mem_neighborFinset G x.1 y.1).mpr hG⟩⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  have hu_in_of : ∀ (h : G.Adj x.1 u),
      (((G.neighborFinset x.1).erase u).erase v).card + 1 ≤ (G.neighborFinset x.1).card := by
    intro h
    have hm : u ∈ G.neighborFinset x.1 := (mem_neighborFinset G x.1 u).mpr h
    have h1 : (((G.neighborFinset x.1).erase u).erase v).card ≤ ((G.neighborFinset x.1).erase u).card :=
      Finset.card_erase_le
    rw [Finset.card_erase_of_mem hm] at h1
    have hpos : 0 < (G.neighborFinset x.1).card := Finset.card_pos.mpr ⟨u, hm⟩
    omega
  have hv_in_of : ∀ (h : G.Adj x.1 v),
      (((G.neighborFinset x.1).erase u).erase v).card + 1 ≤ (G.neighborFinset x.1).card := by
    intro h
    have hm : v ∈ (G.neighborFinset x.1).erase u :=
      Finset.mem_erase.mpr ⟨huv.ne.symm, (mem_neighborFinset G x.1 v).mpr h⟩
    have h1 : (((G.neighborFinset x.1).erase u).erase v).card + 1 = ((G.neighborFinset x.1).erase u).card := by
      rw [Finset.card_erase_of_mem hm]
      have hpos : 0 < ((G.neighborFinset x.1).erase u).card := Finset.card_pos.mpr ⟨v, hm⟩
      omega
    have h2 : ((G.neighborFinset x.1).erase u).card ≤ (G.neighborFinset x.1).card := Finset.card_erase_le
    omega
  by_cases hxt₃ : x.1 = t₃
  · have hle := hsub_base {c₂} (fun z hz => by
      rcases hmem_core z hz with h0 | h1 | h2
      · exact Finset.mem_union_left _ h0
      · rw [hxt₃] at h1
        rcases pair_eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨h', _⟩
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact absurd h' ht₃c₂
      · rw [hxt₃] at h2
        rcases pair_eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩
        · exact absurd h'.symm hdu.2.2.2.2.1
        · exact absurd h' htw)
    simp only [Finset.card_singleton] at hle
    exact hle.trans (hu_in_of (hxt₃ ▸ (hu_adj t₃ (by simp)).symm))
  · by_cases hxc₂ : x.1 = c₂
    · have hle := hsub_base {t₃} (fun z hz => by
        rcases hmem_core z hz with h0 | h1 | h2
        · exact Finset.mem_union_left _ h0
        · rw [hxc₂] at h1
          rcases pair_eq_iff.mp h1 with ⟨h', _⟩ | ⟨_, rfl⟩
          · exact absurd h'.symm ht₃c₂
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · rw [hxc₂] at h2
          rcases pair_eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩
          · exact absurd h'.symm hdu.2.2.2.1
          · exact absurd h' hdv.2.2.2.2.2)
      simp only [Finset.card_singleton] at hle
      exact hle.trans (hu_in_of (hxc₂ ▸ (hu_adj c₂ (by simp)).symm))
    · by_cases hxc₁ : x.1 = c₁
      · have hle := hsub_base {w₃} (fun z hz => by
          rcases hmem_core z hz with h0 | h1 | h2
          · exact Finset.mem_union_left _ h0
          · rw [hxc₁] at h1
            rcases pair_eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
            · exact absurd h' hdu.2.2.2.2.1
            · exact absurd h' hdu.2.2.2.1
          · rw [hxc₁] at h2
            rcases pair_eq_iff.mp h2 with ⟨_, rfl⟩ | ⟨h', _⟩
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact absurd h' hc₁w₃)
        simp only [Finset.card_singleton] at hle
        exact hle.trans (hv_in_of (hxc₁ ▸ (hv_adj c₁ (by simp)).symm))
      · by_cases hxw₃ : x.1 = w₃
        · have hle := hsub_base {c₁} (fun z hz => by
            rcases hmem_core z hz with h0 | h1 | h2
            · exact Finset.mem_union_left _ h0
            · rw [hxw₃] at h1
              rcases pair_eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
              · exact absurd h'.symm htw
              · exact absurd h'.symm hdv.2.2.2.2.2
            · rw [hxw₃] at h2
              rcases pair_eq_iff.mp h2 with ⟨h', _⟩ | ⟨_, rfl⟩
              · exact absurd h'.symm hc₁w₃
              · exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
          simp only [Finset.card_singleton] at hle
          exact hle.trans (hv_in_of (hxw₃ ▸ (hv_adj w₃ (by simp)).symm))
        · have hle := hsub_base ∅ (fun z hz => by
            rcases hmem_core z hz with h0 | h1 | h2
            · exact Finset.mem_union_left _ h0
            · rcases pair_eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
              · exact absurd h' hxt₃
              · exact absurd h' hxc₂
            · rcases pair_eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩
              · exact absurd h' hxc₁
              · exact absurd h' hxw₃)
          simp only [Finset.card_empty, add_zero] at hle
          exact hle.trans (Finset.card_erase_le.trans Finset.card_erase_le)

/-- **Theorem (`bp_C3_deg4_edge_two_common_lift`):**
Given a Configuration `C3` edge `u - v` (`d(u) = d(v) = 4`, 2 common neighbors `c₁, c₂`, distinct
external neighbors `t₃ ≠ w₃`), ANY path-list decomposition `L'` of `bpC3Graph` lifts to a
path-list decomposition `Q :: L_sub` of `G` with:
- `(Q :: L_sub).length = L'.length + 1`,
- `Q.fst = (if G.Adj t₃ c₂ then t₃ else c₂)` and `Q.snd = (if G.Adj c₁ w₃ then w₃ else c₁)`,
- exact `endCount` accounting at every vertex (`u ↦ 0`, `v ↦ 0`, `q₁ ↦ +1`, `q₂ ↦ +1`, rest
  unchanged)! -/
theorem bp_C3_deg4_edge_two_common_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃)
    (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L') :
    ∃ (Q : PathPiece G) (L_sub : List (PathPiece G)),
      IsPathListDecomp G (Q :: L_sub) ∧
      L_sub.length = L'.length ∧
      Q.fst = (if G.Adj t₃ c₂ then t₃ else c₂) ∧
      Q.snd = (if G.Adj c₁ w₃ then w₃ else c₁) ∧
      endCount (Q :: L_sub) u = 0 ∧
      endCount (Q :: L_sub) v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount (Q :: L_sub) z.1 = endCount L' z +
          (if z.1 = (if G.Adj t₃ c₂ then t₃ else c₂) then 1 else 0) +
          (if z.1 = (if G.Adj c₁ w₃ then w₃ else c₁) then 1 else 0)) := by
  have hNu_card : ({v, c₁, c₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, c₁, c₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hdu := card_four_finset_distinct hNu_card
  have hdv := card_four_finset_distinct hNv_card
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hut₃ : G.Adj u t₃ := hu_adj t₃ (by simp)
  have huc₂ : G.Adj u c₂ := hu_adj c₂ (by simp)
  have huc₁ : G.Adj u c₁ := hu_adj c₁ (by simp)
  have hvc₁ : G.Adj v c₁ := hv_adj c₁ (by simp)
  have hvc₂ : G.Adj v c₂ := hv_adj c₂ (by simp)
  have hvw₃ : G.Adj v w₃ := hv_adj w₃ (by simp)
  have he12 : s(t₃, c₂) ≠ s(c₁, w₃) := by
    intro h; rcases pair_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hdu.2.2.2.2.1 h1.symm
    · exact htw h1
  obtain ⟨L_sub, hL_len, hL_disj, hL_union, hL_end, hL_u0, hL_v0⟩ :=
    double_subdivide_pathList huv.ne hut₃ huc₂ hvc₁ hvw₃ ht₃c₂ hc₁w₃ he12
      ⟨hut₃.ne.symm, hdu.2.2.1.symm⟩ ⟨huc₂.ne.symm, hdu.2.1.symm⟩
      ⟨huc₁.ne.symm, hdu.1.symm⟩ ⟨hdv.2.2.1.symm, hvw₃.ne.symm⟩
      (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) (fun _ _ => Iff.rfl) hL'
  -- Build the new simple path `Q` covering `{s(c₂, v), s(v, u), s(u, c₁)}` plus whichever of
  -- `{s(t₃, c₂), s(c₁, w₃)}` are real edges of `G`!
  let base : G.Walk c₂ c₁ := Walk.cons hvc₂.symm (Walk.cons huv.symm (Walk.cons huc₁ Walk.nil))
  have hbase_path : base.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [base, Walk.support_cons, hdu.2.1.symm, huc₂.ne.symm, hdu.2.2.2.1.symm,
      huv.ne.symm, hdu.1, huc₁.ne]
  have hQ_exists : ∃ Q : PathPiece G,
      Q.fst = (if G.Adj t₃ c₂ then t₃ else c₂) ∧
      Q.snd = (if G.Adj c₁ w₃ then w₃ else c₁) ∧
      Q.walk.toSubgraph.edgeSet =
        {s(c₂, v), s(v, u), s(u, c₁)} ∪
          (if G.Adj t₃ c₂ then {s(t₃, c₂)} else ∅) ∪
          (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) := by
    by_cases h1 : G.Adj t₃ c₂ <;> by_cases h2 : G.Adj c₁ w₃
    · let w : G.Walk t₃ w₃ :=
        Walk.cons h1 (Walk.cons hvc₂.symm (Walk.cons huv.symm (Walk.cons huc₁ (Walk.cons h2 Walk.nil))))
      have hw_path : w.IsPath := by
        refine Walk.IsPath.mk' ?_
        simp [w, Walk.support_cons, ht₃c₂, hdu.2.2.1.symm, hut₃.ne.symm, hdu.2.2.2.2.1.symm,
          htw, hdu.2.1.symm, huc₂.ne.symm, hdu.2.2.2.1.symm, hdv.2.2.2.2.2, huv.ne.symm, hdu.1,
          hvw₃.ne, huc₁.ne, hdv.2.2.1, hc₁w₃]
      refine ⟨⟨t₃, w₃, w, hw_path, htw⟩, by simp [h1], by simp [h2], ?_⟩
      ext e
      simp only [w, h1, h2, ↓reduceIte, edgeSet_cons_eq, edgeSet_nil_eq, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false, Set.mem_union, Set.mem_singleton_iff]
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
    · let w : G.Walk t₃ c₁ := Walk.cons h1 base
      have hw_path : w.IsPath := Walk.IsPath.cons hbase_path (by
        simp [base, Walk.support_cons, ht₃c₂, hdu.2.2.1.symm, hut₃.ne.symm, hdu.2.2.2.2.1.symm])
      refine ⟨⟨t₃, c₁, w, hw_path, hdu.2.2.2.2.1.symm⟩, by simp [h1], by simp [h2], ?_⟩
      ext e
      simp only [w, base, h1, h2, ↓reduceIte, edgeSet_cons_eq, edgeSet_nil_eq, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false, Set.mem_union, Set.mem_singleton_iff]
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
    · let w : G.Walk c₂ w₃ :=
        Walk.cons hvc₂.symm (Walk.cons huv.symm (Walk.cons huc₁ (Walk.cons h2 Walk.nil)))
      have hw_path : w.IsPath := by
        refine Walk.IsPath.mk' ?_
        simp [w, Walk.support_cons, hdu.2.1.symm, huc₂.ne.symm, hdu.2.2.2.1.symm,
          hdv.2.2.2.2.2, huv.ne.symm, hdu.1, hvw₃.ne, huc₁.ne, hdv.2.2.1, hc₁w₃]
      refine ⟨⟨c₂, w₃, w, hw_path, hdv.2.2.2.2.2⟩, by simp [h1], by simp [h2], ?_⟩
      ext e
      simp only [w, h1, h2, ↓reduceIte, edgeSet_cons_eq, edgeSet_nil_eq, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false, Set.mem_union, Set.mem_singleton_iff]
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
    · refine ⟨⟨c₂, c₁, base, hbase_path, hdu.2.2.2.1.symm⟩, by simp [h1], by simp [h2], ?_⟩
      ext e
      simp only [base, h1, h2, ↓reduceIte, edgeSet_cons_eq, edgeSet_nil_eq, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false, Set.mem_union, Set.mem_singleton_iff]
  obtain ⟨Q, hQ_fst, hQ_snd, hQ_edge⟩ := hQ_exists
  -- Verify `Q` is edge-disjoint from `L_sub` and `edgeUnion (Q :: L_sub) = G.edgeSet`!
  have hQ_disj_Lsub : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L_sub) := by
    rw [hQ_edge, hL_union, Set.disjoint_left]
    intro e heQ heL
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq] at heQ heL
    rcases heQ with ((rfl | rfl | rfl) | h1) | h2
    · rcases heL with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
      · exact hnotuv (Or.inr (Sym2.mem_mk_right c₂ v))
      · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact huv.ne.symm h'
        · exact hdu.2.2.1 h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact huc₂.ne.symm h'
        · exact huv.ne.symm h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hdu.2.2.2.1.symm h'
        · exact hdu.1 h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hdu.2.1.symm h'
        · exact hdv.2.2.2.2.2 h'
    · rcases heL with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
      · exact hnotuv (Or.inl (Sym2.mem_mk_right v u))
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hdu.2.2.1 h'
        · exact huv.ne.symm h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv.ne.symm h'
        · exact hdu.2.1 h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hdu.1 h'
        · exact huc₁.ne h'
      · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact hdv.2.2.1 h'
        · exact huv.ne h'
    · rcases heL with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
      · exact hnotuv (Or.inl (Sym2.mem_mk_left u c₁))
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hut₃.ne h'
        · exact hdu.2.2.2.2.1 h'
      · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hdu.2.2.2.1 h'
        · exact huc₂.ne h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huc₁.ne h'
        · exact huv.ne h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv.ne h'
        · exact hdv.2.2.1 h'
    · split_ifs at h1 with ha
      · rw [Set.mem_singleton_iff] at h1; subst h1
        rcases heL with ⟨_, hne⟩ | (h | h | h | h)
        · exact hne (Or.inl rfl)
        · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact huc₂.ne.symm h'
          · exact ht₃c₂ h'.symm
        · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hut₃.ne.symm h'
          · exact huc₂.ne.symm h'
        · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact hdu.2.1.symm h'
          · exact hdu.2.2.2.1 h'.symm
        · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hdu.2.2.1.symm h'
          · exact hdu.2.1.symm h'
      · exact h1
    · split_ifs at h2 with ha
      · rw [Set.mem_singleton_iff] at h2; subst h2
        rcases heL with ⟨_, hne⟩ | (h | h | h | h)
        · exact hne (Or.inr rfl)
        · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hdv.2.2.1.symm h'
          · exact huc₁.ne.symm h'
        · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact huc₁.ne.symm h'
          · exact hdv.2.2.1.symm h'
        · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hvw₃.ne.symm h'
          · exact hdu.1.symm h'
        · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hdu.1.symm h'
          · exact hvw₃.ne.symm h'
      · exact h2
  have hQL_disj : PairwiseEdgeDisj (Q :: L_sub) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => ?_, hL_disj⟩
    exact Set.disjoint_of_subset_right
      (Set.subset_biUnion_of_mem (u := fun P : PathPiece G => P.walk.toSubgraph.edgeSet) hP)
      hQ_disj_Lsub
  have hQL_union : edgeUnion (Q :: L_sub) = G.edgeSet := by
    have hcons : edgeUnion (Q :: L_sub) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L_sub := by
      ext e; simp [edgeUnion]
    rw [hcons, hQ_edge, hL_union]
    ext e
    constructor
    · rintro (heQ | heL)
      · exact Q.walk.toSubgraph.edgeSet_subset (hQ_edge ▸ heQ)
      · rcases heL with ⟨⟨heG, _⟩, _⟩ | (rfl | rfl | rfl | rfl)
        · exact heG
        · exact hut₃.symm
        · exact huc₂
        · exact hvc₁.symm
        · exact hvw₃
    · intro heG
      by_cases huv_in : u ∈ e ∨ v ∈ e
      · rcases huv_in with hu_in | hv_in
        · induction e using Sym2.ind with | _ x y =>
          have hxy : G.Adj x y := heG
          have hinc : ∀ a b, G.Adj a b → a = u →
              s(a, b) ∈ ({s(c₂, v), s(v, u), s(u, c₁)} : Set (Sym2 V)) ∪
                (if G.Adj t₃ c₂ then {s(t₃, c₂)} else ∅) ∪
                (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) ∨
              s(a, b) ∈ ((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) \ {s(t₃, c₂), s(c₁, w₃)}) ∪
                {s(t₃, u), s(u, c₂), s(c₁, v), s(v, w₃)} := by
            intro a b hab ha; subst a
            have hb : b ∈ ({v, c₁, c₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u b).mpr hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          rcases Sym2.mem_iff.mp hu_in with hu_x | hu_y
          · exact hinc x y hxy hu_x.symm
          · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x hxy.symm hu_y.symm
        · induction e using Sym2.ind with | _ x y =>
          have hxy : G.Adj x y := heG
          have hinc : ∀ a b, G.Adj a b → a = v →
              s(a, b) ∈ ({s(c₂, v), s(v, u), s(u, c₁)} : Set (Sym2 V)) ∪
                (if G.Adj t₃ c₂ then {s(t₃, c₂)} else ∅) ∪
                (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) ∨
              s(a, b) ∈ ((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) \ {s(t₃, c₂), s(c₁, w₃)}) ∪
                {s(t₃, u), s(u, c₂), s(c₁, v), s(v, w₃)} := by
            intro a b hab ha; subst a
            have hb : b ∈ ({u, c₁, c₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v b).mpr hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          rcases Sym2.mem_iff.mp hv_in with hv_x | hv_y
          · exact hinc x y hxy hv_x.symm
          · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x hxy.symm hv_y.symm
      · by_cases he1 : e = s(t₃, c₂)
        · subst he1; left; left; right
          have h1 : G.Adj t₃ c₂ := heG
          simp [h1]
        · by_cases he2 : e = s(c₁, w₃)
          · subst he2; left; right
            have h2 : G.Adj c₁ w₃ := heG
            simp [h2]
          · right; left; exact ⟨⟨heG, huv_in⟩, by simp [he1, he2]⟩
  have hq1_ne_uv : (if G.Adj t₃ c₂ then t₃ else c₂) ≠ u ∧ (if G.Adj t₃ c₂ then t₃ else c₂) ≠ v := by
    split_ifs
    · exact ⟨hut₃.ne.symm, hdu.2.2.1.symm⟩
    · exact ⟨huc₂.ne.symm, hdu.2.1.symm⟩
  have hq2_ne_uv : (if G.Adj c₁ w₃ then w₃ else c₁) ≠ u ∧ (if G.Adj c₁ w₃ then w₃ else c₁) ≠ v := by
    split_ifs
    · exact ⟨hdv.2.2.1.symm, hvw₃.ne.symm⟩
    · exact ⟨huc₁.ne.symm, hdu.1.symm⟩
  refine ⟨Q, L_sub, ⟨hQL_disj, hQL_union⟩, hL_len, hQ_fst, hQ_snd, ?_, ?_, ?_⟩
  · rw [endCount_cons_split, hQ_fst, hQ_snd, hL_u0]
    simp [hq1_ne_uv.1.symm, hq2_ne_uv.1.symm]
  · rw [endCount_cons_split, hQ_fst, hQ_snd, hL_v0]
    simp [hq1_ne_uv.2.symm, hq2_ne_uv.2.symm]
  · intro z
    rw [endCount_cons_split, hQ_fst, hQ_snd, hL_end z]
    omega

/- ### Section 4: `C4` — Adjacent Degree-4 Edge with Non-Adjacent Neighbor Pairs -/

/-- The reduced graph on `V \ {u, v}` for Configuration `C4` (adding non-edges `s(t₁, t₂)` and
`s(w₁, w₂)`). -/
def bpC4Graph {V : Type*} (G : SimpleGraph V) (u v t₁ t₂ w₁ w₂ : V)
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂) : SimpleGraph {z : V // z ≠ u ∧ z ≠ v} where
  Adj x y := G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(t₁, t₂) ∨ s(x.1, y.1) = s(w₁, w₂)
  symm := ⟨by
    intro x y h
    rcases h with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h2))
    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h3))⟩
  loopless := ⟨by
    intro x h
    rcases h with h1 | h2 | h3
    · exact G.loopless.irrefl x.1 h1
    · rcases pair_eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ht₁₂ (h1'.symm.trans h2')
      · exact ht₁₂ (h2'.symm.trans h1')
    · rcases pair_eq_iff.mp h3 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hw₁₂ (h1'.symm.trans h2')
      · exact hw₁₂ (h2'.symm.trans h1')⟩

/-- Exact degree formula for `bpC4Graph`: `t₃` and `w₃` drop degree by 1, and every other vertex
preserves its exact degree! In particular `Δ(G') ≤ Δ(G)`. -/
theorem bpC4Graph_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (_htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (x : {z : V // z ≠ u ∧ z ≠ v}) :
    (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).degree x +
      (if x.1 = t₃ then 1 else 0) + (if x.1 = w₃ then 1 else 0) = G.degree x.1 := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hdu := card_four_finset_distinct hNu_card
  have hdv := card_four_finset_distinct hNv_card
  have hu_adj_iff : ∀ z : V, G.Adj x.1 u ↔ x.1 = t₁ ∨ x.1 = t₂ ∨ x.1 = t₃ := by
    intro _
    rw [adj_comm, ← mem_neighborFinset, hNu]
    simp [x.2.2]
  have hv_adj_iff : ∀ z : V, G.Adj x.1 v ↔ x.1 = w₁ ∨ x.1 = w₂ ∨ x.1 = w₃ := by
    intro _
    rw [adj_comm, ← mem_neighborFinset, hNv]
    simp [x.2.1]
  have hcard : (G'.neighborFinset x).card = ((G'.neighborFinset x).image Subtype.val).card :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hcard]
  -- Partition `G'.neighborFinset x` image into `base := ((N_G x) \ {u, v})` plus disjoint new edges
  let base : Finset V := ((G.neighborFinset x.1).erase u).erase v
  let addU : Finset V := if x.1 = t₁ then {t₂} else if x.1 = t₂ then {t₁} else ∅
  let addV : Finset V := if x.1 = w₁ then {w₂} else if x.1 = w₂ then {w₁} else ∅
  have himg : (G'.neighborFinset x).image Subtype.val = base ∪ addU ∪ addV := by
    ext z
    simp only [Finset.mem_image, Finset.mem_union, mem_neighborFinset, base, Finset.mem_erase,
      Subtype.exists]
    constructor
    · rintro ⟨z', ⟨hzu, hzv⟩, hadj, rfl⟩
      rcases hadj with hG | h1 | h2
      · exact Or.inl (Or.inl ⟨hzv, hzu, hG⟩)
      · rcases pair_eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr (by simp [addU]))
        · exact Or.inl (Or.inr (by simp [addU, ht₁₂.symm]))
      · rcases pair_eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (by simp [addV])
        · exact Or.inr (by simp [addV, hw₁₂.symm])
    · rintro ((⟨hzv, hzu, hG⟩ | hU) | hV)
      · exact ⟨z, ⟨hzu, hzv⟩, Or.inl hG, rfl⟩
      · dsimp only [addU] at hU
        split_ifs at hU with h1 h2
        · rw [Finset.mem_singleton] at hU; subst z
          have hz_ne : t₂ ≠ u ∧ t₂ ≠ v := ⟨by
            have := (mem_neighborFinset G u t₂).mp (hNu ▸ by simp); exact this.ne.symm, hdu.2.1.symm⟩
          exact ⟨t₂, hz_ne, Or.inr (Or.inl (by rw [h1])), rfl⟩
        · rw [Finset.mem_singleton] at hU; subst z
          have hz_ne : t₁ ≠ u ∧ t₁ ≠ v := ⟨by
            have := (mem_neighborFinset G u t₁).mp (hNu ▸ by simp); exact this.ne.symm, hdu.1.symm⟩
          exact ⟨t₁, hz_ne, Or.inr (Or.inl (by rw [h2, Sym2.eq_swap])), rfl⟩
        · exact absurd hU (Finset.notMem_empty _)
      · dsimp only [addV] at hV
        split_ifs at hV with h1 h2
        · rw [Finset.mem_singleton] at hV; subst z
          have hz_ne : w₂ ≠ u ∧ w₂ ≠ v := ⟨hdv.2.1.symm, by
            have := (mem_neighborFinset G v w₂).mp (hNv ▸ by simp); exact this.ne.symm⟩
          exact ⟨w₂, hz_ne, Or.inr (Or.inr (by rw [h1])), rfl⟩
        · rw [Finset.mem_singleton] at hV; subst z
          have hz_ne : w₁ ≠ u ∧ w₁ ≠ v := ⟨hdv.1.symm, by
            have := (mem_neighborFinset G v w₁).mp (hNv ▸ by simp); exact this.ne.symm⟩
          exact ⟨w₁, hz_ne, Or.inr (Or.inr (by rw [h2, Sym2.eq_swap])), rfl⟩
        · exact absurd hV (Finset.notMem_empty _)
  have hdisj_bU : Disjoint base addU := by
    rw [Finset.disjoint_left]; intro z hz hU
    have hxz : G.Adj x.1 z := (mem_neighborFinset G x.1 z).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    dsimp only [addU] at hU
    split_ifs at hU with h1 h2
    · rw [Finset.mem_singleton] at hU; subst hU; exact hnt (h1 ▸ hxz)
    · rw [Finset.mem_singleton] at hU; subst hU; exact hnt (h2 ▸ hxz).symm
    · exact absurd hU (Finset.notMem_empty _)
  have hdisj_bV : Disjoint base addV := by
    rw [Finset.disjoint_left]; intro z hz hV
    have hxz : G.Adj x.1 z := (mem_neighborFinset G x.1 z).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    dsimp only [addV] at hV
    split_ifs at hV with h1 h2
    · rw [Finset.mem_singleton] at hV; subst hV; exact hnw (h1 ▸ hxz)
    · rw [Finset.mem_singleton] at hV; subst hV; exact hnw (h2 ▸ hxz).symm
    · exact absurd hV (Finset.notMem_empty _)
  have hdisj_UV : Disjoint addU addV := by
    rw [Finset.disjoint_left]; intro z hU hV
    dsimp only [addU] at hU; dsimp only [addV] at hV
    split_ifs at hU with hu1 hu2 <;> split_ifs at hV with hv1 hv2
    · rw [Finset.mem_singleton] at hU hV; subst hU; exact he12 (by rw [← hu1, hv1, hV])
    · rw [Finset.mem_singleton] at hU hV; subst hU; exact he12 (by rw [← hu1, hv2, hV, Sym2.eq_swap])
    · exact absurd hV (Finset.notMem_empty _)
    · rw [Finset.mem_singleton] at hU hV; subst hU; exact he12 (by rw [← hu2, hv1, hV, Sym2.eq_swap])
    · rw [Finset.mem_singleton] at hU hV; subst hU; exact he12 (by rw [← hu2, hv2, hV])
    · exact absurd hV (Finset.notMem_empty _)
    · exact absurd hU (Finset.notMem_empty _)
    · exact absurd hU (Finset.notMem_empty _)
    · exact absurd hU (Finset.notMem_empty _)
  have hcard_img : (base ∪ addU ∪ addV).card = base.card + addU.card + addV.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_bV, hdisj_UV⟩),
      Finset.card_union_of_disjoint hdisj_bU]
  have hbase_card : base.card + (if G.Adj x.1 u then 1 else 0) + (if G.Adj x.1 v then 1 else 0) =
      (G.neighborFinset x.1).card := by
    dsimp only [base]
    by_cases hxu : G.Adj x.1 u
    · have hmu : u ∈ G.neighborFinset x.1 := (mem_neighborFinset G x.1 u).mpr hxu
      by_cases hxv : G.Adj x.1 v
      · have hmv : v ∈ (G.neighborFinset x.1).erase u :=
          Finset.mem_erase.mpr ⟨huv.ne.symm, (mem_neighborFinset G x.1 v).mpr hxv⟩
        rw [if_pos hxu, if_pos hxv, Finset.card_erase_of_mem hmv, Finset.card_erase_of_mem hmu]
        have hpos1 : 0 < ((G.neighborFinset x.1).erase u).card := Finset.card_pos.mpr ⟨v, hmv⟩
        have hpos2 : 0 < (G.neighborFinset x.1).card := Finset.card_pos.mpr ⟨u, hmu⟩
        rw [Finset.card_erase_of_mem hmu] at hpos1
        omega
      · have hmv : v ∉ (G.neighborFinset x.1).erase u :=
          fun h => hxv ((mem_neighborFinset G x.1 v).mp (Finset.mem_of_mem_erase h))
        rw [if_pos hxu, if_neg hxv, Finset.erase_eq_of_notMem hmv, Finset.card_erase_of_mem hmu]
        have hpos : 0 < (G.neighborFinset x.1).card := Finset.card_pos.mpr ⟨u, hmu⟩
        omega
    · have hmu : u ∉ G.neighborFinset x.1 := fun h => hxu ((mem_neighborFinset G x.1 u).mp h)
      rw [if_neg hxu, Finset.erase_eq_of_notMem hmu]
      by_cases hxv : G.Adj x.1 v
      · have hmv : v ∈ G.neighborFinset x.1 := (mem_neighborFinset G x.1 v).mpr hxv
        rw [if_pos hxv, Finset.card_erase_of_mem hmv]
        have hpos : 0 < (G.neighborFinset x.1).card := Finset.card_pos.mpr ⟨v, hmv⟩
        omega
      · have hmv : v ∉ G.neighborFinset x.1 := fun h => hxv ((mem_neighborFinset G x.1 v).mp h)
        rw [if_neg hxv, Finset.erase_eq_of_notMem hmv]; simp
  have hU_bal : addU.card + (if x.1 = t₃ then 1 else 0) = if G.Adj x.1 u then 1 else 0 := by
    simp only [hu_adj_iff x.1]
    dsimp only [addU]
    by_cases h1 : x.1 = t₁
    · simp [h1, hdu.2.2.2.2.1]
    · by_cases h2 : x.1 = t₂
      · simp [h2, ht₁₂.symm, hdu.2.2.2.2.2]
      · by_cases h3 : x.1 = t₃
        · simp [h3, hdu.2.2.2.2.1.symm, hdu.2.2.2.2.2.symm]
        · simp [h1, h2, h3]
  have hV_bal : addV.card + (if x.1 = w₃ then 1 else 0) = if G.Adj x.1 v then 1 else 0 := by
    simp only [hv_adj_iff x.1]
    dsimp only [addV]
    by_cases h1 : x.1 = w₁
    · simp [h1, hdv.2.2.2.2.1]
    · by_cases h2 : x.1 = w₂
      · simp [h2, hw₁₂.symm, hdv.2.2.2.2.2]
      · by_cases h3 : x.1 = w₃
        · simp [h3, hdv.2.2.2.2.1.symm, hdv.2.2.2.2.2.symm]
        · simp [h1, h2, h3]
  rw [himg, hcard_img]
  omega

/-- **Theorem (`bp_C4_deg4_edge_nonadj_lift`):**
Given a Configuration `C4` edge `u - v` (`d(u) = d(v) = 4`, `¬ G.Adj t₁ t₂`, `¬ G.Adj w₁ w₂`,
`t₃ ≠ w₃`, `s(t₁, t₂) ≠ s(w₁, w₂)`), ANY path-list decomposition `L'` of `bpC4Graph` lifts to a
path-list decomposition `Q :: L_sub` of `G` with:
- `(Q :: L_sub).length = L'.length + 1`,
- `Q = (t₃ → u → v → w₃)` (`Q.fst = t₃`, `Q.snd = w₃`),
- exact `endCount` accounting at every vertex (`u ↦ 0`, `v ↦ 0`, `t₃ ↦ +1`, `w₃ ↦ +1`, rest
  unchanged)! -/
theorem bp_C4_deg4_edge_nonadj_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hL' : IsPathListDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L') :
    ∃ (Q : PathPiece G) (L_sub : List (PathPiece G)),
      IsPathListDecomp G (Q :: L_sub) ∧
      L_sub.length = L'.length ∧
      Q.fst = t₃ ∧ Q.snd = w₃ ∧
      Q.walk.toSubgraph.edgeSet = {s(t₃, u), s(u, v), s(v, w₃)} ∧
      endCount (Q :: L_sub) u = 0 ∧
      endCount (Q :: L_sub) v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount (Q :: L_sub) z.1 = endCount L' z +
          (if z.1 = t₃ then 1 else 0) + (if z.1 = w₃ then 1 else 0)) := by
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hdu := card_four_finset_distinct hNu_card
  have hdv := card_four_finset_distinct hNv_card
  have hu_adj : ∀ z ∈ ({v, t₁, t₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, w₁, w₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hut₁ : G.Adj u t₁ := hu_adj t₁ (by simp)
  have hut₂ : G.Adj u t₂ := hu_adj t₂ (by simp)
  have hut₃ : G.Adj u t₃ := hu_adj t₃ (by simp)
  have hvw₁ : G.Adj v w₁ := hv_adj w₁ (by simp)
  have hvw₂ : G.Adj v w₂ := hv_adj w₂ (by simp)
  have hvw₃ : G.Adj v w₃ := hv_adj w₃ (by simp)
  obtain ⟨L_sub, hL_len, hL_disj, hL_union, hL_end, hL_u0, hL_v0⟩ :=
    double_subdivide_pathList huv.ne hut₁ hut₂ hvw₁ hvw₂ ht₁₂ hw₁₂ he12
      ⟨hut₁.ne.symm, hdu.1.symm⟩ ⟨hut₂.ne.symm, hdu.2.1.symm⟩
      ⟨hdv.1.symm, hvw₁.ne.symm⟩ ⟨hdv.2.1.symm, hvw₂.ne.symm⟩
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) (fun _ _ => Iff.rfl) hL'
  let wQ : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
  have hwQ_path : wQ.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [wQ, Walk.support_cons, hut₃.ne.symm, hdu.2.2.1.symm, htw, huv.ne, hdv.2.2.1, hvw₃.ne]
  let Q : PathPiece G := ⟨t₃, w₃, wQ, hwQ_path, htw⟩
  have hQ_edge : Q.walk.toSubgraph.edgeSet = {s(t₃, u), s(u, v), s(v, w₃)} := by
    ext e
    simp only [Q, wQ, edgeSet_cons_eq, edgeSet_nil_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, or_false]
  have hQ_disj_Lsub : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L_sub) := by
    rw [hQ_edge, hL_union, Set.disjoint_left]
    intro e heQ heL
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq] at heQ heL
    rcases heQ with rfl | rfl | rfl
    · rcases heL with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
      · exact hnotuv (Or.inl (Sym2.mem_mk_right t₃ u))
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hdu.2.2.2.2.1 h'.symm
        · exact hut₁.ne h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hut₃.ne.symm h'
        · exact hdu.2.2.2.2.2 h'.symm
      · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact huv.ne h'
        · exact hdv.1 h'
      · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact hdv.2.1 h'
        · exact huv.ne h'
    · rcases heL with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
      · exact hnotuv (Or.inl (Sym2.mem_mk_left u v))
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hut₁.ne h'
        · exact hdu.1 h'
      · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hdu.2.1 h'
        · exact hut₂.ne h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hdv.1 h'
        · exact huv.ne h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv.ne h'
        · exact hdv.2.1 h'
    · rcases heL with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
      · exact hnotuv (Or.inr (Sym2.mem_mk_left v w₃))
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hdu.1 h'
        · exact huv.ne.symm h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv.ne.symm h'
        · exact hdu.2.1 h'
      · rcases pair_eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hvw₁.ne h'
        · exact hdv.2.2.2.2.1 h'.symm
      · rcases pair_eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hdv.2.2.2.2.2 h'.symm
        · exact hvw₂.ne h'
  have hQL_disj : PairwiseEdgeDisj (Q :: L_sub) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => Set.disjoint_of_subset_right
      (Set.subset_biUnion_of_mem (u := fun P : PathPiece G => P.walk.toSubgraph.edgeSet) hP)
      hQ_disj_Lsub, hL_disj⟩
  have hQL_union : edgeUnion (Q :: L_sub) = G.edgeSet := by
    have hcons : edgeUnion (Q :: L_sub) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L_sub := by
      ext e; simp [edgeUnion]
    rw [hcons, hQ_edge, hL_union]
    ext e
    constructor
    · rintro (heQ | heL)
      · exact Q.walk.toSubgraph.edgeSet_subset (hQ_edge ▸ heQ)
      · rcases heL with ⟨⟨heG, _⟩, _⟩ | (rfl | rfl | rfl | rfl)
        · exact heG
        · exact hut₁.symm
        · exact hut₂
        · exact hvw₁.symm
        · exact hvw₂
    · intro heG
      by_cases huv_in : u ∈ e ∨ v ∈ e
      · rcases huv_in with hu_in | hv_in
        · induction e using Sym2.ind with | _ x y =>
          have hxy : G.Adj x y := heG
          have hinc : ∀ a b, G.Adj a b → a = u →
              s(a, b) ∈ ({s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)) ∨
              s(a, b) ∈ ((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) \ {s(t₁, t₂), s(w₁, w₂)}) ∪
                {s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)} := by
            intro a b hab ha; subst a
            have hb : b ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u b).mpr hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inl Sym2.eq_swap)
          rcases Sym2.mem_iff.mp hu_in with hu_x | hu_y
          · exact hinc x y hxy hu_x.symm
          · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x hxy.symm hu_y.symm
        · induction e using Sym2.ind with | _ x y =>
          have hxy : G.Adj x y := heG
          have hinc : ∀ a b, G.Adj a b → a = v →
              s(a, b) ∈ ({s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)) ∨
              s(a, b) ∈ ((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) \ {s(t₁, t₂), s(w₁, w₂)}) ∪
                {s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)} := by
            intro a b hab ha; subst a
            have hb : b ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v b).mpr hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · exact Or.inl (Or.inr (Or.inr rfl))
          rcases Sym2.mem_iff.mp hv_in with hv_x | hv_y
          · exact hinc x y hxy hv_x.symm
          · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x hxy.symm hv_y.symm
      · right; left
        refine ⟨⟨heG, huv_in⟩, ?_⟩
        rintro (rfl | rfl)
        · exact hnt heG
        · exact hnw heG
  refine ⟨Q, L_sub, ⟨hQL_disj, hQL_union⟩, hL_len, rfl, rfl, hQ_edge, ?_, ?_, ?_⟩
  · rw [endCount_cons_split, hL_u0]
    simp [Q, hut₃.ne, hdv.2.2.1]
  · rw [endCount_cons_split, hL_v0]
    simp [Q, hdu.2.2.1, hvw₃.ne]
  · intro z
    rw [endCount_cons_split, hL_end z]
    change (if z.1 = t₃ then 1 else 0) + (if z.1 = w₃ then 1 else 0) + endCount L' z = _
    omega

/- ### Section 5: Bonamy–Perrett (2019) Lemma 3.2 Structural Dichotomy (`Δ ≤ 5`) -/

/-- `G` is a triangle `K₃`. -/
def IsK3 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 3 ∧ ∀ u v : V, u ≠ v → G.Adj u v

/-- Configuration `C1`: a degree-2 vertex with non-adjacent neighbors. -/
def HasC1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v x y : V, G.degree v = 2 ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y

/-- Configuration `C2`: a cut-edge `u - v` with both endpoints even. -/
def HasC2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v : V, IsEvenBridge G u v

/-- Configuration `C3`: an edge `u - v` with `d(u) = d(v) = 4` and precisely 2 common neighbors. -/
def HasC3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v c₁ c₂ t₃ w₃ : V,
    G.Adj u v ∧ G.degree u = 4 ∧ G.degree v = 4 ∧
    c₁ ≠ c₂ ∧ t₃ ≠ w₃ ∧
    G.neighborFinset u = {v, c₁, c₂, t₃} ∧
    G.neighborFinset v = {u, c₁, c₂, w₃}

/-- Configuration `C4`: an edge `u - v` with `d(u) = d(v) = 4`, non-adjacent neighbor pairs
`(t₁, t₂)` of `u` and `(w₁, w₂)` of `v`, distinct third neighbors `t₃ ≠ w₃`, and
`s(t₁, t₂) ≠ s(w₁, w₂)`. -/
def HasC4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v t₁ t₂ t₃ w₁ w₂ w₃ : V,
    G.Adj u v ∧ G.degree u = 4 ∧ G.degree v = 4 ∧
    G.neighborFinset u = {v, t₁, t₂, t₃} ∧
    G.neighborFinset v = {u, w₁, w₂, w₃} ∧
    ¬ G.Adj t₁ t₂ ∧ ¬ G.Adj w₁ w₂ ∧ t₃ ≠ w₃ ∧ s(t₁, t₂) ≠ s(w₁, w₂)

/-- Configuration `C5`: a triangle `(u, v, w)` with `d(u) = 4` and `d(v), d(w) ∈ {2, 4}`. -/
def HasC5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v w : V,
    G.Adj u v ∧ G.Adj v w ∧ G.Adj w u ∧
    G.degree u = 4 ∧ (G.degree v = 2 ∨ G.degree v = 4) ∧ (G.degree w = 2 ∨ G.degree w = 4)

/-- Every vertex on a cycle `C` in a simple graph `H` has at least two distinct neighbors on `C`. -/
private lemma cycle_vertex_two_nbrs {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {v₀ v : V} {C : H.Walk v₀ v₀} (hC : C.IsCycle) (hv : v ∈ C.support) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ H.Adj v w₁ ∧ H.Adj v w₂ ∧ w₁ ∈ C.support ∧ w₂ ∈ C.support := by
  let C' : H.Walk v v := C.rotate v hv
  have hC' : C'.IsCycle := hC.rotate hv
  have hlen : 3 ≤ C'.length := hC'.three_le_length
  have hsupp : ∀ z, z ∈ C'.support ↔ z ∈ C.support := fun z => Walk.mem_support_rotate_iff C v hv
  cases hC'_eq : C' with
  | nil => simp [hC'_eq] at hlen
  | @cons _ w₁ _ h₁ rest =>
    cases hrev_eq : rest.reverse with
    | nil =>
      have : rest.length = 0 := by rw [← Walk.length_reverse, hrev_eq]; rfl
      simp [hC'_eq, this] at hlen
    | @cons _ w₂ _ h₂ rest₂ =>
      have hne : w₁ ≠ w₂ := by
        intro heq; subst heq
        have hnd := (hC'_eq ▸ hC').isTrail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        have hmem : s(v, w₁) ∈ rest.edges := by
          rw [← List.mem_reverse, ← Walk.edges_reverse, hrev_eq, Walk.edges_cons]
          exact List.mem_cons_self ..
        exact hnd.1 hmem
      have hw₁_in : w₁ ∈ C.support := (hsupp w₁).mp (by
        rw [hC'_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest))
      have hw₂_in : w₂ ∈ C.support := (hsupp w₂).mp (by
        rw [hC'_eq, Walk.support_cons]
        have hmem : w₂ ∈ rest.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hrev_eq, Walk.support_cons]
          exact List.mem_cons_of_mem _ (Walk.start_mem_support rest₂)
        exact List.mem_cons_of_mem _ hmem)
      exact ⟨w₁, w₂, hne, h₁, h₂, hw₁_in, hw₂_in⟩

/-- **Theorem (`bp_lemma_3_2_dichotomy` — Bonamy–Perrett 2019 Lemma 3.2 for ALL `Δ ≤ 5`):**
Every connected finite simple graph `G` with `∀ v, G.degree v ≤ 5` satisfies AT LEAST ONE of:
`IsEvenForest G`, `IsK3 G`, `HasC1 G`, `HasC3 G`, `HasC4 G`, `HasC5 G`! -/
theorem bp_lemma_3_2_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) :
    IsEvenForest G ∨ IsK3 G ∨ HasC1 G ∨ HasC3 G ∨ HasC4 G ∨ HasC5 G := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hnfor, hnK3, hnC1, hnC3, hnC4, hnC5⟩ := hnone
  -- Since `¬ IsEvenForest G`, `evenSubgraph G` contains a cycle `C`!
  unfold IsEvenForest SimpleGraph.IsAcyclic at hnfor
  push Not at hnfor
  obtain ⟨v₀, C, hC⟩ := hnfor
  -- Every vertex on `C` has degree 2 or 4 in `G`!
  have hdeg_C : ∀ z ∈ C.support, G.degree z = 2 ∨ G.degree z = 4 := by
    intro z hz
    obtain ⟨w₁, w₂, hne, h₁, h₂, _, _⟩ := cycle_vertex_two_nbrs hC hz
    have hge2 : 2 ≤ G.degree z := by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset z := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (mem_neighborFinset G z _).mpr h₁.1
        · exact (mem_neighborFinset G z _).mpr h₂.1
      calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (G.neighborFinset z).card := Finset.card_le_card hsub
    have hev : Even (G.degree z) := h₁.2.1
    have hle5 : G.degree z ≤ 5 := hΔ z
    obtain ⟨k, hk⟩ := hev
    omega
  -- **Case 1: Some vertex `v ∈ C.support` has `G.degree v = 2` ⇒ `IsK3 G`!**
  by_cases hex2 : ∃ v ∈ C.support, G.degree v = 2
  · obtain ⟨v, hvC, hdv2⟩ := hex2
    obtain ⟨x, y, hxy_ne, hvx, hvy, hxC, hyC⟩ := cycle_vertex_two_nbrs hC hvC
    have hxy : G.Adj x y := by
      by_contra hnxy
      exact hnC1 ⟨v, x, y, hdv2, hvx.1, hvy.1, hxy_ne, hnxy⟩
    have hdx2 : G.degree x = 2 := by
      rcases hdeg_C x hxC with h2 | h4
      · exact h2
      · exfalso
        exact hnC5 ⟨x, v, y, hvx.1.symm, hvy.1, hxy.symm, h4, Or.inl hdv2, hdeg_C y hyC⟩
    have hdy2 : G.degree y = 2 := by
      rcases hdeg_C y hyC with h2 | h4
      · exact h2
      · exfalso
        exact hnC5 ⟨y, v, x, hvy.1.symm, hvx.1, hxy, h4, Or.inl hdv2, Or.inl hdx2⟩
    -- `{v, x, y}` is a 2-regular triangle component; by `G.Connected`, `V = {v, x, y}`!
    have hN_sub : ∀ a b c : V, G.degree a = 2 → G.Adj a b → G.Adj a c → b ≠ c →
        ∀ z : V, G.Adj a z → z = b ∨ z = c := by
      intro a b c hda hab hac hbc z haz
      have heq : G.neighborFinset a = {b, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact (mem_neighborFinset G a _).mpr (by assumption)
        · rw [G.card_neighborFinset_eq_degree, hda, Finset.card_pair hbc]
      have hz_mem : z ∈ ({b, c} : Finset V) := heq ▸ (mem_neighborFinset G a z).mpr haz
      simpa using hz_mem
    have hall_in : ∀ z : V, z = v ∨ z = x ∨ z = y := by
      intro z
      obtain ⟨p⟩ := hconn v z
      suffices ∀ {a b : V} (q : G.Walk a b), (a = v ∨ a = x ∨ a = y) → (b = v ∨ b = x ∨ b = y) from
        this p (Or.inl rfl)
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons u₁ u₂ u₃ hu rest ih =>
        refine ih ?_
        rcases ha with ha | ha | ha
        · subst u₁
          rcases hN_sub v x y hdv2 hvx.1 hvy.1 hxy_ne u₂ hu with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · subst u₁
          rcases hN_sub x v y hdx2 hvx.1.symm hxy hvy.1.ne u₂ hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · subst u₁
          rcases hN_sub y v x hdy2 hvy.1.symm hxy.symm hvx.1.ne u₂ hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
    apply hnK3
    refine ⟨?_, ?_⟩
    · have huniv : (Finset.univ : Finset V) = {v, x, y} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hall_in z
      rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem (by simp [hvx.1.ne, hvy.1.ne]),
        Finset.card_pair hxy_ne]
    · intro a b hab
      rcases hall_in a with rfl | rfl | rfl <;> rcases hall_in b with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hvx.1
      · exact hvy.1
      · exact hvx.1.symm
      · exact absurd rfl hab
      · exact hxy
      · exact hvy.1.symm
      · exact hxy.symm
      · exact absurd rfl hab
  -- **Case 2: EVERY vertex on `C` has `G.degree z = 4`!**
  · push Not at hex2
    have hdeg4_C : ∀ z ∈ C.support, G.degree z = 4 := fun z hz =>
      (hdeg_C z hz).resolve_left (hex2 z hz)
    -- Pick an edge `(u, v)` on `C` plus a second cycle neighbor `z_u` of `u` and `z_v` of `v`!
    let u : V := v₀
    have huC : u ∈ C.support := Walk.start_mem_support C
    obtain ⟨v, z_u, hvz_ne, huv_e, huz_e, hvC, hzuC⟩ := cycle_vertex_two_nbrs hC huC
    have hdu4 : G.degree u = 4 := hdeg4_C u huC
    have hdv4 : G.degree v = 4 := hdeg4_C v hvC
    have hdz4 : G.degree z_u = 4 := hdeg4_C z_u hzuC
    -- Helper Claim A: For any edge `a - b` on `C` with a third neighbor `z` of `a` on `C` (`z ≠ b`),
    -- `(G.neighborFinset a).erase b` CANNOT be a clique!
    have not_clique_of_cycle_edge : ∀ {a b z : V},
        G.Adj a b → G.Adj a z → b ≠ z →
        G.degree a = 4 → G.degree b = 4 → G.degree z = 4 →
        ∃ x₁ x₂ x₃ : V,
          (G.neighborFinset a).erase b = {x₁, x₂, x₃} ∧
          x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ ¬ G.Adj x₁ x₂ := by
      intro a b z hab haz hbz hda hdb hdz
      have hT_card : ((G.neighborFinset a).erase b).card = 3 := by
        rw [Finset.card_erase_of_mem ((mem_neighborFinset G a b).mpr hab),
          G.card_neighborFinset_eq_degree, hda]
      obtain ⟨r₁, r₂, r₃, hr12, hr13, hr23, hT_eq⟩ := card_three_finset_decomp hT_card
      by_cases h12 : G.Adj r₁ r₂
      · by_cases h13 : G.Adj r₁ r₃
        · by_cases h23 : G.Adj r₂ r₃
          · -- All 3 pairs in `T = {r₁, r₂, r₃}` are adjacent (`T` is a clique)!
            -- Since `z ∈ T`, `a` and `z` share at least 2 common neighbors `T \ {z}` ⇒ `C3` or `C5`!
            exfalso
            have hzT : z ∈ ({r₁, r₂, r₃} : Finset V) :=
              hT_eq ▸ Finset.mem_erase.mpr ⟨hbz.symm, (mem_neighborFinset G a z).mpr haz⟩
            have hT_adj : ∀ w ∈ ({r₁, r₂, r₃} : Finset V), G.Adj a w := fun w hw =>
              (mem_neighborFinset G a w).mp (Finset.mem_of_mem_erase (hT_eq.symm ▸ hw))
            have hclique : ∀ x ∈ ({r₁, r₂, r₃} : Finset V), ∀ y ∈ ({r₁, r₂, r₃} : Finset V),
                x ≠ y → G.Adj x y := by
              intro x hx y hy hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact absurd rfl hxy
              · exact h12
              · exact h13
              · exact h12.symm
              · exact absurd rfl hxy
              · exact h23
              · exact h13.symm
              · exact h23.symm
              · exact absurd rfl hxy
            have hrem_card : (({r₁, r₂, r₃} : Finset V).erase z).card = 2 := by
              rw [Finset.card_erase_of_mem hzT, ← hT_eq, hT_card]
            obtain ⟨p, q, hpq, hrem_eq⟩ := card_two_finset_decomp hrem_card
            have hp_in : p ∈ ({r₁, r₂, r₃} : Finset V) :=
              Finset.mem_of_mem_erase (hrem_eq.symm ▸ Finset.mem_insert_self p {q})
            have hq_in : q ∈ ({r₁, r₂, r₃} : Finset V) :=
              Finset.mem_of_mem_erase (hrem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
            have hpz : p ≠ z := (Finset.mem_erase.mp (hrem_eq.symm ▸ Finset.mem_insert_self p {q})).1
            have hqz : q ≠ z :=
              (Finset.mem_erase.mp (hrem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
            have hzp : G.Adj z p := hclique z hzT p hp_in hpz.symm
            have hzq : G.Adj z q := hclique z hzT q hq_in hqz.symm
            have hap : G.Adj a p := hT_adj p hp_in
            have haq : G.Adj a q := hT_adj q hq_in
            by_cases hzb : G.Adj z b
            · exact hnC5 ⟨a, b, z, hab, hzb.symm, haz.symm, hda, Or.inr hdb, Or.inr hdz⟩
            · -- `z` is NOT adjacent to `b`, so `(a, z)` has precisely 2 common neighbors `{p, q}` ⇒ `HasC3`!
              have hNa_eq : G.neighborFinset a = {z, p, q, b} := by
                ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hx
                  by_cases hxb : x = b
                  · exact Or.inr (Or.inr (Or.inr hxb))
                  · have hxT : x ∈ ({r₁, r₂, r₃} : Finset V) := hT_eq ▸ Finset.mem_erase.mpr ⟨hxb, hx⟩
                    by_cases hxz : x = z
                    · exact Or.inl hxz
                    · have hxr : x ∈ ({p, q} : Finset V) := hrem_eq ▸ Finset.mem_erase.mpr ⟨hxz, hxT⟩
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hxr
                      rcases hxr with rfl | rfl
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr (Or.inl rfl))
                · rintro (rfl | rfl | rfl | rfl) <;>
                    exact (mem_neighborFinset G a _).mpr (by assumption)
              have hNz_rem : ((((G.neighborFinset z).erase a).erase p).erase q).card = 1 := by
                have ha_in : a ∈ G.neighborFinset z := (mem_neighborFinset G z a).mpr haz.symm
                have hp_in' : p ∈ (G.neighborFinset z).erase a :=
                  Finset.mem_erase.mpr ⟨hap.ne.symm, (mem_neighborFinset G z p).mpr hzp⟩
                have hq_in' : q ∈ ((G.neighborFinset z).erase a).erase p :=
                  Finset.mem_erase.mpr ⟨hpq.symm,
                    Finset.mem_erase.mpr ⟨haq.ne.symm, (mem_neighborFinset G z q).mpr hzq⟩⟩
                rw [Finset.card_erase_of_mem hq_in', Finset.card_erase_of_mem hp_in',
                  Finset.card_erase_of_mem ha_in, G.card_neighborFinset_eq_degree, hdz]
              obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp hNz_rem
              have hw'_mem : w' ∈ (((G.neighborFinset z).erase a).erase p).erase q :=
                hw' ▸ Finset.mem_singleton_self w'
              have hw'_adj : G.Adj z w' :=
                (mem_neighborFinset G z w').mp (Finset.mem_of_mem_erase
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw'_mem)))
              have hbw' : b ≠ w' := fun h => hzb (h ▸ hw'_adj)
              have hNz_eq : G.neighborFinset z = {a, p, q, w'} := by
                ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hx
                  by_cases hxa : x = a
                  · exact Or.inl hxa
                  · by_cases hxp : x = p
                    · exact Or.inr (Or.inl hxp)
                    · by_cases hxq : x = q
                      · exact Or.inr (Or.inr (Or.inl hxq))
                      · have hxm : x ∈ (((G.neighborFinset z).erase a).erase p).erase q :=
                          Finset.mem_erase.mpr ⟨hxq, Finset.mem_erase.mpr ⟨hxp,
                            Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
                        rw [hw', Finset.mem_singleton] at hxm
                        exact Or.inr (Or.inr (Or.inr hxm))
                · rintro (hx | hx | hx | hx) <;> subst x
                  · exact (mem_neighborFinset G z a).mpr haz.symm
                  · exact (mem_neighborFinset G z p).mpr hzp
                  · exact (mem_neighborFinset G z q).mpr hzq
                  · exact (mem_neighborFinset G z w').mpr hw'_adj
              exact hnC3 ⟨a, z, p, q, b, w', haz, hda, hdz, hpq, hbw', hNa_eq, hNz_eq⟩
          · exact ⟨r₂, r₃, r₁, by rw [hT_eq]; ext x; simp; tauto, hr23, hr12.symm, hr13.symm, h23⟩
        · exact ⟨r₁, r₃, r₂, by rw [hT_eq]; ext x; simp; tauto, hr13, hr12, hr23.symm, h13⟩
      · exact ⟨r₁, r₂, r₃, hT_eq, hr12, hr13, hr23, h12⟩
    -- Obtain a second cycle neighbor `z_v ≠ u` of `v` as well!
    obtain ⟨y₁, y₂, hy12, hvy1, hvy2, hy1C, hy2C⟩ := cycle_vertex_two_nbrs hC hvC
    have hzv_ex : ∃ z_v : V, z_v ≠ u ∧ G.Adj v z_v ∧ G.degree z_v = 4 := by
      by_cases h1 : y₁ = u
      · exact ⟨y₂, fun h => hy12 (h1.trans h.symm), hvy2.1, hdeg4_C y₂ hy2C⟩
      · exact ⟨y₁, h1, hvy1.1, hdeg4_C y₁ hy1C⟩
    obtain ⟨z_v, hzv_ne_u, hvzv, hdzv4⟩ := hzv_ex
    -- Set `T := (N u).erase v` (`|T| = 3`) and `W := (N v).erase u` (`|W| = 3`)!
    let T : Finset V := (G.neighborFinset u).erase v
    let W : Finset V := (G.neighborFinset v).erase u
    have hT_card : T.card = 3 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr huv_e.1),
        G.card_neighborFinset_eq_degree, hdu4]
    have hW_card : W.card = 3 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv_e.1.symm),
        G.card_neighborFinset_eq_degree, hdv4]
    have hTW_le : (T ∩ W).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hT_card)
    have hTW_cases : (T ∩ W).card = 3 ∨ (T ∩ W).card = 2 ∨ (T ∩ W).card = 1 ∨ (T ∩ W).card = 0 := by
      omega
    rcases hTW_cases with h3 | h2 | h1 | h0
    · -- **`|T ∩ W| = 3` ⇒ `T = W` ⇒ `(u, v, z_u)` is a deg-4 triangle (`HasC5`)!**
      have hT_eq_W : T ∩ W = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hzu_T : z_u ∈ T := Finset.mem_erase.mpr ⟨hvz_ne.symm, (mem_neighborFinset G u z_u).mpr huz_e.1⟩
      have hzu_W : z_u ∈ W := (Finset.mem_inter.mp (hT_eq_W.symm ▸ hzu_T)).2
      have hvzu : G.Adj v z_u := (mem_neighborFinset G v z_u).mp (Finset.mem_of_mem_erase hzu_W)
      exact hnC5 ⟨u, v, z_u, huv_e.1, hvzu, huz_e.1.symm, hdu4, Or.inr hdv4, Or.inr hdz4⟩
    · -- **`|T ∩ W| = 2` ⇒ `HasC3` on `(u, v)`!**
      obtain ⟨c₁, c₂, hc12, hTW_eq⟩ := card_two_finset_decomp h2
      have hT_sdiff : (T \ W).card = 1 := by
        have := Finset.card_sdiff_add_card_inter T W; omega
      have hW_sdiff : (W \ T).card = 1 := by
        have := Finset.card_sdiff_add_card_inter W T
        rw [Finset.inter_comm] at this; omega
      obtain ⟨t₃, ht₃⟩ := Finset.card_eq_one.mp hT_sdiff
      obtain ⟨w₃, hw₃⟩ := Finset.card_eq_one.mp hW_sdiff
      have ht₃_in : t₃ ∈ T \ W := ht₃ ▸ Finset.mem_singleton_self t₃
      have hw₃_in : w₃ ∈ W \ T := hw₃ ▸ Finset.mem_singleton_self w₃
      have htw : t₃ ≠ w₃ := fun h => (Finset.mem_sdiff.mp ht₃_in).2 (h ▸ (Finset.mem_sdiff.mp hw₃_in).1)
      have hNu_eq : G.neighborFinset u = {v, c₁, c₂, t₃} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxv : x = v
          · exact Or.inl hxv
          · have hxT : x ∈ T := Finset.mem_erase.mpr ⟨hxv, hx⟩
            by_cases hxW : x ∈ W
            · have hxI : x ∈ ({c₁, c₂} : Finset V) := hTW_eq ▸ Finset.mem_inter.mpr ⟨hxT, hxW⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
              rcases hxI with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
            · have hxD : x ∈ T \ W := Finset.mem_sdiff.mpr ⟨hxT, hxW⟩
              rw [ht₃, Finset.mem_singleton] at hxD
              exact Or.inr (Or.inr (Or.inr hxD))
        · rintro (hx | hx | hx | hx) <;> subst x
          · exact (mem_neighborFinset G u v).mpr huv_e.1
          · exact Finset.mem_of_mem_erase (Finset.mem_inter.mp (hTW_eq.symm ▸ Finset.mem_insert_self c₁ {c₂})).1
          · exact Finset.mem_of_mem_erase (Finset.mem_inter.mp (hTW_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).1
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ht₃_in).1
      have hNv_eq : G.neighborFinset v = {u, c₁, c₂, w₃} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxu : x = u
          · exact Or.inl hxu
          · have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hxu, hx⟩
            by_cases hxT : x ∈ T
            · have hxI : x ∈ ({c₁, c₂} : Finset V) := hTW_eq ▸ Finset.mem_inter.mpr ⟨hxT, hxW⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
              rcases hxI with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
            · have hxD : x ∈ W \ T := Finset.mem_sdiff.mpr ⟨hxW, hxT⟩
              rw [hw₃, Finset.mem_singleton] at hxD
              exact Or.inr (Or.inr (Or.inr hxD))
        · rintro (hx | hx | hx | hx) <;> subst x
          · exact (mem_neighborFinset G v u).mpr huv_e.1.symm
          · exact Finset.mem_of_mem_erase (Finset.mem_inter.mp (hTW_eq.symm ▸ Finset.mem_insert_self c₁ {c₂})).2
          · exact Finset.mem_of_mem_erase (Finset.mem_inter.mp (hTW_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).2
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw₃_in).1
      exact hnC3 ⟨u, v, c₁, c₂, t₃, w₃, huv_e.1, hdu4, hdv4, hc12, htw, hNu_eq, hNv_eq⟩
    · -- **`|T ∩ W| = 1` (`T ∩ W = {c}`): `c` has degree ≤ 5 so CANNOT be adjacent to all 4 of `T\{c} ∪ W\{c}` ⇒ `HasC4`!**
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h1
      have hc_in : c ∈ T ∩ W := hc_eq ▸ Finset.mem_singleton_self c
      have hcT : c ∈ T := (Finset.mem_inter.mp hc_in).1
      have hcW : c ∈ W := (Finset.mem_inter.mp hc_in).2
      have hTc_card : (T.erase c).card = 2 := by rw [Finset.card_erase_of_mem hcT, hT_card]
      have hWc_card : (W.erase c).card = 2 := by rw [Finset.card_erase_of_mem hcW, hW_card]
      obtain ⟨a₁, a₂, ha12, hTc_eq⟩ := card_two_finset_decomp hTc_card
      obtain ⟨b₁, b₂, hb12, hWc_eq⟩ := card_two_finset_decomp hWc_card
      have ha₁_T : a₁ ∈ T := Finset.mem_of_mem_erase (hTc_eq.symm ▸ Finset.mem_insert_self a₁ {a₂})
      have ha₂_T : a₂ ∈ T := Finset.mem_of_mem_erase (hTc_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
      have hb₁_W : b₁ ∈ W := Finset.mem_of_mem_erase (hWc_eq.symm ▸ Finset.mem_insert_self b₁ {b₂})
      have hb₂_W : b₂ ∈ W := Finset.mem_of_mem_erase (hWc_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
      have ha₁_ne_c : a₁ ≠ c := (Finset.mem_erase.mp (hTc_eq.symm ▸ Finset.mem_insert_self a₁ {a₂})).1
      have ha₂_ne_c : a₂ ≠ c := (Finset.mem_erase.mp (hTc_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))).1
      have hb₁_ne_c : b₁ ≠ c := (Finset.mem_erase.mp (hWc_eq.symm ▸ Finset.mem_insert_self b₁ {b₂})).1
      have hb₂_ne_c : b₂ ≠ c := (Finset.mem_erase.mp (hWc_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))).1
      have hdisj_ab : ∀ x ∈ ({a₁, a₂} : Finset V), x ∉ W := by
        intro x hx hxW
        have hxT : x ∈ T.erase c := hTc_eq.symm ▸ hx
        have hxI : x ∈ T ∩ W := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hxT, hxW⟩
        rw [hc_eq, Finset.mem_singleton] at hxI
        exact (Finset.mem_erase.mp hxT).1 hxI
      have hdisj_ba : ∀ y ∈ ({b₁, b₂} : Finset V), y ∉ T := by
        intro y hy hyT
        have hyW : y ∈ W.erase c := hWc_eq.symm ▸ hy
        have hyI : y ∈ T ∩ W := Finset.mem_inter.mpr ⟨hyT, Finset.mem_of_mem_erase hyW⟩
        rw [hc_eq, Finset.mem_singleton] at hyI
        exact (Finset.mem_erase.mp hyW).1 hyI
      have hT_full : T = {c, a₁, a₂} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxc : x = c
          · exact Or.inl hxc
          · have : x ∈ ({a₁, a₂} : Finset V) := hTc_eq ▸ Finset.mem_erase.mpr ⟨hxc, hx⟩
            simpa using Or.inr this
        · rintro (rfl | rfl | rfl) <;> assumption
      have hW_full : W = {c, b₁, b₂} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxc : x = c
          · exact Or.inl hxc
          · have : x ∈ ({b₁, b₂} : Finset V) := hWc_eq ▸ Finset.mem_erase.mpr ⟨hxc, hx⟩
            simpa using Or.inr this
        · rintro (rfl | rfl | rfl) <;> assumption
      have hNu_from_T : ∀ t₁ t₂ t₃ : V, T = {t₁, t₂, t₃} → G.neighborFinset u = {v, t₁, t₂, t₃} := by
        intro t₁ t₂ t₃ hEq
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxv : x = v
          · exact Or.inl hxv
          · have : x ∈ ({t₁, t₂, t₃} : Finset V) := hEq ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩
            simpa using Or.inr this
        · rintro (hx | h)
          · subst x; exact (mem_neighborFinset G u v).mpr huv_e.1
          · exact Finset.mem_of_mem_erase (by change x ∈ T; rw [hEq]; simpa using h)
      have hNv_from_W : ∀ w₁ w₂ w₃ : V, W = {w₁, w₂, w₃} → G.neighborFinset v = {u, w₁, w₂, w₃} := by
        intro w₁ w₂ w₃ hEq
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxu : x = u
          · exact Or.inl hxu
          · have : x ∈ ({w₁, w₂, w₃} : Finset V) := hEq ▸ Finset.mem_erase.mpr ⟨hxu, hx⟩
            simpa using Or.inr this
        · rintro (hx | h)
          · subst x; exact (mem_neighborFinset G v u).mpr huv_e.1.symm
          · exact Finset.mem_of_mem_erase (by change x ∈ W; rw [hEq]; simpa using h)
      -- Helper: any 2-element subset of `T` and 2-element subset of `W` cannot be equal when `|T ∩ W| = 1`!
      have hpair_ne_TW : ∀ x₁ x₂ y₁ y₂ : V,
          x₁ ∈ T → x₂ ∈ T → x₁ ≠ x₂ → y₁ ∈ W → y₂ ∈ W → s(x₁, x₂) ≠ s(y₁, y₂) := by
        intro x₁ x₂ y₁ y₂ hx₁ hx₂ hx12 hy₁ hy₂ heq
        have h1 : x₁ ∈ T ∩ W := Finset.mem_inter.mpr ⟨hx₁, by
          rcases pair_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption⟩
        have h2 : x₂ ∈ T ∩ W := Finset.mem_inter.mpr ⟨hx₂, by
          rcases pair_eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption⟩
        rw [hc_eq, Finset.mem_singleton] at h1 h2
        exact hx12 (h1.trans h2.symm)
      -- Obtain non-edges in `T` and `W` by Claim A!
      obtain ⟨t₁, t₂, t₃, hT_ne_eq, ht12, _, _, hnt⟩ :=
        not_clique_of_cycle_edge huv_e.1 huz_e.1 hvz_ne hdu4 hdv4 hdz4
      obtain ⟨w₁, w₂, w₃, hW_ne_eq, hw12, _, _, hnw⟩ :=
        not_clique_of_cycle_edge huv_e.1.symm hvzv hzv_ne_u.symm hdv4 hdu4 hdzv4
      -- Since `G.degree c ≤ 5`, `c` cannot be adjacent to all 6 of `{u, v, a₁, a₂, b₁, b₂}`!
      have hnot_all4 : ¬ (G.Adj c a₁ ∧ G.Adj c a₂ ∧ G.Adj c b₁ ∧ G.Adj c b₂) := by
        rintro ⟨hca₁, hca₂, hcb₁, hcb₂⟩
        have hcu : G.Adj c u := ((mem_neighborFinset G u c).mp (Finset.mem_of_mem_erase hcT)).symm
        have hcv : G.Adj c v := ((mem_neighborFinset G v c).mp (Finset.mem_of_mem_erase hcW)).symm
        have h6_sub : ({u, v, a₁, a₂, b₁, b₂} : Finset V) ⊆ G.neighborFinset c := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact (mem_neighborFinset G c _).mpr (by assumption)
        have h6_card : ({u, v, a₁, a₂, b₁, b₂} : Finset V).card = 6 := by
          have ha₁_u : a₁ ≠ u := ((mem_neighborFinset G u a₁).mp (Finset.mem_of_mem_erase ha₁_T)).ne.symm
          have ha₂_u : a₂ ≠ u := ((mem_neighborFinset G u a₂).mp (Finset.mem_of_mem_erase ha₂_T)).ne.symm
          have ha₁_v : a₁ ≠ v := (Finset.mem_erase.mp ha₁_T).1
          have ha₂_v : a₂ ≠ v := (Finset.mem_erase.mp ha₂_T).1
          have hb₁_v : b₁ ≠ v := ((mem_neighborFinset G v b₁).mp (Finset.mem_of_mem_erase hb₁_W)).ne.symm
          have hb₂_v : b₂ ≠ v := ((mem_neighborFinset G v b₂).mp (Finset.mem_of_mem_erase hb₂_W)).ne.symm
          have hb₁_u : b₁ ≠ u := (Finset.mem_erase.mp hb₁_W).1
          have hb₂_u : b₂ ≠ u := (Finset.mem_erase.mp hb₂_W).1
          have hab11 : a₁ ≠ b₁ := fun h => hdisj_ab a₁ (by simp) (h ▸ hb₁_W)
          have hab12 : a₁ ≠ b₂ := fun h => hdisj_ab a₁ (by simp) (h ▸ hb₂_W)
          have hab21 : a₂ ≠ b₁ := fun h => hdisj_ab a₂ (by simp) (h ▸ hb₁_W)
          have hab22 : a₂ ≠ b₂ := fun h => hdisj_ab a₂ (by simp) (h ▸ hb₂_W)
          rw [Finset.card_insert_of_notMem (by simp [huv_e.1.ne, ha₁_u.symm, ha₂_u.symm, hb₁_u.symm, hb₂_u.symm]),
            Finset.card_insert_of_notMem (by simp [ha₁_v.symm, ha₂_v.symm, hb₁_v.symm, hb₂_v.symm]),
            Finset.card_insert_of_notMem (by simp [ha12, hab11, hab12]),
            Finset.card_insert_of_notMem (by simp [hab21, hab22]),
            Finset.card_pair hb12]
        have hle := Finset.card_le_card h6_sub
        rw [h6_card, G.card_neighborFinset_eq_degree] at hle
        have := hΔ c; omega
      have h_w1_W : w₁ ∈ W := by change w₁ ∈ (G.neighborFinset v).erase u; rw [hW_ne_eq]; simp
      have h_w2_W : w₂ ∈ W := by change w₂ ∈ (G.neighborFinset v).erase u; rw [hW_ne_eq]; simp
      have h_w3_W : w₃ ∈ W := by change w₃ ∈ (G.neighborFinset v).erase u; rw [hW_ne_eq]; simp
      have h_t1_T : t₁ ∈ T := by change t₁ ∈ (G.neighborFinset u).erase v; rw [hT_ne_eq]; simp
      have h_t2_T : t₂ ∈ T := by change t₂ ∈ (G.neighborFinset u).erase v; rw [hT_ne_eq]; simp
      have h_t3_T : t₃ ∈ T := by change t₃ ∈ (G.neighborFinset u).erase v; rw [hT_ne_eq]; simp
      have hW_swap : W = {c, b₂, b₁} := by
        rw [hW_full]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
      have hT_swap : T = {c, a₂, a₁} := by
        rw [hT_full]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
      by_cases hca₁ : G.Adj c a₁
      · by_cases hca₂ : G.Adj c a₂
        · by_cases hcb₁ : G.Adj c b₁
          · have hncb₂ : ¬ G.Adj c b₂ := fun h => hnot_all4 ⟨hca₁, hca₂, hcb₁, h⟩
            exact hnC4 ⟨u, v, t₁, t₂, t₃, c, b₂, b₁, huv_e.1, hdu4, hdv4,
              hNu_from_T t₁ t₂ t₃ hT_ne_eq,
              hNv_from_W c b₂ b₁ hW_swap,
              hnt, hncb₂, fun h => hdisj_ba b₁ (by simp) (h ▸ h_t3_T),
              hpair_ne_TW t₁ t₂ c b₂ h_t1_T h_t2_T ht12 hcW hb₂_W⟩
          · exact hnC4 ⟨u, v, t₁, t₂, t₃, c, b₁, b₂, huv_e.1, hdu4, hdv4,
              hNu_from_T t₁ t₂ t₃ hT_ne_eq,
              hNv_from_W c b₁ b₂ hW_full,
              hnt, hcb₁, fun h => hdisj_ba b₂ (by simp) (h ▸ h_t3_T),
              hpair_ne_TW t₁ t₂ c b₁ h_t1_T h_t2_T ht12 hcW hb₁_W⟩
        · exact hnC4 ⟨u, v, c, a₂, a₁, w₁, w₂, w₃, huv_e.1, hdu4, hdv4,
            hNu_from_T c a₂ a₁ hT_swap,
            hNv_from_W w₁ w₂ w₃ hW_ne_eq,
            hca₂, hnw, fun h => hdisj_ab a₁ (by simp) (h ▸ h_w3_W),
            hpair_ne_TW c a₂ w₁ w₂ hcT ha₂_T ha₂_ne_c.symm h_w1_W h_w2_W⟩
      · exact hnC4 ⟨u, v, c, a₁, a₂, w₁, w₂, w₃, huv_e.1, hdu4, hdv4,
          hNu_from_T c a₁ a₂ hT_full,
          hNv_from_W w₁ w₂ w₃ hW_ne_eq,
          hca₁, hnw, fun h => hdisj_ab a₂ (by simp) (h ▸ h_w3_W),
          hpair_ne_TW c a₁ w₁ w₂ hcT ha₁_T ha₁_ne_c.symm h_w1_W h_w2_W⟩
    · -- **`|T ∩ W| = 0` (`T ∩ W = ∅`): Claim A directly gives `HasC4`!**
      obtain ⟨t₁, t₂, t₃, hT_eq, _, _, _, hnt⟩ :=
        not_clique_of_cycle_edge huv_e.1 huz_e.1 hvz_ne hdu4 hdv4 hdz4
      obtain ⟨w₁, w₂, w₃, hW_eq, _, _, _, hnw⟩ :=
        not_clique_of_cycle_edge huv_e.1.symm hvzv hzv_ne_u.symm hdv4 hdu4 hdzv4
      have hdisj : Disjoint T W := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      have hNu_eq : G.neighborFinset u = {v, t₁, t₂, t₃} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxv : x = v
          · exact Or.inl hxv
          · have : x ∈ ({t₁, t₂, t₃} : Finset V) := hT_eq ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩
            simpa using Or.inr this
        · rintro (hx | h)
          · subst x; exact (mem_neighborFinset G u v).mpr huv_e.1
          · exact Finset.mem_of_mem_erase (by rw [hT_eq]; simpa using h)
      have hNv_eq : G.neighborFinset v = {u, w₁, w₂, w₃} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxu : x = u
          · exact Or.inl hxu
          · have : x ∈ ({w₁, w₂, w₃} : Finset V) := hW_eq ▸ Finset.mem_erase.mpr ⟨hxu, hx⟩
            simpa using Or.inr this
        · rintro (hx | h)
          · subst x; exact (mem_neighborFinset G v u).mpr huv_e.1.symm
          · exact Finset.mem_of_mem_erase (by rw [hW_eq]; simpa using h)
      have ht₃_T : t₃ ∈ T := by change t₃ ∈ (G.neighborFinset u).erase v; rw [hT_eq]; simp
      have hw₃_W : w₃ ∈ W := by change w₃ ∈ (G.neighborFinset v).erase u; rw [hW_eq]; simp
      have ht₁_T : t₁ ∈ T := by change t₁ ∈ (G.neighborFinset u).erase v; rw [hT_eq]; simp
      have hw₁_W : w₁ ∈ W := by change w₁ ∈ (G.neighborFinset v).erase u; rw [hW_eq]; simp
      have hw₂_W : w₂ ∈ W := by change w₂ ∈ (G.neighborFinset v).erase u; rw [hW_eq]; simp
      have htw : t₃ ≠ w₃ := fun h => Finset.disjoint_left.mp hdisj ht₃_T (h ▸ hw₃_W)
      have he12 : s(t₁, t₂) ≠ s(w₁, w₂) := fun h => by
        rcases pair_eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Finset.disjoint_left.mp hdisj ht₁_T hw₁_W
        · exact Finset.disjoint_left.mp hdisj ht₁_T hw₂_W
      exact hnC4 ⟨u, v, t₁, t₂, t₃, w₁, w₂, w₃, huv_e.1, hdu4, hdv4, hNu_eq, hNv_eq,
        hnt, hnw, htw, he12⟩

end Erdos583.C3BPReductions
