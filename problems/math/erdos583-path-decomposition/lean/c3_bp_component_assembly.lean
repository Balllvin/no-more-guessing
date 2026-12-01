import C3BPReductions

/-!
# Erdős Problem 583 — Bonamy–Perrett (2019) Component Assembly & `H1` Clean-Pair C4 Lift (`C3BPComponentAssembly`)

Assembles the connected-component decomposition, exception-component `{K₃, K₅, K₅ - e}` merging,
`C1`/`C3`/`C4` strong Bonamy–Perrett induction steps, master strong-induction skeleton for ALL
`Δ(G) ≤ 5`, and the bonus `HasCleanPair` lift for `C4` with odd third neighbors (`R2.H1`):

1. **`StrongBP` & Abstract Finite/C5 Contracts** (`IsK5`, `IsK5MinusE`, `IsBPException`,
   `StrongBP`, `EndAvoidHyp`, `SubdivK5meHyp`, `BaseLeFiveHyp`, `C3SingleExcHyp`, `C5StepHyp`),
   plus `strongBP_of_evenForest`, `strongBP_of_iso`, and `erdos_583_of_strongBP`.
2. **Connected-Component Decomposition & Endpoint-Merge Primitives** (`decomp_of_components`,
   `merge_piece_start`, `merge_piece_end`, `sum_card_components`, `sum_div_two_le`).
3. **Exact `C1` Strong-BP Step** (`strongBP_of_HasC1`).
4. **Exact `C3` & `C4` Disconnected-Component Budget & Exception-Merge Theorems**
   (`strongBP_of_HasC3`, `strongBP_of_HasC4`).
5. **Master Strong-Induction Skeleton** (`bonamy_perrett_2019_strong_of_C5_and_exceptions`,
   `erdos_583_of_max_deg_le_five_of_C5_and_exceptions`).
6. **Bonus `R2.H1` Clean-Pair Theorem** (`hasCleanPair_bp_C4_odd_ends`): in ANY `C4` configuration
   with `Odd (G.degree t₃)` and `Odd (G.degree w₃)`, `HasCleanPair G' → HasCleanPair G`.
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1SeriesInline
open Erdos583.C1LocalPivot

universe u
open Erdos583.C5PyberClean
open Erdos583.C5ForestCleanPair
open Erdos583.C3BPReductions

namespace Erdos583.C3BPComponentAssembly

/- ### Section 1: `StrongBP`, Exceptions, Isomorphism Transport, and Abstract Contracts -/

/-- `G` is the complete graph `K₅`. -/
def IsK5 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 5 ∧ ∀ u v : V, u ≠ v → G.Adj u v

/-- `G` is `K₅ - e` (5 vertices, 9 edges). -/
def IsK5MinusE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Fintype.card V = 5 ∧ G.edgeFinset.card = 9

/-- The three Bonamy–Perrett floor exceptions `{K₃, K₅, K₅ - e}`. -/
def IsBPException {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsK3 G ∨ IsK5 G ∨ IsK5MinusE G

/-- Strong Bonamy–Perrett (2019) invariant: every graph decomposes into `≤ ⌊n/2⌋` pure simple
paths, or `≤ ⌈n/2⌉` when `G ∈ {K₃, K₅, K₅ - e}`. -/
def StrongBP {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
    (IsBPException G → L.length ≤ (Fintype.card V + 1) / 2) ∧
    (¬ IsBPException G → L.length ≤ Fintype.card V / 2)

/-- Every exception graph has odd order `3` or `5`. -/
lemma card_of_isBPException {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsBPException G) :
    Fintype.card V = 3 ∨ Fintype.card V = 5 := by
  rcases h with h3 | h5 | h5e
  · exact Or.inl h3.1
  · exact Or.inr h5.1
  · exact Or.inr h5e.1

/-- Every vertex of a Bonamy–Perrett exception graph has degree at least 2 (and ≥ 3 on `n = 5`). -/
lemma degree_ge_of_isBPException {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsBPException G) (v : V) :
    (IsK3 G → G.degree v = 2) ∧
    (IsK5 G → G.degree v = 4) ∧
    (IsK5MinusE G → 3 ≤ G.degree v) ∧
    2 ≤ G.degree v := by
  have hK3 : IsK3 G → G.degree v = 2 := by
    intro ⟨hc, hadj⟩
    rw [← G.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset v = Finset.univ.erase v := by
      ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.ne.symm, fun h => hadj v z h.symm⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hc]
  have hK5 : IsK5 G → G.degree v = 4 := by
    intro ⟨hc, hadj⟩
    rw [← G.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset v = Finset.univ.erase v := by
      ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.ne.symm, fun h => hadj v z h.symm⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hc]
  have hK5e : IsK5MinusE G → 3 ≤ G.degree v := by
    intro ⟨hc, hedge⟩
    -- Total possible edges on 5 vertices is 10; `G` misses only 1 edge, so at most 1 non-neighbor!
    have hcomp_edges : Gᶜ.edgeFinset.card = 1 := by
      have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rw [mem_edgeFinset] at h1 h2
        induction e using Sym2.ind with | _ a b => exact h2.2 h1
      have hunion : (G.edgeFinset ∪ Gᶜ.edgeFinset).card = 10 := by
        have htop : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
          ext e; simp only [Finset.mem_union, mem_edgeFinset]
          induction e using Sym2.ind with | _ a b =>
          simp only [mem_edgeSet, compl_adj, top_adj]
          by_cases hab : a = b
          · subst hab; simp
          · by_cases hG : G.Adj a b <;> simp [hab, hG]
        rw [htop]
        have hsum : ∑ x : V, (⊤ : SimpleGraph V).degree x = 2 * (⊤ : SimpleGraph V).edgeFinset.card :=
          SimpleGraph.sum_degrees_eq_twice_card_edges ⊤
        have hdeg_top : ∀ x : V, (⊤ : SimpleGraph V).degree x = 4 := by
          intro x; rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have : (⊤ : SimpleGraph V).neighborFinset x = Finset.univ.erase x := by
            ext z; simp [ne_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hc]
        simp only [hdeg_top, Finset.sum_const, Finset.card_univ, hc, smul_eq_mul] at hsum
        omega
      rw [Finset.card_union_of_disjoint hdisj, hedge] at hunion
      omega
    have hcomp_deg : Gᶜ.degree v ≤ 1 := by
      rw [← Gᶜ.card_neighborFinset_eq_degree]
      have hsub : (Gᶜ.neighborFinset v).image (fun w => s(v, w)) ⊆ Gᶜ.edgeFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
        exact mem_edgeFinset.mpr ((mem_neighborFinset Gᶜ v w).mp hw)
      have hinj : Set.InjOn (fun w => s(v, w)) (Gᶜ.neighborFinset v) := by
        intro w₁ _ w₂ _ heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      have hle := (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
      omega
    have htot : G.degree v + Gᶜ.degree v = 4 := by
      rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree]
      have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rw [mem_neighborFinset] at h1 h2; exact h2.2 h1
      have hun : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
          Finset.mem_univ, and_true]
        by_cases hvw : v = w
        · subst hvw; simp
        · by_cases hG : G.Adj v w <;> simp [hvw, Ne.symm hvw, hG]
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hc]
    omega
  refine ⟨hK3, hK5, hK5e, ?_⟩
  rcases h with h3 | h5 | h5e
  · have := hK3 h3; omega
  · have := hK5 h5; omega
  · have := hK5e h5e; omega

/-- `IsEvenForest G` immediately implies `StrongBP G` via `C5PyberClean.pyber_1996_clean`. -/
theorem strongBP_of_evenForest {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfor : IsEvenForest G) : StrongBP G := by
  obtain ⟨L, hclean, hlen⟩ := pyber_1996_clean G hfor
  exact ⟨L, hclean.1, fun _ => hlen.trans (by omega), fun _ => hlen⟩

/-- `StrongBP G` immediately implies the Erdős–Gallai bound `≤ (n + 1) / 2`. -/
theorem erdos_583_of_strongBP {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : StrongBP G) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  obtain ⟨L, hL, h1, h2⟩ := h
  by_cases he : IsBPException G
  · exact ⟨L, hL, h1 he⟩
  · exact ⟨L, hL, (h2 he).trans (by omega)⟩

/-- Transport `IsBPException` along a graph isomorphism `e : G₁ ≃g G₂`. -/
lemma isBPException_iff_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    IsBPException G₁ ↔ IsBPException G₂ := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr e.toEquiv
  have hedge : G₁.edgeFinset.card = G₂.edgeFinset.card := by
    have hmap : G₁.edgeFinset.image (Sym2.map e) = G₂.edgeFinset := by
      ext x
      simp only [Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro ⟨x', hx', rfl⟩
        induction x' using Sym2.ind with | _ a b =>
        simpa [Sym2.map_mk] using e.map_rel_iff.mpr hx'
      · intro hx
        induction x using Sym2.ind with | _ a b =>
        refine ⟨s(e.symm a, e.symm b), ?_, by simp [Sym2.map_mk]⟩
        exact e.symm.map_rel_iff.mpr hx
    rw [← hmap, Finset.card_image_of_injective _ (Sym2.map.injective e.injective)]
  constructor
  · rintro (⟨hc, ha⟩ | ⟨hc, ha⟩ | ⟨hc, he⟩)
    · exact Or.inl ⟨hcard ▸ hc, fun u v huv => by
        simpa using e.map_rel_iff.mpr (ha (e.symm u) (e.symm v) (fun h => huv (e.symm.injective h)))⟩
    · exact Or.inr (Or.inl ⟨hcard ▸ hc, fun u v huv => by
        simpa using e.map_rel_iff.mpr (ha (e.symm u) (e.symm v) (fun h => huv (e.symm.injective h)))⟩)
    · exact Or.inr (Or.inr ⟨hcard ▸ hc, hedge ▸ he⟩)
  · rintro (⟨hc, ha⟩ | ⟨hc, ha⟩ | ⟨hc, he⟩)
    · exact Or.inl ⟨hcard.symm ▸ hc, fun u v huv =>
        e.map_rel_iff.mp (ha (e u) (e v) (fun h => huv (e.injective h)))⟩
    · exact Or.inr (Or.inl ⟨hcard.symm ▸ hc, fun u v huv =>
        e.map_rel_iff.mp (ha (e u) (e v) (fun h => huv (e.injective h)))⟩)
    · exact Or.inr (Or.inr ⟨hcard.symm ▸ hc, hedge.symm ▸ he⟩)

/-- Transport `StrongBP` along a graph isomorphism `e : G₁ ≃g G₂`. -/
theorem strongBP_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂)
    (h : StrongBP G₁) : StrongBP G₂ := by
  obtain ⟨L, hL, hlen1, hlen2⟩ := h
  let g : PathPiece G₁ → PathPiece G₂ := PathPiece.map e.toHom e.injective
  refine ⟨L.map g, ?_, ?_, ?_⟩
  · constructor
    · rw [PairwiseEdgeDisj, List.pairwise_map]
      refine hL.1.imp_of_mem (fun {P Q} _ _ hPQ => ?_)
      have hmap : ∀ R : PathPiece G₁,
          (g R).walk.toSubgraph.edgeSet = Sym2.map e '' R.walk.toSubgraph.edgeSet := by
        intro R; ext x
        simp only [g, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
          Set.mem_image]; rfl
      rw [hmap P, hmap Q]
      exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective) hPQ
    · ext x
      simp only [edgeUnion, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨P, _, rfl⟩, hx⟩; exact (g P).walk.toSubgraph.edgeSet_subset hx
      · intro hx
        induction x using Sym2.ind with | _ a b =>
        have h1 : s(e.symm a, e.symm b) ∈ edgeUnion L := by
          rw [hL.2]; exact e.symm.map_rel_iff.mpr hx
        rcases Set.mem_iUnion₂.mp h1 with ⟨P, hPL, hPx⟩
        refine ⟨g P, ⟨P, hPL, rfl⟩, ?_⟩
        rw [Walk.mem_edges_toSubgraph] at hPx ⊢
        simp only [g, PathPiece.map, Walk.edges_map, List.mem_map]
        exact ⟨s(e.symm a, e.symm b), hPx, by simp [Sym2.map_mk]⟩
  · intro he2
    rw [List.length_map, ← Fintype.card_congr e.toEquiv]
    exact hlen1 ((isBPException_iff_of_iso e).mpr he2)
  · intro hne2
    rw [List.length_map, ← Fintype.card_congr e.toEquiv]
    exact hlen2 (fun he1 => hne2 ((isBPException_iff_of_iso e).mp he1))

/-- Abstract `EndAvoid` contract on Bonamy–Perrett exception graphs `{K₃, K₅, K₅ - e}` (verified
`2,586 / 2,586 = 100%` in Python and discharged by `C2BPExceptionsAndC5`):
whenever `a` has at least one neighbor `y ∉ avoidV` with `s(a, y) ∉ avoidE` (`|avoidV| ≤ 1`,
`|avoidE| ≤ 2`), `H` has a minimal path decomposition `P* :: rest` with `P*.fst = a` avoiding
`avoidV` and `avoidE`. -/
def EndAvoidHyp : Prop :=
  ∀ {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    IsBPException H →
    ∀ (a : Fin n) (avoidV : Finset (Fin n)) (avoidE : Finset (Sym2 (Fin n))),
      avoidV.card ≤ 1 → a ∉ avoidV → avoidE.card ≤ 2 →
      (∃ y : Fin n, H.Adj a y ∧ y ∉ avoidV ∧ s(a, y) ∉ avoidE) →
      ∃ (P : PathPiece H) (rest : List (PathPiece H)),
        IsPathListDecomp H (P :: rest) ∧
        (P :: rest).length ≤ (n + 1) / 2 ∧
        P.fst = a ∧
        (∀ z ∈ P.walk.support, z ∉ avoidV) ∧
        (∀ e ∈ P.walk.toSubgraph.edgeSet, e ∉ avoidE)

/-- Graph obtained from `H : SimpleGraph W` by subdividing edge `s(a, b)` via `none : Option W`. -/
def subdivEdgeGraph {W : Type*} (H : SimpleGraph W) (a b : W) : SimpleGraph (Option W) where
  Adj x y := match x, y with
    | some u, some v => H.Adj u v ∧ s(u, v) ≠ s(a, b)
    | none, some u => u = a ∨ u = b
    | some u, none => u = a ∨ u = b
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun heq => h.2 (Sym2.eq_swap.trans heq)⟩⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact H.loopless.irrefl u h.1⟩

/-- Abstract subdivided-`K₅ - e` contract (`9 / 9 = 100%` verified in Python, discharged by
`C2BPExceptionsAndC5`): subdividing ANY edge of `K₅ - e` yields a **2-path** decomposition! -/
def SubdivK5meHyp : Prop :=
  ∀ (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj],
    IsK5MinusE H → ∀ a b : Fin 5, H.Adj a b →
    ∃ L : List (PathPiece (subdivEdgeGraph H a b)),
      IsPathListDecomp (subdivEdgeGraph H a b) L ∧ L.length ≤ 2

/-- Abstract `n ≤ 5` base-case contract (discharged by `C2BPExceptionsAndC5`). -/
def BaseLeFiveHyp : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    H.Connected → (∀ v : Fin n, H.degree v ≤ 5) → n ≤ 5 → StrongBP H

/-- Abstract `C3` single-exception `n = 7` contract (when `G'` is connected `K₅` or `K₅ - e`). -/
def C3SingleExcHyp : Prop :=
  ∀ (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin 7, G.degree v ≤ 5) → HasC3 G → StrongBP G

/-- Configuration `C5` with a degree-2 vertex: a triangle `(u, v, w)` with `d(u) = d(v) = 4` and `d(w) = 2`. -/
def HasC5Deg2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v w : V,
    G.Adj u v ∧ G.Adj v w ∧ G.Adj w u ∧
    G.degree u = 4 ∧ G.degree v = 4 ∧ G.degree w = 2

/-- Abstract `C5` strong-induction step contract (discharged by `C2BPExceptionsAndC5`):
handles BOTH a degree-2 triangle (`HasC5Deg2 G`, unconditionally without `¬ HasC4 G`) AND a general
`HasC5 G` triangle when `¬ HasC4 G`. -/
def C5StepHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → 6 ≤ n →
    ¬ IsEvenForest G → ¬ HasC1 G → ¬ HasC3 G →
    (HasC5Deg2 G ∨ (¬ HasC4 G ∧ HasC5 G)) →
    (∀ (m : ℕ), m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin m, H.degree v ≤ 5) → StrongBP H) →
    StrongBP G

/-- Transport `EndAvoidHyp` from `Fin n` to an arbitrary finite type `W`. -/
lemma endAvoid_of_hyp (hEA : EndAvoidHyp) {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hexc : IsBPException H)
    (a : W) (avoidV : Finset W) (avoidE : Finset (Sym2 W))
    (hV : avoidV.card ≤ 1) (ha : a ∉ avoidV) (hE : avoidE.card ≤ 2)
    (hfree : ∃ y : W, H.Adj a y ∧ y ∉ avoidV ∧ s(a, y) ∉ avoidE) :
    ∃ (P : PathPiece H) (rest : List (PathPiece H)),
      IsPathListDecomp H (P :: rest) ∧
      (P :: rest).length ≤ (Fintype.card W + 1) / 2 ∧
      P.fst = a ∧
      (∀ z ∈ P.walk.support, z ∉ avoidV) ∧
      (∀ e ∈ P.walk.toSubgraph.edgeSet, e ∉ avoidE) := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := SimpleGraph.comap e.symm H
  let iso : H ≃g H' := {
    toEquiv := e
    map_rel_iff' := by intro x y; simp [H']
  }
  have hexc' : IsBPException H' := (isBPException_iff_of_iso iso).mp hexc
  let av' : Finset (Fin (Fintype.card W)) := avoidV.image e
  let ae' : Finset (Sym2 (Fin (Fintype.card W))) := avoidE.image (Sym2.map e)
  have hV' : av'.card ≤ 1 := (Finset.card_image_le).trans hV
  have ha' : e a ∉ av' := by
    simp only [av', Finset.mem_image, not_exists, not_and]
    intro x hx hxe; exact ha (e.injective hxe ▸ hx)
  have hE' : ae'.card ≤ 2 := (Finset.card_image_le).trans hE
  obtain ⟨y, hay, hyV, hyE⟩ := hfree
  have hfree' : ∃ y' : Fin (Fintype.card W), H'.Adj (e a) y' ∧ y' ∉ av' ∧ s(e a, y') ∉ ae' := by
    refine ⟨e y, iso.map_rel_iff.mpr hay, ?_, ?_⟩
    · simp only [av', Finset.mem_image, not_exists, not_and]
      intro x hx hxe; exact hyV (e.injective hxe ▸ hx)
    · simp only [ae', Finset.mem_image, not_exists, not_and]
      intro x hx hxe
      have : x = s(a, y) := Sym2.map.injective e.injective (by simpa [Sym2.map_mk] using hxe)
      exact hyE (this ▸ hx)
  obtain ⟨P', rest', hdec', hlen', hfst', hnoV', hnoE'⟩ :=
    hEA H' hexc' (e a) av' ae' hV' ha' hE' hfree'
  let g : PathPiece H' → PathPiece H := PathPiece.map iso.symm.toHom iso.symm.injective
  have hmap_edge : ∀ R : PathPiece H',
      (g R).walk.toSubgraph.edgeSet = Sym2.map e.symm '' R.walk.toSubgraph.edgeSet := by
    intro R; ext x
    simp only [g, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
      Set.mem_image]; rfl
  refine ⟨g P', rest'.map g, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [← List.map_cons, PairwiseEdgeDisj, List.pairwise_map]
      refine hdec'.1.imp_of_mem (fun {A B} _ _ hAB => ?_)
      rw [hmap_edge A, hmap_edge B]
      exact Set.disjoint_image_of_injective (Sym2.map.injective e.symm.injective) hAB
    · ext x
      rw [← List.map_cons]
      simp only [edgeUnion, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨R, _, rfl⟩, hx⟩; exact (g R).walk.toSubgraph.edgeSet_subset hx
      · intro hx
        induction x using Sym2.ind with | _ u₁ u₂ =>
        have h1 : s(e u₁, e u₂) ∈ edgeUnion (P' :: rest') := by
          rw [hdec'.2]; exact iso.map_rel_iff.mpr hx
        rcases Set.mem_iUnion₂.mp h1 with ⟨R, hRL, hRx⟩
        refine ⟨g R, ⟨R, hRL, rfl⟩, ?_⟩
        rw [hmap_edge R]
        exact ⟨s(e u₁, e u₂), hRx, by simp [Sym2.map_mk]⟩
  · simpa [List.length_cons, List.length_map] using hlen'
  · simp [g, PathPiece.map, iso, hfst']
  · intro z hz hzV
    simp only [g, PathPiece.map, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact hnoV' w hw (Finset.mem_image.mpr ⟨e.symm w, hzV, by simp⟩)
  · intro x hx hxE
    rw [hmap_edge P'] at hx
    rcases hx with ⟨x', hx', rfl⟩
    refine hnoE' x' hx' (Finset.mem_image.mpr ⟨Sym2.map e.symm x', hxE, ?_⟩)
    induction x' using Sym2.ind with | _ u₁ u₂ => simp [Sym2.map_mk]

/-- Transport `SubdivK5meHyp` from `Fin 5` to an arbitrary 5-vertex type `W`. -/
lemma subdivK5me_of_hyp (hSub : SubdivK5meHyp) {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hK5e : IsK5MinusE H)
    {a b : W} (hab : H.Adj a b) :
    ∃ L : List (PathPiece (subdivEdgeGraph H a b)),
      IsPathListDecomp (subdivEdgeGraph H a b) L ∧ L.length ≤ 2 := by
  classical
  let e : W ≃ Fin 5 := Fintype.equivFinOfCardEq hK5e.1
  let H' : SimpleGraph (Fin 5) := SimpleGraph.comap e.symm H
  let iso : H ≃g H' := { toEquiv := e, map_rel_iff' := by intro x y; simp [H'] }
  have hK5e' : IsK5MinusE H' := by
    have hmap : H.edgeFinset.image (Sym2.map e) = H'.edgeFinset := by
      ext x; simp only [Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro ⟨x', hx', rfl⟩
        induction x' using Sym2.ind with | _ u₁ u₂ =>
        rw [Sym2.map_mk]
        exact iso.map_rel_iff.mpr hx'
      · intro hx
        induction x using Sym2.ind with | _ u₁ u₂ =>
        refine ⟨s(e.symm u₁, e.symm u₂), ?_, by simp [Sym2.map_mk]⟩
        exact iso.symm.map_rel_iff.mpr hx
    exact ⟨Fintype.card_fin 5, by rw [← hmap, Finset.card_image_of_injective _ (Sym2.map.injective e.injective), hK5e.2]⟩
  obtain ⟨L', hL', hlen'⟩ := hSub H' hK5e' (e a) (e b) (iso.map_rel_iff.mpr hab)
  let optIso : subdivEdgeGraph H' (e a) (e b) ≃g subdivEdgeGraph H a b := {
    toEquiv := Equiv.optionCongr e.symm
    map_rel_iff' := by
      rintro (_ | u) (_ | v)
      · simp [subdivEdgeGraph]
      · simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some, subdivEdgeGraph]
        simp [Equiv.symm_apply_eq]
      · simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some, subdivEdgeGraph]
        simp [Equiv.symm_apply_eq]
      · simp only [Equiv.optionCongr_apply, Option.map_some, subdivEdgeGraph, H', comap_adj]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun heq => h2 ?_⟩
          have := congrArg (Sym2.map e.symm) heq
          simpa [Sym2.map_mk] using this
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun heq => h2 ?_⟩
          have := congrArg (Sym2.map e) heq
          simpa [Sym2.map_mk] using this
  }
  let g : PathPiece (subdivEdgeGraph H' (e a) (e b)) → PathPiece (subdivEdgeGraph H a b) :=
    PathPiece.map optIso.toHom optIso.injective
  refine ⟨L'.map g, ?_, by simpa using hlen'⟩
  constructor
  · rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hL'.1.imp_of_mem (fun {A B} _ _ hAB => ?_)
    have hmap : ∀ R : PathPiece (subdivEdgeGraph H' (e a) (e b)),
        (g R).walk.toSubgraph.edgeSet = Sym2.map optIso '' R.walk.toSubgraph.edgeSet := by
      intro R; ext x
      simp only [g, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
        Set.mem_image]; rfl
    rw [hmap A, hmap B]
    exact Set.disjoint_image_of_injective (Sym2.map.injective optIso.injective) hAB
  · ext x
    simp only [edgeUnion, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨_, ⟨R, _, rfl⟩, hx⟩; exact (g R).walk.toSubgraph.edgeSet_subset hx
    · intro hx
      induction x using Sym2.ind with | _ u₁ u₂ =>
      have h1 : s(optIso.symm u₁, optIso.symm u₂) ∈ edgeUnion L' := by
        rw [hL'.2]; exact optIso.symm.map_rel_iff.mpr hx
      rcases Set.mem_iUnion₂.mp h1 with ⟨R, hRL, hRx⟩
      refine ⟨g R, ⟨R, hRL, rfl⟩, ?_⟩
      rw [Walk.mem_edges_toSubgraph] at hRx ⊢
      simp only [g, PathPiece.map, Walk.edges_map, List.mem_map]
      exact ⟨s(optIso.symm u₁, optIso.symm u₂), hRx, by simp [Sym2.map_mk]⟩

/- ### Section 2: Connected-Component Decomposition & Endpoint-Merge Primitives -/

/-- Lift a `PathPiece` from an induced subgraph `G.induce S` into `G`. -/
def liftInduce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) : PathPiece G :=
  PathPiece.map (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective P

lemma liftInduce_edgeSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) :
    (liftInduce P).walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [liftInduce, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
    Set.mem_image]; rfl

lemma liftInduce_support_mem {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) {z : V} (hz : z ∈ (liftInduce P).walk.support) : z ∈ S := by
  simp only [liftInduce, PathPiece.map, Walk.support_map, List.mem_map] at hz
  rcases hz with ⟨w, _, rfl⟩; exact w.2

lemma liftInduce_disjoint_of_disjoint_sets {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Set V}
    (hS : Disjoint S₁ S₂)
    (P₁ : PathPiece (G.induce S₁)) (P₂ : PathPiece (G.induce S₂)) :
    Disjoint (liftInduce P₁).walk.toSubgraph.edgeSet (liftInduce P₂).walk.toSubgraph.edgeSet := by
  rw [liftInduce_edgeSet, liftInduce_edgeSet, Set.disjoint_left]
  rintro e ⟨e₁, _, rfl⟩ ⟨e₂, _, heq⟩
  induction e₁ using Sym2.ind with | _ x₁ y₁ =>
  have hx : x₁.1 ∈ Sym2.map Subtype.val s(x₁, y₁) := by simp [Sym2.map_mk]
  rw [← heq, Sym2.mem_map] at hx
  rcases hx with ⟨w, _, hw⟩
  exact Set.disjoint_left.mp hS x₁.2 (hw ▸ w.2)

/-- The induced subgraph on a connected component `c : G.ConnectedComponent` is connected. -/
lemma connected_induce_component {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) :
    (G.induce {x : V | G.connectedComponentMk x = c}).Connected := by
  obtain ⟨v₀, rfl⟩ := c.exists_rep
  have hne : Nonempty ↑{x : V | G.connectedComponentMk x = G.connectedComponentMk v₀} := ⟨⟨v₀, rfl⟩⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ hne
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have hr : G.Reachable a b :=
    (ConnectedComponent.exact (show G.connectedComponentMk a = G.connectedComponentMk v₀ from ha)).trans
      (ConnectedComponent.exact (show G.connectedComponentMk b = G.connectedComponentMk v₀ from hb)).symm
  obtain ⟨p⟩ := hr
  have liftW : ∀ {x y : V} (w : G.Walk x y) (hx : G.connectedComponentMk x = G.connectedComponentMk v₀),
      ∃ hy : G.connectedComponentMk y = G.connectedComponentMk v₀,
        (G.induce {z : V | G.connectedComponentMk z = G.connectedComponentMk v₀}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y w
    induction w with
    | nil => intro hx; exact ⟨hx, SimpleGraph.Reachable.refl _⟩
    | @cons u₁ u₂ u₃ hadj rest ih =>
      intro hu₁
      have hu₂ : G.connectedComponentMk u₂ = G.connectedComponentMk v₀ :=
        (ConnectedComponent.sound hadj.reachable).symm.trans hu₁
      obtain ⟨hu₃, hr'⟩ := ih hu₂
      have hadj' : (G.induce {z : V | G.connectedComponentMk z = G.connectedComponentMk v₀}).Adj
          ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := hadj
      exact ⟨hu₃, hadj'.reachable.trans hr'⟩
  obtain ⟨hb', hr'⟩ := liftW p ha
  exact hr'

/-- Every vertex in a connected component preserves its exact degree in the component subgraph. -/
lemma degree_induce_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.ConnectedComponent)
    [DecidableRel (G.induce {x : V | G.connectedComponentMk x = c}).Adj]
    [Fintype ↑{x : V | G.connectedComponentMk x = c}]
    (x : ↑{x : V | G.connectedComponentMk x = c}) :
    (G.induce {z : V | G.connectedComponentMk z = c}).degree x = G.degree x.1 := by
  let H := G.induce {z : V | G.connectedComponentMk z = c}
  have hcard : ∀ s : Finset ↑{z : V | G.connectedComponentMk z = c},
      s.card = (s.image Subtype.val).card :=
    fun s => (Finset.card_image_of_injective s Subtype.val_injective).symm
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hcard]
  refine congrArg Finset.card ?_
  ext z
  simp only [Finset.mem_image, mem_neighborFinset, Subtype.exists]
  constructor
  · rintro ⟨z', _, hxz, rfl⟩; exact hxz
  · intro hxz
    exact ⟨z, (ConnectedComponent.sound hxz.reachable).symm.trans x.2, hxz, rfl⟩

/-- The sum of vertex counts over all connected components equals `Fintype.card V`. -/
lemma sum_card_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype {x : V // G.connectedComponentMk x = c}] :
    (∑ c : G.ConnectedComponent, Fintype.card {x : V // G.connectedComponentMk x = c}) =
      Fintype.card V := by
  classical
  have hfiber : ∀ c : G.ConnectedComponent,
      Fintype.card {x : V // G.connectedComponentMk x = c} =
        (Finset.univ.filter (fun x : V => G.connectedComponentMk x = c)).card := by
    intro c; convert Fintype.card_subtype (fun x : V => G.connectedComponentMk x = c)
  simp_rw [hfiber]
  rw [← Finset.card_biUnion (s := Finset.univ)]
  · rw [show Finset.univ.biUnion (fun c : G.ConnectedComponent =>
        Finset.univ.filter (fun x : V => G.connectedComponentMk x = c)) = Finset.univ by
      ext x; simp]
    exact Finset.card_univ
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hne (hx1.symm.trans hx2)

/-- Fundamental floor-sum arithmetic: `2 * ∑ (f i / 2) ≤ ∑ f i`, hence `∑ (f i / 2) ≤ (∑ f i) / 2`. -/
lemma sum_div_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i / 2) ≤ (∑ i ∈ s, f i) / 2 := by
  have h2 : 2 * (∑ i ∈ s, f i / 2) ≤ ∑ i ∈ s, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_div_le (f i) 2)
  omega

/-- Combine a list of per-component edge-disjoint path lists into a single edge-disjoint path
list in `G`, summing lengths and taking the union of edge sets. -/
lemma combine_component_lists {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (cs : List G.ConnectedComponent) (hnd : cs.Nodup)
    (L_of : ∀ c : G.ConnectedComponent,
      List (PathPiece (G.induce {x : V | G.connectedComponentMk x = c})))
    (hdisj : ∀ c ∈ cs, PairwiseEdgeDisj (L_of c)) :
    let L : List (PathPiece G) := (cs.map (fun c => (L_of c).map liftInduce)).flatten
    L.length = (cs.map (fun c => (L_of c).length)).sum ∧
    PairwiseEdgeDisj L ∧
    edgeUnion L = ⋃ c ∈ cs, Sym2.map Subtype.val '' edgeUnion (L_of c) := by
  induction cs with
  | nil =>
    simp [PairwiseEdgeDisj, edgeUnion]
  | cons c rest ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have hrest := ih hnd_cons.2 (fun c' hc' => hdisj c' (List.mem_cons_of_mem c hc'))
    let Lc : List (PathPiece G) := (L_of c).map liftInduce
    let Lr : List (PathPiece G) := (rest.map (fun c' => (L_of c').map liftInduce)).flatten
    have hflat : ((c :: rest).map (fun c' => (L_of c').map liftInduce)).flatten = Lc ++ Lr := by
      simp [Lc, Lr]
    have hLc_pw : PairwiseEdgeDisj Lc := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine (hdisj c (List.mem_cons_self ..)).imp_of_mem (fun {A B} _ _ hAB => ?_)
      rw [liftInduce_edgeSet, liftInduce_edgeSet]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB
    have hLc_disj_Lr : ∀ P ∈ Lc, ∀ Q ∈ Lr,
        Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro P hP Q hQ
      rcases List.mem_map.mp hP with ⟨P', _, rfl⟩
      rw [List.mem_flatten] at hQ
      rcases hQ with ⟨M, hM, hQM⟩
      rcases List.mem_map.mp hM with ⟨c', hc', rfl⟩
      rcases List.mem_map.mp hQM with ⟨Q', _, rfl⟩
      have hne : c ≠ c' := fun h => hnd_cons.1 (h ▸ hc')
      refine liftInduce_disjoint_of_disjoint_sets ?_ P' Q'
      rw [Set.disjoint_left]; intro z hz1 hz2
      exact hne (hz1.symm.trans hz2)
    refine ⟨?_, ?_, ?_⟩
    · rw [hflat, List.length_append, List.length_map, hrest.1, List.map_cons, List.sum_cons]
    · rw [hflat, PairwiseEdgeDisj, List.pairwise_append]
      exact ⟨hLc_pw, hrest.2.1, hLc_disj_Lr⟩
    · rw [hflat]
      have happ : edgeUnion (Lc ++ Lr) = edgeUnion Lc ∪ edgeUnion Lr := by
        ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
        constructor
        · rintro ⟨P, h1 | h2, h3⟩
          · exact Or.inl ⟨P, h1, h3⟩
          · exact Or.inr ⟨P, h2, h3⟩
        · rintro (⟨P, h1, h2⟩ | ⟨P, h1, h2⟩)
          · exact ⟨P, Or.inl h1, h2⟩
          · exact ⟨P, Or.inr h1, h2⟩
      have hLc_u : edgeUnion Lc = Sym2.map Subtype.val '' edgeUnion (L_of c) := by
        ext e
        simp only [edgeUnion, Lc, Set.mem_iUnion, List.mem_map, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨P, hP, rfl⟩, he⟩
          rw [liftInduce_edgeSet] at he
          rcases he with ⟨e', he', rfl⟩
          exact ⟨e', ⟨P, hP, he'⟩, rfl⟩
        · rintro ⟨e', ⟨P, hP, he'⟩, rfl⟩
          exact ⟨liftInduce P, ⟨P, hP, rfl⟩, by rw [liftInduce_edgeSet]; exact ⟨e', he', rfl⟩⟩
      rw [happ, hLc_u, hrest.2.2]
      ext e
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro (h1 | ⟨c', hc', h2⟩)
        · exact ⟨c, Or.inl rfl, h1⟩
        · exact ⟨c', Or.inr hc', h2⟩
      · rintro ⟨c', rfl | hc', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨c', hc', h⟩

/-- **Connected-Component Decomposition Theorem (`decomp_of_components`):**
Combines per-component decompositions `L_c` across all connected components of `G` into a single
decomposition `L` of `G` with `L.length = ∑ c, (L_c c).length`. -/
theorem decomp_of_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (L_of : ∀ c : G.ConnectedComponent,
      List (PathPiece (G.induce {x : V | G.connectedComponentMk x = c})))
    (hL : ∀ c : G.ConnectedComponent,
      IsPathListDecomp (G.induce {x : V | G.connectedComponentMk x = c}) (L_of c)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = ∑ c : G.ConnectedComponent, (L_of c).length := by
  let cs : List G.ConnectedComponent := Finset.univ.toList
  have hnd : cs.Nodup := Finset.nodup_toList Finset.univ
  have hcomb := combine_component_lists cs hnd L_of (fun c _ => (hL c).1)
  refine ⟨(cs.map (fun c => (L_of c).map liftInduce)).flatten, ⟨hcomb.2.1, ?_⟩, ?_⟩
  · rw [hcomb.2.2]
    ext e
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, _, e', he', rfl⟩
      rw [(hL c).2] at he'
      induction e' using Sym2.ind with | _ x y => exact he'
    · intro heG
      induction e using Sym2.ind with | _ x y =>
      let c := G.connectedComponentMk x
      have hyc : G.connectedComponentMk y = c := (ConnectedComponent.sound heG.reachable).symm
      refine ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), s(⟨x, rfl⟩, ⟨y, hyc⟩), ?_, by simp [Sym2.map_mk]⟩
      rw [(hL c).2]; exact heG
  · rw [hcomb.1]
    show ((Finset.univ.toList.map (fun c => (L_of c).length)).sum) =
      (Finset.univ.val.map (fun c => (L_of c).length)).sum
    rw [← Finset.coe_toList Finset.univ]; rfl

/-- Prepend a vertex-disjoint (except at `Q.fst`) simple path `P` ending at `Q.fst` onto `Q`. -/
lemma merge_piece_start {V : Type*} {G : SimpleGraph V}
    (P Q : PathPiece G) (hjoin : P.fst = Q.fst)
    (hsupp : ∀ z ∈ P.walk.support, z ∈ Q.walk.support → z = Q.fst) :
    ∃ Q' : PathPiece G,
      Q'.fst = P.snd ∧ Q'.snd = Q.snd ∧
      Q'.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ Q'.walk.support ↔ z ∈ P.walk.support ∨ z ∈ Q.walk.support) := by
  let pRev : G.Walk P.snd Q.fst := P.walk.reverse.copy rfl hjoin
  have hpRev_path : pRev.IsPath := by
    rw [Walk.isPath_copy]; exact P.isPath.reverse
  have hpRev_supp : ∀ z : V, z ∈ pRev.support ↔ z ∈ P.walk.support := by
    intro z; simp [pRev, Walk.support_copy, Walk.support_reverse]
  have hpRev_edge : pRev.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e; simp [pRev]
  let w : G.Walk P.snd Q.snd := pRev.append Q.walk
  have hw_path : w.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, List.nodup_append]
    refine ⟨hpRev_path.support_nodup, Q.isPath.support_nodup.tail, ?_⟩
    intro x hx y hy hxy; subst hxy
    have hxP : x ∈ P.walk.support := (hpRev_supp x).mp hx
    have hxQ : x ∈ Q.walk.support := List.mem_of_mem_tail hy
    have hxeq : x = Q.fst := hsupp x hxP hxQ
    subst hxeq
    have hndQ := Q.isPath.support_nodup
    rw [← Walk.cons_tail_support Q.walk, List.nodup_cons] at hndQ
    exact hndQ.1 hy
  have hne : P.snd ≠ Q.snd := fun heq => by
    have h1 : P.snd = Q.fst := hsupp P.snd (Walk.end_mem_support P.walk)
      (by rw [heq]; exact Walk.end_mem_support Q.walk)
    exact Q.ne_ends (h1.symm.trans heq)
  refine ⟨⟨P.snd, Q.snd, w, hw_path, hne⟩, rfl, rfl, ?_, ?_⟩
  · show (pRev.append Q.walk).toSubgraph.edgeSet = _
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
    rw [← Walk.mem_edges_toSubgraph pRev, hpRev_edge, Walk.mem_edges_toSubgraph]
  · intro z
    show z ∈ (pRev.append Q.walk).support ↔ _
    rw [Walk.mem_support_append_iff, hpRev_supp]

/-- Append a vertex-disjoint (except at `Q.snd`) simple path `P` starting at `Q.snd` onto `Q`. -/
lemma merge_piece_end {V : Type*} {G : SimpleGraph V}
    (Q P : PathPiece G) (hjoin : P.fst = Q.snd)
    (hsupp : ∀ z ∈ P.walk.support, z ∈ Q.walk.support → z = Q.snd) :
    ∃ Q' : PathPiece G,
      Q'.fst = Q.fst ∧ Q'.snd = P.snd ∧
      Q'.walk.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet ∪ P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ Q'.walk.support ↔ z ∈ Q.walk.support ∨ z ∈ P.walk.support) := by
  let pShift : G.Walk Q.snd P.snd := P.walk.copy hjoin rfl
  have hpS_path : pShift.IsPath := by rw [Walk.isPath_copy]; exact P.isPath
  have hpS_supp : ∀ z : V, z ∈ pShift.support ↔ z ∈ P.walk.support := by
    intro z; simp [pShift, Walk.support_copy]
  have hpS_edge : pShift.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e; simp [pShift]
  let w : G.Walk Q.fst P.snd := Q.walk.append pShift
  have hw_path : w.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, List.nodup_append]
    refine ⟨Q.isPath.support_nodup, hpS_path.support_nodup.tail, ?_⟩
    intro x hx y hy hxy; subst hxy
    have hxP : x ∈ P.walk.support := (hpS_supp x).mp (List.mem_of_mem_tail hy)
    have hxeq : x = Q.snd := hsupp x hxP hx
    subst hxeq
    have hndP := hpS_path.support_nodup
    rw [← Walk.cons_tail_support pShift, List.nodup_cons] at hndP
    exact hndP.1 hy
  have hne : Q.fst ≠ P.snd := fun heq => by
    have h1 : Q.fst = Q.snd := hsupp Q.fst
      (by rw [heq]; exact Walk.end_mem_support P.walk) (Walk.start_mem_support Q.walk)
    exact Q.ne_ends h1
  refine ⟨⟨Q.fst, P.snd, w, hw_path, hne⟩, rfl, rfl, ?_, ?_⟩
  · show (Q.walk.append pShift).toSubgraph.edgeSet = _
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
    rw [← Walk.mem_edges_toSubgraph pShift, hpS_edge, Walk.mem_edges_toSubgraph]
  · intro z
    show z ∈ (Q.walk.append pShift).support ↔ _
    rw [Walk.mem_support_append_iff, hpS_supp]

/- ### Section 3: Exact `C1` Strong-BP Step (`strongBP_of_HasC1`) -/

/-- Suppressing a degree-2 vertex `w` with non-adjacent neighbors `a, b` preserves connectedness. -/
lemma connected_contractDeg2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (_hwa : G.Adj w a) (_hwb : G.Adj w b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    (hconn : G.Connected) :
    (contractDeg2 G w a b haw hbw hab).Connected := by
  let G' := contractDeg2 G w a b haw hbw hab
  have hne : Nonempty {z : V // z ≠ w} := ⟨⟨a, haw⟩⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ hne
  intro x y
  obtain ⟨p⟩ := hconn x.1 y.1
  let q := p.toPath
  have liftPath : ∀ (k : ℕ) {u₁ u₂ : V} (r : G.Walk u₁ u₂), r.length ≤ k → r.IsPath →
      ∀ (hu₁ : u₁ ≠ w) (hu₂ : u₂ ≠ w), G'.Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
    intro k
    induction k with
    | zero =>
      intro u₁ u₂ r hlen _ hu₁ hu₂
      cases r with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro u₁ u₂ r hlen hr hu₁ hu₂
      cases r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ z₂ _ hz rest =>
        by_cases hz₂ : z₂ = w
        · subst z₂
          cases rest with
          | nil => exact absurd rfl hu₂
          | @cons _ z₄ _ hz' rest' =>
            have hz₄ : z₄ ≠ w := hz'.ne.symm
            have h1 : u₁ = a ∨ u₁ = b := hdeg2 u₁ hz.symm
            have h2 : z₄ = a ∨ z₄ = b := hdeg2 z₄ hz'
            have h14 : u₁ ≠ z₄ := by
              have hnd := hr.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
              exact fun heq => hnd.1.2 (heq ▸ Walk.start_mem_support rest')
            have hadj_14 : G'.Adj ⟨u₁, hu₁⟩ ⟨z₄, hz₄⟩ := by
              right
              rcases h1 with hu_a | hu_b <;> rcases h2 with hz_a | hz_b
              · exact absurd (hu_a.trans hz_a.symm) h14
              · simp [hu_a, hz_b]
              · simp [Subtype.ext_iff, hu_b, hz_a]
              · exact absurd (hu_b.trans hz_b.symm) h14
            have hlen' : rest'.length ≤ k := by simp at hlen; omega
            exact hadj_14.reachable.trans (ih rest' hlen' hr.of_cons.of_cons hz₄ hu₂)
        · have hadj_12 : G'.Adj ⟨u₁, hu₁⟩ ⟨z₂, hz₂⟩ := Or.inl hz
          have hlen' : rest.length ≤ k := by simp at hlen; omega
          exact hadj_12.reachable.trans (ih rest hlen' hr.of_cons hz₂ hu₂)
  exact liftPath q.1.length q.1 (le_refl _) q.2 x.2 y.2

/-- **Exact `C1` Strong-BP Step:**
If `G` is connected, `Δ(G) ≤ 5`, `HasC1 G`, and `G' = contractDeg2 G` satisfies `StrongBP G'`,
then `G` satisfies `StrongBP G` (`≤ Fintype.card V / 2`)! -/
theorem strongBP_of_HasC1 {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) (hC1 : HasC1 G)
    (hIH : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → (∀ v : W, H.degree v ≤ 5) → StrongBP H) :
    StrongBP G := by
  classical
  obtain ⟨w, a, b, hdw2, hwa, hwb, hab, hnab⟩ := hC1
  have haw : a ≠ w := hwa.ne.symm
  have hbw : b ≠ w := hwb.ne.symm
  have hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b := by
    intro z hwz
    have hNw : G.neighborFinset w = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx <;> subst x
        · exact (mem_neighborFinset G w a).mpr hwa
        · exact (mem_neighborFinset G w b).mpr hwb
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
  have hΔ' : ∀ x : {z : V // z ≠ w}, G'.degree x ≤ 5 := fun x => by
    rw [degree_contractDeg2 hwa hwb hnab hdeg2 x]; exact hΔ x.1
  obtain ⟨L', hL', hlen1', hlen2'⟩ := hIH G' hlt hconn' hΔ'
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
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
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
  have hlen_G : L.length ≤ Fintype.card V / 2 := by
    rw [hL_len]
    by_cases hexc' : IsBPException G'
    · have h1 := hlen1' hexc'
      rcases card_of_isBPException hexc' with hc3 | hc5 <;> omega
    · have h2 := hlen2' hexc'
      omega
  exact ⟨L, ⟨hL_disj, hL_cov⟩, fun _ => hlen_G.trans (by omega), fun _ => hlen_G⟩

/- ### Section 7: Bonus `R2.H1` (`PTree`) Theorem — `hasCleanPair_bp_C4_odd_ends` -/

private lemma card_four_distinct {V : Type*} [DecidableEq V] {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hab; subst hab
    have : ({a, a, c, d} : Finset V).card ≤ 3 := by
      have h1 : ({a, a, c, d} : Finset V) = {a, c, d} := by ext x; simp
      rw [h1]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le c ({d} : Finset V); simp at this; omega)
    omega
  · intro hac; subst hac
    have : ({a, b, a, d} : Finset V).card ≤ 3 := by
      have h1 : ({a, b, a, d} : Finset V) = {a, b, d} := by ext x; simp; tauto
      rw [h1]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({d} : Finset V); simp at this; omega)
    omega
  · intro had; subst had
    have : ({a, b, c, a} : Finset V).card ≤ 3 := by
      have h1 : ({a, b, c, a} : Finset V) = {a, b, c} := by ext x; simp; tauto
      rw [h1]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega
  · intro hbc; subst hbc
    have : ({a, b, b, d} : Finset V).card ≤ 3 := by
      have h1 : ({a, b, b, d} : Finset V) = {a, b, d} := by ext x; simp
      rw [h1]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({d} : Finset V); simp at this; omega)
    omega
  · intro hbd; subst hbd
    have : ({a, b, c, b} : Finset V).card ≤ 3 := by
      have h1 : ({a, b, c, b} : Finset V) = {a, b, c} := by ext x; simp; tauto
      rw [h1]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega
  · intro hcd; subst hcd
    have : ({a, b, c, c} : Finset V).card ≤ 3 := by
      have h1 : ({a, b, c, c} : Finset V) = {a, b, c} := by ext x; simp
      rw [h1]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega

/- ### Section 4: General Path-List Lifting, Conditional Double Subdivision & `C3` Step -/

private lemma card_ne_two {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {z : V // z ≠ u ∧ z ≠ v} = Fintype.card V - 2 := by
  have heq : (Finset.univ.filter (fun z : V => z ≠ u ∧ z ≠ v)) =
      ((Finset.univ : Finset V).erase u).erase v := by
    ext z; simp [and_comm]
  rw [Fintype.card_subtype, heq,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- Every vertex in a supergraph `G'` of `G - {u, v}` is `G'`-reachable from a neighbor of `u` or `v`. -/
private lemma reach_neighbor_of_remove_two {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V}
    (G' : SimpleGraph {z : V // z ≠ u ∧ z ≠ v})
    (hsub : ∀ a b : {z : V // z ≠ u ∧ z ≠ v}, G.Adj a.1 b.1 → G'.Adj a b)
    (x : {z : V // z ≠ u ∧ z ≠ v}) :
    ∃ y : {z : V // z ≠ u ∧ z ≠ v},
      G'.Reachable x y ∧ (G.Adj u y.1 ∨ G.Adj v y.1) := by
  obtain ⟨p⟩ := hconn x.1 u
  have hex : ∀ {a b : V} (q : G.Walk a b) (ha : a ≠ u ∧ a ≠ v), (b = u ∨ b = v) →
      ∃ y : {z : V // z ≠ u ∧ z ≠ v},
        G'.Reachable ⟨a, ha⟩ y ∧ (G.Adj u y.1 ∨ G.Adj v y.1) := by
    intro a b q
    induction q with
    | nil =>
      intro ha hb
      rcases hb with rfl | rfl
      · exact absurd rfl ha.1
      · exact absurd rfl ha.2
    | @cons w₁ w₂ w₃ h12 rest ih =>
      intro hw₁ hw₃
      by_cases hw₂ : w₂ = u ∨ w₂ = v
      · refine ⟨⟨w₁, hw₁⟩, SimpleGraph.Reachable.refl _, ?_⟩
        rcases hw₂ with rfl | rfl
        · exact Or.inl h12.symm
        · exact Or.inr h12.symm
      · push Not at hw₂
        obtain ⟨y, hr, hy⟩ := ih hw₂ hw₃
        exact ⟨y, (hsub ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h12).reachable.trans hr, hy⟩
  exact hex p x.2 (Or.inl rfl)

/-- Map a simple path `p` across an injection `f : V → W` whenever every edge of `p` maps to an
edge of `G₂` (without requiring a global graph homomorphism `G₁ →g G₂`). -/
private lemma map_walk_of_edges {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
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

/-- Map a single `PathPiece` across an injection `f` using `map_walk_of_edges`. -/
private lemma map_piece_of_edges {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f) (P : PathPiece G₁)
    (hadj : ∀ x y : V, s(x, y) ∈ P.walk.edges → G₂.Adj (f x) (f y)) :
    ∃ Q : PathPiece G₂,
      Q.fst = f P.fst ∧ Q.snd = f P.snd ∧
      Q.walk.support = P.walk.support.map f ∧
      Q.walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  obtain ⟨q, hq_p, hq_supp, hq_edge⟩ := map_walk_of_edges f hf P.walk P.isPath hadj
  exact ⟨⟨f P.fst, f P.snd, q, hq_p, fun h => P.ne_ends (hf h)⟩, rfl, rfl, hq_supp, hq_edge⟩

/-- Map an entire `PairwiseEdgeDisj` path list across an injection `f` whenever every edge in
`edgeUnion L` maps to an edge of `G₂`. -/
private lemma map_pathList_of_edges {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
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
Given any `PairwiseEdgeDisj` path list `L'` in a graph `G'` on `{z // z ≠ u ∧ z ≠ v}` whose edges
all lie in `G` except possibly `{s(a₁, b₁), s(a₂, b₂)}`, subdivides `s(a₁, b₁)` via `u` IF present
in `edgeUnion L'`, and subdivides `s(a₂, b₂)` via `v` IF present in `edgeUnion L'`. -/
private lemma conditional_double_subdivide {V : Type*} [DecidableEq V] {G : SimpleGraph V}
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
  -- Step 1: move `L'` from `G'` to `G₁` (subdividing `s(a₁, b₁)` via `⟨u, huv⟩` if present).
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
  -- Note `s(a₂, b₂) ∈ Sym2.map Subtype.val '' edgeUnion L₁ ↔ s(a₂, b₂) ∈ Sym2.map Subtype.val '' edgeUnion L'`!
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
  -- Step 2: move `L₁` from `G₁` to `G` (subdividing `s(a₂, b₂)` via `v` if present).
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

set_option maxHeartbeats 400000 in
/-- **Exact `C3` Strong-BP Step (`strongBP_of_HasC3`):**
For any connected graph `G` with `Δ ≤ 5`, `n ≥ 6`, and `HasC3 G`, handles BOTH the connected
`G'` case (via `bp_C3_deg4_edge_two_common_lift` + `C3SingleExcHyp`) AND the 2-component `G'`
case (via `EndAvoidHyp` + `conditional_double_subdivide` + `merge_piece_start`/`merge_piece_end`)! -/
theorem strongBP_of_HasC3 {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) (h6 : 6 ≤ Fintype.card V)
    (hC3 : HasC3 G)
    (hEA : EndAvoidHyp) (hC3Exc : C3SingleExcHyp)
    (hIH : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → (∀ v : W, H.degree v ≤ 5) → StrongBP H) :
    StrongBP G := by
  classical
  obtain ⟨u, v, c₁, c₂, t₃, w₃, huv, hdu4, hdv4, hc₁₂, htw, hNu, hNv⟩ := hC3
  have hNu_card : ({v, c₁, c₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu4]
  have hNv_card : ({u, c₁, c₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdv4]
  have hdu := card_four_distinct hNu_card
  have hdv := card_four_distinct hNv_card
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
  have hcard' : Fintype.card {z : V // z ≠ u ∧ z ≠ v} = Fintype.card V - 2 := card_ne_two huv.ne
  have hΔ' : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, G'.degree x ≤ 5 := fun x =>
    (bpC3Graph_degree_le huv hdu4 hdv4 hNu hNv htw ht₃c₂ hc₁w₃ x).trans (hΔ x.1)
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
    obtain ⟨y, hr, hy⟩ := reach_neighbor_of_remove_two hconn G' (fun _ _ h => Or.inl h) x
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
  -- Split on whether `G'` is connected (`comp₁ = comp₂`) or has 2 components (`comp₁ ≠ comp₂`)!
  by_cases hsame : comp₁ = comp₂
  · -- **Case 1: `G'` is connected!**
    have hconn' : G'.Connected := by
      have hne : Nonempty {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃'⟩
      refine @SimpleGraph.Connected.mk _ _ ?_ hne
      intro a b
      have ha : G'.connectedComponentMk a = comp₁ := (hcomp_two a).elim id (fun h => h.trans hsame.symm)
      have hb : G'.connectedComponentMk b = comp₁ := (hcomp_two b).elim id (fun h => h.trans hsame.symm)
      exact ConnectedComponent.exact (ha.trans hb.symm)
    by_cases hexc' : IsBPException G'
    · -- `|V(G')| ∈ {3, 5}` and `n ≥ 6` ⇒ `n = 7` ⇒ discharge via `C3SingleExcHyp`!
      have h7 : Fintype.card V = 7 := by
        rcases card_of_isBPException hexc' with h3 | h5 <;> omega
      let e7 : V ≃ Fin 7 := Fintype.equivFinOfCardEq h7
      let G7 : SimpleGraph (Fin 7) := SimpleGraph.comap e7.symm G
      let iso : G ≃g G7 := { toEquiv := e7, map_rel_iff' := by intro x y; simp [G7] }
      have hconn7 : G7.Connected := by
        have hne : Nonempty (Fin 7) := ⟨0⟩
        refine @SimpleGraph.Connected.mk _ _ ?_ hne
        intro x y
        obtain ⟨p⟩ := hconn (e7.symm x) (e7.symm y)
        exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
      have hdeg7 : ∀ x : Fin 7, G7.degree x = G.degree (e7.symm x) := fun x => by
        rw [← G7.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        have hmap : (G.neighborFinset (e7.symm x)).image e7 = G7.neighborFinset x := by
          ext y; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa [iso] using iso.map_rel_iff.mpr hz
          · intro hy; refine ⟨e7.symm y, ?_, by simp⟩; exact iso.symm.map_rel_iff.mpr hy
        rw [← hmap, Finset.card_image_of_injective _ e7.injective]
      have hΔ7 : ∀ x : Fin 7, G7.degree x ≤ 5 := fun x => by rw [hdeg7 x]; exact hΔ _
      have hC3_7 : HasC3 G7 := by
        refine ⟨e7 u, e7 v, e7 c₁, e7 c₂, e7 t₃, e7 w₃, iso.map_rel_iff.mpr huv,
          by rw [hdeg7, Equiv.symm_apply_apply]; exact hdu4,
          by rw [hdeg7, Equiv.symm_apply_apply]; exact hdv4,
          fun h => hc₁₂ (e7.injective h), fun h => htw (e7.injective h), ?_, ?_⟩
        · ext x; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          have : G7.Adj (e7 u) x ↔ G.Adj u (e7.symm x) := by
            simpa [iso] using (iso.symm.map_rel_iff (a := e7 u) (b := x)).symm
          rw [this, ← mem_neighborFinset, hNu]
          simp [Equiv.symm_apply_eq]
        · ext x; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          have : G7.Adj (e7 v) x ↔ G.Adj v (e7.symm x) := by
            simpa [iso] using (iso.symm.map_rel_iff (a := e7 v) (b := x)).symm
          rw [this, ← mem_neighborFinset, hNv]
          simp [Equiv.symm_apply_eq]
      exact strongBP_of_iso iso.symm (hC3Exc G7 hconn7 hΔ7 hC3_7)
    · -- `G'` is connected & NOT an exception ⇒ `L'.length ≤ (n - 2) / 2` ⇒ `Q :: L_sub` has length `≤ n / 2`!
      obtain ⟨L', hL', _, hlen'⟩ := hIH G' (by omega) hconn' hΔ'
      have hL'_le : L'.length ≤ (Fintype.card V - 2) / 2 := by
        have := hlen' hexc'; rwa [hcard'] at this
      obtain ⟨Q, L_sub, hQL, hlen_sub, _, _, _, _, _⟩ :=
        bp_C3_deg4_edge_two_common_lift huv hdu4 hdv4 hNu hNv htw ht₃c₂ hc₁w₃ hL'
      refine ⟨Q :: L_sub, hQL, ?_, ?_⟩
      · intro _; simp only [List.length_cons, hlen_sub]; omega
      · intro _; simp only [List.length_cons, hlen_sub]; omega
  · -- **Case 2: `G'` has EXACTLY 2 disjoint connected components `comp₁` and `comp₂`!**
    let S₁ : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = comp₁}
    let S₂ : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = comp₂}
    let H₁ := G'.induce S₁
    let H₂ := G'.induce S₂
    have hconn1 : H₁.Connected := connected_induce_component comp₁
    have hconn2 : H₂.Connected := connected_induce_component comp₂
    have hΔ1 : ∀ x : S₁, H₁.degree x ≤ 5 := fun x => by
      rw [degree_induce_component comp₁ x]; exact hΔ' x.1
    have hΔ2 : ∀ x : S₂, H₂.degree x ≤ 5 := fun x => by
      rw [degree_induce_component comp₂ x]; exact hΔ' x.1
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
    -- Central path `Q₀` of `C3` (same construction as in `bp_C3_deg4_edge_two_common_lift`):
    let q₁ : V := if G.Adj t₃ c₂ then t₃ else c₂
    let o₁ : V := if G.Adj t₃ c₂ then c₂ else t₃
    let q₂ : V := if G.Adj c₁ w₃ then w₃ else c₁
    let o₂ : V := if G.Adj c₁ w₃ then c₁ else w₃
    have hq₁_in : (⟨q₁, by dsimp [q₁]; split_ifs <;> assumption⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S₁ := by
      dsimp [q₁, S₁]; split_ifs
      · rfl
      · exact hc₂_comp
    have ho₁_in : (⟨o₁, by dsimp [o₁]; split_ifs <;> assumption⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S₁ := by
      dsimp [o₁, S₁]; split_ifs
      · exact hc₂_comp
      · rfl
    have hq₂_in : (⟨q₂, by dsimp [q₂]; split_ifs <;> assumption⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S₂ := by
      dsimp [q₂, S₂]; split_ifs
      · exact hw₃_comp
      · rfl
    have ho₂_in : (⟨o₂, by dsimp [o₂]; split_ifs <;> assumption⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S₂ := by
      dsimp [o₂, S₂]; split_ifs
      · rfl
      · exact hw₃_comp
    have hq₁o₁_ne : q₁ ≠ o₁ := by dsimp [q₁, o₁]; split_ifs; exact ht₃c₂; exact ht₃c₂.symm
    have hq₂o₂_ne : q₂ ≠ o₂ := by dsimp [q₂, o₂]; split_ifs; exact hc₁w₃.symm; exact hc₁w₃
    have hpair1 : s(q₁, o₁) = s(t₃, c₂) := by
      dsimp [q₁, o₁]; split_ifs; rfl; exact Sym2.eq_swap
    have hpair2 : s(q₂, o₂) = s(c₁, w₃) := by
      dsimp [q₂, o₂]; split_ifs; exact Sym2.eq_swap; rfl
    -- Build the central `G`-path `Q₀` from `q₁` to `q₂`:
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
            Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
            Set.mem_singleton_iff]
        · intro z hz; simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨Q₀, hQ₀_fst, hQ₀_snd, hQ₀_edge, hQ₀_supp⟩ := hQ₀_ex
    -- Helper: extract `(optP, rest)` from component `H₁` (and symmetrically `H₂`)!
    have hex1 : ∃ (optP₁ : Option (PathPiece G)) (rest₁ : List (PathPiece H₁)),
        rest₁.length ≤ Fintype.card S₁ / 2 ∧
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
      by_cases hexc1 : IsBPException H₁
      · let q₁H : S₁ := ⟨⟨q₁, by dsimp [q₁]; split_ifs <;> assumption⟩, hq₁_in⟩
        let o₁H : S₁ := ⟨⟨o₁, by dsimp [o₁]; split_ifs <;> assumption⟩, ho₁_in⟩
        have hdeg_q1 : 2 ≤ H₁.degree q₁H := (degree_ge_of_isBPException hexc1 q₁H).2.2.2
        have hfree : ∃ y : S₁, H₁.Adj q₁H y ∧ y ∉ ({o₁H} : Finset S₁) ∧
            s(q₁H, y) ∉ ({s(q₁H, o₁H)} : Finset (Sym2 S₁)) := by
          have hcard_gt : 1 < (H₁.neighborFinset q₁H).card := by
            rw [H₁.card_neighborFinset_eq_degree]; omega
          have hne_em : ((H₁.neighborFinset q₁H).erase o₁H).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hem
            have hsub : H₁.neighborFinset q₁H ⊆ {o₁H} := by
              intro z hz; by_contra hzo
              exact (Finset.notMem_empty z) (hem ▸ Finset.mem_erase.mpr ⟨by simpa using hzo, hz⟩)
            have := Finset.card_le_card hsub; simp at this; omega
          obtain ⟨y, hy⟩ := hne_em
          rw [Finset.mem_erase, mem_neighborFinset] at hy
          refine ⟨y, hy.2, by simp [hy.1], ?_⟩
          simp only [Finset.mem_singleton]
          intro hsym
          rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hsym :
              (q₁H = q₁H ∧ y = o₁H) ∨ (q₁H = o₁H ∧ y = q₁H)) with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hy.1 h'
          · exact hq₁o₁_ne (congrArg (fun a : S₁ => a.1.1) h')
        obtain ⟨P₁', rest₁, hdec₁, hlen₁, hfst₁, hnoV₁, hnoE₁⟩ :=
          endAvoid_of_hyp hEA hexc1 q₁H {o₁H} {s(q₁H, o₁H)} (by simp)
            (by simp; intro h; exact hq₁o₁_ne (congrArg (fun a : S₁ => a.1.1) h))
            (by simp) hfree
        have hrest_le : rest₁.length ≤ Fintype.card S₁ / 2 := by
          simp only [List.length_cons] at hlen₁
          rcases card_of_isBPException hexc1 with h3 | h5 <;> omega
        have hpw₁ := List.pairwise_cons.mp hdec₁.1
        -- Lift `P₁'` directly into `G` (since `P₁'` avoids `s(t₃, c₂)` and `S₁` avoids `c₁, w₃`!).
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
        refine ⟨some P₁, rest₁, hrest_le, hpw₁.2, ?_⟩
        refine ⟨by rw [hP₁_fst, hfst₁], ?_, ?_, ?_, ?_⟩
        · intro z hz
          rw [hP₁_supp, List.mem_map] at hz
          rcases hz with ⟨w, hw, rfl⟩
          exact ⟨fun heq => hnoV₁ w hw (Finset.mem_singleton.mpr (hf heq)), w.1.2, w.2⟩
        · intro he
          rw [hP₁_edge] at he
          rcases he with ⟨e', he', heq⟩
          induction e' using Sym2.ind with | _ x y =>
          exact hP₁'_no_e1 x y ((Walk.mem_edges_toSubgraph _).mp he') (by simpa [f, Sym2.map_mk] using heq)
        · rw [hP₁_edge, ← hf_img]
          refine Set.disjoint_image_of_injective (Sym2.map.injective hf) ?_
          rw [Set.disjoint_left]; intro e he1 he2
          rcases Set.mem_iUnion₂.mp he2 with ⟨R, hR, heR⟩
          exact Set.disjoint_left.mp (hpw₁.1 R hR) he1 heR
        · rw [hP₁_edge, ← hf_img, ← hf_img, ← Set.image_union]
          congr 1
          rw [← hdec₁.2]
          ext e; simp [edgeUnion]
      · obtain ⟨L₁, hL₁, _, hlen₁⟩ := hIH H₁ hcard1_lt hconn1 hΔ1
        exact ⟨none, L₁, hlen₁ hexc1, hL₁.1, hL₁.2⟩
    have hex2 : ∃ (optP₂ : Option (PathPiece G)) (rest₂ : List (PathPiece H₂)),
        rest₂.length ≤ Fintype.card S₂ / 2 ∧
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
      by_cases hexc2 : IsBPException H₂
      · let q₂H : S₂ := ⟨⟨q₂, by dsimp [q₂]; split_ifs <;> assumption⟩, hq₂_in⟩
        let o₂H : S₂ := ⟨⟨o₂, by dsimp [o₂]; split_ifs <;> assumption⟩, ho₂_in⟩
        have hdeg_q2 : 2 ≤ H₂.degree q₂H := (degree_ge_of_isBPException hexc2 q₂H).2.2.2
        have hfree : ∃ y : S₂, H₂.Adj q₂H y ∧ y ∉ ({o₂H} : Finset S₂) ∧
            s(q₂H, y) ∉ ({s(q₂H, o₂H)} : Finset (Sym2 S₂)) := by
          have hcard_gt : 1 < (H₂.neighborFinset q₂H).card := by
            rw [H₂.card_neighborFinset_eq_degree]; omega
          have hne_em : ((H₂.neighborFinset q₂H).erase o₂H).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hem
            have hsub : H₂.neighborFinset q₂H ⊆ {o₂H} := by
              intro z hz; by_contra hzo
              exact (Finset.notMem_empty z) (hem ▸ Finset.mem_erase.mpr ⟨by simpa using hzo, hz⟩)
            have := Finset.card_le_card hsub; simp at this; omega
          obtain ⟨y, hy⟩ := hne_em
          rw [Finset.mem_erase, mem_neighborFinset] at hy
          refine ⟨y, hy.2, by simp [hy.1], ?_⟩
          simp only [Finset.mem_singleton]
          intro hsym
          rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hsym :
              (q₂H = q₂H ∧ y = o₂H) ∨ (q₂H = o₂H ∧ y = q₂H)) with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hy.1 h'
          · exact hq₂o₂_ne (congrArg (fun a : S₂ => a.1.1) h')
        obtain ⟨P₂', rest₂, hdec₂, hlen₂, hfst₂, hnoV₂, hnoE₂⟩ :=
          endAvoid_of_hyp hEA hexc2 q₂H {o₂H} {s(q₂H, o₂H)} (by simp)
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
        refine ⟨some P₂, rest₂, hrest_le, hpw₂.2, ?_⟩
        refine ⟨by rw [hP₂_fst, hfst₂], ?_, ?_, ?_, ?_⟩
        · intro z hz
          rw [hP₂_supp, List.mem_map] at hz
          rcases hz with ⟨w, hw, rfl⟩
          exact ⟨fun heq => hnoV₂ w hw (Finset.mem_singleton.mpr (hf heq)), w.1.2, w.2⟩
        · intro he
          rw [hP₂_edge] at he
          rcases he with ⟨e', he', heq⟩
          induction e' using Sym2.ind with | _ x y =>
          exact hP₂'_no_e2 x y ((Walk.mem_edges_toSubgraph _).mp he') (by simpa [f, Sym2.map_mk] using heq)
        · rw [hP₂_edge, ← hf_img]
          refine Set.disjoint_image_of_injective (Sym2.map.injective hf) ?_
          rw [Set.disjoint_left]; intro e he1 he2
          rcases Set.mem_iUnion₂.mp he2 with ⟨R, hR, heR⟩
          exact Set.disjoint_left.mp (hpw₂.1 R hR) he1 heR
        · rw [hP₂_edge, ← hf_img, ← hf_img, ← Set.image_union]
          congr 1
          rw [← hdec₂.2]
          ext e; simp [edgeUnion]
      · obtain ⟨L₂, hL₂, _, hlen₂⟩ := hIH H₂ hcard2_lt hconn2 hΔ2
        exact ⟨none, L₂, hlen₂ hexc2, hL₂.1, hL₂.2⟩
    obtain ⟨optP₁, rest₁, hlen1, hdisj1, hspec1⟩ := hex1
    obtain ⟨optP₂, rest₂, hlen2, hdisj2, hspec2⟩ := hex2
    -- Combine `rest₁` and `rest₂` into `R : List (PathPiece G')`:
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
    -- Notice BOTH `s(t₃, c₂)` and `s(c₁, w₃)` lie in `Sym2.map Subtype.val '' edgeUnion R`!
    have he1_in_H1 : s(t₃, c₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet) := by
      refine ⟨s(t₃', c₂'), ⟨s(⟨t₃', rfl⟩, ⟨c₂', hc₂_comp⟩), Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩,
        by simp [Sym2.map_mk, t₃', c₂']⟩
    have he2_in_H2 : s(c₁, w₃) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet) := by
      refine ⟨s(c₁', w₃'), ⟨s(⟨c₁', rfl⟩, ⟨w₃', hw₃_comp⟩), Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩,
        by simp [Sym2.map_mk, c₁', w₃']⟩
    have he1_in_R : s(t₃, c₂) ∈ Sym2.map Subtype.val '' edgeUnion R := by
      rw [hR_union]; left
      cases optP₁ with
      | none => rw [hspec1]; exact he1_in_H1
      | some P₁ =>
        have := hspec1.2.2.2.2 ▸ he1_in_H1
        exact this.resolve_left hspec1.2.2.1
    have he2_in_R : s(c₁, w₃) ∈ Sym2.map Subtype.val '' edgeUnion R := by
      rw [hR_union]; right
      cases optP₂ with
      | none => rw [hspec2]; exact he2_in_H2
      | some P₂ =>
        have := hspec2.2.2.2.2 ▸ he2_in_H2
        exact this.resolve_left hspec2.2.2.1
    -- Subdivide `s(t₃, c₂)` via `u` and `s(c₁, w₃)` via `v` in `R`!
    obtain ⟨R_G, hRG_len, hRG_disj, hRG_union⟩ :=
      conditional_double_subdivide huv.ne hut₃ huc₂ hvc₁ hvw₃ hc₁w₃ he12
        ht₃_ne hc₂_ne hc₁_ne hw₃_ne G' (fun _ _ h => h) hR_disj
    rw [if_pos he1_in_R, if_pos he2_in_R] at hRG_union
    -- Merge `optP₁` (if any) onto `Q₀.fst = q₁`, and `optP₂` (if any) onto `Q₁.snd = q₂`!
    let EP₁ : Set (Sym2 V) := optP₁.elim ∅ (fun P => P.walk.toSubgraph.edgeSet)
    let EP₂ : Set (Sym2 V) := optP₂.elim ∅ (fun P => P.walk.toSubgraph.edgeSet)
    have hQ₁_ex : ∃ Q₁ : PathPiece G,
        Q₁.snd = q₂ ∧
        Q₁.walk.toSubgraph.edgeSet = EP₁ ∪ Q₀.walk.toSubgraph.edgeSet ∧
        (∀ z ∈ Q₁.walk.support, z ∈ Q₀.walk.support ∨ ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S₁) := by
      cases optP₁ with
      | none =>
        exact ⟨Q₀, hQ₀_snd, by simp [EP₁], fun z hz => Or.inl hz⟩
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
            · dsimp [q₁, o₁] at hz_no1 ⊢; split_ifs at hz_no1 ⊢
              · exact absurd rfl hz_no1
              · rfl
            · dsimp [q₁, o₁] at hz_no1 ⊢; split_ifs at hz_no1 ⊢
              · rfl
              · exact absurd rfl hz_no1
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
            rcases hQ₁_supp z hzQ with hzQ₀ | ⟨hz_ne', hz_S1⟩
            · rcases hQ₀_supp z hzQ₀ with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hz_ne.1
              · exact absurd rfl hz_ne.2
              · dsimp [q₂, o₂] at hz_no2 ⊢; split_ifs at hz_no2 ⊢
                · exact absurd rfl hz_no2
                · rfl
              · exact absurd ((by rw [show (⟨z, hz_ne⟩ : {x : V // x ≠ u ∧ x ≠ v}) = c₂' from Subtype.ext rfl]; exact hc₂_comp : G'.connectedComponentMk ⟨z, hz_ne⟩ = comp₁).symm.trans hz_S2) hsame
              · exact absurd ((show G'.connectedComponentMk ⟨z, hz_ne⟩ = comp₁ from rfl).symm.trans hz_S2) hsame
              · dsimp [q₂, o₂] at hz_no2 ⊢; split_ifs at hz_no2 ⊢
                · rfl
                · exact absurd rfl hz_no2
            · exact absurd (hz_S1.symm.trans hz_S2) hsame)
        exact ⟨Q₂, by rw [hQ₂_edge, hQ₁_edge]; rfl⟩
    obtain ⟨Q₂, hQ₂_edge⟩ := hQ₂_ex
    -- Helper: `H₁` and `H₂` edge images in `V` are disjoint and their union equals `Sym2.map Subtype.val '' G'.edgeSet`!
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
        · refine ⟨Sym2.map Subtype.val e₁, ?_, rfl⟩
          induction e₁ using Sym2.ind with | _ x y => exact he₁
        · refine ⟨Sym2.map Subtype.val e₂, ?_, rfl⟩
          induction e₂ using Sym2.ind with | _ x y => exact he₂
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ x y =>
        have hxy : G'.connectedComponentMk x = G'.connectedComponentMk y :=
          ConnectedComponent.sound (show G'.Adj x y from he').reachable
        rcases hcomp_two x with hx1 | hx2
        · left
          refine ⟨s(x, y), ⟨s(⟨x, hx1⟩, ⟨y, hxy.symm.trans hx1⟩), he', by simp [Sym2.map_mk]⟩, rfl⟩
        · right
          refine ⟨s(x, y), ⟨s(⟨x, hx2⟩, ⟨y, hxy.symm.trans hx2⟩), he', by simp [Sym2.map_mk]⟩, rfl⟩
    have hEP1_sub : EP₁ ⊆ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet) := by
      cases optP₁ with
      | none => exact Set.empty_subset _
      | some P₁ => rw [← hspec1.2.2.2.2]; exact Set.subset_union_left
    have hEP2_sub : EP₂ ⊆ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet) := by
      cases optP₂ with
      | none => exact Set.empty_subset _
      | some P₂ => rw [← hspec2.2.2.2.2]; exact Set.subset_union_left
    have hEP_no_e12 : ∀ e ∈ EP₁ ∪ EP₂, e ≠ s(t₃, c₂) ∧ e ≠ s(c₁, w₃) := by
      intro e he
      rcases he with he1 | he2
      · cases optP₁ with
        | none => exact absurd he1 (Set.notMem_empty _)
        | some P₁ =>
          refine ⟨fun h => hspec1.2.2.1 (h ▸ he1), fun h =>
            Set.disjoint_left.mp hH12_disj (hEP1_sub he1) (h ▸ he2_in_H2)⟩
      · cases optP₂ with
        | none => exact absurd he2 (Set.notMem_empty _)
        | some P₂ =>
          refine ⟨fun h => Set.disjoint_left.mp hH12_disj (h ▸ he1_in_H1) (hEP2_sub he2),
            fun h => hspec2.2.2.1 (h ▸ he2)⟩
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
      · cases optP₁ with
        | none => exact Set.empty_disjoint _
        | some P₁ => exact hspec1.2.2.2.1
      · cases optP₂ with
        | none => exact Set.empty_disjoint _
        | some P₂ => exact hspec2.2.2.2.1
    have hEP_union_R : (EP₁ ∪ EP₂) ∪ (Sym2.map Subtype.val '' edgeUnion R) =
        Sym2.map Subtype.val '' G'.edgeSet := by
      rw [hR_union, ← hH12_union]
      have h1 : EP₁ ∪ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₁) =
          Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₁.edgeSet) := by
        cases optP₁ with
        | none => simp [EP₁, hspec1]
        | some P₁ => exact hspec1.2.2.2.2
      have h2 : EP₂ ∪ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest₂) =
          Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H₂.edgeSet) := by
        cases optP₂ with
        | none => simp [EP₂, hspec2]
        | some P₂ => exact hspec2.2.2.2.2
      rw [← h1, ← h2]
      ext e; simp only [Set.mem_union]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      · rintro ((h | h) | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
    -- Verify `Q₂` is edge-disjoint from `R_G` and `Q₂ :: R_G` covers `G.edgeSet`!
    have hno_uv_G' : ∀ e ∈ Sym2.map Subtype.val '' G'.edgeSet, u ∉ e ∧ v ∉ e := by
      rintro e ⟨e', _, rfl⟩
      induction e' using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
      exact ⟨⟨x.2.1.symm, y.2.1.symm⟩, ⟨x.2.2.symm, y.2.2.symm⟩⟩
    have hQ₂_disj_RG : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion R_G) := by
      rw [hQ₂_edge, hRG_union, Set.disjoint_left]
      intro e heQ heR
      have hnot_uv_EP : ∀ x ∈ EP₁ ∪ EP₂, u ∉ x ∧ v ∉ x := fun x hx =>
        hno_uv_G' x (hEP_union_R ▸ Or.inl hx)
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
          · split_ifs at h1 with ha
            · exact hne12 (Or.inl h1)
            · exact h1
          · split_ifs at h2 with ha
            · exact hne12 (Or.inr h2)
            · exact h2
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
      rw [hcons]
      ext e; constructor
      · rintro (heQ | heR)
        · exact Q₂.walk.toSubgraph.edgeSet_subset heQ
        · rcases Set.mem_iUnion₂.mp heR with ⟨P, _, hPe⟩
          exact P.walk.toSubgraph.edgeSet_subset hPe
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
            have h1 : G.Adj t₃ c₂ := heG
            simp [h1]
          · by_cases he2 : e = s(c₁, w₃)
            · subst he2; left; left; right; rw [hQ₀_edge]; right
              have h2 : G.Adj c₁ w₃ := heG
              simp [h2]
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
    have hlen_final : (Q₂ :: R_G).length ≤ Fintype.card V / 2 := by
      rw [List.length_cons, hRG_len]
      change (rest₁.map liftInduce ++ rest₂.map liftInduce).length + 1 ≤ Fintype.card V / 2
      rw [List.length_append, List.length_map, List.length_map]
      omega
    exact ⟨Q₂ :: R_G, ⟨hdisj_all, hcov⟩, fun _ => hlen_final.trans (by omega), fun _ => hlen_final⟩

/- ### Section 5: Exact `C4` Strong-BP Step (`strongBP_of_HasC4`) -/

open scoped Classical in
/-- Direct `K₅ - e` lift in Configuration `C4`: when a `K₅ - e` component `H` of `bpC4Graph`
contains at least one of `{s(t₁, t₂), s(w₁, w₂)}`, `SubdivK5meHyp` (plus `single_subdivide_pathList`
if BOTH edges lie in `H`) yields `≤ 2` pairwise edge-disjoint paths in `G` covering all edges of `H`
with the added edge(s) replaced by `{t₁u, ut₂}` / `{w₁v, vw₂}`. -/
private lemma c4_direct_K5me_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (huv : u ≠ v) (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂)
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (S : Set {z : V // z ≠ u ∧ z ≠ v})
    [Fintype S] [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).Adj]
    (hK5e : IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S))
    (hSub : SubdivK5meHyp)
    (he_in : s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet) ∨
      s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet)) :
    let E_H : Set (Sym2 V) :=
      Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet)
    ∃ L_dir : List (PathPiece G),
      L_dir.length ≤ 2 ∧
      PairwiseEdgeDisj L_dir ∧
      edgeUnion L_dir =
        (E_H \ {s(t₁, t₂), s(w₁, w₂)}) ∪
        (if s(t₁, t₂) ∈ E_H then {s(t₁, u), s(u, t₂)} else ∅) ∪
        (if s(w₁, w₂) ∈ E_H then {s(w₁, v), s(v, w₂)} else ∅) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let H := G'.induce S
  let E_H : Set (Sym2 V) := Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet)
  by_cases h1 : s(t₁, t₂) ∈ E_H
  · obtain ⟨_, ⟨e₁, he₁_H, rfl⟩, he₁_eq⟩ := id h1
    induction e₁ using Sym2.ind with | _ a b =>
    have hab_H : H.Adj a b := he₁_H
    have hab_eq : s(a.1.1, b.1.1) = s(t₁, t₂) := by simpa [Sym2.map_mk] using he₁_eq
    have hab_u : G.Adj u a.1.1 ∧ G.Adj u b.1.1 := by
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
          (a.1.1 = t₁ ∧ b.1.1 = t₂) ∨ (a.1.1 = t₂ ∧ b.1.1 = t₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha ▸ hut₁, hb ▸ hut₂⟩
      · exact ⟨ha ▸ hut₂, hb ▸ hut₁⟩
    obtain ⟨L_s, hLs_dec, hLs_len⟩ := subdivK5me_of_hyp hSub hK5e hab_H
    let f : Option S → V := fun o => o.elim u (fun x => x.1.1)
    have hf : Function.Injective f := by
      rintro (_ | x) (_ | y) h
      · rfl
      · exact absurd h.symm y.1.2.1
      · exact absurd h x.1.2.1
      · exact congrArg some (Subtype.ext (Subtype.ext h))
    have hf_edgeSet : Sym2.map f '' (subdivEdgeGraph H a b).edgeSet =
        (E_H \ {s(t₁, t₂)}) ∪ {s(t₁, u), s(u, t₂)} := by
      have hpair_u : ({s(a.1.1, u), s(u, b.1.1)} : Set (Sym2 V)) = {s(t₁, u), s(u, t₂)} := by
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
            (a.1.1 = t₁ ∧ b.1.1 = t₂) ∨ (a.1.1 = t₂ ∧ b.1.1 = t₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
        · rw [ha, hb]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inr Sym2.eq_swap
            · exact Or.inl Sym2.eq_swap
          · rintro (rfl | rfl)
            · exact Or.inr Sym2.eq_swap
            · exact Or.inl Sym2.eq_swap
      ext e; rw [← hpair_u]
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ x y =>
        cases x with
        | none =>
          cases y with
          | none => exact absurd he' id
          | some y =>
            rcases (show y = a ∨ y = b from he') with rfl | rfl
            · right; left; simp [f, Sym2.map_mk, Sym2.eq_swap]
            · right; right; simp [f, Sym2.map_mk]
        | some x =>
          cases y with
          | none =>
            rcases (show x = a ∨ x = b from he') with rfl | rfl
            · right; left; simp [f, Sym2.map_mk]
            · right; right; simp [f, Sym2.map_mk, Sym2.eq_swap]
          | some y =>
            rcases (show H.Adj x y ∧ s(x, y) ≠ s(a, b) from he') with ⟨hxy, hne⟩
            left
            refine ⟨⟨s(x.1, y.1), ⟨s(x, y), hxy, by simp [Sym2.map_mk]⟩, by simp [f, Sym2.map_mk]⟩, ?_⟩
            intro heq; apply hne
            have : s(x.1.1, y.1.1) = s(a.1.1, b.1.1) := by
              simpa [f, Sym2.map_mk, hab_eq] using heq
            exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
              (by simpa [Sym2.map_mk] using this)
      · rintro (⟨⟨_, ⟨e', he', rfl⟩, rfl⟩, hne⟩ | rfl | rfl)
        · induction e' using Sym2.ind with | _ x y =>
          refine ⟨s(some x, some y), ⟨he', fun h => hne ?_⟩, by simp [f, Sym2.map_mk]⟩
          have := congrArg (Sym2.map (fun p : S => p.1.1)) h
          simpa [Sym2.map_mk, hab_eq] using this
        · exact ⟨s(some a, none), Or.inl rfl, by simp [f, Sym2.map_mk]⟩
        · exact ⟨s(none, some b), Or.inr rfl, by simp [f, Sym2.map_mk]⟩
    by_cases h2 : s(w₁, w₂) ∈ E_H
    · have h2_in : s(w₁, w₂) ∈ Sym2.map f '' edgeUnion L_s := by
        rw [hLs_dec.2, hf_edgeSet]; left; exact ⟨h2, he12.symm⟩
      obtain ⟨L_dir, hlen_dir, hdisj_dir, hunion_dir, _, _⟩ :=
        single_subdivide_pathList (G := G) (G' := subdivEdgeGraph H a b) f hf
          v w₁ w₂ (fun o => by cases o with | none => exact huv | some x => exact x.1.2.2)
          hvw₁ hvw₂
          (fun x y hxy hne => by
            cases x with
            | none =>
              cases y with
              | none => exact absurd hxy id
              | some y => rcases hxy with rfl | rfl; exact hab_u.1; exact hab_u.2
            | some x =>
              cases y with
              | none => rcases hxy with rfl | rfl; exact hab_u.1.symm; exact hab_u.2.symm
              | some y =>
                rcases hxy.1 with hG | he1' | he2'
                · exact hG
                · exfalso; apply hxy.2
                  exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
                    (by rw [Sym2.map_mk, Sym2.map_mk]; exact he1'.trans hab_eq.symm)
                · exact absurd he2' hne)
          hLs_dec.1 h2_in
      refine ⟨L_dir, hlen_dir.symm ▸ hLs_len, hdisj_dir, ?_⟩
      rw [hunion_dir, hLs_dec.2, hf_edgeSet, if_pos h1, if_pos h2]
      have hnot_w : s(t₁, u) ≠ s(w₁, w₂) ∧ s(u, t₂) ≠ s(w₁, w₂) := by
        have hno_u : u ∉ s(w₁, w₂) := fun hu_w => by
          rcases h2 with ⟨_, ⟨e₂, _, rfl⟩, he₂⟩
          induction e₂ using Sym2.ind with | _ p q =>
          have : u ∈ s(p.1.1, q.1.1) :=
            (by simpa [Sym2.map_mk] using he₂ : s(p.1.1, q.1.1) = s(w₁, w₂)) ▸ hu_w
          rcases Sym2.mem_iff.mp this with hp | hq
          · exact p.1.2.1 hp.symm
          · exact q.1.2.1 hq.symm
        exact ⟨fun h => hno_u (h ▸ Sym2.mem_mk_right t₁ u), fun h => hno_u (h ▸ Sym2.mem_mk_left u t₂)⟩
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · rintro (⟨⟨he, hne1⟩ | rfl | rfl, hne2⟩ | rfl | rfl)
        · exact Or.inl (Or.inl ⟨he, hne1, hne2⟩)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro ((⟨he, hne1, hne2⟩ | rfl | rfl) | rfl | rfl)
        · exact Or.inl ⟨Or.inl ⟨he, hne1⟩, hne2⟩
        · exact Or.inl ⟨Or.inr (Or.inl rfl), hnot_w.1⟩
        · exact Or.inl ⟨Or.inr (Or.inr rfl), hnot_w.2⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · obtain ⟨L_dir, hlen_dir, hdisj_dir, hunion_dir⟩ :=
        map_pathList_of_edges (G₂ := G) f hf hLs_dec.1 (fun x y hxy => by
          have hadj_s : (subdivEdgeGraph H a b).Adj x y := by
            have hmem := hxy; rw [hLs_dec.2] at hmem; exact hmem
          cases x with
          | none =>
            cases y with
            | none => exact absurd hadj_s id
            | some y => rcases hadj_s with rfl | rfl; exact hab_u.1; exact hab_u.2
          | some x =>
            cases y with
            | none => rcases hadj_s with rfl | rfl; exact hab_u.1.symm; exact hab_u.2.symm
            | some y =>
              rcases hadj_s.1 with hG | he1' | he2'
              · exact hG
              · exfalso; apply hadj_s.2
                exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
                  (by rw [Sym2.map_mk, Sym2.map_mk]; exact he1'.trans hab_eq.symm)
              · exact absurd ⟨s(x.1, y.1), ⟨s(x, y), hadj_s.1, by simp [Sym2.map_mk]⟩,
                  by simpa [Sym2.map_mk] using he2'⟩ h2)
      refine ⟨L_dir, hlen_dir.symm ▸ hLs_len, hdisj_dir, ?_⟩
      rw [hunion_dir, hLs_dec.2, hf_edgeSet, if_pos h1, if_neg h2, Set.union_empty]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · rintro (⟨he, hne1⟩ | rfl | rfl)
        · exact Or.inl ⟨he, hne1, fun heq => h2 (heq ▸ he)⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨he, hne1, _⟩ | rfl | rfl)
        · exact Or.inl ⟨he, hne1⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
  · have h2 : s(w₁, w₂) ∈ E_H := he_in.resolve_left h1
    obtain ⟨_, ⟨e₂, he₂_H, rfl⟩, he₂_eq⟩ := id h2
    induction e₂ using Sym2.ind with | _ a b =>
    have hab_H : H.Adj a b := he₂_H
    have hab_eq : s(a.1.1, b.1.1) = s(w₁, w₂) := by simpa [Sym2.map_mk] using he₂_eq
    have hab_v : G.Adj v a.1.1 ∧ G.Adj v b.1.1 := by
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
          (a.1.1 = w₁ ∧ b.1.1 = w₂) ∨ (a.1.1 = w₂ ∧ b.1.1 = w₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha ▸ hvw₁, hb ▸ hvw₂⟩
      · exact ⟨ha ▸ hvw₂, hb ▸ hvw₁⟩
    obtain ⟨L_s, hLs_dec, hLs_len⟩ := subdivK5me_of_hyp hSub hK5e hab_H
    let f : Option S → V := fun o => o.elim v (fun x => x.1.1)
    have hf : Function.Injective f := by
      rintro (_ | x) (_ | y) h
      · rfl
      · exact absurd h.symm y.1.2.2
      · exact absurd h x.1.2.2
      · exact congrArg some (Subtype.ext (Subtype.ext h))
    have hf_edgeSet : Sym2.map f '' (subdivEdgeGraph H a b).edgeSet =
        (E_H \ {s(w₁, w₂)}) ∪ {s(w₁, v), s(v, w₂)} := by
      have hpair_v : ({s(a.1.1, v), s(v, b.1.1)} : Set (Sym2 V)) = {s(w₁, v), s(v, w₂)} := by
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
            (a.1.1 = w₁ ∧ b.1.1 = w₂) ∨ (a.1.1 = w₂ ∧ b.1.1 = w₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
        · rw [ha, hb]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl); exact Or.inr Sym2.eq_swap; exact Or.inl Sym2.eq_swap
          · rintro (rfl | rfl); exact Or.inr Sym2.eq_swap; exact Or.inl Sym2.eq_swap
      ext e; rw [← hpair_v]
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ x y =>
        cases x with
        | none =>
          cases y with
          | none => exact absurd he' id
          | some y =>
            rcases (show y = a ∨ y = b from he') with rfl | rfl
            · right; left; simp [f, Sym2.map_mk, Sym2.eq_swap]
            · right; right; simp [f, Sym2.map_mk]
        | some x =>
          cases y with
          | none =>
            rcases (show x = a ∨ x = b from he') with rfl | rfl
            · right; left; simp [f, Sym2.map_mk]
            · right; right; simp [f, Sym2.map_mk, Sym2.eq_swap]
          | some y =>
            rcases (show H.Adj x y ∧ s(x, y) ≠ s(a, b) from he') with ⟨hxy, hne⟩
            left
            refine ⟨⟨s(x.1, y.1), ⟨s(x, y), hxy, by simp [Sym2.map_mk]⟩, by simp [f, Sym2.map_mk]⟩, ?_⟩
            intro heq; apply hne
            have : s(x.1.1, y.1.1) = s(a.1.1, b.1.1) := by simpa [f, Sym2.map_mk, hab_eq] using heq
            exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
              (by simpa [Sym2.map_mk] using this)
      · rintro (⟨⟨_, ⟨e', he', rfl⟩, rfl⟩, hne⟩ | rfl | rfl)
        · induction e' using Sym2.ind with | _ x y =>
          refine ⟨s(some x, some y), ⟨he', fun h => hne ?_⟩, by simp [f, Sym2.map_mk]⟩
          have := congrArg (Sym2.map (fun p : S => p.1.1)) h
          simpa [Sym2.map_mk, hab_eq] using this
        · exact ⟨s(some a, none), Or.inl rfl, by simp [f, Sym2.map_mk]⟩
        · exact ⟨s(none, some b), Or.inr rfl, by simp [f, Sym2.map_mk]⟩
    obtain ⟨L_dir, hlen_dir, hdisj_dir, hunion_dir⟩ :=
      map_pathList_of_edges (G₂ := G) f hf hLs_dec.1 (fun x y hxy => by
        have hadj_s : (subdivEdgeGraph H a b).Adj x y := by
          have hmem := hxy; rw [hLs_dec.2] at hmem; exact hmem
        cases x with
        | none =>
          cases y with
          | none => exact absurd hadj_s id
          | some y => rcases hadj_s with rfl | rfl; exact hab_v.1; exact hab_v.2
        | some x =>
          cases y with
          | none => rcases hadj_s with rfl | rfl; exact hab_v.1.symm; exact hab_v.2.symm
          | some y =>
            rcases hadj_s.1 with hG | he1' | he2'
            · exact hG
            · exact absurd ⟨s(x.1, y.1), ⟨s(x, y), hadj_s.1, by simp [Sym2.map_mk]⟩,
                by simpa [Sym2.map_mk] using he1'⟩ h1
            · exfalso; apply hadj_s.2
              exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
                (by rw [Sym2.map_mk, Sym2.map_mk]; exact he2'.trans hab_eq.symm))
    refine ⟨L_dir, hlen_dir.symm ▸ hLs_len, hdisj_dir, ?_⟩
    rw [hunion_dir, hLs_dec.2, hf_edgeSet, if_neg h1, if_pos h2, Set.union_empty]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (⟨he, hne2⟩ | rfl | rfl)
      · exact Or.inl ⟨he, fun heq => h1 (heq ▸ he), hne2⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (⟨he, _, hne2⟩ | rfl | rfl)
      · exact Or.inl ⟨he, hne2⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

set_option maxHeartbeats 400000 in
/-- Under `¬ HasC1 G ∧ ¬ HasC3 G ∧ ¬ HasC5Deg2 G`, any exception component `H` of `bpC4Graph`
avoiding both `t₃` and `w₃` MUST be `K₅ - e` containing at least one of `{s(t₁, t₂), s(w₁, w₂)}`! -/
private lemma c4_exc_without_t3_w3_is_K5me {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (hconn : G.Connected) (hnC1 : ¬ HasC1 G) (hnC3 : ¬ HasC3 G) (hnC5d2 : ¬ HasC5Deg2 G)
    (huv : G.Adj u v) (hdu4 : G.degree u = 4) (hdv4 : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    [Fintype ↑{x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}]
    [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}).Adj]
    (hexc : IsBPException ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (ht3_out : ∀ ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v,
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht₃_ne⟩ ≠ c)
    (hw3_out : ∀ hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v,
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw₃_ne⟩ ≠ c) :
    let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
    let S := {x : {z : V // z ≠ u ∧ z ≠ v} | G'.connectedComponentMk x = c}
    IsK5MinusE (G'.induce S) ∧
    (s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' (G'.induce S).edgeSet) ∨
     s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' (G'.induce S).edgeSet)) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let S : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let H := G'.induce S
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu4]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdv4]
  have hdu := card_four_distinct hNu_card
  have hdv := card_four_distinct hNv_card
  have hu_adj : ∀ z ∈ ({v, t₁, t₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, w₁, w₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hut₁ : G.Adj u t₁ := hu_adj t₁ (by simp)
  have hut₂ : G.Adj u t₂ := hu_adj t₂ (by simp)
  have hvw₁ : G.Adj v w₁ := hv_adj w₁ (by simp)
  have hvw₂ : G.Adj v w₂ := hv_adj w₂ (by simp)
  have ht₁_ne : t₁ ≠ u ∧ t₁ ≠ v := ⟨hut₁.ne.symm, hdu.1.symm⟩
  have ht₂_ne : t₂ ≠ u ∧ t₂ ≠ v := ⟨hut₂.ne.symm, hdu.2.1.symm⟩
  have hw₁_ne : w₁ ≠ u ∧ w₁ ≠ v := ⟨hdv.1.symm, hvw₁.ne.symm⟩
  have hw₂_ne : w₂ ≠ u ∧ w₂ ≠ v := ⟨hdv.2.1.symm, hvw₂.ne.symm⟩
  have hdeg_G : ∀ x : S, G.degree x.1.1 = H.degree x := fun x => by
    have hxt : x.1.1 ≠ t₃ := fun h => ht3_out (h ▸ x.1.2) (by
      have : (⟨t₃, h ▸ x.1.2⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 := Subtype.ext h.symm
      rw [this]; exact x.2)
    have hxw : x.1.1 ≠ w₃ := fun h => hw3_out (h ▸ x.1.2) (by
      have : (⟨w₃, h ▸ x.1.2⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 := Subtype.ext h.symm
      rw [this]; exact x.2)
    have hd := bpC4Graph_degree_eq huv hdu4 hdv4 hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ x.1
    simp only [hxt, hxw, ↓reduceIte, add_zero] at hd
    rw [← hd, degree_induce_component c x]
  -- Step 1: `H` contains at least one of `{s(t₁, t₂), s(w₁, w₂)}`!
  have he_in : s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) ∨
      s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) := by
    have hpos : 0 < Fintype.card S := by
      have hc := card_of_isBPException hexc
      change Fintype.card S = 3 ∨ Fintype.card S = 5 at hc
      rcases hc with h3 | h5 <;> omega
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨y, hr, hy⟩ := reach_neighbor_of_remove_two hconn G' (fun _ _ h => Or.inl h) x₀.1
    have hyS : y ∈ S := (ConnectedComponent.sound hr).symm.trans x₀.2
    rcases hy with huy | hvy
    · have hy_mem : y.1 ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u y.1).mpr huy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h | h | h | h
      · exact absurd h y.2.2
      · left
        have ht1S : (⟨t₁, ht₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S := by
          rw [show (⟨t₁, ht₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS
        have ht2S : (⟨t₂, ht₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S :=
          (ConnectedComponent.sound (show G'.Adj ⟨t₁, ht₁_ne⟩ ⟨t₂, ht₂_ne⟩ from Or.inr (Or.inl rfl)).reachable).symm.trans ht1S
        exact ⟨s(⟨t₁, ht₁_ne⟩, ⟨t₂, ht₂_ne⟩), ⟨s(⟨⟨t₁, ht₁_ne⟩, ht1S⟩, ⟨⟨t₂, ht₂_ne⟩, ht2S⟩),
          Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩, by simp [Sym2.map_mk]⟩
      · left
        have ht2S : (⟨t₂, ht₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S := by
          rw [show (⟨t₂, ht₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS
        have ht1S : (⟨t₁, ht₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S :=
          (ConnectedComponent.sound (show G'.Adj ⟨t₂, ht₂_ne⟩ ⟨t₁, ht₁_ne⟩ from Or.inr (Or.inl Sym2.eq_swap)).reachable).symm.trans ht2S
        exact ⟨s(⟨t₁, ht₁_ne⟩, ⟨t₂, ht₂_ne⟩), ⟨s(⟨⟨t₁, ht₁_ne⟩, ht1S⟩, ⟨⟨t₂, ht₂_ne⟩, ht2S⟩),
          Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩, by simp [Sym2.map_mk]⟩
      · exact absurd ((by rw [show (⟨t₃, h ▸ y.2⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS)) (ht3_out (h ▸ y.2))
    · have hy_mem : y.1 ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v y.1).mpr hvy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h | h | h | h
      · exact absurd h y.2.1
      · right
        have hw1S : (⟨w₁, hw₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S := by
          rw [show (⟨w₁, hw₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS
        have hw2S : (⟨w₂, hw₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S :=
          (ConnectedComponent.sound (show G'.Adj ⟨w₁, hw₁_ne⟩ ⟨w₂, hw₂_ne⟩ from Or.inr (Or.inr rfl)).reachable).symm.trans hw1S
        exact ⟨s(⟨w₁, hw₁_ne⟩, ⟨w₂, hw₂_ne⟩), ⟨s(⟨⟨w₁, hw₁_ne⟩, hw1S⟩, ⟨⟨w₂, hw₂_ne⟩, hw2S⟩),
          Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩, by simp [Sym2.map_mk]⟩
      · right
        have hw2S : (⟨w₂, hw₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S := by
          rw [show (⟨w₂, hw₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS
        have hw1S : (⟨w₁, hw₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S :=
          (ConnectedComponent.sound (show G'.Adj ⟨w₂, hw₂_ne⟩ ⟨w₁, hw₁_ne⟩ from Or.inr (Or.inr Sym2.eq_swap)).reachable).symm.trans hw2S
        exact ⟨s(⟨w₁, hw₁_ne⟩, ⟨w₂, hw₂_ne⟩), ⟨s(⟨⟨w₁, hw₁_ne⟩, hw1S⟩, ⟨⟨w₂, hw₂_ne⟩, hw2S⟩),
          Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩, by simp [Sym2.map_mk]⟩
      · exact absurd ((by rw [show (⟨w₃, h ▸ y.2⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS)) (hw3_out (h ▸ y.2))
  -- Step 2: `H` CANNOT be `K₃`!
  have hnoK3 : ¬ IsK3 H := by
    intro hK3
    have hdeg2 : ∀ x : S, G.degree x.1.1 = 2 := fun x => by
      rw [hdeg_G x]; exact (degree_ge_of_isBPException hexc x).1 hK3
    by_cases h1 : s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet)
    · rcases h1 with ⟨_, ⟨e₁, he₁, rfl⟩, he₁_eq⟩
      induction e₁ using Sym2.ind with | _ a b =>
      have hab_eq : s(a.1.1, b.1.1) = s(t₁, t₂) := by simpa [Sym2.map_mk] using he₁_eq
      have ha_ne_b : a ≠ b := fun h => ht₁₂ (by
        rw [h] at hab_eq
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
            (b.1.1 = t₁ ∧ b.1.1 = t₂) ∨ (b.1.1 = t₂ ∧ b.1.1 = t₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1.symm.trans h2
        · exact h2.symm.trans h1)
      by_cases h2 : s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet)
      · -- Both `e₁, e₂ ∈ E(H)` on 3 vertices ⇒ they share a vertex `z ∈ {t₁, t₂} ∩ {w₁, w₂}` ⇒ `HasC5 G`!
        rcases h2 with ⟨_, ⟨e₂, he₂, rfl⟩, he₂_eq⟩
        induction e₂ using Sym2.ind with | _ p q =>
        have hpq_eq : s(p.1.1, q.1.1) = s(w₁, w₂) := by simpa [Sym2.map_mk] using he₂_eq
        have hp_ne_q : p ≠ q := fun h => hw₁₂ (by
          rw [h] at hpq_eq
          rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hpq_eq :
              (q.1.1 = w₁ ∧ q.1.1 = w₂) ∨ (q.1.1 = w₂ ∧ q.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1.symm.trans h2
          · exact h2.symm.trans h1)
        have hcommon : p = a ∨ p = b ∨ q = a ∨ q = b := by
          by_contra hnone; push Not at hnone
          have h4 : ({a, b, p, q} : Finset S).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [ha_ne_b, hnone.1.symm, hnone.2.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [hnone.2.1.symm, hnone.2.2.2.symm]),
              Finset.card_pair hp_ne_q]
          have hle := Finset.card_le_univ ({a, b, p, q} : Finset S)
          rw [h4, hK3.1] at hle; omega
        have htri : ∀ z : S, (z = a ∨ z = b) → (z = p ∨ z = q) → HasC5Deg2 G := fun z hzab hzpq => by
          have huz : G.Adj u z.1.1 := by
            have hz12 : z.1.1 ∈ s(t₁, t₂) := hab_eq ▸ (hzab.elim (fun h => h ▸ Sym2.mem_mk_left a.1.1 b.1.1)
              (fun h => h ▸ Sym2.mem_mk_right a.1.1 b.1.1))
            rcases Sym2.mem_iff.mp hz12 with h | h <;> rw [h]; exact hut₁; exact hut₂
          have hvz : G.Adj v z.1.1 := by
            have hz12 : z.1.1 ∈ s(w₁, w₂) := hpq_eq ▸ (hzpq.elim (fun h => h ▸ Sym2.mem_mk_left p.1.1 q.1.1)
              (fun h => h ▸ Sym2.mem_mk_right p.1.1 q.1.1))
            rcases Sym2.mem_iff.mp hz12 with h | h <;> rw [h]; exact hvw₁; exact hvw₂
          exact ⟨u, v, z.1.1, huv, hvz, huz.symm, hdu4, hdv4, hdeg2 z⟩
        rcases hcommon with h | h | h | h
        · exact hnC5d2 (htri p (Or.inl h) (Or.inl rfl))
        · exact hnC5d2 (htri p (Or.inr h) (Or.inl rfl))
        · exact hnC5d2 (htri q (Or.inl h) (Or.inr rfl))
        · exact hnC5d2 (htri q (Or.inr h) (Or.inr rfl))
      · -- Only `e₁ ∈ E(H)`: the 3rd vertex `d` of `H` gives `HasC1 G`!
        have h3rd : ((Finset.univ.erase a).erase b).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have hcard : ((Finset.univ.erase a).erase b).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne_b.symm, Finset.mem_univ b⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hK3.1]
          rw [hem] at hcard; simp at hcard
        obtain ⟨d, hd⟩ := h3rd
        rw [Finset.mem_erase, Finset.mem_erase] at hd
        have hda_G : G.Adj d.1.1 a.1.1 := by
          have hH : H.Adj d a := hK3.2 d a hd.2.1
          rcases hH with hG | he1' | he2'
          · exact hG
          · exfalso
            have hd_in : d.1.1 ∈ s(a.1.1, b.1.1) := (he1'.trans hab_eq.symm) ▸ Sym2.mem_mk_left d.1.1 a.1.1
            rcases Sym2.mem_iff.mp hd_in with h | h
            · exact hd.2.1 (Subtype.ext (Subtype.ext h))
            · exact hd.1 (Subtype.ext (Subtype.ext h))
          · exact absurd ⟨s(d.1, a.1), ⟨s(d, a), hK3.2 d a hd.2.1, by simp [Sym2.map_mk]⟩,
              by simpa [Sym2.map_mk] using he2'⟩ h2
        have hdb_G : G.Adj d.1.1 b.1.1 := by
          have hH : H.Adj d b := hK3.2 d b hd.1
          rcases hH with hG | he1' | he2'
          · exact hG
          · exfalso
            have hd_in : d.1.1 ∈ s(a.1.1, b.1.1) := (he1'.trans hab_eq.symm) ▸ Sym2.mem_mk_left d.1.1 b.1.1
            rcases Sym2.mem_iff.mp hd_in with h | h
            · exact hd.2.1 (Subtype.ext (Subtype.ext h))
            · exact hd.1 (Subtype.ext (Subtype.ext h))
          · exact absurd ⟨s(d.1, b.1), ⟨s(d, b), hK3.2 d b hd.1, by simp [Sym2.map_mk]⟩,
              by simpa [Sym2.map_mk] using he2'⟩ h2
        have hnab : ¬ G.Adj a.1.1 b.1.1 := by
          rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
              (a.1.1 = t₁ ∧ b.1.1 = t₂) ∨ (a.1.1 = t₂ ∧ b.1.1 = t₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]; exact hnt
          · rw [ha, hb]; exact fun h => hnt h.symm
        exact hnC1 ⟨d.1.1, a.1.1, b.1.1, hdeg2 d, hda_G, hdb_G,
          fun h => ha_ne_b (Subtype.ext (Subtype.ext h)), hnab⟩
    · -- Only `e₂ ∈ E(H)`: symmetric `HasC1 G`!
      have h2 : s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) :=
        he_in.resolve_left h1
      rcases h2 with ⟨_, ⟨e₂, he₂, rfl⟩, he₂_eq⟩
      induction e₂ using Sym2.ind with | _ a b =>
      have hab_eq : s(a.1.1, b.1.1) = s(w₁, w₂) := by simpa [Sym2.map_mk] using he₂_eq
      have ha_ne_b : a ≠ b := fun h => hw₁₂ (by
        rw [h] at hab_eq
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
            (b.1.1 = w₁ ∧ b.1.1 = w₂) ∨ (b.1.1 = w₂ ∧ b.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1.symm.trans h2
        · exact h2.symm.trans h1)
      have h3rd : ((Finset.univ.erase a).erase b).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hem
        have hcard : ((Finset.univ.erase a).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne_b.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hK3.1]
        rw [hem] at hcard; simp at hcard
      obtain ⟨d, hd⟩ := h3rd
      rw [Finset.mem_erase, Finset.mem_erase] at hd
      have hda_G : G.Adj d.1.1 a.1.1 := by
        have hH : H.Adj d a := hK3.2 d a hd.2.1
        rcases hH with hG | he1' | he2'
        · exact hG
        · exact absurd ⟨s(d.1, a.1), ⟨s(d, a), hK3.2 d a hd.2.1, by simp [Sym2.map_mk]⟩,
            by simpa [Sym2.map_mk] using he1'⟩ h1
        · exfalso
          have hd_in : d.1.1 ∈ s(a.1.1, b.1.1) := (he2'.trans hab_eq.symm) ▸ Sym2.mem_mk_left d.1.1 a.1.1
          rcases Sym2.mem_iff.mp hd_in with h | h
          · exact hd.2.1 (Subtype.ext (Subtype.ext h))
          · exact hd.1 (Subtype.ext (Subtype.ext h))
      have hdb_G : G.Adj d.1.1 b.1.1 := by
        have hH : H.Adj d b := hK3.2 d b hd.1
        rcases hH with hG | he1' | he2'
        · exact hG
        · exact absurd ⟨s(d.1, b.1), ⟨s(d, b), hK3.2 d b hd.1, by simp [Sym2.map_mk]⟩,
            by simpa [Sym2.map_mk] using he1'⟩ h1
        · exfalso
          have hd_in : d.1.1 ∈ s(a.1.1, b.1.1) := (he2'.trans hab_eq.symm) ▸ Sym2.mem_mk_left d.1.1 b.1.1
          rcases Sym2.mem_iff.mp hd_in with h | h
          · exact hd.2.1 (Subtype.ext (Subtype.ext h))
          · exact hd.1 (Subtype.ext (Subtype.ext h))
      have hnab : ¬ G.Adj a.1.1 b.1.1 := by
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
            (a.1.1 = w₁ ∧ b.1.1 = w₂) ∨ (a.1.1 = w₂ ∧ b.1.1 = w₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact hnw
        · rw [ha, hb]; exact fun h => hnw h.symm
      exact hnC1 ⟨d.1.1, a.1.1, b.1.1, hdeg2 d, hda_G, hdb_G,
        fun h => ha_ne_b (Subtype.ext (Subtype.ext h)), hnab⟩
  -- Step 3: `H` CANNOT be `K₅` (gives `HasC3 G` directly — ZERO need for `¬ HasC5 G`!)
  have hnoK5 : ¬ IsK5 H := by
    intro hK5
    have hdeg4 : ∀ x : S, G.degree x.1.1 = 4 := fun x => by
      rw [hdeg_G x]; exact (degree_ge_of_isBPException hexc x).2.1 hK5
    let finj : S → V := fun x => x.1.1
    have hfinj : Function.Injective finj := fun x y h => Subtype.ext (Subtype.ext h)
    -- Unified helper: given a virtual edge `s(a, b) ∈ E_V(H)` (with `G.Adj u₀ a`, `G.Adj u₀ b`,
    -- `u₀ ∉ S`, `s(a, b) ≠ s(c₁, c₂)`), extract a `C3` edge `p - q` inside `H`!
    have k5_gives_C3 : ∀ (u₀ a b c₁ c₂ : V),
        (∀ x : S, x.1.1 ≠ u₀) →
        G.Adj u₀ a → G.Adj u₀ b → a ≠ b → s(a, b) ≠ s(c₁, c₂) →
        (∀ x y : S, x ≠ y → s(x.1.1, y.1.1) ≠ s(a, b) → s(x.1.1, y.1.1) ≠ s(c₁, c₂) → G.Adj x.1.1 y.1.1) →
        s(a, b) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) →
        HasC3 G := by
      intro u₀ a b c₁ c₂ hu₀_out hu₀a hu₀b hab hne_e hreal he_ab
      rcases he_ab with ⟨_, ⟨e_ab, _, rfl⟩, he_eq⟩
      induction e_ab using Sym2.ind with | _ aH bH =>
      have hab_eq : s(aH.1.1, bH.1.1) = s(a, b) := by simpa [Sym2.map_mk] using he_eq
      have haH_ne_bH : aH ≠ bH := fun h => hab (by
        rw [h] at hab_eq
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
            (bH.1.1 = a ∧ bH.1.1 = b) ∨ (bH.1.1 = b ∧ bH.1.1 = a)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1.symm.trans h2
        · exact h2.symm.trans h1)
      -- Pick `p ∈ {aH, bH}` with `p.1.1 ∉ {c₁, c₂}`, and let `p'` be the other!
      have hp_ex : ∃ p p' : S, p ≠ p' ∧ s(p.1.1, p'.1.1) = s(a, b) ∧ p.1.1 ≠ c₁ ∧ p.1.1 ≠ c₂ := by
        by_cases ha_ok : aH.1.1 ≠ c₁ ∧ aH.1.1 ≠ c₂
        · exact ⟨aH, bH, haH_ne_bH, hab_eq, ha_ok.1, ha_ok.2⟩
        · by_cases hb_ok : bH.1.1 ≠ c₁ ∧ bH.1.1 ≠ c₂
          · exact ⟨bH, aH, haH_ne_bH.symm, Sym2.eq_swap.trans hab_eq, hb_ok.1, hb_ok.2⟩
          · exfalso
            have ha_in : aH.1.1 = c₁ ∨ aH.1.1 = c₂ := by
              by_cases h1 : aH.1.1 = c₁
              · exact Or.inl h1
              · exact Or.inr (by by_contra h2; exact ha_ok ⟨h1, h2⟩)
            have hb_in : bH.1.1 = c₁ ∨ bH.1.1 = c₂ := by
              by_cases h1 : bH.1.1 = c₁
              · exact Or.inl h1
              · exact Or.inr (by by_contra h2; exact hb_ok ⟨h1, h2⟩)
            rcases ha_in with ha1 | ha2 <;> rcases hb_in with hb1 | hb2
            · exact haH_ne_bH (hfinj (ha1.trans hb1.symm))
            · exact hne_e (hab_eq.symm.trans (by rw [ha1, hb2]))
            · exact hne_e (hab_eq.symm.trans (by rw [ha2, hb1]; exact Sym2.eq_swap))
            · exact haH_ne_bH (hfinj (ha2.trans hb2.symm))
      obtain ⟨p, p', hpp', hpp'_eq, hpc1, hpc2⟩ := hp_ex
      have hpu₀ : G.Adj p.1.1 u₀ := by
        have hp_in : p.1.1 ∈ s(a, b) := hpp'_eq ▸ Sym2.mem_mk_left p.1.1 p'.1.1
        rcases Sym2.mem_iff.mp hp_in with h | h <;> rw [h]; exact hu₀a.symm; exact hu₀b.symm
      -- Pick `q ∈ R := (univ.erase p).erase p'` (`|R| = 3`) with `q.1.1 ≠ c₁ ∧ q.1.1 ≠ c₂`:
      let R : Finset S := (Finset.univ.erase p).erase p'
      have hR_card : R.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpp'.symm, Finset.mem_univ p'⟩),
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hK5.1]
      have hq_ex : ∃ q ∈ R, q.1.1 ≠ c₁ ∧ q.1.1 ≠ c₂ := by
        by_contra hall; push Not at hall
        have hsub : R.image finj ⊆ {c₁, c₂} := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          by_cases h1 : x.1.1 = c₁
          · simp [finj, h1]
          · simp [finj, hall x hx h1]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hfinj, hR_card] at hle
        have h2 : ({c₁, c₂} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
      obtain ⟨q, hqR, hqc1, hqc2⟩ := hq_ex
      have hqp' : q ≠ p' := (Finset.mem_erase.mp hqR).1
      have hqp : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hqR).2).1
      -- Remaining 2 vertices `{r₁, r₂} = R.erase q`:
      have hR'_card : (R.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqR, hR_card]
      obtain ⟨r₁, r₂, hr12, hR'_eq⟩ := Finset.card_eq_two.mp hR'_card
      have hr1R : r₁ ∈ R.erase q := by rw [hR'_eq]; simp
      have hr2R : r₂ ∈ R.erase q := by rw [hR'_eq]; simp
      have hr1_ne : r₁ ≠ q ∧ r₁ ≠ p' ∧ r₁ ≠ p :=
        ⟨(Finset.mem_erase.mp hr1R).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr1R).2).1,
         (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr1R).2).2).1⟩
      have hr2_ne : r₂ ≠ q ∧ r₂ ≠ p' ∧ r₂ ≠ p :=
        ⟨(Finset.mem_erase.mp hr2R).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr2R).2).1,
         (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr2R).2).2).1⟩
      have hne_other : ∀ x y : S, (x.1.1 ≠ c₁ ∧ x.1.1 ≠ c₂) → s(x.1.1, y.1.1) ≠ s(c₁, c₂) := by
        intro x y hx heq
        have : x.1.1 ∈ s(c₁, c₂) := heq ▸ Sym2.mem_mk_left x.1.1 y.1.1
        rcases Sym2.mem_iff.mp this with h | h; exact hx.1 h; exact hx.2 h
      have hne_main_p : ∀ y : S, y ≠ p' → s(p.1.1, y.1.1) ≠ s(a, b) := by
        intro y hy heq
        have hpp_eq : s(p.1.1, y.1.1) = s(p.1.1, p'.1.1) := heq.trans hpp'_eq.symm
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hpp_eq :
            (p.1.1 = p.1.1 ∧ y.1.1 = p'.1.1) ∨ (p.1.1 = p'.1.1 ∧ y.1.1 = p.1.1)) with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hy (hfinj h')
        · exact hpp' (hfinj h')
      have hne_main_q : ∀ y : S, s(q.1.1, y.1.1) ≠ s(a, b) := by
        intro y heq
        have hq_in : q.1.1 ∈ s(p.1.1, p'.1.1) := (heq.trans hpp'_eq.symm) ▸ Sym2.mem_mk_left q.1.1 y.1.1
        rcases Sym2.mem_iff.mp hq_in with h | h; exact hqp (hfinj h); exact hqp' (hfinj h)
      have hpq : G.Adj p.1.1 q.1.1 := hreal p q hqp.symm (hne_main_p q hqp') (hne_other p q ⟨hpc1, hpc2⟩)
      have hNp : G.neighborFinset p.1.1 = {q.1.1, r₁.1.1, r₂.1.1, u₀} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (mem_neighborFinset G _ _).mpr hpq
          · exact (mem_neighborFinset G _ _).mpr (hreal p r₁ hr1_ne.2.2.symm (hne_main_p r₁ hr1_ne.2.1) (hne_other p r₁ ⟨hpc1, hpc2⟩))
          · exact (mem_neighborFinset G _ _).mpr (hreal p r₂ hr2_ne.2.2.symm (hne_main_p r₂ hr2_ne.2.1) (hne_other p r₂ ⟨hpc1, hpc2⟩))
          · exact (mem_neighborFinset G _ _).mpr hpu₀
        · rw [G.card_neighborFinset_eq_degree, hdeg4 p]
          rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hr1_ne.1 (hfinj h).symm, fun h => hr2_ne.1 (hfinj h).symm, hu₀_out q⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hr12 (hfinj h), hu₀_out r₁⟩),
            Finset.card_pair (hu₀_out r₂)]
      have hNq : G.neighborFinset q.1.1 = {p.1.1, r₁.1.1, r₂.1.1, p'.1.1} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (mem_neighborFinset G _ _).mpr hpq.symm
          · exact (mem_neighborFinset G _ _).mpr (hreal q r₁ hr1_ne.1.symm (hne_main_q r₁) (hne_other q r₁ ⟨hqc1, hqc2⟩))
          · exact (mem_neighborFinset G _ _).mpr (hreal q r₂ hr2_ne.1.symm (hne_main_q r₂) (hne_other q r₂ ⟨hqc1, hqc2⟩))
          · exact (mem_neighborFinset G _ _).mpr (hreal q p' hqp' (hne_main_q p') (hne_other q p' ⟨hqc1, hqc2⟩))
        · rw [G.card_neighborFinset_eq_degree, hdeg4 q]
          rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hr1_ne.2.2 (hfinj h).symm, fun h => hr2_ne.2.2 (hfinj h).symm, fun h => hpp' (hfinj h)⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hr12 (hfinj h), fun h => hr1_ne.2.1 (hfinj h)⟩),
            Finset.card_pair (fun h => hr2_ne.2.1 (hfinj h))]
      exact ⟨p.1.1, q.1.1, r₁.1.1, r₂.1.1, u₀, p'.1.1, hpq, hdeg4 p, hdeg4 q,
        fun h => hr12 (hfinj h), (hu₀_out p').symm, hNp, hNq⟩
    rcases he_in with h1 | h2
    · exact hnC3 (k5_gives_C3 u t₁ t₂ w₁ w₂ (fun x => x.1.2.1) hut₁ hut₂ ht₁₂ he12
        (fun x y hxy h1' h2' => by
          rcases hK5.2 x y hxy with hG | he1' | he2'
          · exact hG
          · exact absurd he1' h1'
          · exact absurd he2' h2') h1)
    · exact hnC3 (k5_gives_C3 v w₁ w₂ t₁ t₂ (fun x => x.1.2.2) hvw₁ hvw₂ hw₁₂ he12.symm
        (fun x y hxy h1' h2' => by
          rcases hK5.2 x y hxy with hG | he1' | he2'
          · exact hG
          · exact absurd he1' h2'
          · exact absurd he2' h1') h2)
  rcases hexc with hK3 | hK5 | hK5e
  · exact absurd hK3 hnoK3
  · exact absurd hK5 hnoK5
  · exact ⟨hK5e, he_in⟩

/-- Under `¬ HasC5Deg2 G`, any exception component `H` of `bpC4Graph` containing `t₃` or `w₃` yields
(via `EndAvoidHyp`) a `G`-path `P` starting at `t₃` (avoiding `w₃`) or starting at `w₃` (avoiding
`t₃`), avoiding `{s(t₁, t₂), s(w₁, w₂)}`, plus `rest` of length `≤ |V(H)| / 2` partitioning `H`! -/
private lemma c4_exc_with_t3_or_w3_extract {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (hnC5d2 : ¬ HasC5Deg2 G)
    (huv : G.Adj u v) (hdu4 : G.degree u = 4) (hdv4 : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v) (hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v)
    (hEA : EndAvoidHyp)
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    [Fintype ↑{x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}]
    [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}).Adj]
    (hexc : IsBPException ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (hhas : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht₃_ne⟩ = c ∨
            (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw₃_ne⟩ = c) :
    let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
    let S := {x : {z : V // z ≠ u ∧ z ≠ v} | G'.connectedComponentMk x = c}
    let H := G'.induce S
    ∃ (P : PathPiece G) (rest : List (PathPiece H)),
      rest.length ≤ Fintype.card S / 2 ∧
      PairwiseEdgeDisj rest ∧
      ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
      (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S) ∧
      s(t₁, t₂) ∉ P.walk.toSubgraph.edgeSet ∧
      s(w₁, w₂) ∉ P.walk.toSubgraph.edgeSet ∧
      Disjoint P.walk.toSubgraph.edgeSet
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) ∧
      P.walk.toSubgraph.edgeSet ∪
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) =
        Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let S : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let H := G'.induce S
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu4]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdv4]
  have hdu := card_four_distinct hNu_card
  have hdv := card_four_distinct hNv_card
  have hu_adj : ∀ z ∈ ({v, t₁, t₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, w₁, w₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hut₁ : G.Adj u t₁ := hu_adj t₁ (by simp)
  have hut₂ : G.Adj u t₂ := hu_adj t₂ (by simp)
  have hvw₁ : G.Adj v w₁ := hv_adj w₁ (by simp)
  have hvw₂ : G.Adj v w₂ := hv_adj w₂ (by simp)
  let f : S → V := fun x => x.1.1
  have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
  let avoidE : Finset (Sym2 S) :=
    (Finset.univ : Finset (Sym2 S)).filter (fun e => Sym2.map f e = s(t₁, t₂) ∨ Sym2.map f e = s(w₁, w₂))
  have havoidE_card : avoidE.card ≤ 2 := by
    have hsub : avoidE.image (Sym2.map f) ⊆ {s(t₁, t₂), s(w₁, w₂)} := by
      intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rw [Finset.mem_filter] at he'; simpa using he'.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Sym2.map.injective hf)] at hle
    exact hle.trans ((Finset.card_insert_le _ _).trans (by simp))
  have hmem_avoidE : ∀ x y : S, s(x, y) ∈ avoidE ↔ s(x.1.1, y.1.1) = s(t₁, t₂) ∨ s(x.1.1, y.1.1) = s(w₁, w₂) := by
    intro x y; simp [avoidE, f, Sym2.map_mk]
  -- Helper: from ANY valid `EndAvoid` start `a : S` (with `a.1.1 = t₃` or `a.1.1 = w₃`) and `avoidV`
  -- containing the other (if in `S`), lift `P'` into `G` and finish!
  have finish : ∀ (a : S) (avoidV : Finset S),
      ((a.1.1 = t₃ ∧ ∀ x : S, x.1.1 = w₃ → x ∈ avoidV) ∨
       (a.1.1 = w₃ ∧ ∀ x : S, x.1.1 = t₃ → x ∈ avoidV)) →
      avoidV.card ≤ 1 → a ∉ avoidV →
      (∃ y : S, H.Adj a y ∧ y ∉ avoidV ∧ s(a, y) ∉ avoidE) →
      ∃ (P : PathPiece G) (rest : List (PathPiece H)),
        rest.length ≤ Fintype.card S / 2 ∧
        PairwiseEdgeDisj rest ∧
        ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
        (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S) ∧
        s(t₁, t₂) ∉ P.walk.toSubgraph.edgeSet ∧
        s(w₁, w₂) ∉ P.walk.toSubgraph.edgeSet ∧
        Disjoint P.walk.toSubgraph.edgeSet
          (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) ∧
        P.walk.toSubgraph.edgeSet ∪
          (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) =
          Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) := by
    intro a avoidV hside hV ha_out hfree
    obtain ⟨P', rest, hdec, hlen, hfst, hnoV, hnoE⟩ :=
      endAvoid_of_hyp hEA hexc a avoidV avoidE hV ha_out havoidE_card hfree
    have hrest_le : rest.length ≤ Fintype.card S / 2 := by
      simp only [List.length_cons] at hlen
      change rest.length + 1 ≤ (Fintype.card S + 1) / 2 at hlen
      have hc := card_of_isBPException hexc
      change Fintype.card S = 3 ∨ Fintype.card S = 5 at hc
      rcases hc with h3 | h5 <;> omega
    have hpw := List.pairwise_cons.mp hdec.1
    have hP'_no : ∀ x y : S, s(x, y) ∈ P'.walk.edges →
        s(x.1.1, y.1.1) ≠ s(t₁, t₂) ∧ s(x.1.1, y.1.1) ≠ s(w₁, w₂) := by
      intro x y hxy
      have hnot := hnoE s(x, y) ((Walk.mem_edges_toSubgraph _).mpr hxy)
      rw [hmem_avoidE] at hnot; push Not at hnot; exact hnot
    obtain ⟨P, hP_fst, _, hP_supp, hP_edge⟩ := map_piece_of_edges f hf P' (fun x y hxy => by
      have hG' : G'.Adj x.1 y.1 := P'.walk.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph _).mpr hxy)
      rcases hG' with hG | he1' | he2'
      · exact hG
      · exact absurd he1' (hP'_no x y hxy).1
      · exact absurd he2' (hP'_no x y hxy).2)
    have hf_img : ∀ E : Set (Sym2 S),
        Sym2.map f '' E = Sym2.map Subtype.val '' (Sym2.map Subtype.val '' E) := by
      intro E; ext e; simp only [Set.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩
        exact ⟨Sym2.map Subtype.val e', ⟨e', he', rfl⟩,
          by induction e' using Sym2.ind with | _ x y => simp [f, Sym2.map_mk]⟩
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        exact ⟨e', he', by induction e' using Sym2.ind with | _ x y => simp [f, Sym2.map_mk]⟩
    refine ⟨P, rest, hrest_le, hpw.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hside with ⟨ha_t, hav_w⟩ | ⟨ha_w, hav_t⟩
      · left; refine ⟨by rw [hP_fst, hfst]; exact ha_t, fun hw => ?_⟩
        rw [hP_supp, List.mem_map] at hw
        rcases hw with ⟨x, hx, hxw⟩
        exact hnoV x hx (hav_w x hxw)
      · right; refine ⟨by rw [hP_fst, hfst]; exact ha_w, fun ht => ?_⟩
        rw [hP_supp, List.mem_map] at ht
        rcases ht with ⟨x, hx, hxt⟩
        exact hnoV x hx (hav_t x hxt)
    · intro z hz
      rw [hP_supp, List.mem_map] at hz
      rcases hz with ⟨x, _, rfl⟩
      exact ⟨x.1.2, x.2⟩
    · intro he; rw [hP_edge] at he; rcases he with ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      exact (hP'_no x y ((Walk.mem_edges_toSubgraph _).mp he')).1 (by simpa [f, Sym2.map_mk] using heq)
    · intro he; rw [hP_edge] at he; rcases he with ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      exact (hP'_no x y ((Walk.mem_edges_toSubgraph _).mp he')).2 (by simpa [f, Sym2.map_mk] using heq)
    · rw [hP_edge, ← hf_img]
      refine Set.disjoint_image_of_injective (Sym2.map.injective hf) ?_
      rw [Set.disjoint_left]; intro e he1 he2
      rcases Set.mem_iUnion₂.mp he2 with ⟨R, hR, heR⟩
      exact Set.disjoint_left.mp (hpw.1 R hR) he1 heR
    · rw [hP_edge, ← hf_img, ← hf_img, ← Set.image_union]
      congr 1; rw [← hdec.2]; ext e; simp only [edgeUnion, Set.mem_union, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro (h | ⟨R, hR, heR⟩); exact ⟨P', Or.inl rfl, h⟩; exact ⟨R, Or.inr hR, heR⟩
      · rintro ⟨R, rfl | hR, heR⟩; exact Or.inl heR; exact Or.inr ⟨R, hR, heR⟩
  -- Helper: `t₃ ∉ {t₁, t₂}` and `w₃ ∉ {w₁, w₂}`, so `s(t₃, y) ≠ s(t₁, t₂)` and `s(w₃, y) ≠ s(w₁, w₂)`!
  have ht3_ne_e1 : ∀ y : V, s(t₃, y) ≠ s(t₁, t₂) := fun y h => by
    have : t₃ ∈ s(t₁, t₂) := h ▸ Sym2.mem_mk_left t₃ y
    rcases Sym2.mem_iff.mp this with h' | h'
    · exact hdu.2.2.2.2.1 h'.symm
    · exact hdu.2.2.2.2.2 h'.symm
  have hw3_ne_e2 : ∀ y : V, s(w₃, y) ≠ s(w₁, w₂) := fun y h => by
    have : w₃ ∈ s(w₁, w₂) := h ▸ Sym2.mem_mk_left w₃ y
    rcases Sym2.mem_iff.mp this with h' | h'
    · exact hdv.2.2.2.2.1 h'.symm
    · exact hdv.2.2.2.2.2 h'.symm
  -- Split on whether `t₃' ∈ S` and/or `w₃' ∈ S`:
  by_cases ht3S : G'.connectedComponentMk ⟨t₃, ht₃_ne⟩ = c
  · let t₃H : S := ⟨⟨t₃, ht₃_ne⟩, ht3S⟩
    by_cases hw3S : G'.connectedComponentMk ⟨w₃, hw₃_ne⟩ = c
    · -- **BOTH `t₃' ∈ S` AND `w₃' ∈ S`!**
      let w₃H : S := ⟨⟨w₃, hw₃_ne⟩, hw3S⟩
      have htwH : t₃H ≠ w₃H := fun h => htw (congrArg f h)
      rcases hexc with hK3 | hK5 | hK5e
      · -- `H = K₃ = {t₃H, w₃H, z}`: pick the 3rd vertex `z`!
        have hz_ex : ((Finset.univ.erase t₃H).erase w₃H).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hem
          have hc : ((Finset.univ.erase t₃H).erase w₃H).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htwH.symm, Finset.mem_univ w₃H⟩),
              Finset.card_erase_of_mem (Finset.mem_univ t₃H), Finset.card_univ, hK3.1]
          rw [hem] at hc; simp at hc
        obtain ⟨z, hz⟩ := hz_ex
        rw [Finset.mem_erase, Finset.mem_erase] at hz
        by_cases hbad_t : s(t₃, z.1.1) = s(w₁, w₂)
        · by_cases hbad_w : s(w₃, z.1.1) = s(t₁, t₂)
          · -- BOTH blocked ⇒ `z ∈ {w₁, w₂} ∩ {t₁, t₂}` and `G.degree z = 2` ⇒ `HasC5 G`!
            exfalso
            have huz : G.Adj u z.1.1 := by
              have : z.1.1 ∈ s(t₁, t₂) := hbad_w ▸ Sym2.mem_mk_right w₃ z.1.1
              rcases Sym2.mem_iff.mp this with h | h <;> rw [h]; exact hut₁; exact hut₂
            have hvz : G.Adj v z.1.1 := by
              have : z.1.1 ∈ s(w₁, w₂) := hbad_t ▸ Sym2.mem_mk_right t₃ z.1.1
              rcases Sym2.mem_iff.mp this with h | h <;> rw [h]; exact hvw₁; exact hvw₂
            have hz_deg2 : G.degree z.1.1 = 2 := by
              have hzt : z.1.1 ≠ t₃ := fun h => hz.2.1 (hf h)
              have hzw : z.1.1 ≠ w₃ := fun h => hz.1 (hf h)
              have hd := bpC4Graph_degree_eq huv hdu4 hdv4 hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ z.1
              simp only [hzt, hzw, ↓reduceIte, add_zero] at hd
              rw [← hd, ← degree_induce_component c z]
              exact (degree_ge_of_isBPException (Or.inl hK3) z).1 hK3
            exact hnC5d2 ⟨u, v, z.1.1, huv, hvz, huz.symm, hdu4, hdv4, hz_deg2⟩
          · -- `z` is FREE for `w₃H` (avoiding `{t₃H}`)!
            exact finish w₃H {t₃H} (Or.inr ⟨rfl, fun x hx => Finset.mem_singleton.mpr (hf hx)⟩)
              (by simp) (by simp [htwH.symm])
              ⟨z, hK3.2 w₃H z hz.1.symm, by simp [hz.2.1], by rw [hmem_avoidE]; push Not; exact ⟨hbad_w, hw3_ne_e2 z.1.1⟩⟩
        · -- `z` is FREE for `t₃H` (avoiding `{w₃H}`)!
          exact finish t₃H {w₃H} (Or.inl ⟨rfl, fun x hx => Finset.mem_singleton.mpr (hf hx)⟩)
            (by simp) (by simp [htwH])
            ⟨z, hK3.2 t₃H z hz.2.1.symm, by simp [hz.1], by rw [hmem_avoidE]; push Not; exact ⟨ht3_ne_e1 z.1.1, hbad_t⟩⟩
      · -- `H = K₅`: `H.degree t₃H = 4 ≥ 3`, at most 2 neighbors blocked (`w₃H` and at most 1 via `e₂`)!
        have hdeg3 : 3 ≤ (H.neighborFinset t₃H).card := by
          rw [H.card_neighborFinset_eq_degree]
          have h4 := (degree_ge_of_isBPException (Or.inr (Or.inl hK5)) t₃H).2.1 hK5
          change H.degree t₃H = 4 at h4; omega
        let bad_w : V := if t₃ = w₁ then w₂ else w₁
        have hfree_ex : ∃ y ∈ H.neighborFinset t₃H, y ≠ w₃H ∧ y.1.1 ≠ bad_w := by
          by_contra hall; push Not at hall
          have hsub : (H.neighborFinset t₃H).image f ⊆ {w₃, bad_w} := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            by_cases hyw : y = w₃H
            · subst hyw; simp [f, w₃H]
            · simp [f, hall y hy hyw]
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hf] at hle
          have h2 : ({w₃, bad_w} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          omega
        obtain ⟨y, hy_mem, hy_nw, hy_nb⟩ := hfree_ex
        exact finish t₃H {w₃H} (Or.inl ⟨rfl, fun x hx => Finset.mem_singleton.mpr (hf hx)⟩)
          (by simp) (by simp [htwH])
          ⟨y, (mem_neighborFinset H t₃H y).mp hy_mem, by simp [hy_nw], by
            rw [hmem_avoidE]; push Not
            refine ⟨ht3_ne_e1 y.1.1, fun heq => ?_⟩
            rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq :
                (t₃ = w₁ ∧ y.1.1 = w₂) ∨ (t₃ = w₂ ∧ y.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hy_nb (by simp [bad_w, h1, h2])
            · exact hy_nb (by simp [bad_w, h1, hw₁₂.symm, h2])⟩
      · -- `H = K₅ - e`: `H.degree t₃H ≥ 3`, identical 2-blocked-neighbor argument!
        have hdeg3 : 3 ≤ (H.neighborFinset t₃H).card := by
          rw [H.card_neighborFinset_eq_degree]
          exact (degree_ge_of_isBPException (Or.inr (Or.inr hK5e)) t₃H).2.2.1 hK5e
        let bad_w : V := if t₃ = w₁ then w₂ else w₁
        have hfree_ex : ∃ y ∈ H.neighborFinset t₃H, y ≠ w₃H ∧ y.1.1 ≠ bad_w := by
          by_contra hall; push Not at hall
          have hsub : (H.neighborFinset t₃H).image f ⊆ {w₃, bad_w} := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            by_cases hyw : y = w₃H
            · subst hyw; simp [f, w₃H]
            · simp [f, hall y hy hyw]
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hf] at hle
          have h2 : ({w₃, bad_w} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          omega
        obtain ⟨y, hy_mem, hy_nw, hy_nb⟩ := hfree_ex
        exact finish t₃H {w₃H} (Or.inl ⟨rfl, fun x hx => Finset.mem_singleton.mpr (hf hx)⟩)
          (by simp) (by simp [htwH])
          ⟨y, (mem_neighborFinset H t₃H y).mp hy_mem, by simp [hy_nw], by
            rw [hmem_avoidE]; push Not
            refine ⟨ht3_ne_e1 y.1.1, fun heq => ?_⟩
            rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq :
                (t₃ = w₁ ∧ y.1.1 = w₂) ∨ (t₃ = w₂ ∧ y.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hy_nb (by simp [bad_w, h1, h2])
            · exact hy_nb (by simp [bad_w, h1, hw₁₂.symm, h2])⟩
    · -- **ONLY `t₃' ∈ S` (`w₃' ∉ S`):** `avoidV = ∅`, `H.degree t₃H ≥ 2`, at most 1 neighbor blocked by `e₂`!
      have hdeg2 : 2 ≤ (H.neighborFinset t₃H).card := by
        rw [H.card_neighborFinset_eq_degree]; exact (degree_ge_of_isBPException hexc t₃H).2.2.2
      let bad_w : V := if t₃ = w₁ then w₂ else w₁
      have hfree_ex : ∃ y ∈ H.neighborFinset t₃H, y.1.1 ≠ bad_w := by
        by_contra hall; push Not at hall
        have hsub : (H.neighborFinset t₃H).image f ⊆ {bad_w} := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; simp [f, hall y hy]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hf, Finset.card_singleton] at hle; omega
      obtain ⟨y, hy_mem, hy_nb⟩ := hfree_ex
      exact finish t₃H ∅ (Or.inl ⟨rfl, fun x hx => absurd (by
        have : (⟨w₃, hw₃_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 := Subtype.ext hx.symm
        rw [this]; exact x.2) hw3S⟩)
        (by simp) (by simp)
        ⟨y, (mem_neighborFinset H t₃H y).mp hy_mem, by simp, by
          rw [hmem_avoidE]; push Not
          refine ⟨ht3_ne_e1 y.1.1, fun heq => ?_⟩
          rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq :
              (t₃ = w₁ ∧ y.1.1 = w₂) ∨ (t₃ = w₂ ∧ y.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hy_nb (by simp [bad_w, h1, h2])
          · exact hy_nb (by simp [bad_w, h1, hw₁₂.symm, h2])⟩
  · -- **ONLY `w₃' ∈ S` (`t₃' ∉ S`):** symmetric!
    have hw3S : G'.connectedComponentMk ⟨w₃, hw₃_ne⟩ = c := hhas.resolve_left ht3S
    let w₃H : S := ⟨⟨w₃, hw₃_ne⟩, hw3S⟩
    have hdeg2 : 2 ≤ (H.neighborFinset w₃H).card := by
      rw [H.card_neighborFinset_eq_degree]; exact (degree_ge_of_isBPException hexc w₃H).2.2.2
    let bad_t : V := if w₃ = t₁ then t₂ else t₁
    have hfree_ex : ∃ y ∈ H.neighborFinset w₃H, y.1.1 ≠ bad_t := by
      by_contra hall; push Not at hall
      have hsub : (H.neighborFinset w₃H).image f ⊆ {bad_t} := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; simp [f, hall y hy]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hf, Finset.card_singleton] at hle; omega
    obtain ⟨y, hy_mem, hy_nb⟩ := hfree_ex
    exact finish w₃H ∅ (Or.inr ⟨rfl, fun x hx => absurd (by
      have : (⟨t₃, ht₃_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 := Subtype.ext hx.symm
      rw [this]; exact x.2) ht3S⟩)
      (by simp) (by simp)
      ⟨y, (mem_neighborFinset H w₃H y).mp hy_mem, by simp, by
        rw [hmem_avoidE]; push Not
        refine ⟨fun heq => ?_, hw3_ne_e2 y.1.1⟩
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq :
            (w₃ = t₁ ∧ y.1.1 = t₂) ∨ (w₃ = t₂ ∧ y.1.1 = t₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hy_nb (by simp [bad_t, h1, h2])
        · exact hy_nb (by simp [bad_t, h1, ht₁₂.symm, h2])⟩

set_option maxHeartbeats 600000 in
/-- **Exact `C4` Strong-BP Step (`strongBP_of_HasC4`):**
For any connected graph `G` with `Δ ≤ 5`, `n ≥ 6`, `¬ HasC1 G`, `¬ HasC3 G`, `¬ HasC5Deg2 G`, and
`HasC4 G`, handles ALL connected-component topologies of `bpC4Graph` (including arbitrary exception
components in `{K₃, K₅, K₅ - e}` via `EndAvoidHyp` + `SubdivK5meHyp`) to obtain `StrongBP G`! -/
theorem strongBP_of_HasC4 {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) (h6 : 6 ≤ Fintype.card V)
    (hnC1 : ¬ HasC1 G) (hnC3 : ¬ HasC3 G) (hnC5d2 : ¬ HasC5Deg2 G) (hC4 : HasC4 G)
    (hEA : EndAvoidHyp) (hSub : SubdivK5meHyp)
    (hIH : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → (∀ v : W, H.degree v ≤ 5) → StrongBP H) :
    StrongBP G := by
  classical
  obtain ⟨u, v, t₁, t₂, t₃, w₁, w₂, w₃, huv, hdu4, hdv4, hNu, hNv, hnt, hnw, htw, he12⟩ := hC4
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu4]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdv4]
  have hdu := card_four_distinct hNu_card
  have hdv := card_four_distinct hNv_card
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
  have ht₁₂ : t₁ ≠ t₂ := hdu.2.2.2.1
  have hw₁₂ : w₁ ≠ w₂ := hdv.2.2.2.1
  have ht₁_ne : t₁ ≠ u ∧ t₁ ≠ v := ⟨hut₁.ne.symm, hdu.1.symm⟩
  have ht₂_ne : t₂ ≠ u ∧ t₂ ≠ v := ⟨hut₂.ne.symm, hdu.2.1.symm⟩
  have ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v := ⟨hut₃.ne.symm, hdu.2.2.1.symm⟩
  have hw₁_ne : w₁ ≠ u ∧ w₁ ≠ v := ⟨hdv.1.symm, hvw₁.ne.symm⟩
  have hw₂_ne : w₂ ≠ u ∧ w₂ ≠ v := ⟨hdv.2.1.symm, hvw₂.ne.symm⟩
  have hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v := ⟨hdv.2.2.1.symm, hvw₃.ne.symm⟩
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hcard' : Fintype.card {z : V // z ≠ u ∧ z ≠ v} = Fintype.card V - 2 := card_ne_two huv.ne
  have hΔ' : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, G'.degree x ≤ 5 := fun x => by
    have hd := bpC4Graph_degree_eq huv hdu4 hdv4 hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ x
    change ((G'.degree x + if x.1 = t₃ then 1 else 0) + if x.1 = w₃ then 1 else 0) = G.degree x.1 at hd
    have := hΔ x.1; omega
  let S_of (c : G'.ConnectedComponent) : Set {z : V // z ≠ u ∧ z ≠ v} :=
    {x | G'.connectedComponentMk x = c}
  let H_of (c : G'.ConnectedComponent) := G'.induce (S_of c)
  let E_of (c : G'.ConnectedComponent) : Set (Sym2 V) :=
    Sym2.map Subtype.val '' (Sym2.map Subtype.val '' (H_of c).edgeSet)
  let ct : G'.ConnectedComponent := G'.connectedComponentMk ⟨t₃, ht₃_ne⟩
  let cw : G'.ConnectedComponent := G'.connectedComponentMk ⟨w₃, hw₃_ne⟩
  -- Every component `c` has `|S_of c| ≤ |V'| < |V|`, `Connected`, and `Δ ≤ 5`:
  have hcard_c_lt : ∀ c : G'.ConnectedComponent, Fintype.card (S_of c) < Fintype.card V := fun c => by
    have hle : Fintype.card (S_of c) ≤ Fintype.card {z : V // z ≠ u ∧ z ≠ v} :=
      Fintype.card_subtype_le _
    omega
  -- Per-component decomposition:
  --   * Direct `K₅ - e` (`c ≠ ct ∧ c ≠ cw ∧ IsBPException (H_of c)`): `L_dir c` in `G` (`length ≤ |S_of c| / 2`).
  --   * Other (`c = ct ∨ c = cw ∨ ¬ IsBPException (H_of c)`): `(optP c, rest c)` in `H_of c` (`rest.length ≤ |S_of c| / 2`).
  let isDirect (c : G'.ConnectedComponent) : Prop := c ≠ ct ∧ c ≠ cw ∧ IsBPException (H_of c)
  have hdirect_ex : ∀ c : G'.ConnectedComponent, isDirect c →
      ∃ L_dir : List (PathPiece G),
        L_dir.length ≤ Fintype.card (S_of c) / 2 ∧
        PairwiseEdgeDisj L_dir ∧
        edgeUnion L_dir =
          (E_of c \ {s(t₁, t₂), s(w₁, w₂)}) ∪
          (if s(t₁, t₂) ∈ E_of c then {s(t₁, u), s(u, t₂)} else ∅) ∪
          (if s(w₁, w₂) ∈ E_of c then {s(w₁, v), s(v, w₂)} else ∅) := by
    intro c ⟨hct, hcw, hexc⟩
    obtain ⟨hK5e, he_in⟩ := c4_exc_without_t3_w3_is_K5me hconn hnC1 hnC3 hnC5d2 huv hdu4 hdv4 hNu hNv hnt hnw htw
      he12 ht₁₂ hw₁₂ c hexc (fun _ => hct.symm) (fun _ => hcw.symm)
    obtain ⟨L_dir, hlen, hdisj, hunion⟩ :=
      c4_direct_K5me_lift huv.ne hut₁ hut₂ hvw₁ hvw₂ ht₁₂ hw₁₂ he12 (S_of c) hK5e hSub he_in
    have h5 : Fintype.card (S_of c) = 5 := hK5e.1
    exact ⟨L_dir, by omega, hdisj, hunion⟩
  have hother_ex : ∀ c : G'.ConnectedComponent, ¬ isDirect c →
      ∃ (optP : Option (PathPiece G)) (rest : List (PathPiece (H_of c))),
        rest.length ≤ Fintype.card (S_of c) / 2 ∧
        PairwiseEdgeDisj rest ∧
        (match optP with
         | none => edgeUnion rest = (H_of c).edgeSet
         | some P =>
           (c = ct ∨ c = cw) ∧
           ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
           (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S_of c) ∧
           s(t₁, t₂) ∉ P.walk.toSubgraph.edgeSet ∧
           s(w₁, w₂) ∉ P.walk.toSubgraph.edgeSet ∧
           Disjoint P.walk.toSubgraph.edgeSet
             (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) ∧
           P.walk.toSubgraph.edgeSet ∪
             (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) = E_of c) := by
    intro c hndir
    by_cases hexc : IsBPException (H_of c)
    · have hhas : ct = c ∨ cw = c := by
        by_contra h; push Not at h
        exact hndir ⟨h.1.symm, h.2.symm, hexc⟩
      obtain ⟨P, rest, hlen, hdisj, hside, hsupp, hn1, hn2, hPdisj, hPunion⟩ :=
        c4_exc_with_t3_or_w3_extract hnC5d2 huv hdu4 hdv4 hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
          ht₃_ne hw₃_ne hEA c hexc hhas
      exact ⟨some P, rest, hlen, hdisj, hhas.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm),
        hside, hsupp, hn1, hn2, hPdisj, hPunion⟩
    · have hΔc : ∀ x : S_of c, (H_of c).degree x ≤ 5 := fun x => by
        rw [degree_induce_component c x]; exact hΔ' x.1
      obtain ⟨L_c, hLc, _, hlen_c⟩ := hIH (H_of c) (hcard_c_lt c) (connected_induce_component c) hΔc
      exact ⟨none, L_c, hlen_c hexc, hLc.1, hLc.2⟩
  -- Choose canonical per-component data using `Classical.choose`:
  let L_dir (c : G'.ConnectedComponent) : List (PathPiece G) :=
    if h : isDirect c then Classical.choose (hdirect_ex c h) else []
  let optP (c : G'.ConnectedComponent) : Option (PathPiece G) :=
    if h : ¬ isDirect c then Classical.choose (hother_ex c h) else none
  let rest (c : G'.ConnectedComponent) : List (PathPiece (H_of c)) :=
    if h : ¬ isDirect c then Classical.choose (Classical.choose_spec (hother_ex c h)) else []
  have hL_dir_spec : ∀ (c : G'.ConnectedComponent) (h : isDirect c),
      (L_dir c).length ≤ Fintype.card (S_of c) / 2 ∧
      PairwiseEdgeDisj (L_dir c) ∧
      edgeUnion (L_dir c) =
        (E_of c \ {s(t₁, t₂), s(w₁, w₂)}) ∪
        (if s(t₁, t₂) ∈ E_of c then {s(t₁, u), s(u, t₂)} else ∅) ∪
        (if s(w₁, w₂) ∈ E_of c then {s(w₁, v), s(v, w₂)} else ∅) := fun c h => by
    simpa [L_dir, h] using Classical.choose_spec (hdirect_ex c h)
  have hrest_spec : ∀ (c : G'.ConnectedComponent) (h : ¬ isDirect c),
      (rest c).length ≤ Fintype.card (S_of c) / 2 ∧
      PairwiseEdgeDisj (rest c) ∧
      (match optP c with
       | none => edgeUnion (rest c) = (H_of c).edgeSet
       | some P =>
         (c = ct ∨ c = cw) ∧
         ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
         (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S_of c) ∧
         s(t₁, t₂) ∉ P.walk.toSubgraph.edgeSet ∧
         s(w₁, w₂) ∉ P.walk.toSubgraph.edgeSet ∧
         Disjoint P.walk.toSubgraph.edgeSet
           (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion (rest c))) ∧
         P.walk.toSubgraph.edgeSet ∪
           (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion (rest c))) = E_of c) := fun c h => by
    simpa [optP, rest, h] using Classical.choose_spec (Classical.choose_spec (hother_ex c h))
  -- Disjointness & union of `E_of c` across all `c : G'.ConnectedComponent`:
  have hE_disj : ∀ c₁ c₂ : G'.ConnectedComponent, c₁ ≠ c₂ → Disjoint (E_of c₁) (E_of c₂) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro e ⟨_, ⟨e₁, _, rfl⟩, rfl⟩ ⟨_, ⟨e₂, _, heq⟩, heq2⟩
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    have hx : x₁.1.1 ∈ Sym2.map Subtype.val (Sym2.map Subtype.val s(x₁, y₁)) := by simp [Sym2.map_mk]
    rw [← heq2, ← heq] at hx
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with hx | hx
    · exact hne (x₁.2.symm.trans ((Subtype.ext hx : x₁.1 = x₂.1) ▸ x₂.2))
    · exact hne (x₁.2.symm.trans ((Subtype.ext hx : x₁.1 = y₂.1) ▸ y₂.2))
  have hE_union : (⋃ c : G'.ConnectedComponent, E_of c) = Sym2.map Subtype.val '' G'.edgeSet := by
    ext e; simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, _, ⟨e', he', rfl⟩, rfl⟩
      refine ⟨Sym2.map Subtype.val e', ?_, rfl⟩
      induction e' using Sym2.ind with | _ x y => exact he'
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ x y =>
      let c := G'.connectedComponentMk x
      have hy : G'.connectedComponentMk y = c := (ConnectedComponent.sound (show G'.Adj x y from he').reachable).symm
      exact ⟨c, s(x, y), ⟨s(⟨x, rfl⟩, ⟨y, hy⟩), he', by simp [Sym2.map_mk]⟩, rfl⟩
  have hE_no_uv : ∀ c : G'.ConnectedComponent, ∀ e ∈ E_of c, u ∉ e ∧ v ∉ e := by
    intro c e he
    have he' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := hE_union ▸ Set.mem_iUnion.mpr ⟨c, he⟩
    rcases he' with ⟨e', _, rfl⟩
    induction e' using Sym2.ind with | _ x y =>
    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
    exact ⟨⟨x.2.1.symm, y.2.1.symm⟩, ⟨x.2.2.symm, y.2.2.symm⟩⟩
  -- Build the `other` component path list `R` in `G'` and the `direct` list `D_G` in `G`:
  let all_cs : List G'.ConnectedComponent := Finset.univ.toList
  have hall_nd : all_cs.Nodup := Finset.nodup_toList Finset.univ
  have hall_mem : ∀ c : G'.ConnectedComponent, c ∈ all_cs := fun c => Finset.mem_toList.mpr (Finset.mem_univ c)
  let dir_cs : List G'.ConnectedComponent := all_cs.filter (fun c => decide (isDirect c))
  let oth_cs : List G'.ConnectedComponent := all_cs.filter (fun c => decide (¬ isDirect c))
  have hdir_nd : dir_cs.Nodup := hall_nd.filter _
  have hoth_nd : oth_cs.Nodup := hall_nd.filter _
  have hdir_mem : ∀ c : G'.ConnectedComponent, c ∈ dir_cs ↔ isDirect c := fun c => by
    simp [dir_cs, hall_mem c]
  have hoth_mem : ∀ c : G'.ConnectedComponent, c ∈ oth_cs ↔ ¬ isDirect c := fun c => by
    simp [oth_cs, hall_mem c]
  have hcomb_R := combine_component_lists oth_cs hoth_nd rest (fun c hc => (hrest_spec c ((hoth_mem c).mp hc)).2.1)
  let R : List (PathPiece G') := (oth_cs.map (fun c => (rest c).map liftInduce)).flatten
  obtain ⟨R_G, hRG_len, hRG_disj, hRG_union⟩ :=
    conditional_double_subdivide huv.ne hut₁ hut₂ hvw₁ hvw₂ hw₁₂ he12
      ht₁_ne ht₂_ne hw₁_ne hw₂_ne G' (fun _ _ h => h) hcomb_R.2.1
  -- Flatten `D_G := (dir_cs.map L_dir).flatten`:
  have hD_build : ∀ (cs : List G'.ConnectedComponent), cs.Nodup → (∀ c ∈ cs, isDirect c) →
      let D := (cs.map L_dir).flatten
      D.length = (cs.map (fun c => (L_dir c).length)).sum ∧
      PairwiseEdgeDisj D ∧
      edgeUnion D = ⋃ c ∈ cs, edgeUnion (L_dir c) := by
    intro cs hnd hdir
    induction cs with
    | nil => simp [PairwiseEdgeDisj, edgeUnion]
    | cons c cs' ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hrest_D := ih hnd'.2 (fun c' hc' => hdir c' (List.mem_cons_of_mem c hc'))
      have hc_dir := hdir c (List.mem_cons_self ..)
      have hc_sp := hL_dir_spec c hc_dir
      let Dc := L_dir c
      let Dr := (cs'.map L_dir).flatten
      have hflat : ((c :: cs').map L_dir).flatten = Dc ++ Dr := by simp [Dc, Dr]
      have hdisj_c_r : ∀ P ∈ Dc, ∀ Q ∈ Dr, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
        intro P hP Q hQ
        rw [List.mem_flatten] at hQ
        rcases hQ with ⟨M, hM, hQM⟩
        rcases List.mem_map.mp hM with ⟨c', hc', rfl⟩
        have hne : c ≠ c' := fun h => hnd'.1 (h ▸ hc')
        have hc'_sp := hL_dir_spec c' (hdir c' (List.mem_cons_of_mem c hc'))
        have hsub1 : P.walk.toSubgraph.edgeSet ⊆ edgeUnion (L_dir c) :=
          fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
        have hsub2 : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion (L_dir c') :=
          fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQM, he⟩
        refine Set.disjoint_of_subset hsub1 hsub2 ?_
        rw [hc_sp.2.2, hc'_sp.2.2, Set.disjoint_left]
        intro e he1 he2
        have h12_disj : Disjoint (E_of c) (E_of c') := hE_disj c c' hne
        have he1_in : s(t₁, t₂) ∈ E_of c → s(t₁, t₂) ∉ E_of c' := fun h h' => Set.disjoint_left.mp h12_disj h h'
        have he2_in : s(w₁, w₂) ∈ E_of c → s(w₁, w₂) ∉ E_of c' := fun h h' => Set.disjoint_left.mp h12_disj h h'
        have hnot_u_w : ∀ x ∈ ({s(t₁, u), s(u, t₂)} : Set (Sym2 V)), x ∉ ({s(w₁, v), s(v, w₂)} : Set (Sym2 V)) := by
          intro x hx hw
          rcases hx with rfl | rfl <;> rcases hw with h | h
          · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_right t₁ u
            rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
          · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_right t₁ u
            rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
          · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_left u t₂
            rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
          · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_left u t₂
            rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
        rcases he1 with (⟨he1E, _⟩ | h1a) | h1b
        · rcases he2 with (⟨he2E, _⟩ | h2a) | h2b
          · exact Set.disjoint_left.mp h12_disj he1E he2E
          · split_ifs at h2a with h
            · rcases h2a with rfl | rfl
              · exact (hE_no_uv c _ he1E).1 (Sym2.mem_mk_right t₁ u)
              · exact (hE_no_uv c _ he1E).1 (Sym2.mem_mk_left u t₂)
            · exact h2a
          · split_ifs at h2b with h
            · rcases h2b with rfl | rfl
              · exact (hE_no_uv c _ he1E).2 (Sym2.mem_mk_right w₁ v)
              · exact (hE_no_uv c _ he1E).2 (Sym2.mem_mk_left v w₂)
            · exact h2b
        · split_ifs at h1a with ht_c
          · rcases he2 with (⟨he2E, _⟩ | h2a) | h2b
            · rcases h1a with rfl | rfl
              · exact (hE_no_uv c' _ he2E).1 (Sym2.mem_mk_right t₁ u)
              · exact (hE_no_uv c' _ he2E).1 (Sym2.mem_mk_left u t₂)
            · split_ifs at h2a with ht_c'
              · exact he1_in ht_c ht_c'
              · exact h2a
            · split_ifs at h2b with hw_c'
              · exact hnot_u_w e h1a h2b
              · exact h2b
          · exact h1a
        · split_ifs at h1b with hw_c
          · rcases he2 with (⟨he2E, _⟩ | h2a) | h2b
            · rcases h1b with rfl | rfl
              · exact (hE_no_uv c' _ he2E).2 (Sym2.mem_mk_right w₁ v)
              · exact (hE_no_uv c' _ he2E).2 (Sym2.mem_mk_left v w₂)
            · split_ifs at h2a with ht_c'
              · exact hnot_u_w e h2a h1b
              · exact h2a
            · split_ifs at h2b with hw_c'
              · exact he2_in hw_c hw_c'
              · exact h2b
          · exact h1b
      refine ⟨?_, ?_, ?_⟩
      · rw [hflat, List.length_append, hrest_D.1, List.map_cons, List.sum_cons]
      · rw [hflat, PairwiseEdgeDisj, List.pairwise_append]
        exact ⟨hc_sp.2.1, hrest_D.2.1, hdisj_c_r⟩
      · rw [hflat]
        have happ : edgeUnion (Dc ++ Dr) = edgeUnion Dc ∪ edgeUnion Dr := by
          ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
          constructor
          · rintro ⟨P, h1 | h2, h3⟩; exact Or.inl ⟨P, h1, h3⟩; exact Or.inr ⟨P, h2, h3⟩
          · rintro (⟨P, h1, h2⟩ | ⟨P, h1, h2⟩); exact ⟨P, Or.inl h1, h2⟩; exact ⟨P, Or.inr h1, h2⟩
        rw [happ, hrest_D.2.2]
        ext e; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
        constructor
        · rintro (h1 | ⟨c', hc', h2⟩); exact ⟨c, Or.inl rfl, h1⟩; exact ⟨c', Or.inr hc', h2⟩
        · rintro ⟨c', rfl | hc', h⟩; exact Or.inl h; exact Or.inr ⟨c', hc', h⟩
  have hD := hD_build dir_cs hdir_nd (fun c hc => (hdir_mem c).mp hc)
  let D_G : List (PathPiece G) := (dir_cs.map L_dir).flatten
  -- Collect the extracted `EndAvoid` path(s) from `{ct, cw}` and merge onto `Q₀ = (t₃ - u - v - w₃)`!
  let Q₀_walk : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
  have hQ₀_path : Q₀_walk.IsPath := Walk.IsPath.mk' (by
    simp [Q₀_walk, Walk.support_cons, hut₃.ne.symm, ht₃_ne.2, htw, huv.ne, hw₃_ne.1.symm, hvw₃.ne])
  let Q₀ : PathPiece G := ⟨t₃, w₃, Q₀_walk, hQ₀_path, htw⟩
  have hQ₀_edge : Q₀.walk.toSubgraph.edgeSet = {s(t₃, u), s(u, v), s(v, w₃)} := by
    ext e; simp only [Q₀, Q₀_walk, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hQ₀_supp : ∀ z ∈ Q₀.walk.support, z = t₃ ∨ z = u ∨ z = v ∨ z = w₃ := by
    intro z hz; simp [Q₀, Q₀_walk, Walk.support_cons] at hz; exact hz
  let EP_all : Set (Sym2 V) := ⋃ c : G'.ConnectedComponent, (optP c).elim ∅ (fun P => P.walk.toSubgraph.edgeSet)
  have hoptP_only_ct_cw : ∀ c : G'.ConnectedComponent, c ≠ ct → c ≠ cw → optP c = none := by
    intro c h1 h2
    by_cases hd : isDirect c
    · simp [optP, hd]
    · cases hop : optP c with
      | none => rfl
      | some P =>
        have hsp := (hrest_spec c hd).2.2
        rw [hop] at hsp
        exact absurd hsp.1 (not_or.mpr ⟨h1, h2⟩)
  -- Build `Q₂ : PathPiece G` merging `optP ct` and (if `cw ≠ ct`) `optP cw` onto `Q₀`!
  have hQ₂_ex : ∃ Q₂ : PathPiece G,
      Q₂.walk.toSubgraph.edgeSet = Q₀.walk.toSubgraph.edgeSet ∪ EP_all := by
    have hEP_two : EP_all =
        (optP ct).elim ∅ (fun P => P.walk.toSubgraph.edgeSet) ∪
        (if cw = ct then ∅ else (optP cw).elim ∅ (fun P => P.walk.toSubgraph.edgeSet)) := by
      ext e; simp only [EP_all, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨c, hc⟩
        by_cases hct : c = ct
        · subst hct; exact Or.inl hc
        · by_cases hcw : c = cw
          · subst hcw; right; rw [if_neg hct]; exact hc
          · rw [hoptP_only_ct_cw c hct hcw] at hc; exact absurd hc (Set.notMem_empty _)
      · rintro (h1 | h2)
        · exact ⟨ct, h1⟩
        · split_ifs at h2 with h
          · exact absurd h2 (Set.notMem_empty _)
          · exact ⟨cw, h2⟩
    have hct_nd : ¬ isDirect ct := fun h => h.1 rfl
    have hcw_nd : ¬ isDirect cw := fun h => h.2.1 rfl
    by_cases hsame : cw = ct
    · -- At most ONE extracted path (`optP ct`)!
      rw [hEP_two, if_pos hsame, Set.union_empty]
      cases hpt : optP ct with
      | none => exact ⟨Q₀, by simp⟩
      | some P =>
        have hsp := (hrest_spec ct hct_nd).2.2
        rw [hpt] at hsp
        rcases hsp.2.1 with ⟨hfst_t, hno_w⟩ | ⟨hfst_w, hno_t⟩
        · obtain ⟨Q₂, _, _, hQ₂e, _⟩ := merge_piece_start P Q₀ hfst_t (fun z hzP hzQ => by
            obtain ⟨hz_ne, _⟩ := hsp.2.2.1 z hzP
            rcases hQ₀_supp z hzQ with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd rfl hz_ne.1
            · exact absurd rfl hz_ne.2
            · exact absurd hzP hno_w)
          exact ⟨Q₂, by rw [hQ₂e, Set.union_comm]; rfl⟩
        · obtain ⟨Q₂, _, _, hQ₂e, _⟩ := merge_piece_end Q₀ P hfst_w (fun z hzP hzQ => by
            obtain ⟨hz_ne, _⟩ := hsp.2.2.1 z hzP
            rcases hQ₀_supp z hzQ with rfl | rfl | rfl | rfl
            · exact absurd hzP hno_t
            · exact absurd rfl hz_ne.1
            · exact absurd rfl hz_ne.2
            · rfl)
          exact ⟨Q₂, by rw [hQ₂e]; rfl⟩
    · -- `cw ≠ ct`: `optP ct` (if `some`) starts at `t₃`, and `optP cw` (if `some`) starts at `w₃`!
      rw [hEP_two, if_neg hsame]
      have hQ₁_ex : ∃ Q₁ : PathPiece G,
          Q₁.snd = w₃ ∧
          Q₁.walk.toSubgraph.edgeSet = Q₀.walk.toSubgraph.edgeSet ∪
            (optP ct).elim ∅ (fun P => P.walk.toSubgraph.edgeSet) ∧
          (∀ z ∈ Q₁.walk.support, z ∈ Q₀.walk.support ∨ ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S_of ct) := by
        cases hpt : optP ct with
        | none => exact ⟨Q₀, rfl, by simp, fun z hz => Or.inl hz⟩
        | some P =>
          have hsp := (hrest_spec ct hct_nd).2.2
          rw [hpt] at hsp
          have hfst_t : P.fst = t₃ := by
            rcases hsp.2.1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · exfalso
              obtain ⟨hz_ne, hz_S⟩ := hsp.2.2.1 w₃ (h1 ▸ Walk.start_mem_support P.walk)
              exact hsame ((by congr 1 : cw = G'.connectedComponentMk ⟨w₃, hz_ne⟩).trans hz_S)
          obtain ⟨Q₁, _, hQ₁s, hQ₁e, hQ₁supp⟩ := merge_piece_start P Q₀ hfst_t (fun z hzP hzQ => by
            obtain ⟨hz_ne, hz_S⟩ := hsp.2.2.1 z hzP
            rcases hQ₀_supp z hzQ with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd rfl hz_ne.1
            · exact absurd rfl hz_ne.2
            · exact absurd ((by congr 1 : cw = G'.connectedComponentMk ⟨z, hz_ne⟩).trans hz_S) hsame)
          exact ⟨Q₁, hQ₁s, by rw [hQ₁e, Set.union_comm]; rfl, fun z hz =>
            ((hQ₁supp z).mp hz).elim (fun h => Or.inr (hsp.2.2.1 z h)) Or.inl⟩
      obtain ⟨Q₁, hQ₁s, hQ₁e, hQ₁supp⟩ := hQ₁_ex
      cases hpw : optP cw with
      | none => exact ⟨Q₁, by simp [hQ₁e]⟩
      | some P =>
        have hsp := (hrest_spec cw hcw_nd).2.2
        rw [hpw] at hsp
        have hfst_w : P.fst = w₃ := by
          rcases hsp.2.1 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exfalso
            obtain ⟨hz_ne, hz_S⟩ := hsp.2.2.1 t₃ (h1 ▸ Walk.start_mem_support P.walk)
            exact hsame ((by congr 1 : ct = G'.connectedComponentMk ⟨t₃, hz_ne⟩).trans hz_S).symm
          · exact h1
        obtain ⟨Q₂, _, _, hQ₂e, _⟩ := merge_piece_end Q₁ P (hfst_w.trans hQ₁s.symm) (fun z hzP hzQ => by
          obtain ⟨hz_ne, hz_S⟩ := hsp.2.2.1 z hzP
          rw [hQ₁s]
          rcases hQ₁supp z hzQ with hzQ₀ | ⟨hz_ne', hz_S'⟩
          · rcases hQ₀_supp z hzQ₀ with rfl | rfl | rfl | rfl
            · exact absurd ((by congr 1 : ct = G'.connectedComponentMk ⟨z, hz_ne⟩).trans hz_S).symm hsame
            · exact absurd rfl hz_ne.1
            · exact absurd rfl hz_ne.2
            · rfl
          · exact absurd (hz_S.symm.trans hz_S') hsame)
        exact ⟨Q₂, by rw [hQ₂e, hQ₁e, Set.union_assoc]; rfl⟩
  obtain ⟨Q₂, hQ₂_edge⟩ := hQ₂_ex
  -- Exact edge accounting:
  -- Let `E_R := Sym2.map Subtype.val '' edgeUnion R`. Notice `E_R`, `EP_all`, and `⋃ c ∈ dir_cs, E_of c`
  -- partition `Sym2.map Subtype.val '' G'.edgeSet`!
  let E_R : Set (Sym2 V) := Sym2.map Subtype.val '' edgeUnion R
  have hER_eq : E_R = ⋃ c ∈ oth_cs, Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion (rest c)) := by
    ext e
    simp only [E_R, R, hcomb_R.2.2, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨c, hc, e', he', rfl⟩, rfl⟩
      exact ⟨c, hc, Sym2.map Subtype.val e', ⟨e', he', rfl⟩, rfl⟩
    · rintro ⟨c, hc, _, ⟨e', he', rfl⟩, rfl⟩
      exact ⟨Sym2.map Subtype.val e', ⟨c, hc, e', he', rfl⟩, rfl⟩
  have hER_sub_oth : ∀ e ∈ E_R, ∃ c ∈ oth_cs, e ∈ E_of c := by
    intro e he; rw [hER_eq] at he
    rcases Set.mem_iUnion₂.mp he with ⟨c, hc, hec⟩
    refine ⟨c, hc, ?_⟩
    have hsp := (hrest_spec c ((hoth_mem c).mp hc)).2.2
    cases hop : optP c with
    | none => rw [hop] at hsp; dsimp [E_of]; rwa [← hsp]
    | some P => rw [hop] at hsp; rw [← hsp.2.2.2.2.2.2]; exact Or.inr hec
  have hEP_sub_oth : ∀ e ∈ EP_all, ∃ c ∈ oth_cs, e ∈ E_of c ∧ e ≠ s(t₁, t₂) ∧ e ≠ s(w₁, w₂) ∧ e ∉ E_R := by
    intro e he
    rcases Set.mem_iUnion.mp he with ⟨c, hc⟩
    cases hop : optP c with
    | none => rw [hop] at hc; exact absurd hc (Set.notMem_empty _)
    | some P =>
      rw [hop] at hc
      have hnd : ¬ isDirect c := by
        intro hd; simp [optP, hd] at hop
      have hsp := (hrest_spec c hnd).2.2
      rw [hop] at hsp
      refine ⟨c, (hoth_mem c).mpr hnd, hsp.2.2.2.2.2.2 ▸ Or.inl hc,
        fun h => hsp.2.2.2.1 (h ▸ hc), fun h => hsp.2.2.2.2.1 (h ▸ hc), fun heR => ?_⟩
      rw [hER_eq] at heR
      rcases Set.mem_iUnion₂.mp heR with ⟨c', hc', hec'⟩
      by_cases hcc : c = c'
      · subst hcc; exact Set.disjoint_left.mp hsp.2.2.2.2.2.1 hc hec'
      · have hec'_E : e ∈ E_of c' := by
          have hsp' := (hrest_spec c' ((hoth_mem c').mp hc')).2.2
          cases hop' : optP c' with
          | none => rw [hop'] at hsp'; dsimp [E_of]; rwa [← hsp']
          | some P' => rw [hop'] at hsp'; rw [← hsp'.2.2.2.2.2.2]; exact Or.inr hec'
        exact Set.disjoint_left.mp (hE_disj c c' hcc) (hsp.2.2.2.2.2.2 ▸ Or.inl hc) hec'_E
  -- Key fact: `s(t₁, t₂) ∈ E_R ↔ ∀ c ∈ dir_cs, s(t₁, t₂) ∉ E_of c` (and symmetrically for `s(w₁, w₂)`)!
  have he1_G' : s(t₁, t₂) ∈ Sym2.map Subtype.val '' G'.edgeSet :=
    ⟨s(⟨t₁, ht₁_ne⟩, ⟨t₂, ht₂_ne⟩), Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩
  have he2_G' : s(w₁, w₂) ∈ Sym2.map Subtype.val '' G'.edgeSet :=
    ⟨s(⟨w₁, hw₁_ne⟩, ⟨w₂, hw₂_ne⟩), Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩
  have hpart_G' : ∀ e ∈ Sym2.map Subtype.val '' G'.edgeSet,
      e ∈ EP_all ∨ e ∈ E_R ∨ ∃ c ∈ dir_cs, e ∈ E_of c := by
    intro e he
    rw [← hE_union] at he
    rcases Set.mem_iUnion.mp he with ⟨c, hec⟩
    by_cases hd : isDirect c
    · exact Or.inr (Or.inr ⟨c, (hdir_mem c).mpr hd, hec⟩)
    · have hsp := (hrest_spec c hd).2.2
      cases hop : optP c with
      | none =>
        rw [hop] at hsp
        right; left; rw [hER_eq]
        exact Set.mem_iUnion₂.mpr ⟨c, (hoth_mem c).mpr hd, hsp.symm ▸ hec⟩
      | some P =>
        rw [hop] at hsp
        rw [← hsp.2.2.2.2.2.2] at hec
        rcases hec with hP | hrest
        · left; exact Set.mem_iUnion.mpr ⟨c, by rw [hop]; exact hP⟩
        · right; left; rw [hER_eq]
          exact Set.mem_iUnion₂.mpr ⟨c, (hoth_mem c).mpr hd, hrest⟩
  -- Prove `R_G`, `D_G`, and `Q₂` are pairwise edge-disjoint!
  have hRG_disj_DG : Disjoint (edgeUnion R_G) (edgeUnion D_G) := by
    rw [hRG_union, hD.2.2, Set.disjoint_left]
    intro e heR heD
    rcases Set.mem_iUnion₂.mp heD with ⟨c, hc, heDc⟩
    have hc_sp := hL_dir_spec c ((hdir_mem c).mp hc)
    rw [hc_sp.2.2] at heDc
    have hnot_u_w : ∀ x ∈ ({s(t₁, u), s(u, t₂)} : Set (Sym2 V)), x ∉ ({s(w₁, v), s(v, w₂)} : Set (Sym2 V)) := by
      intro x hx hw
      rcases hx with rfl | rfl <;> rcases hw with h | h
      · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_right t₁ u
        rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
      · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_right t₁ u
        rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
      · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_left u t₂
        rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
      · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_left u t₂
        rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
    rcases heR with (⟨heRE, _⟩ | hRa) | hRb
    · obtain ⟨c', hc', hec'⟩ := hER_sub_oth e heRE
      have hne : c' ≠ c := fun h => (hoth_mem c').mp hc' (h ▸ (hdir_mem c).mp hc)
      rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
      · exact Set.disjoint_left.mp (hE_disj c' c hne) hec' heDE
      · split_ifs at hDa with h
        · rcases hDa with rfl | rfl
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_right t₁ u)
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_left u t₂)
        · exact hDa
      · split_ifs at hDb with h
        · rcases hDb with rfl | rfl
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_right w₁ v)
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_left v w₂)
        · exact hDb
    · split_ifs at hRa with he1R
      · obtain ⟨c', hc', hec'⟩ := hER_sub_oth s(t₁, t₂) he1R
        have hne : c' ≠ c := fun h => (hoth_mem c').mp hc' (h ▸ (hdir_mem c).mp hc)
        rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
        · rcases hRa with rfl | rfl
          · exact (hE_no_uv c _ heDE).1 (Sym2.mem_mk_right t₁ u)
          · exact (hE_no_uv c _ heDE).1 (Sym2.mem_mk_left u t₂)
        · split_ifs at hDa with he1c
          · exact Set.disjoint_left.mp (hE_disj c' c hne) hec' he1c
          · exact hDa
        · split_ifs at hDb with he2c
          · exact hnot_u_w e hRa hDb
          · exact hDb
      · exact hRa
    · split_ifs at hRb with he2R
      · obtain ⟨c', hc', hec'⟩ := hER_sub_oth s(w₁, w₂) he2R
        have hne : c' ≠ c := fun h => (hoth_mem c').mp hc' (h ▸ (hdir_mem c).mp hc)
        rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
        · rcases hRb with rfl | rfl
          · exact (hE_no_uv c _ heDE).2 (Sym2.mem_mk_right w₁ v)
          · exact (hE_no_uv c _ heDE).2 (Sym2.mem_mk_left v w₂)
        · split_ifs at hDa with he1c
          · exact hnot_u_w e hDa hRb
          · exact hDa
        · split_ifs at hDb with he2c
          · exact Set.disjoint_left.mp (hE_disj c' c hne) hec' he2c
          · exact hDb
      · exact hRb
  have hQ0_no_sub : ∀ e ∈ Q₀.walk.toSubgraph.edgeSet,
      (u ∈ e ∨ v ∈ e) ∧ e ∉ ({s(t₁, u), s(u, t₂)} : Set (Sym2 V)) ∧ e ∉ ({s(w₁, v), s(v, w₂)} : Set (Sym2 V)) := by
    intro e he; rw [hQ₀_edge] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨Or.inl (Sym2.mem_mk_right t₃ u), ?_, ?_⟩
      · rintro (h | h)
        · have : t₃ ∈ s(t₁, u) := h ▸ Sym2.mem_mk_left t₃ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact hdu.2.2.2.2.1 h'.symm; exact ht₃_ne.1 h'
        · have : t₃ ∈ s(u, t₂) := h ▸ Sym2.mem_mk_left t₃ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact ht₃_ne.1 h'; exact hdu.2.2.2.2.2 h'.symm
      · rintro (h | h)
        · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_right t₃ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
        · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_right t₃ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
    · refine ⟨Or.inl (Sym2.mem_mk_left u v), ?_, ?_⟩
      · rintro (h | h)
        · have : v ∈ s(t₁, u) := h ▸ Sym2.mem_mk_right u v
          rcases Sym2.mem_iff.mp this with h' | h'; exact ht₁_ne.2 h'.symm; exact huv.ne.symm h'
        · have : v ∈ s(u, t₂) := h ▸ Sym2.mem_mk_right u v
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne.symm h'; exact ht₂_ne.2 h'.symm
      · rintro (h | h)
        · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_left u v
          rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
        · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_left u v
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
    · refine ⟨Or.inr (Sym2.mem_mk_left v w₃), ?_, ?_⟩
      · rintro (h | h)
        · have : v ∈ s(t₁, u) := h ▸ Sym2.mem_mk_left v w₃
          rcases Sym2.mem_iff.mp this with h' | h'; exact ht₁_ne.2 h'.symm; exact huv.ne.symm h'
        · have : v ∈ s(u, t₂) := h ▸ Sym2.mem_mk_left v w₃
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne.symm h'; exact ht₂_ne.2 h'.symm
      · rintro (h | h)
        · have : w₃ ∈ s(w₁, v) := h ▸ Sym2.mem_mk_right v w₃
          rcases Sym2.mem_iff.mp this with h' | h'; exact hdv.2.2.2.2.1 h'.symm; exact hw₃_ne.2 h'
        · have : w₃ ∈ s(v, w₂) := h ▸ Sym2.mem_mk_right v w₃
          rcases Sym2.mem_iff.mp this with h' | h'; exact hw₃_ne.2 h'; exact hdv.2.2.2.2.2 h'.symm
  have hQ₂_disj_RG : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion R_G) := by
    rw [hQ₂_edge, hRG_union, Set.disjoint_left]
    intro e heQ heR
    rcases heQ with hQ0 | hEP
    · have h0 := hQ0_no_sub e hQ0
      rcases heR with (⟨heRE, _⟩ | hRa) | hRb
      · obtain ⟨c', _, hec'⟩ := hER_sub_oth e heRE
        rcases h0.1 with hu | hv
        · exact (hE_no_uv c' e hec').1 hu
        · exact (hE_no_uv c' e hec').2 hv
      · split_ifs at hRa; exact h0.2.1 hRa; exact hRa
      · split_ifs at hRb; exact h0.2.2 hRb; exact hRb
    · obtain ⟨c', _, hec', _, _, hnotR⟩ := hEP_sub_oth e hEP
      rcases heR with (⟨heRE, _⟩ | hRa) | hRb
      · exact hnotR heRE
      · split_ifs at hRa
        · rcases hRa with rfl | rfl
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_right t₁ u)
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_left u t₂)
        · exact hRa
      · split_ifs at hRb
        · rcases hRb with rfl | rfl
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_right w₁ v)
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_left v w₂)
        · exact hRb
  have hQ₂_disj_DG : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion D_G) := by
    rw [hQ₂_edge, hD.2.2, Set.disjoint_left]
    intro e heQ heD
    rcases Set.mem_iUnion₂.mp heD with ⟨c, hc, heDc⟩
    have hc_sp := hL_dir_spec c ((hdir_mem c).mp hc)
    rw [hc_sp.2.2] at heDc
    rcases heQ with hQ0 | hEP
    · have h0 := hQ0_no_sub e hQ0
      rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
      · rcases h0.1 with hu | hv
        · exact (hE_no_uv c e heDE).1 hu
        · exact (hE_no_uv c e heDE).2 hv
      · split_ifs at hDa; exact h0.2.1 hDa; exact hDa
      · split_ifs at hDb; exact h0.2.2 hDb; exact hDb
    · obtain ⟨c', hc', hec', _, _, _⟩ := hEP_sub_oth e hEP
      have hne : c' ≠ c := fun h => (hoth_mem c').mp hc' (h ▸ (hdir_mem c).mp hc)
      rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
      · exact Set.disjoint_left.mp (hE_disj c' c hne) hec' heDE
      · split_ifs at hDa
        · rcases hDa with rfl | rfl
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_right t₁ u)
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_left u t₂)
        · exact hDa
      · split_ifs at hDb
        · rcases hDb with rfl | rfl
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_right w₁ v)
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_left v w₂)
        · exact hDb
  let L_all : List (PathPiece G) := Q₂ :: (R_G ++ D_G)
  have hRD_disj : PairwiseEdgeDisj (R_G ++ D_G) := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    refine ⟨hRG_disj, hD.2.1, fun P hP Q hQ => Set.disjoint_of_subset
      (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hP)
      (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hQ)
      hRG_disj_DG⟩
  have hL_disj : PairwiseEdgeDisj L_all := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => ?_, hRD_disj⟩
    rcases List.mem_append.mp hP with hPR | hPD
    · exact Set.disjoint_of_subset_right
        (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hPR)
        hQ₂_disj_RG
    · exact Set.disjoint_of_subset_right
        (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hPD)
        hQ₂_disj_DG
  have hL_cov : edgeUnion L_all = G.edgeSet := by
    have hunion_all : edgeUnion L_all = Q₂.walk.toSubgraph.edgeSet ∪ edgeUnion R_G ∪ edgeUnion D_G := by
      ext e; simp only [L_all, edgeUnion, Set.mem_iUnion, List.mem_cons, List.mem_append, Set.mem_union]
      constructor
      · rintro ⟨P, rfl | hR | hD, hP⟩
        · exact Or.inl (Or.inl hP)
        · exact Or.inl (Or.inr ⟨P, hR, hP⟩)
        · exact Or.inr ⟨P, hD, hP⟩
      · rintro ((hQ | ⟨P, hR, hP⟩) | ⟨P, hD, hP⟩)
        · exact ⟨Q₂, Or.inl rfl, hQ⟩
        · exact ⟨P, Or.inr (Or.inl hR), hP⟩
        · exact ⟨P, Or.inr (Or.inr hD), hP⟩
    ext e; constructor
    · intro he; rcases Set.mem_iUnion₂.mp he with ⟨P, _, hPe⟩
      exact P.walk.toSubgraph.edgeSet_subset hPe
    · intro heG
      rw [hunion_all, hQ₂_edge, hRG_union, hD.2.2]
      by_cases huv_in : u ∈ e ∨ v ∈ e
      · rcases huv_in with hu_in | hv_in
        · induction e using Sym2.ind with | _ x y =>
          have hinc : ∀ a b, G.Adj a b → a = u →
              s(a, b) ∈ (Q₀.walk.toSubgraph.edgeSet ∪ EP_all) ∪
                ((E_R \ {s(t₁, t₂), s(w₁, w₂)}) ∪
                  (if s(t₁, t₂) ∈ E_R then {s(t₁, u), s(u, t₂)} else ∅) ∪
                  (if s(w₁, w₂) ∈ E_R then {s(w₁, v), s(v, w₂)} else ∅)) ∪
                ⋃ c ∈ dir_cs, edgeUnion (L_dir c) := by
            intro a b hab ha; subst a
            have hb : b ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u b).mpr hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with hb | hb | hb | hb
            · rw [hb]; exact Or.inl (Or.inl (Or.inl (by rw [hQ₀_edge]; exact Or.inr (Or.inl rfl))))
            · rw [hb]; rcases hpart_G' s(t₁, t₂) he1_G' with hEP | hER | ⟨c, hc, hec⟩
              · obtain ⟨_, _, _, hne, _, _⟩ := hEP_sub_oth s(t₁, t₂) hEP; exact absurd rfl hne
              · exact Or.inl (Or.inr (Or.inl (Or.inr (by rw [if_pos hER]; exact Or.inl Sym2.eq_swap))))
              · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
                rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2, if_pos hec]
                exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
            · rw [hb]; rcases hpart_G' s(t₁, t₂) he1_G' with hEP | hER | ⟨c, hc, hec⟩
              · obtain ⟨_, _, _, hne, _, _⟩ := hEP_sub_oth s(t₁, t₂) hEP; exact absurd rfl hne
              · exact Or.inl (Or.inr (Or.inl (Or.inr (by rw [if_pos hER]; exact Or.inr rfl))))
              · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
                rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2, if_pos hec]
                exact Or.inl (Or.inr (Or.inr rfl))
            · rw [hb]; exact Or.inl (Or.inl (Or.inl (by rw [hQ₀_edge]; exact Or.inl Sym2.eq_swap)))
          rcases Sym2.mem_iff.mp hu_in with hu_x | hu_y
          · exact hinc x y heG hu_x.symm
          · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x heG.symm hu_y.symm
        · induction e using Sym2.ind with | _ x y =>
          have hinc : ∀ a b, G.Adj a b → a = v →
              s(a, b) ∈ (Q₀.walk.toSubgraph.edgeSet ∪ EP_all) ∪
                ((E_R \ {s(t₁, t₂), s(w₁, w₂)}) ∪
                  (if s(t₁, t₂) ∈ E_R then {s(t₁, u), s(u, t₂)} else ∅) ∪
                  (if s(w₁, w₂) ∈ E_R then {s(w₁, v), s(v, w₂)} else ∅)) ∪
                ⋃ c ∈ dir_cs, edgeUnion (L_dir c) := by
            intro a b hab ha; subst a
            have hb : b ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v b).mpr hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with hb | hb | hb | hb
            · rw [hb]; exact Or.inl (Or.inl (Or.inl (by rw [hQ₀_edge]; exact Or.inr (Or.inl Sym2.eq_swap))))
            · rw [hb]; rcases hpart_G' s(w₁, w₂) he2_G' with hEP | hER | ⟨c, hc, hec⟩
              · obtain ⟨_, _, _, _, hne, _⟩ := hEP_sub_oth s(w₁, w₂) hEP; exact absurd rfl hne
              · exact Or.inl (Or.inr (Or.inr (by rw [if_pos hER]; exact Or.inl Sym2.eq_swap)))
              · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
                rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2, if_pos hec]
                exact Or.inr (Or.inl Sym2.eq_swap)
            · rw [hb]; rcases hpart_G' s(w₁, w₂) he2_G' with hEP | hER | ⟨c, hc, hec⟩
              · obtain ⟨_, _, _, _, hne, _⟩ := hEP_sub_oth s(w₁, w₂) hEP; exact absurd rfl hne
              · exact Or.inl (Or.inr (Or.inr (by rw [if_pos hER]; exact Or.inr rfl)))
              · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
                rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2, if_pos hec]
                exact Or.inr (Or.inr rfl)
            · rw [hb]; exact Or.inl (Or.inl (Or.inl (by rw [hQ₀_edge]; exact Or.inr (Or.inr rfl))))
          rcases Sym2.mem_iff.mp hv_in with hv_x | hv_y
          · exact hinc x y heG hv_x.symm
          · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x heG.symm hv_y.symm
      · have hne1 : e ≠ s(t₁, t₂) := fun h => hnt (by rw [h] at heG; exact heG)
        have hne2 : e ≠ s(w₁, w₂) := fun h => hnw (by rw [h] at heG; exact heG)
        have heG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := by
          induction e using Sym2.ind with | _ x y =>
          have hx : x ≠ u ∧ x ≠ v := ⟨fun h => huv_in (Or.inl (h ▸ Sym2.mem_mk_left x y)),
            fun h => huv_in (Or.inr (h ▸ Sym2.mem_mk_left x y))⟩
          have hy : y ≠ u ∧ y ≠ v := ⟨fun h => huv_in (Or.inl (h ▸ Sym2.mem_mk_right x y)),
            fun h => huv_in (Or.inr (h ▸ Sym2.mem_mk_right x y))⟩
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), Or.inl heG, by simp [Sym2.map_mk]⟩
        rcases hpart_G' e heG' with hEP | hER | ⟨c, hc, hec⟩
        · exact Or.inl (Or.inl (Or.inr hEP))
        · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨hER, by simp [hne1, hne2]⟩)))
        · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
          rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2]
          exact Or.inl (Or.inl ⟨hec, by simp [hne1, hne2]⟩)
  -- Length bound: `1 + R.length + D_G.length ≤ 1 + ∑ c, |S_of c| / 2 ≤ 1 + (n - 2) / 2 = n / 2`!
  have hlen_bound : L_all.length ≤ Fintype.card V / 2 := by
    have hsum_R : (oth_cs.map (fun c => (rest c).length)).sum ≤
        (oth_cs.map (fun c => Fintype.card (S_of c) / 2)).sum := by
      have hle : ∀ (cs : List G'.ConnectedComponent), (∀ c ∈ cs, ¬ isDirect c) →
          (cs.map (fun c => (rest c).length)).sum ≤ (cs.map (fun c => Fintype.card (S_of c) / 2)).sum := by
        intro cs hcs; induction cs with
        | nil => simp
        | cons c cs' ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hrest_spec c (hcs c (List.mem_cons_self ..))).1
            (ih (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')))
      exact hle oth_cs (fun c hc => (hoth_mem c).mp hc)
    have hsum_D : (dir_cs.map (fun c => (L_dir c).length)).sum ≤
        (dir_cs.map (fun c => Fintype.card (S_of c) / 2)).sum := by
      have hle : ∀ (cs : List G'.ConnectedComponent), (∀ c ∈ cs, isDirect c) →
          (cs.map (fun c => (L_dir c).length)).sum ≤ (cs.map (fun c => Fintype.card (S_of c) / 2)).sum := by
        intro cs hcs; induction cs with
        | nil => simp
        | cons c cs' ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hL_dir_spec c (hcs c (List.mem_cons_self ..))).1
            (ih (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')))
      exact hle dir_cs (fun c hc => (hdir_mem c).mp hc)
    have hsum_split : (oth_cs.map (fun c => Fintype.card (S_of c) / 2)).sum +
        (dir_cs.map (fun c => Fintype.card (S_of c) / 2)).sum =
        (all_cs.map (fun c => Fintype.card (S_of c) / 2)).sum := by
      have hgen : ∀ (cs : List G'.ConnectedComponent) (f : G'.ConnectedComponent → ℕ),
          ((cs.filter (fun c => decide (¬ isDirect c))).map f).sum +
          ((cs.filter (fun c => decide (isDirect c))).map f).sum = (cs.map f).sum := by
        intro cs f; induction cs with
        | nil => simp
        | cons c cs' ih =>
          by_cases hd : isDirect c
          · simp only [List.filter_cons, decide_eq_true hd, decide_eq_false (not_not.mpr hd),
              Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
          · simp only [List.filter_cons, decide_eq_true hd, decide_eq_false hd,
              Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
      exact hgen all_cs (fun c => Fintype.card (S_of c) / 2)
    have hsum_finset : (all_cs.map (fun c => Fintype.card (S_of c) / 2)).sum =
        ∑ c : G'.ConnectedComponent, Fintype.card (S_of c) / 2 := by
      show (Finset.univ.toList.map (fun c => Fintype.card (S_of c) / 2)).sum =
        (Finset.univ.val.map (fun c => Fintype.card (S_of c) / 2)).sum
      rw [← Finset.coe_toList Finset.univ]; rfl
    have hsum_card : (∑ c : G'.ConnectedComponent, Fintype.card (S_of c)) = Fintype.card V - 2 := by
      rw [← hcard']
      exact sum_card_components G'
    have hdiv_le : (∑ c : G'.ConnectedComponent, Fintype.card (S_of c) / 2) ≤ (Fintype.card V - 2) / 2 := by
      rw [← hsum_card]
      exact sum_div_two_le Finset.univ (fun c => Fintype.card (S_of c))
    have hRG_len' : R_G.length = R.length := hRG_len
    have hR_len : R.length = (oth_cs.map (fun c => (rest c).length)).sum := hcomb_R.1
    have hD_len : D_G.length = (dir_cs.map (fun c => (L_dir c).length)).sum := hD.1
    have hlen_eq : L_all.length = 1 + R.length + D_G.length := by
      simp only [L_all, List.length_cons, List.length_append, hRG_len']; omega
    rw [hlen_eq, hR_len, hD_len]
    omega
  exact ⟨L_all, ⟨hL_disj, hL_cov⟩, fun _ => hlen_bound.trans (by omega), fun _ => hlen_bound⟩

/- ### Section 6: Master Bonamy–Perrett (2019) Strong-Induction Skeleton (`Δ ≤ 5`) -/

/-- **Master Strong-Induction Theorem (`bonamy_perrett_2019_strong_of_C5_and_exceptions`):**
Given the 5 finite/C5 contracts (`BaseLeFiveHyp`, `EndAvoidHyp`, `SubdivK5meHyp`, `C3SingleExcHyp`,
`C5StepHyp`), EVERY connected finite simple graph `G` with `Δ(G) ≤ 5` satisfies `StrongBP G`! -/
theorem bonamy_perrett_2019_strong_of_C5_and_exceptions
    (hBase : BaseLeFiveHyp) (hEA : EndAvoidHyp) (hSub : SubdivK5meHyp)
    (hC3Exc : C3SingleExcHyp) (hC5 : C5StepHyp)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) :
    StrongBP G := by
  classical
  -- Step 1: Prove on `SimpleGraph (Fin n)` by strong induction on `n`:
  have hFin : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, H.degree v ≤ 5) → StrongBP H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H _ hHconn hHΔ
      have hIH_arb : ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
          Fintype.card W < Fintype.card (Fin n) → K.Connected → (∀ v : W, K.degree v ≤ 5) → StrongBP K := by
        intro W _ _ K _ hlt hKconn hKΔ
        let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
        let K' : SimpleGraph (Fin (Fintype.card W)) := SimpleGraph.comap e.symm K
        let iso : K ≃g K' := { toEquiv := e, map_rel_iff' := by intro x y; simp [K'] }
        have hK'conn : K'.Connected := by
          obtain ⟨w₀⟩ := hKconn.nonempty
          have hne : Nonempty (Fin (Fintype.card W)) := ⟨e w₀⟩
          refine @SimpleGraph.Connected.mk _ _ ?_ hne
          intro x y
          obtain ⟨p⟩ := hKconn (e.symm x) (e.symm y)
          exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
        have hK'Δ : ∀ v : Fin (Fintype.card W), K'.degree v ≤ 5 := fun v => by
          have hdeg : K'.degree v = K.degree (e.symm v) := by
            rw [← K'.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
            have hmap : (K.neighborFinset (e.symm v)).image e = K'.neighborFinset v := by
              ext y; simp only [Finset.mem_image, mem_neighborFinset]
              constructor
              · rintro ⟨z, hz, rfl⟩; simpa [iso] using iso.map_rel_iff.mpr hz
              · intro hy; refine ⟨e.symm y, ?_, by simp⟩; exact iso.symm.map_rel_iff.mpr hy
            rw [← hmap, Finset.card_image_of_injective _ e.injective]
          rw [hdeg]; exact hKΔ _
        exact strongBP_of_iso iso.symm (ih (Fintype.card W) (by simpa using hlt) K' hK'conn hK'Δ)
      by_cases h5 : n ≤ 5
      · exact hBase n H hHconn hHΔ h5
      · have h6 : 6 ≤ n := by omega
        have h6' : 6 ≤ Fintype.card (Fin n) := by simp; omega
        by_cases hEF : IsEvenForest H
        · exact strongBP_of_evenForest hEF
        · by_cases hC1 : HasC1 H
          · exact strongBP_of_HasC1 hHconn hHΔ hC1 hIH_arb
          · by_cases hC3 : HasC3 H
            · exact strongBP_of_HasC3 hHconn hHΔ h6' hC3 hEA hC3Exc hIH_arb
            · by_cases hC5d2 : HasC5Deg2 H
              · exact hC5 n H hHconn hHΔ h6 hEF hC1 hC3 (Or.inl hC5d2) ih
              · by_cases hC4 : HasC4 H
                · exact strongBP_of_HasC4 hHconn hHΔ h6' hC1 hC3 hC5d2 hC4 hEA hSub hIH_arb
                · have hC5_H : HasC5 H := by
                    rcases bp_lemma_3_2_dichotomy H hHconn hHΔ with h | h | h | h | h | h
                    · exact absurd h hEF
                    · have h3 : Fintype.card (Fin n) = 3 := h.1
                      simp at h3; omega
                    · exact absurd h hC1
                    · exact absurd h hC3
                    · exact absurd h hC4
                    · exact h
                  exact hC5 n H hHconn hHΔ h6 hEF hC1 hC3 (Or.inr ⟨hC4, hC5_H⟩) ih
  -- Step 2: Transport from `Fin (Fintype.card V)` to arbitrary `V` via `Fintype.equivFin V`:
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro x y; simp [G'] }
  have hG'conn : G'.Connected := by
    obtain ⟨v₀⟩ := hconn.nonempty
    have hne : Nonempty (Fin (Fintype.card V)) := ⟨e v₀⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro x y
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hG'Δ : ∀ v : Fin (Fintype.card V), G'.degree v ≤ 5 := fun v => by
    have hdeg : G'.degree v = G.degree (e.symm v) := by
      rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have hmap : (G.neighborFinset (e.symm v)).image e = G'.neighborFinset v := by
        ext y; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [iso] using iso.map_rel_iff.mpr hz
        · intro hy; refine ⟨e.symm y, ?_, by simp⟩; exact iso.symm.map_rel_iff.mpr hy
      rw [← hmap, Finset.card_image_of_injective _ e.injective]
    rw [hdeg]; exact hΔ _
  exact strongBP_of_iso iso.symm (hFin (Fintype.card V) G' hG'conn hG'Δ)

/-- **Master Erdős #583 Corollary for ALL `Δ(G) ≤ 5` (`erdos_583_of_max_deg_le_five_of_C5_and_exceptions`):**
Every connected finite simple graph `G` with `Δ(G) ≤ 5` decomposes into `≤ ⌈n / 2⌉` simple paths
(modulo the 5 finite/C5 contracts discharged by `C2BPExceptionsAndC5`)! -/
theorem erdos_583_of_max_deg_le_five_of_C5_and_exceptions
    (hBase : BaseLeFiveHyp) (hEA : EndAvoidHyp) (hSub : SubdivK5meHyp)
    (hC3Exc : C3SingleExcHyp) (hC5 : C5StepHyp)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 :=
  erdos_583_of_strongBP
    (bonamy_perrett_2019_strong_of_C5_and_exceptions hBase hEA hSub hC3Exc hC5 G hconn hΔ)

/-- Helper: given a path-list `L` with `endCount L z = 2` and a vertex `u` appearing in the support
of at most one path of `L`, there exists a path `P` in `L` ending at `z` whose support avoids `u`. -/
private lemma exists_end_path_avoiding_of_ec_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {z u : V}
    (hec : endCount L z = 2)
    (hatmost : ∀ (i j : Fin L.length), i ≠ j →
      u ∈ (L[i.val]).walk.support → u ∉ (L[j.val]).walk.support) :
    ∃ (P : PathPiece G) (A B : List (PathPiece G)),
      L = A ++ P :: B ∧ (P.fst = z ∨ P.snd = z) ∧ u ∉ P.walk.support := by
  -- Find two distinct indices `i₁ ≠ i₂` where `L[i]` has `z` as an endpoint!
  have hex2 : ∃ (i₁ i₂ : Fin L.length), i₁ ≠ i₂ ∧
      (L[i₁.val].fst = z ∨ L[i₁.val].snd = z) ∧ (L[i₂.val].fst = z ∨ L[i₂.val].snd = z) := by
    have hfilt : (Finset.univ.filter (fun i : Fin L.length =>
        z = L[i.val].fst ∨ z = L[i.val].snd)).card = 2 := by
      have hcnt : ∀ (M : List (PathPiece G)),
          (Finset.univ.filter (fun i : Fin M.length =>
            z = M[i.val].fst ∨ z = M[i.val].snd)).card = endCount M z := by
        intro M
        induction M with
        | nil => simp
        | cons P rest ih =>
          rw [endCount_cons, ← ih]
          let e : Fin (P :: rest).length ≃ Option (Fin rest.length) := {
            toFun := fun i => Fin.cases none some i
            invFun := fun o => o.elim ⟨0, Nat.zero_lt_succ _⟩ Fin.succ
            left_inv := fun i => by refine Fin.cases rfl (fun _ => rfl) i
            right_inv := fun o => by cases o <;> rfl
          }
          have hcard_e := Finset.card_bij (fun i _ => e i)
            (s := Finset.univ.filter (fun i : Fin (P :: rest).length =>
              z = (P :: rest)[i.val].fst ∨ z = (P :: rest)[i.val].snd))
            (t := (if z = P.fst ∨ z = P.snd then {none} else ∅) ∪
              (Finset.univ.filter (fun j : Fin rest.length =>
                z = rest[j.val].fst ∨ z = rest[j.val].snd)).image some)
          have hbij : (Finset.univ.filter (fun i : Fin (P :: rest).length =>
              z = (P :: rest)[i.val].fst ∨ z = (P :: rest)[i.val].snd)).card =
              ((if z = P.fst ∨ z = P.snd then {none} else ∅) ∪
              (Finset.univ.filter (fun j : Fin rest.length =>
                z = rest[j.val].fst ∨ z = rest[j.val].snd)).image some).card := by
            apply hcard_e
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine Fin.cases ?_ ?_ i hi
              · intro h0
                change z = P.fst ∨ z = P.snd at h0
                simp [e, h0]
              · intro j hj; simp only [e, Finset.mem_union, Finset.mem_image,
                  Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inr ⟨j, hj, rfl⟩
            · intro i₁ _ i₂ _ h; exact e.injective h
            · intro o ho
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and] at ho
              rcases ho with h0 | ⟨j, hj, rfl⟩
              · split_ifs at h0 with hp
                · rw [Finset.mem_singleton] at h0; subst h0
                  exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [hp], rfl⟩
                · exact absurd h0 (Finset.notMem_empty _)
              · exact ⟨j.succ, by simp [hj], rfl⟩
          rw [hbij, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Option.some_injective _)]
          · split_ifs <;> simp
          · rw [Finset.disjoint_left]; intro o h1 h2
            simp only [Finset.mem_image] at h2
            rcases h2 with ⟨j, _, rfl⟩
            split_ifs at h1 <;> simp at h1
      rw [hcnt L, hec]
    have h1lt : 1 < (Finset.univ.filter (fun i : Fin L.length =>
        z = L[i.val].fst ∨ z = L[i.val].snd)).card := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp h1lt
    rw [Finset.mem_filter] at hi₁ hi₂
    exact ⟨i₁, i₂, hne, hi₁.2.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm),
      hi₂.2.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
  obtain ⟨i₁, i₂, hne, h1, h2⟩ := hex2
  have hpick : ∃ i : Fin L.length, (L[i.val].fst = z ∨ L[i.val].snd = z) ∧ u ∉ L[i.val].walk.support := by
    by_cases hu1 : u ∈ L[i₁.val].walk.support
    · exact ⟨i₂, h2, hatmost i₁ i₂ hne hu1⟩
    · exact ⟨i₁, h1, hu1⟩
  obtain ⟨i, hi_end, hi_no⟩ := hpick
  refine ⟨L[i.val], L.take i.val, L.drop (i.val + 1), ?_, hi_end, hi_no⟩
  have hsplit := List.take_append_drop i.val L
  have hdrop : L.drop i.val = L[i.val] :: L.drop (i.val + 1) := List.drop_eq_getElem_cons i.isLt
  rw [← hdrop, hsplit]

/-- Extend one path of `L` ending at `z` (whose support avoids `u`) by edge `s(z, u)` (`s(z, u) ∉ edgeUnion L`). -/
private lemma extend_end_path_by_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {z u : V} (hzu : G.Adj z u)
    (hL : PairwiseEdgeDisj L) (hnot : s(z, u) ∉ edgeUnion L)
    (P : PathPiece G) (A B : List (PathPiece G))
    (hL_eq : L = A ++ P :: B) (hPend : P.fst = z ∨ P.snd = z) (hu_no : u ∉ P.walk.support) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(z, u) (edgeUnion L) ∧
      endCount L' u = endCount L u + 1 ∧
      endCount L' z + 1 = endCount L z ∧
      (∀ x : V, x ≠ z → x ≠ u → endCount L' x = endCount L x) ∧
      (∀ (v : V), v ≠ u →
        (∀ i j : Fin L.length, i ≠ j → v ∈ L[i.val].walk.support → v ∉ L[j.val].walk.support) →
        (∀ i j : Fin L'.length, i ≠ j → v ∈ L'[i.val].walk.support → v ∉ L'[j.val].walk.support)) := by
  let P_ori : PathPiece G := if P.fst = z then P else ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩
  have hPo_fst : P_ori.fst = z := by
    by_cases h : P.fst = z
    · simp [P_ori, h]
    · simp only [P_ori, if_neg h]; exact hPend.resolve_left h
  have hPo_supp : ∀ x, x ∈ P_ori.walk.support ↔ x ∈ P.walk.support := by
    intro x; by_cases h : P.fst = z
    · have hEq : P_ori = P := by simp [P_ori, h]
      rw [hEq]
    · have hEq : P_ori = ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩ := by simp [P_ori, h]
      rw [hEq]; simp [Walk.support_reverse]
  have hPo_edge : P_ori.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    by_cases h : P.fst = z
    · have hEq : P_ori = P := by simp [P_ori, h]
      rw [hEq]
    · have hEq : P_ori = ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩ := by simp [P_ori, h]
      rw [hEq]; ext e; simp
  have hu_no' : u ∉ P_ori.walk.support := fun h => hu_no ((hPo_supp u).mp h)
  let w' : G.Walk u P_ori.snd := Walk.cons (hPo_fst.symm ▸ hzu.symm) P_ori.walk
  have hw'_path : w'.IsPath := Walk.IsPath.cons P_ori.isPath hu_no'
  have hw'_ne : u ≠ P_ori.snd := fun h => hu_no' (h ▸ Walk.end_mem_support P_ori.walk)
  let P' : PathPiece G := ⟨u, P_ori.snd, w', hw'_path, hw'_ne⟩
  have hP'_edge : P'.walk.toSubgraph.edgeSet = insert s(z, u) P.walk.toSubgraph.edgeSet := by
    show w'.toSubgraph.edgeSet = _
    ext e
    simp only [w', Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
    rw [← Walk.mem_edges_toSubgraph P_ori.walk, hPo_edge, Walk.mem_edges_toSubgraph, hPo_fst,
      Sym2.eq_swap (a := u) (b := z)]
  let L' : List (PathPiece G) := A ++ P' :: B
  have hlen : L'.length = L.length := by simp [L', hL_eq]
  have hL_pw := hL; rw [PairwiseEdgeDisj, hL_eq, List.pairwise_append] at hL_pw
  have hdisj' : PairwiseEdgeDisj L' := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    refine ⟨hL_pw.1, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, (List.pairwise_cons.mp hL_pw.2.1).2⟩
      rw [hP'_edge, Set.disjoint_insert_left]
      refine ⟨fun h => hnot (Set.mem_iUnion₂.mpr ⟨Q, by rw [hL_eq]; simp [hQ], h⟩),
        (List.pairwise_cons.mp hL_pw.2.1).1 Q hQ⟩
    · intro Q hQ R hR
      rcases List.mem_cons.mp hR with rfl | hB
      · rw [hP'_edge, Set.disjoint_insert_right]
        exact ⟨fun h => hnot (Set.mem_iUnion₂.mpr ⟨Q, by rw [hL_eq]; simp [hQ], h⟩),
          hL_pw.2.2 Q hQ P (List.mem_cons_self ..)⟩
      · exact hL_pw.2.2 Q hQ R (List.mem_cons_of_mem _ hB)
  have hunion' : edgeUnion L' = insert s(z, u) (edgeUnion L) := by
    ext e
    simp only [edgeUnion, L', hL_eq, Set.mem_iUnion, List.mem_append, List.mem_cons, Set.mem_insert_iff]
    constructor
    · rintro ⟨R, hA | rfl | hB, he⟩
      · exact Or.inr ⟨R, Or.inl hA, he⟩
      · rw [hP'_edge, Set.mem_insert_iff] at he
        rcases he with rfl | hP
        · exact Or.inl rfl
        · exact Or.inr ⟨P, Or.inr (Or.inl rfl), hP⟩
      · exact Or.inr ⟨R, Or.inr (Or.inr hB), he⟩
    · rintro (rfl | ⟨R, hA | rfl | hB, he⟩)
      · exact ⟨P', Or.inr (Or.inl rfl), by rw [hP'_edge]; exact Set.mem_insert ..⟩
      · exact ⟨R, Or.inl hA, he⟩
      · exact ⟨P', Or.inr (Or.inl rfl), by rw [hP'_edge]; exact Set.mem_insert_of_mem _ he⟩
      · exact ⟨R, Or.inr (Or.inr hB), he⟩
  have hec_diff : ∀ x : V,
      endCount L' x + (if x = z then 1 else 0) = endCount L x + (if x = u then 1 else 0) := by
    intro x
    have hP_bal : (if x = P_ori.fst then (1 : ℕ) else 0) + (if x = P_ori.snd then 1 else 0) =
        (if x = P.fst then 1 else 0) + (if x = P.snd then 1 else 0) := by
      by_cases h : P.fst = z
      · simp [P_ori, h]
      · simp only [P_ori, if_neg h]; omega
    rw [hPo_fst] at hP_bal
    simp only [L', hL_eq, endCount_append, endCount_cons]
    have h1 : (if x = P'.fst ∨ x = P'.snd then (1 : ℕ) else 0) =
        (if x = P'.fst then 1 else 0) + (if x = P'.snd then 1 else 0) := by
      have := P'.ne_ends
      by_cases ha : x = P'.fst <;> by_cases hb : x = P'.snd
      · exact absurd (ha.symm.trans hb) this
      · simp [ha, this]
      · simp [hb, this.symm]
      · simp [ha, hb]
    have h2 : (if x = P.fst ∨ x = P.snd then (1 : ℕ) else 0) =
        (if x = P.fst then 1 else 0) + (if x = P.snd then 1 else 0) := by
      have := P.ne_ends
      by_cases ha : x = P.fst <;> by_cases hb : x = P.snd
      · exact absurd (ha.symm.trans hb) this
      · simp [ha, this]
      · simp [hb, this.symm]
      · simp [ha, hb]
    rw [h1, h2]
    change endCount A x + ((if x = u then 1 else 0) + (if x = P_ori.snd then 1 else 0) + endCount B x) +
        (if x = z then 1 else 0) =
      endCount A x + ((if x = P.fst then 1 else 0) + (if x = P.snd then 1 else 0) + endCount B x) +
        (if x = u then 1 else 0)
    omega
  refine ⟨L', hlen, hdisj', hunion', ?_, ?_, ?_, ?_⟩
  · have h := hec_diff u; simp [hzu.ne.symm] at h; exact h
  · have h := hec_diff z; simp [hzu.ne] at h; exact h
  · intro x hxz hxu; have h := hec_diff x; simp [hxz, hxu] at h; exact h
  · intro v hvu hat i j hij hvi hvj
    have hmem_back : ∀ (k : Fin L'.length),
        v ∈ L'[k.val].walk.support → v ∈ (L[k.val]'(hlen ▸ k.isLt)).walk.support := by
      intro k hk
      by_cases hlt : k.val < A.length
      · have h1 : L'[k.val] = A[k.val] := by simp [L', List.getElem_append_left hlt]
        have h2 : L[k.val]'(hlen ▸ k.isLt) = A[k.val] := by simp [hL_eq, List.getElem_append_left hlt]
        rw [h2, ← h1]; exact hk
      · by_cases heq : k.val = A.length
        · have h1 : L'[k.val] = P' := by simp [L', heq]
          have h2 : L[k.val]'(hlen ▸ k.isLt) = P := by simp [hL_eq, heq]
          rw [h1] at hk; rw [h2]
          simp only [P', w', Walk.support_cons, List.mem_cons] at hk
          exact (hPo_supp v).mp (hk.resolve_left hvu)
        · have hgt : A.length < k.val := by omega
          have hkB : k.val - A.length - 1 < B.length := by
            have hk_lt : k.val < (A ++ P' :: B).length := k.isLt
            simp only [List.length_append, List.length_cons] at hk_lt
            omega
          have hsub : k.val - A.length = (k.val - A.length - 1) + 1 := by omega
          have h1 : L'[k.val] = B[k.val - A.length - 1]'hkB := by
            have hk1 : k.val < (A ++ P' :: B).length := k.isLt
            change (A ++ P' :: B)[k.val]'hk1 = _
            rw [List.getElem_append_right (Nat.le_of_lt hgt)]
            have hstep : (P' :: B)[k.val - A.length]'(by simp; omega) =
                (P' :: B)[(k.val - A.length - 1) + 1]'(by simp; omega) := by
              congr 1
            exact hstep
          have h2 : L[k.val]'(hlen ▸ k.isLt) = B[k.val - A.length - 1]'hkB := by
            have hk2 : k.val < (A ++ P :: B).length := hL_eq ▸ (hlen ▸ k.isLt)
            have hEq_get : L[k.val]'(hlen ▸ k.isLt) = (A ++ P :: B)[k.val]'hk2 := by congr 1
            rw [hEq_get, List.getElem_append_right (Nat.le_of_lt hgt)]
            have hstep : (P :: B)[k.val - A.length]'(by simp; omega) =
                (P :: B)[(k.val - A.length - 1) + 1]'(by simp; omega) := by
              congr 1
            exact hstep
          rw [h2, ← h1]; exact hk
    exact hat ⟨i.val, hlen ▸ i.isLt⟩ ⟨j.val, hlen ▸ j.isLt⟩
      (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) (hmem_back i hvi) (hmem_back j hvj)

/-- An internal vertex of a simple path has at least 2 distinct incident edges in the path. -/
private lemma two_edges_at_internal {V : Type*} {G : SimpleGraph V}
    {a b u : V} (p : G.Walk a b) (hp : p.IsPath) (hu : u ∈ p.support)
    (hne1 : u ≠ a) (hne2 : u ≠ b) :
    ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧
      s(u, x₁) ∈ p.toSubgraph.edgeSet ∧ s(u, x₂) ∈ p.toSubgraph.edgeSet := by
  induction p with
  | nil => simp at hu; exact absurd hu hne1
  | @cons v₁ v₂ v₃ h12 rest ih =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hrest_p : rest.IsPath := Walk.IsPath.mk' hnd.2
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu_rest
    · exact absurd rfl hne1
    · by_cases hu2 : u = v₂
      · subst hu2
        cases rest with
        | nil => exact absurd rfl hne2
        | @cons _ v₄ _ h24 rest' =>
          refine ⟨v₁, v₄, ?_, ?_, ?_⟩
          · intro heq; subst heq
            exact hnd.1 (by simp [Walk.support_cons])
          · rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
            exact Or.inl Sym2.eq_swap
          · rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_cons]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · obtain ⟨x₁, x₂, hne, he1, he2⟩ := ih hrest_p hu_rest hu2 hne2
        refine ⟨x₁, x₂, hne, ?_, ?_⟩
        · rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]
          exact List.mem_cons_of_mem _ ((Walk.mem_edges_toSubgraph rest).mp he1)
        · rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]
          exact List.mem_cons_of_mem _ ((Walk.mem_edges_toSubgraph rest).mp he2)

set_option maxHeartbeats 400000 in
/-- **Bonus `R2.H1` (`PTree`) Theorem (`hasCleanPair_bp_C4_odd_ends`):**
In ANY Configuration `C4` edge `u - v` with `Odd (G.degree t₃)` and `Odd (G.degree w₃)`,
`HasCleanPair` lifts UNCONDITIONALLY from `bpC4Graph` to `G`! -/
theorem hasCleanPair_bp_C4_odd_ends {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (ht₃_odd : Odd (G.degree t₃)) (hw₃_odd : Odd (G.degree w₃))
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (hcp' : HasCleanPair (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)) :
    HasCleanPair G := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hdu := card_four_distinct hNu_card
  have hdv := card_four_distinct hNv_card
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
  have ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v := ⟨hut₃.ne.symm, hdu.2.2.1.symm⟩
  have hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v := ⟨hdv.2.2.1.symm, hvw₃.ne.symm⟩
  have hdeg_eq := fun x =>
    bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ x
  have ht₃_ev' : Even (G'.degree ⟨t₃, ht₃_ne⟩) := by
    have h : G'.degree ⟨t₃, ht₃_ne⟩ + 1 = G.degree t₃ := by
      simpa [G', htw] using hdeg_eq ⟨t₃, ht₃_ne⟩
    obtain ⟨k, hk⟩ := ht₃_odd; exact ⟨k, by omega⟩
  have hw₃_ev' : Even (G'.degree ⟨w₃, hw₃_ne⟩) := by
    have h : G'.degree ⟨w₃, hw₃_ne⟩ + 1 = G.degree w₃ := by
      simpa [G', htw.symm] using hdeg_eq ⟨w₃, hw₃_ne⟩
    obtain ⟨k, hk⟩ := hw₃_odd; exact ⟨k, by omega⟩
  -- For ANY clean decomposition `L'` of `G'`, build a clean decomposition `L` of `G` whose even
  -- support is contained in `(S' \ {t₃, w₃}) ∪ (if t₃ ∈ S' then {u} else ∅) ∪ (if w₃ ∈ S' then {v} else ∅)`!
  have lift_one : ∀ (L' : List (PathPiece G')), IsCleanDecomp G' L' →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
        (∀ z : V, z ∈ evenSupport G L →
          (z = u ∧ ⟨t₃, ht₃_ne⟩ ∈ evenSupport G' L') ∨
          (z = v ∧ ⟨w₃, hw₃_ne⟩ ∈ evenSupport G' L') ∨
          (∃ hz : z ≠ u ∧ z ≠ v, z ≠ t₃ ∧ z ≠ w₃ ∧ ⟨z, hz⟩ ∈ evenSupport G' L')) := by
    intro L' hclean'
    obtain ⟨L_sub, _, hL_disj, hL_union, hL_end, hL_u0, hL_v0⟩ :=
      double_subdivide_pathList huv.ne hut₁ hut₂ hvw₁ hvw₂ ht₁₂ hw₁₂ he12
        ⟨hut₁.ne.symm, hdu.1.symm⟩ ⟨hut₂.ne.symm, hdu.2.1.symm⟩
        ⟨hdv.1.symm, hvw₁.ne.symm⟩ ⟨hdv.2.1.symm, hvw₂.ne.symm⟩
        G' (fun _ _ => Iff.rfl) hclean'.1
    -- Both `u` and `v` have at most 2 incident edges in `L_sub` (`{t₁u, ut₂}` and `{w₁v, vw₂}`),
    -- AND `endCount L_sub u = 0`, `endCount L_sub v = 0`, so EACH lies in AT MOST ONE path of `L_sub`!
    have hu_atmost : ∀ (i j : Fin L_sub.length), i ≠ j →
        u ∈ L_sub[i.val].walk.support → u ∉ L_sub[j.val].walk.support := by
      intro i j hij hui huj
      -- Any path `P` in `L_sub` containing `u` has `u ≠ P.fst ∧ u ≠ P.snd` (since `endCount u = 0`),
      -- so `P` contains AT LEAST 2 edges incident to `u`, but `L_sub` only has `{s(t₁, u), s(u, t₂)}`!
      have hinc2 : ∀ (k : Fin L_sub.length), u ∈ L_sub[k.val].walk.support →
          s(t₁, u) ∈ L_sub[k.val].walk.toSubgraph.edgeSet ∧
          s(u, t₂) ∈ L_sub[k.val].walk.toSubgraph.edgeSet := by
        intro k huk
        let P := L_sub[k.val]
        have hu_not_end : u ≠ P.fst ∧ u ≠ P.snd := by
          have hmem : P ∈ L_sub := List.getElem_mem k.isLt
          obtain ⟨A, B, hEq⟩ := List.append_of_mem hmem
          rw [hEq, endCount_append, endCount_cons] at hL_u0
          by_contra h
          push Not at h
          have hor : u = P.fst ∨ u = P.snd := by
            by_cases h1 : u = P.fst
            · exact Or.inl h1
            · exact Or.inr (h h1)
          simp [hor] at hL_u0
        obtain ⟨x₁, x₂, hx12, hx1_in, hx2_in⟩ :=
          two_edges_at_internal P.walk P.isPath huk hu_not_end.1 hu_not_end.2
        have hu_edges_only : ∀ w, s(u, w) ∈ P.walk.toSubgraph.edgeSet → w = t₁ ∨ w = t₂ := by
          intro w hw
          have hmem : s(u, w) ∈ edgeUnion L_sub :=
            Set.mem_iUnion₂.mpr ⟨P, List.getElem_mem k.isLt, hw⟩
          rw [hL_union] at hmem
          rcases hmem with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
          · exact absurd (Or.inl (Sym2.mem_mk_left u w)) hnotuv
          · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = t₁ ∧ w = u) ∨ (u = u ∧ w = t₁))
              with ⟨h', _⟩ | ⟨_, h'⟩
            · exact absurd h' hut₁.ne
            · exact Or.inl h'
          · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = u ∧ w = t₂) ∨ (u = t₂ ∧ w = u))
              with ⟨_, h'⟩ | ⟨h', _⟩
            · exact Or.inr h'
            · exact absurd h' hut₂.ne
          · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = w₁ ∧ w = v) ∨ (u = v ∧ w = w₁))
              with ⟨h', _⟩ | ⟨h', _⟩
            · exact absurd h' hdv.1
            · exact absurd h' huv.ne
          · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = v ∧ w = w₂) ∨ (u = w₂ ∧ w = v))
              with ⟨h', _⟩ | ⟨h', _⟩
            · exact absurd h' huv.ne
            · exact absurd h' hdv.2.1
        rcases hu_edges_only x₁ hx1_in with rfl | rfl <;>
          rcases hu_edges_only x₂ hx2_in with rfl | rfl
        · exact absurd rfl hx12
        · exact ⟨Sym2.eq_swap ▸ hx1_in, hx2_in⟩
        · exact ⟨Sym2.eq_swap ▸ hx2_in, hx1_in⟩
        · exact absurd rfl hx12
      have hdisj_ij : Disjoint L_sub[i.val].walk.toSubgraph.edgeSet L_sub[j.val].walk.toSubgraph.edgeSet := by
        have hpw := List.pairwise_iff_getElem.mp hL_disj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hpw i.val j.val i.isLt j.isLt hlt
        · exact (hpw j.val i.val j.isLt i.isLt hgt).symm
      exact Set.disjoint_left.mp hdisj_ij (hinc2 i hui).1 (hinc2 j huj).1
    have hv_atmost : ∀ (i j : Fin L_sub.length), i ≠ j →
        v ∈ L_sub[i.val].walk.support → v ∉ L_sub[j.val].walk.support := by
      intro i j hij hvi hvj
      have hinc2 : ∀ (k : Fin L_sub.length), v ∈ L_sub[k.val].walk.support →
          s(w₁, v) ∈ L_sub[k.val].walk.toSubgraph.edgeSet ∧
          s(v, w₂) ∈ L_sub[k.val].walk.toSubgraph.edgeSet := by
        intro k hvk
        let P := L_sub[k.val]
        have hv_not_end : v ≠ P.fst ∧ v ≠ P.snd := by
          have hmem : P ∈ L_sub := List.getElem_mem k.isLt
          obtain ⟨A, B, hEq⟩ := List.append_of_mem hmem
          rw [hEq, endCount_append, endCount_cons] at hL_v0
          by_contra h; push Not at h
          have hor : v = P.fst ∨ v = P.snd := by
            by_cases h1 : v = P.fst
            · exact Or.inl h1
            · exact Or.inr (h h1)
          simp [hor] at hL_v0
        obtain ⟨x₁, x₂, hx12, hx1_in, hx2_in⟩ :=
          two_edges_at_internal P.walk P.isPath hvk hv_not_end.1 hv_not_end.2
        have hv_edges_only : ∀ w, s(v, w) ∈ P.walk.toSubgraph.edgeSet → w = w₁ ∨ w = w₂ := by
          intro w hw
          have hmem : s(v, w) ∈ edgeUnion L_sub :=
            Set.mem_iUnion₂.mpr ⟨P, List.getElem_mem k.isLt, hw⟩
          rw [hL_union] at hmem
          rcases hmem with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
          · exact absurd (Or.inr (Sym2.mem_mk_left v w)) hnotuv
          · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (v = t₁ ∧ w = u) ∨ (v = u ∧ w = t₁))
              with ⟨h', _⟩ | ⟨h', _⟩
            · exact absurd h' hdu.1
            · exact absurd h' huv.ne.symm
          · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (v = u ∧ w = t₂) ∨ (v = t₂ ∧ w = u))
              with ⟨h', _⟩ | ⟨h', _⟩
            · exact absurd h' huv.ne.symm
            · exact absurd h' hdu.2.1
          · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (v = w₁ ∧ w = v) ∨ (v = v ∧ w = w₁))
              with ⟨h', _⟩ | ⟨_, h'⟩
            · exact absurd h' hvw₁.ne
            · exact Or.inl h'
          · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (v = v ∧ w = w₂) ∨ (v = w₂ ∧ w = v))
              with ⟨_, h'⟩ | ⟨h', _⟩
            · exact Or.inr h'
            · exact absurd h' hvw₂.ne
        rcases hv_edges_only x₁ hx1_in with rfl | rfl <;>
          rcases hv_edges_only x₂ hx2_in with rfl | rfl
        · exact absurd rfl hx12
        · exact ⟨Sym2.eq_swap ▸ hx1_in, hx2_in⟩
        · exact ⟨Sym2.eq_swap ▸ hx2_in, hx1_in⟩
        · exact absurd rfl hx12
      have hdisj_ij : Disjoint L_sub[i.val].walk.toSubgraph.edgeSet L_sub[j.val].walk.toSubgraph.edgeSet := by
        have hpw := List.pairwise_iff_getElem.mp hL_disj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hpw i.val j.val i.isLt j.isLt hlt
        · exact (hpw j.val i.val j.isLt i.isLt hgt).symm
      exact Set.disjoint_left.mp hdisj_ij (hinc2 i hvi).1 (hinc2 j hvj).1
    -- Helper: `{s(t₃, u), s(u, v), s(v, w₃)}` are all disjoint from `edgeUnion L_sub`!
    have hnot_3 : s(t₃, u) ∉ edgeUnion L_sub ∧ s(u, v) ∉ edgeUnion L_sub ∧ s(v, w₃) ∉ edgeUnion L_sub := by
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [hL_union] at h
        rcases h with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
        · exact hnotuv (Or.inl (Sym2.mem_mk_right t₃ u))
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (t₃ = t₁ ∧ u = u) ∨ (t₃ = u ∧ u = t₁)) with ⟨h', _⟩ | ⟨h', _⟩
          · exact hdu.2.2.2.2.1 h'.symm
          · exact hut₃.ne.symm h'
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (t₃ = u ∧ u = t₂) ∨ (t₃ = t₂ ∧ u = u)) with ⟨h', _⟩ | ⟨h', _⟩
          · exact hut₃.ne.symm h'
          · exact hdu.2.2.2.2.2 h'.symm
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (t₃ = w₁ ∧ u = v) ∨ (t₃ = v ∧ u = w₁)) with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact huv.ne h'
          · exact hdv.1 h'
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (t₃ = v ∧ u = w₂) ∨ (t₃ = w₂ ∧ u = v)) with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact hdv.2.1 h'
          · exact huv.ne h'
      · intro h; rw [hL_union] at h
        rcases h with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
        · exact hnotuv (Or.inl (Sym2.mem_mk_left u v))
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = t₁ ∧ v = u) ∨ (u = u ∧ v = t₁)) with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hut₁.ne h'
          · exact hdu.1 h'
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = u ∧ v = t₂) ∨ (u = t₂ ∧ v = u)) with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hdu.2.1 h'
          · exact hut₂.ne h'
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = w₁ ∧ v = v) ∨ (u = v ∧ v = w₁)) with ⟨h', _⟩ | ⟨h', _⟩
          · exact hdv.1 h'
          · exact huv.ne h'
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = v ∧ v = w₂) ∨ (u = w₂ ∧ v = v)) with ⟨h', _⟩ | ⟨h', _⟩
          · exact huv.ne h'
          · exact hdv.2.1 h'
      · intro h; rw [hL_union] at h
        rcases h with ⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h)
        · exact hnotuv (Or.inr (Sym2.mem_mk_left v w₃))
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (v = t₁ ∧ w₃ = u) ∨ (v = u ∧ w₃ = t₁)) with ⟨h', _⟩ | ⟨h', _⟩
          · exact hdu.1 h'
          · exact huv.ne.symm h'
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (v = u ∧ w₃ = t₂) ∨ (v = t₂ ∧ w₃ = u)) with ⟨h', _⟩ | ⟨h', _⟩
          · exact huv.ne.symm h'
          · exact hdu.2.1 h'
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (v = w₁ ∧ w₃ = v) ∨ (v = v ∧ w₃ = w₁)) with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hvw₁.ne h'
          · exact hdv.2.2.2.2.1 h'.symm
        · rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (v = v ∧ w₃ = w₂) ∨ (v = w₂ ∧ w₃ = v)) with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hdv.2.2.2.2.2 h'.symm
          · exact hvw₂.ne h'
    -- Step A (t₃-side): if `endCount L' t₃ = 2`, absorb `s(t₃, u)` into one path avoiding `u`!
    have hstepA : ∃ L₁ : List (PathPiece G),
        PairwiseEdgeDisj L₁ ∧
        edgeUnion L₁ = (if endCount L' ⟨t₃, ht₃_ne⟩ = 2 then insert s(t₃, u) (edgeUnion L_sub) else edgeUnion L_sub) ∧
        endCount L₁ u = (if endCount L' ⟨t₃, ht₃_ne⟩ = 2 then 1 else 0) ∧
        endCount L₁ v = 0 ∧
        endCount L₁ t₃ = (if endCount L' ⟨t₃, ht₃_ne⟩ = 2 then 1 else 0) ∧
        (∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ t₃ → endCount L₁ z.1 = endCount L' z) ∧
        (∀ i j : Fin L₁.length, i ≠ j → v ∈ L₁[i.val].walk.support → v ∉ L₁[j.val].walk.support) := by
      rcases hclean'.2.2 ⟨t₃, ht₃_ne⟩ ht₃_ev' with h0 | h2
      · refine ⟨L_sub, hL_disj, by simp [h0], by simp [h0, hL_u0], hL_v0,
          by simp [h0, hL_end ⟨t₃, ht₃_ne⟩], fun z _ => hL_end z, hv_atmost⟩
      · have hec_t3 : endCount L_sub t₃ = 2 := by rw [hL_end ⟨t₃, ht₃_ne⟩, h2]
        obtain ⟨P, A, B, hEq, hPend, hu_no⟩ := exists_end_path_avoiding_of_ec_two hec_t3 hu_atmost
        obtain ⟨L₁, _, h1_disj, h1_union, h1_u, h1_t3, h1_rest, h1_v_at⟩ :=
          extend_end_path_by_edge hut₃.symm hL_disj hnot_3.1 P A B hEq hPend hu_no
        refine ⟨L₁, h1_disj, by simp [h2, h1_union], by simp [h2, h1_u, hL_u0],
          by rw [h1_rest v ht₃_ne.2.symm huv.ne.symm, hL_v0],
          by simp [h2]; omega,
          fun z hz => by rw [h1_rest z.1 hz z.2.1, hL_end z],
          h1_v_at v huv.ne.symm hv_atmost⟩
    obtain ⟨L₁, h1_disj, h1_union, h1_u, h1_v, h1_t3, h1_rest, h1_v_at⟩ := hstepA
    -- Step B (w₃-side): if `endCount L' w₃ = 2`, absorb `s(w₃, v)` into one path avoiding `v`!
    have hnot_vw3_L1 : s(w₃, v) ∉ edgeUnion L₁ := by
      rw [h1_union]; split_ifs
      · simp only [Set.mem_insert_iff, not_or]
        refine ⟨fun h => ?_, Sym2.eq_swap ▸ hnot_3.2.2⟩
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (w₃ = t₃ ∧ v = u) ∨ (w₃ = u ∧ v = t₃)) with ⟨_, h'⟩ | ⟨h', _⟩
        · exact huv.ne.symm h'
        · exact hw₃_ne.1 h'
      · exact Sym2.eq_swap ▸ hnot_3.2.2
    have hstepB : ∃ L₂ : List (PathPiece G),
        PairwiseEdgeDisj L₂ ∧
        edgeUnion L₂ =
          (if endCount L' ⟨w₃, hw₃_ne⟩ = 2 then insert s(v, w₃) (edgeUnion L₁) else edgeUnion L₁) ∧
        endCount L₂ u = (if endCount L' ⟨t₃, ht₃_ne⟩ = 2 then 1 else 0) ∧
        endCount L₂ v = (if endCount L' ⟨w₃, hw₃_ne⟩ = 2 then 1 else 0) ∧
        endCount L₂ t₃ = (if endCount L' ⟨t₃, ht₃_ne⟩ = 2 then 1 else 0) ∧
        endCount L₂ w₃ = (if endCount L' ⟨w₃, hw₃_ne⟩ = 2 then 1 else 0) ∧
        (∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ t₃ → z.1 ≠ w₃ → endCount L₂ z.1 = endCount L' z) := by
      rcases hclean'.2.2 ⟨w₃, hw₃_ne⟩ hw₃_ev' with h0 | h2
      · refine ⟨L₁, h1_disj, by simp [h0], h1_u, by simp [h0, h1_v], h1_t3,
          by simp [h0, h1_rest ⟨w₃, hw₃_ne⟩ htw.symm], fun z hz1 _ => h1_rest z hz1⟩
      · have hec_w3 : endCount L₁ w₃ = 2 := by rw [h1_rest ⟨w₃, hw₃_ne⟩ htw.symm, h2]
        obtain ⟨P, A, B, hEq, hPend, hv_no⟩ := exists_end_path_avoiding_of_ec_two hec_w3 h1_v_at
        obtain ⟨L₂, _, h2_disj, h2_union, h2_v, h2_w3, h2_rest, _⟩ :=
          extend_end_path_by_edge hvw₃.symm h1_disj hnot_vw3_L1 P A B hEq hPend hv_no
        refine ⟨L₂, h2_disj, by simp [h2, h2_union, Sym2.eq_swap (a := w₃) (b := v)],
          by rw [h2_rest u hw₃_ne.1.symm huv.ne, h1_u],
          by simp [h2, h2_v, h1_v],
          by rw [h2_rest t₃ htw ht₃_ne.2, h1_t3],
          by simp [h2]; omega,
          fun z hz1 hz2 => by rw [h2_rest z.1 hz2 z.2.2, h1_rest z hz1]⟩
    obtain ⟨L₂, h2_disj, h2_union, h2_u, h2_v, h2_t3, h2_w3, h2_rest⟩ := hstepB
    -- Step C: Build the trimmed central path `Q` covering `{s(u, v)}` plus whichever of
    -- `{s(t₃, u), s(v, w₃)}` were NOT absorbed in Steps A/B!
    have hQ_ex : ∃ Q : PathPiece G,
        Q.fst = (if endCount L' ⟨t₃, ht₃_ne⟩ = 2 then u else t₃) ∧
        Q.snd = (if endCount L' ⟨w₃, hw₃_ne⟩ = 2 then v else w₃) ∧
        Q.walk.toSubgraph.edgeSet =
          {s(u, v)} ∪
            (if endCount L' ⟨t₃, ht₃_ne⟩ = 2 then ∅ else {s(t₃, u)}) ∪
            (if endCount L' ⟨w₃, hw₃_ne⟩ = 2 then ∅ else {s(v, w₃)}) := by
      by_cases ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 <;> by_cases hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2
      · let w : G.Walk u v := Walk.cons huv Walk.nil
        refine ⟨⟨u, v, w, Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]), huv.ne⟩,
          by simp [ht], by simp [hw], ?_⟩
        ext e; simp [w, ht, hw]
      · let w : G.Walk u w₃ := Walk.cons huv (Walk.cons hvw₃ Walk.nil)
        have hp : w.IsPath := Walk.IsPath.mk' (by simp [w, Walk.support_cons, huv.ne, hw₃_ne.1.symm, hvw₃.ne])
        refine ⟨⟨u, w₃, w, hp, hw₃_ne.1.symm⟩, by simp [ht], by simp [hw], ?_⟩
        ext e; simp only [w, ht, hw, ↓reduceIte, Walk.mem_edges_toSubgraph, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_empty_iff_false]
      · let w : G.Walk t₃ v := Walk.cons hut₃.symm (Walk.cons huv Walk.nil)
        have hp : w.IsPath := Walk.IsPath.mk' (by simp [w, Walk.support_cons, hut₃.ne.symm, ht₃_ne.2, huv.ne])
        refine ⟨⟨t₃, v, w, hp, ht₃_ne.2⟩, by simp [ht], by simp [hw], ?_⟩
        ext e; simp only [w, ht, hw, ↓reduceIte, Walk.mem_edges_toSubgraph, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_empty_iff_false]
        exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
      · let w : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
        have hp : w.IsPath := Walk.IsPath.mk' (by
          simp [w, Walk.support_cons, hut₃.ne.symm, ht₃_ne.2, htw, huv.ne, hw₃_ne.1.symm, hvw₃.ne])
        refine ⟨⟨t₃, w₃, w, hp, htw⟩, by simp [ht], by simp [hw], ?_⟩
        ext e; simp only [w, ht, hw, ↓reduceIte, Walk.mem_edges_toSubgraph, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
          Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl
        · rintro ((rfl | rfl) | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
    obtain ⟨Q, hQ_fst, hQ_snd, hQ_edge⟩ := hQ_ex
    have hdisj_QL2 : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L₂) := by
      rw [hQ_edge, h2_union, h1_union, Set.disjoint_left]
      intro e heQ heL
      have hne_uv_t3 : s(u, v) ≠ s(t₃, u) := fun h => by
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = t₃ ∧ v = u) ∨ (u = u ∧ v = t₃)) with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact huv.ne.symm h'
        · exact ht₃_ne.2.symm h'
      have hne_uv_w3 : s(u, v) ≠ s(v, w₃) := fun h => by
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (u = v ∧ v = w₃) ∨ (u = w₃ ∧ v = v)) with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv.ne h'
        · exact hw₃_ne.1.symm h'
      have hne_t3_w3 : s(t₃, u) ≠ s(v, w₃) := fun h => by
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using h : (t₃ = v ∧ u = w₃) ∨ (t₃ = w₃ ∧ u = v)) with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact hw₃_ne.1.symm h'
        · exact huv.ne h'
      by_cases ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 <;> by_cases hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2 <;>
        simp only [ht, hw, ↓reduceIte, Set.union_empty, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff] at heQ heL
      · subst heQ
        rcases heL with h | h | h
        · exact hne_uv_w3 h
        · exact hne_uv_t3 h
        · exact hnot_3.2.1 h
      · rcases heQ with rfl | rfl
        · rcases heL with h | h
          · exact hne_uv_t3 h
          · exact hnot_3.2.1 h
        · rcases heL with h | h
          · exact hne_t3_w3 h.symm
          · exact hnot_3.2.2 h
      · rcases heQ with rfl | rfl
        · rcases heL with h | h
          · exact hne_uv_w3 h
          · exact hnot_3.2.1 h
        · rcases heL with h | h
          · exact hne_t3_w3 h
          · exact hnot_3.1 h
      · rcases heQ with (rfl | rfl) | rfl
        · exact hnot_3.2.1 heL
        · exact hnot_3.1 heL
        · exact hnot_3.2.2 heL
    have hQL_disj : PairwiseEdgeDisj (Q :: L₂) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      exact ⟨fun P hP => Set.disjoint_of_subset_right
        (Set.subset_biUnion_of_mem (u := fun P : PathPiece G => P.walk.toSubgraph.edgeSet) hP)
        hdisj_QL2, h2_disj⟩
    have hQL_union : edgeUnion (Q :: L₂) = G.edgeSet := by
      have hcons : edgeUnion (Q :: L₂) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L₂ := by
        ext e; simp [edgeUnion]
      rw [hcons, hQ_edge, h2_union, h1_union]
      have hcov_base : {s(t₃, u), s(u, v), s(v, w₃)} ∪ edgeUnion L_sub = G.edgeSet := by
        obtain ⟨Q₀, L₀, hQL₀, _, _, _, hQ₀e, _, _, _⟩ :=
          bp_C4_deg4_edge_nonadj_lift huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hclean'.1
        -- Directly verify `{s(t₃, u), s(u, v), s(v, w₃)} ∪ edgeUnion L_sub = G.edgeSet`!
        rw [hL_union]; ext e; constructor
        · rintro ((rfl | rfl | rfl) | ⟨⟨heG, _⟩, _⟩ | (rfl | rfl | rfl | rfl))
          · exact hut₃.symm
          · exact huv
          · exact hvw₃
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
          · right; left; refine ⟨⟨heG, huv_in⟩, ?_⟩
            rintro (rfl | rfl)
            · exact hnt heG
            · exact hnw heG
      rw [← hcov_base]
      by_cases ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 <;> by_cases hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2
      · ext e; simp only [ht, hw, ↓reduceIte, Set.union_empty, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro (rfl | (rfl | rfl | he))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr he
        · rintro ((rfl | rfl | rfl) | he)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr he))
      · ext e; simp only [ht, hw, ↓reduceIte, Set.union_empty, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl) | (rfl | he))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr he
        · rintro ((rfl | rfl | rfl) | he)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr he)
      · ext e; simp only [ht, hw, ↓reduceIte, Set.union_empty, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl) | (rfl | he))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr he
        · rintro ((rfl | rfl | rfl) | he)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr he)
      · ext e; simp only [ht, hw, ↓reduceIte, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro (((rfl | rfl) | rfl) | he)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr he
        · rintro ((rfl | rfl | rfl) | he)
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr he
    -- Exact `endCount` of `Q :: L₂`:
    have hec_u : endCount (Q :: L₂) u = if endCount L' ⟨t₃, ht₃_ne⟩ = 2 then 2 else 0 := by
      rw [endCount_cons, hQ_fst, hQ_snd, h2_u]
      by_cases ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 <;> by_cases hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2 <;>
        simp [ht, hw, huv.ne, ht₃_ne.1.symm, hw₃_ne.1.symm]
    have hec_v : endCount (Q :: L₂) v = if endCount L' ⟨w₃, hw₃_ne⟩ = 2 then 2 else 0 := by
      rw [endCount_cons, hQ_fst, hQ_snd, h2_v]
      by_cases ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 <;> by_cases hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2 <;>
        simp [ht, hw, huv.ne.symm, ht₃_ne.2.symm, hw₃_ne.2.symm]
    have hec_t3 : endCount (Q :: L₂) t₃ = 1 := by
      rw [endCount_cons, hQ_fst, hQ_snd, h2_t3]
      by_cases ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 <;> by_cases hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2 <;>
        simp [ht, hw, ht₃_ne.1, ht₃_ne.2, htw]
    have hec_w3 : endCount (Q :: L₂) w₃ = 1 := by
      rw [endCount_cons, hQ_fst, hQ_snd, h2_w3]
      by_cases ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 <;> by_cases hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2 <;>
        simp [ht, hw, hw₃_ne.1, hw₃_ne.2, htw.symm]
    have hec_other : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ t₃ → z.1 ≠ w₃ →
        endCount (Q :: L₂) z.1 = endCount L' z := by
      intro z hz1 hz2
      rw [endCount_cons, hQ_fst, hQ_snd, h2_rest z hz1 hz2]
      by_cases ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 <;> by_cases hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2 <;>
        simp [ht, hw, z.2.1, z.2.2, hz1, hz2]
    have hclean : IsCleanDecomp G (Q :: L₂) := by
      refine ⟨⟨hQL_disj, hQL_union⟩, ?_, ?_⟩
      · intro z hz_odd
        by_cases hzu : z = u
        · subst hzu; exact absurd (by rw [hdeg_u]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hz_odd)
        · by_cases hzv : z = v
          · subst hzv; exact absurd (by rw [hdeg_v]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hz_odd)
          · by_cases hz1 : z = t₃
            · subst hz1; exact hec_t3
            · by_cases hz2 : z = w₃
              · subst hz2; exact hec_w3
              · rw [hec_other ⟨z, hzu, hzv⟩ hz1 hz2]
                have hd := hdeg_eq ⟨z, hzu, hzv⟩; simp [hz1, hz2] at hd
                exact hclean'.2.1 ⟨z, hzu, hzv⟩ (hd.symm ▸ hz_odd)
      · intro z hz_ev
        by_cases hzu : z = u
        · subst hzu; rw [hec_u]; split_ifs <;> simp
        · by_cases hzv : z = v
          · subst hzv; rw [hec_v]; split_ifs <;> simp
          · by_cases hz1 : z = t₃
            · subst hz1; exact absurd hz_ev (Nat.not_even_iff_odd.mpr ht₃_odd)
            · by_cases hz2 : z = w₃
              · subst hz2; exact absurd hz_ev (Nat.not_even_iff_odd.mpr hw₃_odd)
              · rw [hec_other ⟨z, hzu, hzv⟩ hz1 hz2]
                have hd := hdeg_eq ⟨z, hzu, hzv⟩; simp [hz1, hz2] at hd
                exact hclean'.2.2 ⟨z, hzu, hzv⟩ (hd.symm ▸ hz_ev)
    refine ⟨Q :: L₂, hclean, ?_⟩
    intro z hz_es
    rw [mem_evenSupport] at hz_es
    by_cases hzu : z = u
    · subst hzu; left
      rw [hec_u] at hz_es
      have ht : endCount L' ⟨t₃, ht₃_ne⟩ = 2 := by
        by_contra h; simp [h] at hz_es
      exact ⟨rfl, mem_evenSupport.mpr ⟨ht₃_ev', ht⟩⟩
    · by_cases hzv : z = v
      · subst hzv; right; left
        rw [hec_v] at hz_es
        have hw : endCount L' ⟨w₃, hw₃_ne⟩ = 2 := by
          by_contra h; simp [h] at hz_es
        exact ⟨rfl, mem_evenSupport.mpr ⟨hw₃_ev', hw⟩⟩
      · right; right
        have hz1 : z ≠ t₃ := fun h => Nat.not_even_iff_odd.mpr ht₃_odd (h ▸ hz_es.1)
        have hz2 : z ≠ w₃ := fun h => Nat.not_even_iff_odd.mpr hw₃_odd (h ▸ hz_es.1)
        refine ⟨⟨hzu, hzv⟩, hz1, hz2, mem_evenSupport.mpr ⟨?_, ?_⟩⟩
        · have hd := hdeg_eq ⟨z, hzu, hzv⟩; simp [hz1, hz2] at hd; exact hd.symm ▸ hz_es.1
        · rw [← hec_other ⟨z, hzu, hzv⟩ hz1 hz2]; exact hz_es.2
  obtain ⟨L₁', L₂', h1', h2', hdisj'⟩ := hcp'
  obtain ⟨L₁, h1, hsub1⟩ := lift_one L₁' h1'
  obtain ⟨L₂, h2, hsub2⟩ := lift_one L₂' h2'
  refine ⟨L₁, L₂, h1, h2, Finset.disjoint_left.mpr ?_⟩
  intro z hz1 hz2
  rcases hsub1 z hz1 with ⟨hzu, ht1⟩ | ⟨hzv, hw1⟩ | ⟨hz, hz1', hz2', hs1⟩
  · subst hzu
    rcases hsub2 z hz2 with ⟨_, ht2⟩ | ⟨huv', _⟩ | ⟨hu', _, _, _⟩
    · exact Finset.disjoint_left.mp hdisj' ht1 ht2
    · exact huv.ne huv'
    · exact hu'.1 rfl
  · subst hzv
    rcases hsub2 z hz2 with ⟨hvu', _⟩ | ⟨_, hw2⟩ | ⟨hv', _, _, _⟩
    · exact huv.ne.symm hvu'
    · exact Finset.disjoint_left.mp hdisj' hw1 hw2
    · exact hv'.2 rfl
  · rcases hsub2 z hz2 with ⟨hzu, _⟩ | ⟨hzv, _⟩ | ⟨_, _, _, hs2⟩
    · exact hz.1 hzu
    · exact hz.2 hzv
    · exact Finset.disjoint_left.mp hdisj' hs1 hs2

end Erdos583.C3BPComponentAssembly
