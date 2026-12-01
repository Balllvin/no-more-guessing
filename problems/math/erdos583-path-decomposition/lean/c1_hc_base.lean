import C5TriFreeCactusPTree
import C3BPReductions

/-!
# Erdős Problem 583 — `HalfCleanExc` Foundation, Exception Decompositions, `n ≤ 5` Base, Path Surgery & Disconnected Assembly (`C1HCBase`)

Provides the zero-sorry foundation shared by `C1HCC3`, `C1HCC5Deg2`, and `C1HCC5444` (and reusable
by `C5HalfCleanCore` / the final `R2.H1` assembly):
1. **Core Definitions:** `IsK5`, `IsK5MinusE`, `IsExcGraph`, `HalfCleanAt`, `HalfCleanExc`, `NoRule2`.
2. **General Path-Surgery Primitives:**
   - `append_path_disj`: append two vertex-disjoint (except at junction) simple walks into a simple walk.
   - `split_piece_at_vertex`: split a `PathPiece` at an internal vertex `v` into 2 pieces `A, B`.
   - `split_piece_at_edge`: split a `PathPiece` at an edge `s(x, y)` into vertex-disjoint walks `wA : pA ⇝ x`, `wB : y ⇝ pB`.
   - `extend_piece_by_walk`: extend a `PathPiece` at endpoint `a` by a simple walk `W : a ⇝ b` avoiding `P.support \ {a}`.
   - `replace_edge_by_walk`: replace an edge `s(x, y)` in a `PathPiece` by a simple walk `W : x ⇝ y` whose internal vertices avoid `P.support`.
3. **Explicit Exception-Graph Decompositions & Rotations:**
   - `K3_clean_decomp` (`evenSupport = {a, b}`, `[a-b]` avoids `w`), `K3_ec2_decomp` (`ec(x') = 2`, `evenSupport \ {x'} = {a₁}`)
   - `K5_clean_decomp` (`evenSupport = {s₀, s₁, s₂}`, `[s₀-s₂-s₁]` avoids `{z₀, z₁}`)
   - `K5MinusE_clean_decomp1` (Family 1: `[o_a-e₁-e₂]` avoids `{o_b, e₃}`, `evenSupport = {e₁, e₂}`)
   - `K5MinusE_clean_decomp2` (Family 2: `[e₁-e₃-e₂]` avoids `{o_a, o_b}`, `evenSupport = {e₁, e₂}`)
   - `K5MinusE_ec3_decomp` (`ec(o₁) = 3, ec(o₂) = 1, evenSupport = {e₁}`)
   - `halfCleanExc_of_isExcGraph`
4. **All Connected `n ≤ 5` Graphs:**
   - `halfCleanExc_of_card_le_five` (via `IsEvenForest`, `IsExcGraph`, `C₄`, and the 5 explicit `n = 5` classes — all satisfying `HasCleanPair`!).
5. **Disconnected Component Assembly (`halfCleanExc_disconn`):**
   - Component-wise assembly with custom clean decompositions on `exc_full` components and exact defect accounting `2 * |B₀ ∩ S(L)| ≤ |B₀| + |exc_full|`.
-/

set_option linter.style.moduleDocstring false
set_option linter.style.longLine false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C6AllOdd Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions

namespace Erdos583.C1HCBase

/-! ## 1. Core Definitions (`IsExcGraph`, `HalfCleanAt`, `HalfCleanExc`, `NoRule2`) -/

/-- `G` is the complete graph `K₅`. -/
def IsK5 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 5 ∧ ∀ u v : V, u ≠ v → G.Adj u v

/-- `G` is `K₅ - e` (5 vertices, missing precisely one edge `s(o₁, o₂)`). -/
def IsK5MinusE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  Fintype.card V = 5 ∧
  ∃ o₁ o₂ : V, o₁ ≠ o₂ ∧ ¬G.Adj o₁ o₂ ∧
    ∀ u v : V, u ≠ v → s(u, v) ≠ s(o₁, o₂) → G.Adj u v

/-- The three Bonamy–Perrett / HalfClean exception graphs `{K₃, K₅, K₅ - e}`. -/
def IsExcGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  IsK3 G ∨ IsK5 G ∨ IsK5MinusE G

/-- `HalfCleanAt G B₀`: there exists a clean decomposition of `G` hitting at most half of `B₀`. -/
def HalfCleanAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B₀ : Finset V) : Prop :=
  ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
    2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- `HalfCleanExc G` for a connected graph `G`:
- Whenever `¬ (IsExcGraph G ∧ ∀ v, Even (G.degree v) → v ∈ B₀)`, `HalfCleanAt G B₀` holds;
- Always (even on `exc_full`), `∃ L, IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card + 1`. -/
def HalfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ B₀ : Finset V, (∀ v ∈ B₀, Even (G.degree v)) →
    (¬ (IsExcGraph G ∧ ∀ v : V, Even (G.degree v) → v ∈ B₀) → HalfCleanAt G B₀) ∧
    (∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card + 1)

/-- `NoRule2 G B₀`: no degree-4 vertex `v ∉ B₀` has `≥ 2` even-degree neighbors in `G`. -/
def NoRule2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B₀ : Finset V) : Prop :=
  ∀ v : V, G.degree v = 4 → v ∉ B₀ →
    ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card < 2

/-- Any graph satisfying `HalfClean G` satisfies `HalfCleanExc G`. -/
theorem halfClean_implies_halfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : HalfClean G) : HalfCleanExc G := by
  intro B₀ hB₀
  obtain ⟨L, hcl, hbd⟩ := h B₀ hB₀
  exact ⟨fun _ => ⟨L, hcl, hbd⟩, ⟨L, hcl, by omega⟩⟩

/-- Any graph satisfying `HasCleanPair G` satisfies `HalfCleanExc G`. -/
theorem hasCleanPair_implies_halfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : HasCleanPair G) : HalfCleanExc G :=
  halfClean_implies_halfCleanExc (hasCleanPair_implies_halfClean h)

/-- Under `NoRule2 G B₀`, any degree-4 vertex with two distinct even neighbors belongs to `B₀`. -/
lemma mem_B0_of_noRule2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B₀ : Finset V}
    (hNR2 : NoRule2 G B₀) {v w₁ w₂ : V}
    (hdv : G.degree v = 4) (hw₁ : G.Adj v w₁) (hw₂ : G.Adj v w₂) (hne : w₁ ≠ w₂)
    (he₁ : Even (G.degree w₁)) (he₂ : Even (G.degree w₂)) : v ∈ B₀ := by
  by_contra hnot
  have hlt := hNR2 v hdv hnot
  have hsub : ({w₁, w₂} : Finset V) ⊆ (G.neighborFinset v).filter (fun w => Even (G.degree w)) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_filter, mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact ⟨hw₁, he₁⟩
    · exact ⟨hw₂, he₂⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hle
  omega

/-- Transport `HalfCleanAt` across a graph isomorphism. -/
lemma halfCleanAt_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {B₀ : Finset W}
    (h : HalfCleanAt G (B₀.map e.symm.toEquiv.toEmbedding)) :
    HalfCleanAt H B₀ := by
  obtain ⟨L, hcl, hbd⟩ := h
  let L' := L.map (PathPiece.map e.toHom e.injective)
  have hdeg : ∀ v : V, H.degree (e v) = G.degree v := by
    intro v
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_).symm
    · intro y hy; exact (mem_neighborFinset H (e v) (e y)).mpr (e.map_rel_iff.mpr ((mem_neighborFinset G v y).mp hy))
    · intro z hz
      refine ⟨e.symm z, (mem_neighborFinset G v (e.symm z)).mpr ?_, by simp⟩
      have h1 := (mem_neighborFinset H (e v) z).mp hz
      have h2 := e.symm.map_rel_iff.mpr h1
      simpa using h2
  have hdeg_symm : ∀ w : W, G.degree (e.symm w) = H.degree w := fun w => by
    have h1 := hdeg (e.symm w); rw [e.apply_symm_apply] at h1; exact h1.symm
  have hend : ∀ w : W, endCount L' w = endCount L (e.symm w) := fun w => by
    have h1 := endCount_map_apply e.toHom e.injective L (e.symm w)
    simpa [L'] using h1
  have hDecomp : IsPathListDecomp H L' := by
    refine ⟨hcl.1.1.map e.toHom e.injective, ?_⟩
    rw [edgeUnion_map, hcl.1.2]
    ext ed
    induction ed using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e0, he0, heq⟩
      induction e0 using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e.map_rel_iff.mpr he0
      · exact (e.map_rel_iff.mpr he0).symm
    · intro hab
      exact ⟨s(e.symm a, e.symm b), e.symm.map_rel_iff.mpr hab, by simp⟩
  have hClean : IsCleanDecomp H L' := by
    refine ⟨hDecomp, ?_, ?_⟩
    · intro w hodd; rw [hend w]; exact hcl.2.1 (e.symm w) (by rw [hdeg_symm w]; exact hodd)
    · intro w hev; rw [hend w]; exact hcl.2.2 (e.symm w) (by rw [hdeg_symm w]; exact hev)
  refine ⟨L', hClean, ?_⟩
  have hcard_inter : (B₀ ∩ evenSupport H L').card =
      ((B₀.map e.symm.toEquiv.toEmbedding) ∩ evenSupport G L).card := by
    refine Finset.card_bij (fun w _ => e.symm w) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro w hw
      rw [Finset.mem_inter] at hw ⊢
      refine ⟨Finset.mem_map.mpr ⟨w, hw.1, rfl⟩, ?_⟩
      rw [mem_evenSupport] at hw ⊢
      rw [hdeg_symm w, ← hend w]
      exact hw.2
    · intro v hv
      rw [Finset.mem_inter] at hv
      rcases Finset.mem_map.mp hv.1 with ⟨w, hw, rfl⟩
      refine ⟨w, Finset.mem_inter.mpr ⟨hw, ?_⟩, rfl⟩
      rw [mem_evenSupport] at hv ⊢
      rw [← hdeg_symm w, hend w]
      exact hv.2
  rw [hcard_inter]
  simpa [Finset.card_map] using hbd

/-! ## 2. General Path-Surgery Primitives -/

/-- Helper: `s(a, b) = s(c, d)` iff `(a = c ∧ b = d) ∨ (a = d ∧ b = c)`. -/
lemma sym2_eq_iff_or {V : Type*} {a b c d : V} :
    s(a, b) = s(c, d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

/-- Appending two simple walks `w₁ : a ⇝ b` and `w₂ : b ⇝ c` whose supports intersect only at `b`
yields a simple walk `w₁.append w₂` with disjoint edge sets and union of supports. -/
theorem append_path_disj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} {w₁ : G.Walk a b} {w₂ : G.Walk b c}
    (hp₁ : w₁.IsPath) (hp₂ : w₂.IsPath)
    (hinter : ∀ z : V, z ∈ w₁.support → z ∈ w₂.support → z = b) :
    (w₁.append w₂).IsPath ∧
    Disjoint w₁.toSubgraph.edgeSet w₂.toSubgraph.edgeSet ∧
    (w₁.append w₂).toSubgraph.edgeSet = w₁.toSubgraph.edgeSet ∪ w₂.toSubgraph.edgeSet ∧
    (∀ z : V, z ∈ (w₁.append w₂).support ↔ z ∈ w₁.support ∨ z ∈ w₂.support) := by
  have hpath : (w₁.append w₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hy2 : x ∈ w₂.support := List.mem_of_mem_tail hy
    have hxb : x = b := hinter x hx hy2
    subst hxb
    have hnd2 := hp₂.support_nodup
    cases w₂ with
    | nil => simp at hy
    | cons _ _ =>
      rw [Walk.support_cons, List.nodup_cons] at hnd2
      rw [Walk.support_cons, List.tail_cons] at hy
      exact hnd2.1 hy
  have hdisj : Disjoint w₁.toSubgraph.edgeSet w₂.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ x y =>
    have hm1 : s(x, y) ∈ w₁.edges := (Walk.mem_edges_toSubgraph w₁).mp he1
    have hm2 : s(x, y) ∈ w₂.edges := (Walk.mem_edges_toSubgraph w₂).mp he2
    have hx1 : x ∈ w₁.support := Walk.fst_mem_support_of_mem_edges w₁ hm1
    have hy1 : y ∈ w₁.support := Walk.snd_mem_support_of_mem_edges w₁ hm1
    have hx2 : x ∈ w₂.support := Walk.fst_mem_support_of_mem_edges w₂ hm2
    have hy2 : y ∈ w₂.support := Walk.snd_mem_support_of_mem_edges w₂ hm2
    have hxb : x = b := hinter x hx1 hx2
    have hyb : y = b := hinter y hy1 hy2
    exact (Walk.adj_of_mem_edges w₁ hm1).ne (hxb.trans hyb.symm)
  have hunion : (w₁.append w₂).toSubgraph.edgeSet =
      w₁.toSubgraph.edgeSet ∪ w₂.toSubgraph.edgeSet := by
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
  have hsupp : ∀ z : V, z ∈ (w₁.append w₂).support ↔ z ∈ w₁.support ∨ z ∈ w₂.support := by
    intro z
    rw [Walk.support_append, List.mem_append]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (List.mem_of_mem_tail h2)
    · rintro (h1 | h2)
      · exact Or.inl h1
      · cases w₂ with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at h2
          exact Or.inl (h2 ▸ Walk.end_mem_support w₁)
        | cons _ _ =>
          rw [Walk.support_cons, List.mem_cons] at h2
          rcases h2 with rfl | htl
          · exact Or.inl (Walk.end_mem_support w₁)
          · exact Or.inr (by rw [Walk.support_cons, List.tail_cons]; exact htl)
  exact ⟨hpath, hdisj, hunion, hsupp⟩

/-- Split a `PathPiece G` at a strictly internal vertex `v` into two edge-disjoint `PathPiece`s
`A` (`P.fst ⇝ v`) and `B` (`v ⇝ P.snd`) meeting only at `v`. -/
theorem split_piece_at_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {v : V} (hv : v ∈ P.walk.support) (hf : v ≠ P.fst) (hs : v ≠ P.snd) :
    ∃ A B : PathPiece G,
      A.fst = P.fst ∧ A.snd = v ∧ B.fst = v ∧ B.snd = P.snd ∧
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet ∧
      A.walk.toSubgraph.edgeSet ∪ B.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ A.walk.support → z ∈ B.walk.support → z = v) ∧
      (∀ z : V, z ∈ P.walk.support ↔ z ∈ A.walk.support ∨ z ∈ B.walk.support) ∧
      (∀ z : V, endCount [A, B] z = endCount [P] z + (if z = v then 2 else 0)) := by
  let wA := P.walk.takeUntil v hv
  let wB := P.walk.dropUntil v hv
  have hspec : wA.append wB = P.walk := Walk.take_spec P.walk hv
  have hpA : wA.IsPath := P.isPath.takeUntil hv
  have hpB : wB.IsPath := P.isPath.dropUntil hv
  let A : PathPiece G := ⟨P.fst, v, wA, hpA, hf.symm⟩
  let B : PathPiece G := ⟨v, P.snd, wB, hpB, hs⟩
  have hdisj_e : Disjoint wA.toSubgraph.edgeSet wB.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    have hnd : (wA.edges ++ wB.edges).Nodup := by
      rw [← Walk.edges_append, hspec]; exact P.isPath.isTrail.edges_nodup
    exact List.disjoint_of_nodup_append hnd ((Walk.mem_edges_toSubgraph wA).mp he1)
      ((Walk.mem_edges_toSubgraph wB).mp he2)
  have hu_e : wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e
    simp only [Set.mem_union, Walk.mem_edges_toSubgraph]
    rw [← hspec, Walk.edges_append, List.mem_append]
  have hinter : ∀ z : V, z ∈ wA.support → z ∈ wB.support → z = v := by
    intro z hzA hzB
    by_contra hzv
    have hnd : (wA.support ++ wB.support.tail).Nodup := by
      rw [← Walk.support_append, hspec]; exact P.isPath.support_nodup
    have hztail : z ∈ wB.support.tail := by
      cases hB_eq : wB with
      | nil =>
        rw [hB_eq, Walk.support_nil, List.mem_singleton] at hzB
        exact absurd hzB hzv
      | cons _ _ =>
        rw [hB_eq, Walk.support_cons, List.mem_cons] at hzB
        rcases hzB with rfl | htl
        · exact absurd rfl hzv
        · rw [Walk.support_cons, List.tail_cons]; exact htl
    exact List.disjoint_of_nodup_append hnd hzA hztail
  have hsupp : ∀ z : V, z ∈ P.walk.support ↔ z ∈ wA.support ∨ z ∈ wB.support := by
    intro z
    rw [← hspec]
    exact (append_path_disj hpA hpB hinter).2.2.2 z
  refine ⟨A, B, rfl, rfl, rfl, rfl, hdisj_e, hu_e, hinter, hsupp, fun z => ?_⟩
  simp only [endCount, A, B, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  by_cases hzf : z = P.fst
  · subst hzf; simp [hf.symm, P.ne_ends]
  · by_cases hzs : z = P.snd
    · subst hzs; simp [hs.symm, P.ne_ends.symm]
    · by_cases hzv : z = v
      · subst hzv; simp [hzf, hzs]
      · simp [hzf, hzs, hzv]

/-- Split a `PathPiece G` at an edge `s(x, y) ∈ P.walk.edges` into two vertex-disjoint simple walks
`wA : pA ⇝ x` and `wB : y ⇝ pB` covering all edges of `P` except `s(x, y)`, with `{pA, pB} = {P.fst, P.snd}`. -/
theorem split_piece_at_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {x y : V} (hxy : s(x, y) ∈ P.walk.edges) :
    ∃ (pA pB : V) (wA : G.Walk pA x) (wB : G.Walk y pB),
      ((pA = P.fst ∧ pB = P.snd) ∨ (pA = P.snd ∧ pB = P.fst)) ∧
      wA.IsPath ∧ wB.IsPath ∧
      (∀ z : V, z ∈ wA.support → z ∉ wB.support) ∧
      (∀ z : V, z ∈ P.walk.support ↔ z ∈ wA.support ∨ z ∈ wB.support) ∧
      Disjoint wA.toSubgraph.edgeSet wB.toSubgraph.edgeSet ∧
      s(x, y) ∉ wA.toSubgraph.edgeSet ∧ s(x, y) ∉ wB.toSubgraph.edgeSet ∧
      P.walk.toSubgraph.edgeSet = insert s(x, y) (wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet) := by
  -- Helper on arbitrary simple walks `W : u ⇝ v`: find `s(x, y)` oriented along `W` or `W.reverse`!
  have hwalk_split : ∀ {u v : V} (W : G.Walk u v), W.IsPath → s(x, y) ∈ W.edges →
      (∃ (w₁ : G.Walk u x) (w₂ : G.Walk y v),
        w₁.IsPath ∧ w₂.IsPath ∧
        (∀ z, z ∈ w₁.support → z ∉ w₂.support) ∧
        (∀ z, z ∈ W.support ↔ z ∈ w₁.support ∨ z ∈ w₂.support) ∧
        W.edges = w₁.edges ++ s(x, y) :: w₂.edges) ∨
      (∃ (w₁ : G.Walk u y) (w₂ : G.Walk x v),
        w₁.IsPath ∧ w₂.IsPath ∧
        (∀ z, z ∈ w₁.support → z ∉ w₂.support) ∧
        (∀ z, z ∈ W.support ↔ z ∈ w₁.support ∨ z ∈ w₂.support) ∧
        W.edges = w₁.edges ++ s(y, x) :: w₂.edges) := by
    intro u v W
    induction W with
    | nil => intro _ h; simp at h
    | @cons a b c hab rest ih =>
      intro hpath hmem
      rw [Walk.edges_cons, List.mem_cons] at hmem
      have hrest_path : rest.IsPath := hpath.of_cons
      have ha_not : a ∉ rest.support := by
        have hnd := hpath.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      rcases hmem with heq | hrest
      · rcases sym2_eq_iff_or.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left
          refine ⟨Walk.nil, rest, Walk.IsPath.nil, hrest_path, ?_, ?_, by simp⟩
          · intro z hz; simp at hz; subst hz; exact ha_not
          · intro z; simp [Walk.support_cons]
        · right
          refine ⟨Walk.nil, rest, Walk.IsPath.nil, hrest_path, ?_, ?_, by simp⟩
          · intro z hz; simp at hz; subst hz; exact ha_not
          · intro z; simp [Walk.support_cons]
      · rcases ih hrest_path hrest with
            ⟨w₁, w₂, hp1, hp2, hdisj, hsupp, hedges⟩ | ⟨w₁, w₂, hp1, hp2, hdisj, hsupp, hedges⟩
        · left
          have ha_not1 : a ∉ w₁.support := fun h => ha_not ((hsupp a).mpr (Or.inl h))
          have ha_not2 : a ∉ w₂.support := fun h => ha_not ((hsupp a).mpr (Or.inr h))
          refine ⟨Walk.cons hab w₁, w₂, Walk.IsPath.cons hp1 ha_not1, hp2, ?_, ?_, ?_⟩
          · intro z hz
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz1
            · exact ha_not2
            · exact hdisj z hz1
          · intro z
            simp only [Walk.support_cons, List.mem_cons, hsupp z]; tauto
          · rw [Walk.edges_cons, hedges, Walk.edges_cons, List.cons_append]
        · right
          have ha_not1 : a ∉ w₁.support := fun h => ha_not ((hsupp a).mpr (Or.inl h))
          have ha_not2 : a ∉ w₂.support := fun h => ha_not ((hsupp a).mpr (Or.inr h))
          refine ⟨Walk.cons hab w₁, w₂, Walk.IsPath.cons hp1 ha_not1, hp2, ?_, ?_, ?_⟩
          · intro z hz
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz1
            · exact ha_not2
            · exact hdisj z hz1
          · intro z
            simp only [Walk.support_cons, List.mem_cons, hsupp z]; tauto
          · rw [Walk.edges_cons, hedges, Walk.edges_cons, List.cons_append]
  have hnd_e : P.walk.edges.Nodup := P.isPath.isTrail.edges_nodup
  rcases hwalk_split P.walk P.isPath hxy with
      ⟨w₁, w₂, hp1, hp2, hdisj, hsupp, hedges⟩ | ⟨w₁, w₂, hp1, hp2, hdisj, hsupp, hedges⟩
  · rw [hedges, List.nodup_append, List.nodup_cons] at hnd_e
    refine ⟨P.fst, P.snd, w₁, w₂, Or.inl ⟨rfl, rfl⟩, hp1, hp2, hdisj, hsupp, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro e h1 h2
      exact hnd_e.2.2 e ((Walk.mem_edges_toSubgraph w₁).mp h1) e
        (List.mem_cons_of_mem _ ((Walk.mem_edges_toSubgraph w₂).mp h2)) rfl
    · intro h
      exact hnd_e.2.2 s(x, y) ((Walk.mem_edges_toSubgraph w₁).mp h) s(x, y) List.mem_cons_self rfl
    · intro h
      exact hnd_e.2.1.1 ((Walk.mem_edges_toSubgraph w₂).mp h)
    · ext e
      simp only [Walk.mem_edges_toSubgraph, Set.mem_insert_iff, Set.mem_union]
      rw [hedges, List.mem_append, List.mem_cons]; tauto
  · rw [hedges, List.nodup_append, List.nodup_cons] at hnd_e
    refine ⟨P.snd, P.fst, w₂.reverse, w₁.reverse, Or.inr ⟨rfl, rfl⟩, hp2.reverse, hp1.reverse,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz2 hz1
      rw [Walk.support_reverse, List.mem_reverse] at hz2 hz1
      exact hdisj z hz1 hz2
    · intro z
      rw [hsupp z, Walk.support_reverse, Walk.support_reverse, List.mem_reverse, List.mem_reverse]
      tauto
    · rw [Set.disjoint_left]; intro e h2 h1
      rw [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse] at h1 h2
      exact hnd_e.2.2 e h1 e (List.mem_cons_of_mem _ h2) rfl
    · intro h
      rw [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse] at h
      exact hnd_e.2.1.1 (Sym2.eq_swap (a := x) (b := y) ▸ h)
    · intro h
      rw [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse] at h
      exact hnd_e.2.2 s(x, y) h s(y, x) List.mem_cons_self Sym2.eq_swap
    · ext e
      simp only [Walk.mem_edges_toSubgraph, Set.mem_insert_iff, Set.mem_union,
        Walk.edges_reverse, List.mem_reverse]
      rw [hedges, List.mem_append, List.mem_cons, Sym2.eq_swap (a := y) (b := x)]; tauto

/-- Extend a `PathPiece G` at one of its endpoints `a` by a non-trivial simple walk `W : a ⇝ b`
whose vertices intersect `P.walk.support` ONLY at `a`. -/
theorem extend_piece_by_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {a b : V} (ha : a = P.fst ∨ a = P.snd)
    (W : G.Walk a b) (hW : W.IsPath) (hab : a ≠ b)
    (hinter : ∀ z : V, z ∈ P.walk.support → z ∈ W.support → z = a) :
    ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ W.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ Q.walk.support ↔ z ∈ P.walk.support ∨ z ∈ W.support) ∧
      (∀ z : V, (if z = Q.fst ∨ z = Q.snd then (1 : ℕ) else 0) + (if z = a then 1 else 0) =
        (if z = P.fst ∨ z = P.snd then 1 else 0) + (if z = b then 1 else 0)) := by
  obtain ⟨P₁, hP₁_snd, hP₁_edge, hP₁_supp⟩ := orient_snd P a ha
  have hinter1 : ∀ z, z ∈ P₁.walk.support → z ∈ W.support → z = a := by
    intro z hz1 hzW; exact hinter z ((hP₁_supp.1 z).mp hz1) hzW
  let W' : G.Walk P₁.snd b := hP₁_snd.symm ▸ W
  have hW'_path : W'.IsPath := by cases hP₁_snd; exact hW
  have hW'_supp : ∀ z, z ∈ W'.support ↔ z ∈ W.support := by cases hP₁_snd; intro _; rfl
  have hW'_edge : W'.toSubgraph.edgeSet = W.toSubgraph.edgeSet := by cases hP₁_snd; rfl
  obtain ⟨hpath, _, hunion, hsupp⟩ := append_path_disj P₁.isPath hW'_path (fun z hz1 hz2 => by
    rw [hP₁_snd]; exact hinter1 z hz1 ((hW'_supp z).mp hz2))
  have hne : P₁.fst ≠ b := by
    intro heq
    have hbP : b ∈ P₁.walk.support := heq ▸ Walk.start_mem_support P₁.walk
    have hba : b = a := hinter1 b hbP (Walk.end_mem_support W)
    exact hab hba.symm
  let Q : PathPiece G := ⟨P₁.fst, b, P₁.walk.append W', hpath, hne⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · change (P₁.walk.append W').toSubgraph.edgeSet = _
    rw [hunion, hP₁_edge, hW'_edge]
  · intro z
    change z ∈ (P₁.walk.append W').support ↔ _
    rw [hsupp z, hP₁_supp.1 z, hW'_supp z]
  · intro z
    have hiff : (z = P.fst ∨ z = P.snd) ↔ (z = P₁.fst ∨ z = a) := by
      rw [← hP₁_supp.2 z, hP₁_snd]
    have hP₁_ne_a : P₁.fst ≠ a := hP₁_snd ▸ P₁.ne_ends
    simp only [Q, hiff]
    by_cases hzf : z = P₁.fst
    · subst hzf; simp [hne, hP₁_ne_a]
    · by_cases hza : z = a
      · subst hza; simp [hzf, hab]
      · by_cases hzb : z = b
        · subst hzb; simp [hzf, hza]
        · simp [hzf, hza, hzb]

/-- Replace an edge `s(x, y) ∈ P.walk.edges` inside a `PathPiece G` by a non-trivial simple walk
`W : x ⇝ y` whose internal vertices (`∉ {x, y}`) avoid `P.walk.support`, preserving BOTH endpoints! -/
theorem replace_edge_by_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {x y : V} (hxy : s(x, y) ∈ P.walk.edges)
    (W : G.Walk x y) (hW : W.IsPath)
    (havoid : ∀ z : V, z ∈ W.support → z ≠ x → z ≠ y → z ∉ P.walk.support) :
    ∃ Q : PathPiece G,
      Q.fst = P.fst ∧ Q.snd = P.snd ∧
      Q.walk.toSubgraph.edgeSet =
        (P.walk.toSubgraph.edgeSet \ {s(x, y)}) ∪ W.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ Q.walk.support ↔ z ∈ P.walk.support ∨ z ∈ W.support) := by
  obtain ⟨pA, pB, wA, wB, hpAB, hpA, hpB, hdisjAB, hsuppAB, _, hnotA, hnotB, hedgeP⟩ :=
    split_piece_at_edge P hxy
  have hinter1 : ∀ z, z ∈ wA.support → z ∈ W.support → z = x := by
    intro z hzA hzW
    by_cases hzx : z = x
    · exact hzx
    · by_cases hzy : z = y
      · subst hzy; exact absurd (Walk.start_mem_support wB) (hdisjAB z hzA)
      · exact absurd ((hsuppAB z).mpr (Or.inl hzA)) (havoid z hzW hzx hzy)
  obtain ⟨hp1, _, hu1, hs1⟩ := append_path_disj hpA hW hinter1
  have hinter2 : ∀ z, z ∈ (wA.append W).support → z ∈ wB.support → z = y := by
    intro z hz1 hzB
    rcases (hs1 z).mp hz1 with hzA | hzW
    · exact absurd hzB (hdisjAB z hzA)
    · by_cases hzy : z = y
      · exact hzy
      · by_cases hzx : z = x
        · subst hzx; exact absurd hzB (hdisjAB z (Walk.end_mem_support wA))
        · exact absurd ((hsuppAB z).mpr (Or.inr hzB)) (havoid z hzW hzx hzy)
  obtain ⟨hp2, _, hu2, hs2⟩ := append_path_disj hp1 hpB hinter2
  have hpAB_ne : pA ≠ pB := by
    rcases hpAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact P.ne_ends
    · exact P.ne_ends.symm
  let wFull : G.Walk pA pB := (wA.append W).append wB
  have hFull_e : wFull.toSubgraph.edgeSet =
      (P.walk.toSubgraph.edgeSet \ {s(x, y)}) ∪ W.toSubgraph.edgeSet := by
    change ((wA.append W).append wB).toSubgraph.edgeSet = _
    rw [hu2, hu1, hedgeP]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((heA | heW) | heB)
      · exact Or.inl ⟨Or.inr (Or.inl heA), fun h => hnotA (h ▸ heA)⟩
      · exact Or.inr heW
      · exact Or.inl ⟨Or.inr (Or.inr heB), fun h => hnotB (h ▸ heB)⟩
    · rintro (⟨h1 | (hA | hB), hne⟩ | hW')
      · exact absurd h1 hne
      · exact Or.inl (Or.inl hA)
      · exact Or.inr hB
      · exact Or.inl (Or.inr hW')
  have hFull_s : ∀ z, z ∈ wFull.support ↔ z ∈ P.walk.support ∨ z ∈ W.support := by
    intro z
    change z ∈ ((wA.append W).append wB).support ↔ _
    rw [hs2 z, hs1 z, hsuppAB z]; tauto
  rcases hpAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨P.fst, P.snd, wFull, hp2, hpAB_ne⟩, rfl, rfl, hFull_e, hFull_s⟩
  · refine ⟨⟨P.fst, P.snd, wFull.reverse, hp2.reverse, hpAB_ne.symm⟩, rfl, rfl, ?_, ?_⟩
    · have hrev : wFull.reverse.toSubgraph.edgeSet = wFull.toSubgraph.edgeSet := by
        ext e; simp
      rw [hrev]; exact hFull_e
    · intro z; rw [Walk.support_reverse, List.mem_reverse]; exact hFull_s z

/-! ## 3. Explicit Exception-Graph Decompositions (`K₃`, `K₅`, `K₅ - e`) -/

/-- Helper: build a 1-edge `PathPiece` from an adjacency. -/
def mkP1 {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) : PathPiece G :=
  ⟨a, b, Walk.cons h Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]), h.ne⟩

/-- Helper: build a 2-edge `PathPiece` from two adjacencies on 3 distinct vertices. -/
def mkP2 {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (hac : a ≠ c) : PathPiece G :=
  ⟨a, c, Walk.cons h1 (Walk.cons h2 Walk.nil),
    by rw [Walk.isPath_def]; simp [h1.ne, hac, h2.ne], hac⟩

/-- Helper: build a 3-edge `PathPiece` on 4 pairwise distinct vertices. -/
def mkP3 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : PathPiece G :=
  ⟨a, d, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)),
    by rw [Walk.isPath_def]; simp [h1.ne, hac, had, h2.ne, hbd, h3.ne], had⟩

/-- Helper: build a 4-edge `PathPiece` on 5 pairwise distinct vertices. -/
def mkP4 {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : PathPiece G :=
  ⟨a, e, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))),
    by rw [Walk.isPath_def]; simp [h1.ne, hac, had, hae, h2.ne, hbd, hbe, h3.ne, hce, h4.ne], hae⟩

/-- Helper: build a 5-edge `PathPiece` on 6 pairwise distinct vertices. -/
def mkP5 {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f) : PathPiece G :=
  ⟨a, f, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil)))),
    by rw [Walk.isPath_def]; simp [h1.ne, hac, had, hae, haf, h2.ne, hbd, hbe, hbf, h3.ne, hce, hcf, h4.ne, hdf, h5.ne],
    haf⟩

@[simp] lemma mkP1_edgeSet {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    (mkP1 h).walk.toSubgraph.edgeSet = {s(a, b)} := by
  ext e; simp [mkP1]

@[simp] lemma mkP2_edgeSet {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (hac : a ≠ c) :
    (mkP2 h1 h2 hac).walk.toSubgraph.edgeSet = {s(a, b), s(b, c)} := by
  ext e; simp [mkP2]; tauto

@[simp] lemma mkP3_edgeSet {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (mkP3 h1 h2 h3 hac had hbd).walk.toSubgraph.edgeSet = {s(a, b), s(b, c), s(c, d)} := by
  ext e; simp [mkP3]; tauto

@[simp] lemma mkP4_edgeSet {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    (mkP4 h1 h2 h3 h4 hac had hae hbd hbe hce).walk.toSubgraph.edgeSet =
      {s(a, b), s(b, c), s(c, d), s(d, e)} := by
  ext e; simp [mkP4]; tauto

lemma pairwiseEdgeDisj_two {V : Type*} {G : SimpleGraph V} {A B : PathPiece G}
    (h : Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj [A, B] := by
  rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
  exact ⟨fun Q hQ => (List.mem_singleton.mp hQ) ▸ h, (fun _ hm => nomatch hm), List.Pairwise.nil⟩

lemma pairwiseEdgeDisj_three {V : Type*} {G : SimpleGraph V} {A B C : PathPiece G}
    (hAB : Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet)
    (hAC : Disjoint A.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet)
    (hBC : Disjoint B.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj [A, B, C] := by
  rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
  refine ⟨fun Q hQ => ?_, (fun Q hQ => (List.mem_singleton.mp hQ) ▸ hBC),
    (fun _ hm => nomatch hm), List.Pairwise.nil⟩
  rcases List.mem_cons.mp hQ with rfl | hQ'
  · exact hAB
  · exact (List.mem_singleton.mp hQ') ▸ hAC

/-- Helper: distinctness of unordered pairs from distinct endpoints. -/
private lemma sym2_ne {V : Type*} {a b c d : V}
    (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h
  rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h1 with h1 | h1 <;> exact h1 rfl
  · rcases h2 with h2 | h2 <;> exact h2 rfl

/-- Helper: enumerate all vertices of a 3-vertex type given 3 distinct elements. -/
lemma card3_exhaust {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 3) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : V, x = a ∨ x = b ∨ x = c := by
  have huniv : ({a, b, c} : Finset V) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, hcard]
  intro x
  have hx : x ∈ ({a, b, c} : Finset V) := huniv ▸ Finset.mem_univ x
  simpa using hx

/-- Helper: enumerate all vertices of a 5-vertex type given 5 distinct elements. -/
lemma card5_exhaust {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 5) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    ∀ x : V, x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ ∨ x = v₄ := by
  have huniv : ({v₀, v₁, v₂, v₃, v₄} : Finset V) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34, hcard]
  intro x
  have hx : x ∈ ({v₀, v₁, v₂, v₃, v₄} : Finset V) := huniv ▸ Finset.mem_univ x
  simpa using hx

/-- Degree of every vertex in `K₃` is 2. -/
lemma isK3_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK : IsK3 G) (v : V) :
    G.degree v = 2 := by
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset v = Finset.univ.erase v := by
    ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.ne.symm, fun h => hK.2 v z h.symm⟩
  rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hK.1]

/-- Degree of every vertex in `K₅` is 4. -/
lemma isK5_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK : IsK5 G) (v : V) :
    G.degree v = 4 := by
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset v = Finset.univ.erase v := by
    ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.ne.symm, fun h => hK.2 v z h.symm⟩
  rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hK.1]

/-- Degrees in `K₅ - e`: `o₁, o₂` have degree 3 (odd), and all other 3 vertices have degree 4 (even). -/
lemma isK5MinusE_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {o₁ o₂ : V} (ho : o₁ ≠ o₂) (hnadj : ¬G.Adj o₁ o₂)
    (hfull : ∀ u v : V, u ≠ v → s(u, v) ≠ s(o₁, o₂) → G.Adj u v) (v : V) :
    G.degree v = if v = o₁ ∨ v = o₂ then 3 else 4 := by
  rw [← G.card_neighborFinset_eq_degree]
  by_cases h1 : v = o₁
  · subst h1
    have hnb : G.neighborFinset v = (Finset.univ.erase v).erase o₂ := by
      ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hvz; refine ⟨fun h => hnadj (h ▸ hvz), hvz.ne.symm⟩
      · rintro ⟨hzo2, hzv⟩
        exact hfull v z hzv.symm (sym2_ne (Or.inr hzo2) (Or.inl ho))
    rw [if_pos (Or.inl rfl), hnb,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  · by_cases h2 : v = o₂
    · subst h2
      have hnb : G.neighborFinset v = (Finset.univ.erase v).erase o₁ := by
        ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hvz; refine ⟨fun h => hnadj (h ▸ hvz.symm), hvz.ne.symm⟩
        · rintro ⟨hzo1, hzv⟩
          exact hfull v z hzv.symm (sym2_ne (Or.inl ho.symm) (Or.inr hzo1))
      rw [if_pos (Or.inr rfl), hnb,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    · have hnb : G.neighborFinset v = Finset.univ.erase v := by
        ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.ne.symm, fun hzv => hfull v z hzv.symm (sym2_ne (Or.inl h1) (Or.inl h2))⟩
      rw [if_neg (by tauto), hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]

/-- **Explicit `K₃` Clean Decomposition (`K3_clean_decomp`):**
Given distinct `w, a, b` of `K₃`: `L = [a-b, a-w-b]` has `evenSupport = {a, b}`, `endCount w = 0`,
and its first piece `[a-b]` ends at `a` and `b` while completely avoiding `w`! -/
theorem K3_clean_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK : IsK3 G)
    {w a b : V} (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b) :
    let P1 := mkP1 (hK.2 a b hab)
    let P2 := mkP2 (hK.2 a w hwa.symm) (hK.2 w b hwb) hab
    IsCleanDecomp G [P1, P2] ∧
    evenSupport G [P1, P2] = {a, b} ∧
    w ∉ P1.walk.support := by
  let P1 := mkP1 (hK.2 a b hab)
  let P2 := mkP2 (hK.2 a w hwa.symm) (hK.2 w b hwb) hab
  have h1e : P1.walk.toSubgraph.edgeSet = {s(a, b)} := mkP1_edgeSet _
  have h2e : P2.walk.toSubgraph.edgeSet = {s(a, w), s(w, b)} := mkP2_edgeSet _ _ _
  have hdisj : PairwiseEdgeDisj [P1, P2] := pairwiseEdgeDisj_two (by
    rw [h1e, h2e, Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨sym2_ne (Or.inr hwb.symm) (Or.inl hwa.symm), sym2_ne (Or.inl hwa.symm) (Or.inr hwb.symm)⟩)
  have hunion : edgeUnion [P1, P2] = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
      Set.union_empty, h1e, h2e]
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · exact hK.2 a b hab
      · exact hK.2 b a hab.symm
      · exact hK.2 a w hwa.symm
      · exact hK.2 w a hwa
      · exact hK.2 w b hwb
      · exact hK.2 b w hwb.symm
    · intro hxy
      rcases card3_exhaust hK.1 hwa hwb hab x with rfl | rfl | rfl <;>
        rcases card3_exhaust hK.1 hwa hwb hab y with rfl | rfl | rfl
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hxy.ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl hxy.ne
  have hend : ∀ v : V, endCount [P1, P2] v = if v = a ∨ v = b then 2 else 0 := by
    intro v
    simp only [endCount, P1, P2, mkP1, mkP2, List.countP_cons, List.countP_nil, decide_eq_true_eq]
    split_ifs <;> omega
  have hcl : IsCleanDecomp G [P1, P2] := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro v hodd; rw [isK3_degree hK v] at hodd; exact absurd hodd (by decide)
    · intro v _; rw [hend v]; split_ifs <;> simp
  refine ⟨hcl, ?_, ?_⟩
  · ext v
    rw [mem_evenSupport, hend v, Finset.mem_insert, Finset.mem_singleton]
    have hev : Even (G.degree v) := ⟨1, isK3_degree hK v⟩
    simp only [hev, true_and]
    split_ifs with h <;> simp [h]
  · simp [mkP1, hwa, hwb]

/-- **Explicit `K₃` `ec(x') = 2` Decomposition (`K3_ec2_decomp`):**
For `K₃ = {x', a₁, a₂}`: `L = [a₁-x', a₁-a₂-x']` has `endCount x' = 2, endCount a₁ = 2, endCount a₂ = 0`! -/
theorem K3_ec2_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK : IsK3 G)
    {x' a₁ a₂ : V} (hx1 : x' ≠ a₁) (hx2 : x' ≠ a₂) (h12 : a₁ ≠ a₂) :
    let P1 := mkP1 (hK.2 a₁ x' hx1.symm)
    let P2 := mkP2 (hK.2 a₁ a₂ h12) (hK.2 a₂ x' hx2.symm) hx1.symm
    IsCleanDecomp G [P1, P2] ∧
    evenSupport G [P1, P2] = {a₁, x'} := by
  have h := K3_clean_decomp hK h12.symm hx2.symm hx1.symm
  exact ⟨h.1, h.2.1⟩

/-- **Explicit `K₅` Clean Decomposition (`K5_clean_decomp`):**
Given 5 distinct vertices `z₀, z₁, s₀, s₁, s₂` of `K₅`:
- `P₁ = [s₀ - s₁ - z₀ - z₁ - s₂]` (length 4, ends `s₀, s₂`),
- `P₂ = [s₁ - z₁ - s₀ - z₀ - s₂]` (length 4, ends `s₁, s₂`),
- `P₃ = [s₀ - s₂ - s₁]` (length 2, ends `s₀, s₁`, **avoids BOTH `z₀` AND `z₁`**!).
`evenSupport = {s₀, s₁, s₂}` (size 3, `endCount z₀ = endCount z₁ = 0`)! -/
theorem K5_clean_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK : IsK5 G)
    {z₀ z₁ s₀ s₁ s₂ : V}
    (hz01 : z₀ ≠ z₁) (hz0s0 : z₀ ≠ s₀) (hz0s1 : z₀ ≠ s₁) (hz0s2 : z₀ ≠ s₂)
    (hz1s0 : z₁ ≠ s₀) (hz1s1 : z₁ ≠ s₁) (hz1s2 : z₁ ≠ s₂)
    (hs01 : s₀ ≠ s₁) (hs02 : s₀ ≠ s₂) (hs12 : s₁ ≠ s₂) :
    let P1 := mkP4 (hK.2 s₀ s₁ hs01) (hK.2 s₁ z₀ hz0s1.symm) (hK.2 z₀ z₁ hz01) (hK.2 z₁ s₂ hz1s2)
      hz0s0.symm hz1s0.symm hs02 hz1s1.symm hs12 hz0s2
    let P2 := mkP4 (hK.2 s₁ z₁ hz1s1.symm) (hK.2 z₁ s₀ hz1s0) (hK.2 s₀ z₀ hz0s0.symm) (hK.2 z₀ s₂ hz0s2)
      hs01.symm hz0s1.symm hs12 hz01.symm hz1s2 hs02
    let P3 := mkP2 (hK.2 s₀ s₂ hs02) (hK.2 s₂ s₁ hs12.symm) hs01
    IsCleanDecomp G [P1, P2, P3] ∧
    evenSupport G [P1, P2, P3] = {s₀, s₁, s₂} ∧
    z₀ ∉ P3.walk.support ∧ z₁ ∉ P3.walk.support := by
  let P1 := mkP4 (hK.2 s₀ s₁ hs01) (hK.2 s₁ z₀ hz0s1.symm) (hK.2 z₀ z₁ hz01) (hK.2 z₁ s₂ hz1s2)
    hz0s0.symm hz1s0.symm hs02 hz1s1.symm hs12 hz0s2
  let P2 := mkP4 (hK.2 s₁ z₁ hz1s1.symm) (hK.2 z₁ s₀ hz1s0) (hK.2 s₀ z₀ hz0s0.symm) (hK.2 z₀ s₂ hz0s2)
    hs01.symm hz0s1.symm hs12 hz01.symm hz1s2 hs02
  let P3 := mkP2 (hK.2 s₀ s₂ hs02) (hK.2 s₂ s₁ hs12.symm) hs01
  have h1e : P1.walk.toSubgraph.edgeSet = {s(s₀, s₁), s(s₁, z₀), s(z₀, z₁), s(z₁, s₂)} :=
    mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
  have h2e : P2.walk.toSubgraph.edgeSet = {s(s₁, z₁), s(z₁, s₀), s(s₀, z₀), s(z₀, s₂)} :=
    mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
  have h3e : P3.walk.toSubgraph.edgeSet = {s(s₀, s₂), s(s₂, s₁)} := mkP2_edgeSet _ _ _
  have h12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [h1e, h2e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have h13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [h1e, h3e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have h23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [h2e, h3e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hdisj : PairwiseEdgeDisj [P1, P2, P3] := pairwiseEdgeDisj_three h12 h13 h23
  have hunion : edgeUnion [P1, P2, P3] = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons,
      show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
      Set.union_empty, h1e, h2e, h3e]
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      have hne : x ≠ y := by
        rcases h with (h | h | h | h) | (h | h | h | h) | (h | h) <;>
          rcases sym2_eq_iff_or.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          rw [hx, hy]
        · exact hs01
        · exact hs01.symm
        · exact hz0s1.symm
        · exact hz0s1
        · exact hz01
        · exact hz01.symm
        · exact hz1s2
        · exact hz1s2.symm
        · exact hz1s1.symm
        · exact hz1s1
        · exact hz1s0
        · exact hz1s0.symm
        · exact hz0s0.symm
        · exact hz0s0
        · exact hz0s2
        · exact hz0s2.symm
        · exact hs02
        · exact hs02.symm
        · exact hs12.symm
        · exact hs12
      exact hK.2 x y hne
    · intro hxy
      rcases card5_exhaust hK.1 hz01 hz0s0 hz0s1 hz0s2 hz1s0 hz1s1 hz1s2 hs01 hs02 hs12 x with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases card5_exhaust hK.1 hz01 hz0s0 hz0s1 hz0s2 hz1s0 hz1s1 hz1s2 hs01 hs02 hs12 y with
        rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl hxy.ne
  have hend : ∀ v : V, endCount [P1, P2, P3] v = if v = s₀ ∨ v = s₁ ∨ v = s₂ then 2 else 0 := by
    intro v
    simp only [endCount, P1, P2, P3, mkP4, mkP2, List.countP_cons, List.countP_nil, decide_eq_true_eq]
    by_cases h0 : v = s₀
    · subst h0; simp [hs01, hs02]
    · by_cases h1 : v = s₁
      · subst h1; simp [hs01.symm, hs12]
      · by_cases h2 : v = s₂
        · subst h2; simp [hs02.symm, hs12.symm]
        · simp [h0, h1, h2]
  have hcl : IsCleanDecomp G [P1, P2, P3] := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro v hodd; rw [isK5_degree hK v] at hodd; exact absurd hodd (by decide)
    · intro v _; rw [hend v]; split_ifs <;> simp
  refine ⟨hcl, ?_, ?_, ?_⟩
  · ext v
    rw [mem_evenSupport, hend v, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    have hev : Even (G.degree v) := ⟨2, isK5_degree hK v⟩
    simp only [hev, true_and]
    split_ifs with h <;> simp [h]
  · simp [P3, mkP2, hz0s0, hz0s1, hz0s2]
  · simp [P3, mkP2, hz1s0, hz1s1, hz1s2]

/-- **Explicit `K₅ - e` Clean Decomposition Family 1 (`K5MinusE_clean_decomp1`):**
Given odd vertices `o_a, o_b` (non-adjacent) and even vertices `e₁, e₂, e₃`:
- `P₁ = [o_a - e₁ - e₂]` (length 2, ends `o_a, e₂`, **avoids BOTH `o_b` AND `e₃`**!),
- `P₂ = [e₁ - e₃ - o_a - e₂ - o_b]` (length 4, ends `e₁, o_b`),
- `P₃ = [e₁ - o_b - e₃ - e₂]` (length 3, ends `e₁, e₂`, **avoids `o_a`**!).
`evenSupport = {e₁, e₂}` (`endCount e₃ = 0`, `endCount o_a = endCount o_b = 1`)! -/
theorem K5MinusE_clean_decomp1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {oa ob e₁ e₂ e₃ : V}
    (hoab : oa ≠ ob) (hnadj : ¬G.Adj oa ob)
    (hfull : ∀ u v : V, u ≠ v → s(u, v) ≠ s(oa, ob) → G.Adj u v)
    (hoae1 : oa ≠ e₁) (hoae2 : oa ≠ e₂) (hoae3 : oa ≠ e₃)
    (hobe1 : ob ≠ e₁) (hobe2 : ob ≠ e₂) (hobe3 : ob ≠ e₃)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he23 : e₂ ≠ e₃) :
    let adj' : ∀ {x y : V}, x ≠ y → s(x, y) ≠ s(oa, ob) → G.Adj x y := fun h1 h2 => hfull _ _ h1 h2
    let P1 := mkP2
      (adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab)))
      (adj' he12 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))) hoae2
    let P2 := mkP4
      (adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
      (adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
      (adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab)))
      (adj' hobe2.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm)))
      hoae1.symm he12 hobe1.symm he23.symm hobe3.symm hoab
    let P3 := mkP3
      (adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
      (adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm)))
      (adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
      he13 he12 hobe2
    IsCleanDecomp G [P1, P2, P3] ∧
    evenSupport G [P1, P2, P3] = {e₁, e₂} ∧
    ob ∉ P1.walk.support ∧ e₃ ∉ P1.walk.support ∧ oa ∉ P3.walk.support := by
  let adj' : ∀ {x y : V}, x ≠ y → s(x, y) ≠ s(oa, ob) → G.Adj x y := fun h1 h2 => hfull _ _ h1 h2
  let P1 := mkP2
    (adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab)))
    (adj' he12 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))) hoae2
  let P2 := mkP4
    (adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
    (adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
    (adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab)))
    (adj' hobe2.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm)))
    hoae1.symm he12 hobe1.symm he23.symm hobe3.symm hoab
  let P3 := mkP3
    (adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
    (adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm)))
    (adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
    he13 he12 hobe2
  have h1e : P1.walk.toSubgraph.edgeSet = {s(oa, e₁), s(e₁, e₂)} := mkP2_edgeSet _ _ _
  have h2e : P2.walk.toSubgraph.edgeSet = {s(e₁, e₃), s(e₃, oa), s(oa, e₂), s(e₂, ob)} :=
    mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
  have h3e : P3.walk.toSubgraph.edgeSet = {s(e₁, ob), s(ob, e₃), s(e₃, e₂)} :=
    mkP3_edgeSet _ _ _ _ _ _
  have h12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [h1e, h2e, Set.disjoint_left]
    rintro e (rfl | rfl) (h | h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have h13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [h1e, h3e, Set.disjoint_left]
    rintro e (rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have h23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [h2e, h3e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hdisj : PairwiseEdgeDisj [P1, P2, P3] := pairwiseEdgeDisj_three h12 h13 h23
  have hunion : edgeUnion [P1, P2, P3] = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons,
      show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
      Set.union_empty, h1e, h2e, h3e]
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      rcases h with (h | h) | (h | h | h | h) | (h | h | h) <;>
        rcases sym2_eq_iff_or.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · exact adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab))
      · exact (adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab))).symm
      · exact adj' he12 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))
      · exact (adj' he12 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))).symm
      · exact adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))
      · exact (adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))).symm
      · exact adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))
      · exact (adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))).symm
      · exact adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab))
      · exact (adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab))).symm
      · exact adj' hobe2.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm))
      · exact (adj' hobe2.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm))).symm
      · exact adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))
      · exact (adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))).symm
      · exact adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm))
      · exact (adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm))).symm
      · exact adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))
      · exact (adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))).symm
    · intro hxy
      rcases card5_exhaust hcard hoab hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 x with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases card5_exhaust hcard hoab hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 y with
        rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hxy.ne
      · exact absurd hxy hnadj
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd hxy.symm hnadj
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inr Sym2.eq_swap)
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact absurd rfl hxy.ne
  have hend : ∀ v : V, endCount [P1, P2, P3] v =
      if v = oa ∨ v = ob then 1 else if v = e₁ ∨ v = e₂ then 2 else 0 := by
    intro v
    simp only [endCount, P1, P2, P3, mkP2, mkP4, mkP3, List.countP_cons, List.countP_nil,
      decide_eq_true_eq]
    by_cases h1 : v = oa
    · subst h1; simp [hoab, hoae1, hoae2]
    · by_cases h2 : v = ob
      · subst h2; simp [hoab.symm, hobe1, hobe2]
      · by_cases h3 : v = e₁
        · subst h3; simp [hoae1.symm, hobe1.symm, he12]
        · by_cases h4 : v = e₂
          · subst h4; simp [hoae2.symm, hobe2.symm, he12.symm]
          · simp [h1, h2, h3, h4]
  have hcl : IsCleanDecomp G [P1, P2, P3] := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro v hodd
      have hdeg := isK5MinusE_degree hcard hoab hnadj hfull v
      rw [hend v]
      split_ifs at hdeg with ho
      · simp [ho]
      · rw [hdeg] at hodd; exact absurd hodd (by decide)
    · intro v hev
      have hdeg := isK5MinusE_degree hcard hoab hnadj hfull v
      rw [hend v]
      split_ifs at hdeg with ho
      · rw [hdeg] at hev; exact absurd hev (by decide)
      · simp only [ho, ↓reduceIte]; split_ifs <;> simp
  refine ⟨hcl, ?_, ?_, ?_, ?_⟩
  · ext v
    have hdeg := isK5MinusE_degree hcard hoab hnadj hfull v
    rw [mem_evenSupport, hend v, hdeg, Finset.mem_insert, Finset.mem_singleton]
    by_cases ho : v = oa ∨ v = ob
    · simp only [ho, ↓reduceIte]
      constructor
      · rintro ⟨h3, _⟩; exact absurd h3 (by decide)
      · rintro (rfl | rfl) <;> rcases ho with h | h
        · exact absurd h hoae1.symm
        · exact absurd h hobe1.symm
        · exact absurd h hoae2.symm
        · exact absurd h hobe2.symm
    · simp only [ho, ↓reduceIte, show Even 4 from ⟨2, rfl⟩, true_and]
      split_ifs with he <;> simp [he]
  · simp [P1, mkP2, hoab.symm, hobe1, hobe2]
  · simp [P1, mkP2, hoae3.symm, he13.symm, he23.symm]
  · simp [P3, mkP3, hoab, hoae1, hoae2, hoae3]

/-- **Explicit `K₅ - e` Clean Decomposition Family 2 (`K5MinusE_clean_decomp2`):**
Given odd vertices `o_a, o_b` (non-adjacent) and even vertices `e₁, e₂, e₃`:
- `P₁ = [o_a - e₁ - o_b - e₂]` (length 3, ends `o_a, e₂`, avoids `e₃`),
- `P₂ = [o_b - e₃ - o_a - e₂ - e₁]` (length 4, ends `o_b, e₁`),
- `P₃ = [e₁ - e₃ - e₂]` (length 2, ends `e₁, e₂`, **avoids BOTH `o_a` AND `o_b`**!).
`evenSupport = {e₁, e₂}` (`endCount e₃ = 0`)! -/
theorem K5MinusE_clean_decomp2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {oa ob e₁ e₂ e₃ : V}
    (hoab : oa ≠ ob) (hnadj : ¬G.Adj oa ob)
    (hfull : ∀ u v : V, u ≠ v → s(u, v) ≠ s(oa, ob) → G.Adj u v)
    (hoae1 : oa ≠ e₁) (hoae2 : oa ≠ e₂) (hoae3 : oa ≠ e₃)
    (hobe1 : ob ≠ e₁) (hobe2 : ob ≠ e₂) (hobe3 : ob ≠ e₃)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he23 : e₂ ≠ e₃) :
    let adj' : ∀ {x y : V}, x ≠ y → s(x, y) ≠ s(oa, ob) → G.Adj x y := fun h1 h2 => hfull _ _ h1 h2
    let P1 := mkP3
      (adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab)))
      (adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
      (adj' hobe2 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae2.symm)))
      hoab hoae2 he12
    let P2 := mkP4
      (adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm)))
      (adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
      (adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab)))
      (adj' he12.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm)))
      hoab.symm hobe2 hobe1 he23.symm he13.symm hoae1
    let P3 := mkP2
      (adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
      (adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))) he12
    IsCleanDecomp G [P1, P2, P3] ∧
    evenSupport G [P1, P2, P3] = {e₁, e₂} ∧
    oa ∉ P3.walk.support ∧ ob ∉ P3.walk.support := by
  let adj' : ∀ {x y : V}, x ≠ y → s(x, y) ≠ s(oa, ob) → G.Adj x y := fun h1 h2 => hfull _ _ h1 h2
  let P1 := mkP3
    (adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab)))
    (adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
    (adj' hobe2 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae2.symm)))
    hoab hoae2 he12
  let P2 := mkP4
    (adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm)))
    (adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
    (adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab)))
    (adj' he12.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm)))
    hoab.symm hobe2 hobe1 he23.symm he13.symm hoae1
  let P3 := mkP2
    (adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
    (adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))) he12
  have h1e : P1.walk.toSubgraph.edgeSet = {s(oa, e₁), s(e₁, ob), s(ob, e₂)} :=
    mkP3_edgeSet _ _ _ _ _ _
  have h2e : P2.walk.toSubgraph.edgeSet = {s(ob, e₃), s(e₃, oa), s(oa, e₂), s(e₂, e₁)} :=
    mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
  have h3e : P3.walk.toSubgraph.edgeSet = {s(e₁, e₃), s(e₃, e₂)} := mkP2_edgeSet _ _ _
  have h12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [h1e, h2e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have h13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [h1e, h3e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have h23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [h2e, h3e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hdisj : PairwiseEdgeDisj [P1, P2, P3] := pairwiseEdgeDisj_three h12 h13 h23
  have hunion : edgeUnion [P1, P2, P3] = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons,
      show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
      Set.union_empty, h1e, h2e, h3e]
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h | h) | (h | h) <;>
        rcases sym2_eq_iff_or.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · exact adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab))
      · exact (adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab))).symm
      · exact adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))
      · exact (adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))).symm
      · exact adj' hobe2 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae2.symm))
      · exact (adj' hobe2 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae2.symm))).symm
      · exact adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm))
      · exact (adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm))).symm
      · exact adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))
      · exact (adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))).symm
      · exact adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab))
      · exact (adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab))).symm
      · exact adj' he12.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm))
      · exact (adj' he12.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm))).symm
      · exact adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))
      · exact (adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))).symm
      · exact adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))
      · exact (adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))).symm
    · intro hxy
      rcases card5_exhaust hcard hoab hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 x with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases card5_exhaust hcard hoab hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 y with
        rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hxy.ne
      · exact absurd hxy hnadj
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd hxy.symm hnadj
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl hxy.ne
  have hend : ∀ v : V, endCount [P1, P2, P3] v =
      if v = oa ∨ v = ob then 1 else if v = e₁ ∨ v = e₂ then 2 else 0 := by
    intro v
    simp only [endCount, P1, P2, P3, mkP3, mkP4, mkP2, List.countP_cons, List.countP_nil,
      decide_eq_true_eq]
    by_cases h1 : v = oa
    · subst h1; simp [hoab, hoae1, hoae2]
    · by_cases h2 : v = ob
      · subst h2; simp [hoab.symm, hobe1, hobe2]
      · by_cases h3 : v = e₁
        · subst h3; simp [hoae1.symm, hobe1.symm, he12]
        · by_cases h4 : v = e₂
          · subst h4; simp [hoae2.symm, hobe2.symm, he12.symm]
          · simp [h1, h2, h3, h4]
  have hcl : IsCleanDecomp G [P1, P2, P3] := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro v hodd
      have hdeg := isK5MinusE_degree hcard hoab hnadj hfull v
      rw [hend v]
      split_ifs at hdeg with ho
      · simp [ho]
      · rw [hdeg] at hodd; exact absurd hodd (by decide)
    · intro v hev
      have hdeg := isK5MinusE_degree hcard hoab hnadj hfull v
      rw [hend v]
      split_ifs at hdeg with ho
      · rw [hdeg] at hev; exact absurd hev (by decide)
      · simp only [ho, ↓reduceIte]; split_ifs <;> simp
  refine ⟨hcl, ?_, ?_, ?_⟩
  · ext v
    have hdeg := isK5MinusE_degree hcard hoab hnadj hfull v
    rw [mem_evenSupport, hend v, hdeg, Finset.mem_insert, Finset.mem_singleton]
    by_cases ho : v = oa ∨ v = ob
    · simp only [ho, ↓reduceIte]
      constructor
      · rintro ⟨h3, _⟩; exact absurd h3 (by decide)
      · rintro (rfl | rfl) <;> rcases ho with h | h
        · exact absurd h hoae1.symm
        · exact absurd h hobe1.symm
        · exact absurd h hoae2.symm
        · exact absurd h hobe2.symm
    · simp only [ho, ↓reduceIte, show Even 4 from ⟨2, rfl⟩, true_and]
      split_ifs with he <;> simp [he]
  · simp [P3, mkP2, hoae1, hoae2, hoae3]
  · simp [P3, mkP2, hobe1, hobe2, hobe3]

/-- **Explicit `K₅ - e` `ec(o₁) = 3` Decomposition (`K5MinusE_ec3_decomp`):**
Given odd vertices `o₁, o₂` (non-adjacent) and even vertices `e₁, e₂, e₃`:
- `p₁ = [o₁ - e₁ - e₂ - o₂]` (ends `o₁, o₂`),
- `p₂ = [o₁ - e₂ - e₃ - e₁]` (ends `o₁, e₁`, **avoids `o₂`**!),
- `p₃ = [o₁ - e₃ - o₂ - e₁]` (ends `o₁, e₁`).
Exact endpoint counts: `o₁ ↦ 3, o₂ ↦ 1, e₁ ↦ 2, e₂ ↦ 0, e₃ ↦ 0` (`|evenSupport| = 1`!!)! -/
theorem K5MinusE_ec3_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {o₁ o₂ e₁ e₂ e₃ : V}
    (ho12 : o₁ ≠ o₂) (hnadj : ¬G.Adj o₁ o₂)
    (hfull : ∀ u v : V, u ≠ v → s(u, v) ≠ s(o₁, o₂) → G.Adj u v)
    (ho1e1 : o₁ ≠ e₁) (ho1e2 : o₁ ≠ e₂) (ho1e3 : o₁ ≠ e₃)
    (ho2e1 : o₂ ≠ e₁) (ho2e2 : o₂ ≠ e₂) (ho2e3 : o₂ ≠ e₃)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he23 : e₂ ≠ e₃) :
    let adj' : ∀ {x y : V}, x ≠ y → s(x, y) ≠ s(o₁, o₂) → G.Adj x y := fun h1 h2 => hfull _ _ h1 h2
    let p1 := mkP3
      (adj' ho1e1 (sym2_ne (Or.inr ho2e1.symm) (Or.inl ho12)))
      (adj' he12 (sym2_ne (Or.inl ho1e1.symm) (Or.inl ho2e1.symm)))
      (adj' ho2e2.symm (sym2_ne (Or.inl ho1e2.symm) (Or.inl ho2e2.symm)))
      ho1e2 ho12 ho2e1.symm
    let p2 := mkP3
      (adj' ho1e2 (sym2_ne (Or.inr ho2e2.symm) (Or.inl ho12)))
      (adj' he23 (sym2_ne (Or.inl ho1e2.symm) (Or.inl ho2e2.symm)))
      (adj' he13.symm (sym2_ne (Or.inl ho1e3.symm) (Or.inl ho2e3.symm)))
      ho1e3 ho1e1 he12.symm
    let p3 := mkP3
      (adj' ho1e3 (sym2_ne (Or.inr ho2e3.symm) (Or.inl ho12)))
      (adj' ho2e3.symm (sym2_ne (Or.inl ho1e3.symm) (Or.inl ho2e3.symm)))
      (adj' ho2e1 (sym2_ne (Or.inl ho12.symm) (Or.inr ho1e1.symm)))
      ho12 ho1e1 he13.symm
    IsPathListDecomp G [p1, p2, p3] ∧
    (∀ v : V, endCount [p1, p2, p3] v =
      if v = o₁ then 3 else if v = o₂ then 1 else if v = e₁ then 2 else 0) ∧
    o₂ ∉ p2.walk.support := by
  let adj' : ∀ {x y : V}, x ≠ y → s(x, y) ≠ s(o₁, o₂) → G.Adj x y := fun h1 h2 => hfull _ _ h1 h2
  let p1 := mkP3
    (adj' ho1e1 (sym2_ne (Or.inr ho2e1.symm) (Or.inl ho12)))
    (adj' he12 (sym2_ne (Or.inl ho1e1.symm) (Or.inl ho2e1.symm)))
    (adj' ho2e2.symm (sym2_ne (Or.inl ho1e2.symm) (Or.inl ho2e2.symm)))
    ho1e2 ho12 ho2e1.symm
  let p2 := mkP3
    (adj' ho1e2 (sym2_ne (Or.inr ho2e2.symm) (Or.inl ho12)))
    (adj' he23 (sym2_ne (Or.inl ho1e2.symm) (Or.inl ho2e2.symm)))
    (adj' he13.symm (sym2_ne (Or.inl ho1e3.symm) (Or.inl ho2e3.symm)))
    ho1e3 ho1e1 he12.symm
  let p3 := mkP3
    (adj' ho1e3 (sym2_ne (Or.inr ho2e3.symm) (Or.inl ho12)))
    (adj' ho2e3.symm (sym2_ne (Or.inl ho1e3.symm) (Or.inl ho2e3.symm)))
    (adj' ho2e1 (sym2_ne (Or.inl ho12.symm) (Or.inr ho1e1.symm)))
    ho12 ho1e1 he13.symm
  have h1e : p1.walk.toSubgraph.edgeSet = {s(o₁, e₁), s(e₁, e₂), s(e₂, o₂)} := mkP3_edgeSet _ _ _ _ _ _
  have h2e : p2.walk.toSubgraph.edgeSet = {s(o₁, e₂), s(e₂, e₃), s(e₃, e₁)} := mkP3_edgeSet _ _ _ _ _ _
  have h3e : p3.walk.toSubgraph.edgeSet = {s(o₁, e₃), s(e₃, o₂), s(o₂, e₁)} := mkP3_edgeSet _ _ _ _ _ _
  have h12 : Disjoint p1.walk.toSubgraph.edgeSet p2.walk.toSubgraph.edgeSet := by
    rw [h1e, h2e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have h13 : Disjoint p1.walk.toSubgraph.edgeSet p3.walk.toSubgraph.edgeSet := by
    rw [h1e, h3e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have h23 : Disjoint p2.walk.toSubgraph.edgeSet p3.walk.toSubgraph.edgeSet := by
    rw [h2e, h3e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hdisj : PairwiseEdgeDisj [p1, p2, p3] := pairwiseEdgeDisj_three h12 h13 h23
  have hunion : edgeUnion [p1, p2, p3] = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons,
      show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
      Set.union_empty, h1e, h2e, h3e]
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h) | (h | h | h) <;>
        rcases sym2_eq_iff_or.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · exact adj' ho1e1 (sym2_ne (Or.inr ho2e1.symm) (Or.inl ho12))
      · exact (adj' ho1e1 (sym2_ne (Or.inr ho2e1.symm) (Or.inl ho12))).symm
      · exact adj' he12 (sym2_ne (Or.inl ho1e1.symm) (Or.inl ho2e1.symm))
      · exact (adj' he12 (sym2_ne (Or.inl ho1e1.symm) (Or.inl ho2e1.symm))).symm
      · exact adj' ho2e2.symm (sym2_ne (Or.inl ho1e2.symm) (Or.inl ho2e2.symm))
      · exact (adj' ho2e2.symm (sym2_ne (Or.inl ho1e2.symm) (Or.inl ho2e2.symm))).symm
      · exact adj' ho1e2 (sym2_ne (Or.inr ho2e2.symm) (Or.inl ho12))
      · exact (adj' ho1e2 (sym2_ne (Or.inr ho2e2.symm) (Or.inl ho12))).symm
      · exact adj' he23 (sym2_ne (Or.inl ho1e2.symm) (Or.inl ho2e2.symm))
      · exact (adj' he23 (sym2_ne (Or.inl ho1e2.symm) (Or.inl ho2e2.symm))).symm
      · exact adj' he13.symm (sym2_ne (Or.inl ho1e3.symm) (Or.inl ho2e3.symm))
      · exact (adj' he13.symm (sym2_ne (Or.inl ho1e3.symm) (Or.inl ho2e3.symm))).symm
      · exact adj' ho1e3 (sym2_ne (Or.inr ho2e3.symm) (Or.inl ho12))
      · exact (adj' ho1e3 (sym2_ne (Or.inr ho2e3.symm) (Or.inl ho12))).symm
      · exact adj' ho2e3.symm (sym2_ne (Or.inl ho1e3.symm) (Or.inl ho2e3.symm))
      · exact (adj' ho2e3.symm (sym2_ne (Or.inl ho1e3.symm) (Or.inl ho2e3.symm))).symm
      · exact adj' ho2e1 (sym2_ne (Or.inl ho12.symm) (Or.inr ho1e1.symm))
      · exact (adj' ho2e1 (sym2_ne (Or.inl ho12.symm) (Or.inr ho1e1.symm))).symm
    · intro hxy
      rcases card5_exhaust hcard ho12 ho1e1 ho1e2 ho1e3 ho2e1 ho2e2 ho2e3 he12 he13 he23 x with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases card5_exhaust hcard ho12 ho1e1 ho1e2 ho1e3 ho2e1 ho2e2 ho2e3 he12 he13 he23 y with
        rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hxy.ne
      · exact absurd hxy hnadj
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hxy.symm hnadj
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd rfl hxy.ne
  refine ⟨⟨hdisj, hunion⟩, fun v => ?_, ?_⟩
  · simp only [endCount, p1, p2, p3, mkP3, List.countP_cons, List.countP_nil, decide_eq_true_eq]
    by_cases h1 : v = o₁
    · subst h1; simp [ho12, ho1e1]
    · by_cases h2 : v = o₂
      · subst h2; simp [ho12.symm, ho2e1]
      · by_cases h3 : v = e₁
        · subst h3; simp [ho1e1.symm, ho2e1.symm]
        · simp [h1, h2, h3]
  · simp [p2, mkP3, ho12.symm, ho2e1, ho2e2, ho2e3]

/-- Helper: extract 3 distinct elements from a finset of card 3. -/
lemma exists_three_of_card_three {V : Type*} [DecidableEq V] {S : Finset V}
    (hc : S.card = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
  exact ⟨a, b, c, hab, hac, hbc, rfl⟩

/-- **Theorem (`halfCleanExc_of_isExcGraph`):**
Every exception graph `G ∈ {K₃, K₅, K₅ - e}` satisfies `HalfCleanExc G`:
- Strict subsets `B₀ ⊂ V_E(G)` satisfy `2 * |B₀ ∩ S(L)| ≤ |B₀|`,
- Full `B₀ = V_E(G)` satisfies `2 * |B₀ ∩ S(L)| ≤ |B₀| + 1`! -/
theorem halfCleanExc_of_isExcGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hexc : IsExcGraph G) :
    HalfCleanExc G := by
  intro B₀ hB₀
  rcases hexc with hK3 | hK5 | hK5me
  · -- `K₃`: pick `w ∈ B₀` if `B₀.Nonempty`, else any `w`
    have hcard : (Finset.univ : Finset V).card = 3 := by rw [Finset.card_univ, hK3.1]
    obtain ⟨w, hw⟩ : ∃ w : V, (B₀.Nonempty → w ∈ B₀) := by
      by_cases hne : B₀.Nonempty
      · obtain ⟨w, hw⟩ := hne; exact ⟨w, fun _ => hw⟩
      · obtain ⟨w, _⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ : Finset V).card)
        exact ⟨w, fun h => absurd h hne⟩
    have her : (Finset.univ.erase w).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), hcard]
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp her
    have hwa : w ≠ a := fun h => by
      have : a ∈ Finset.univ.erase w := hpair ▸ Finset.mem_insert_self a {b}
      exact (Finset.mem_erase.mp this).1 h.symm
    have hwb : w ≠ b := fun h => by
      have : b ∈ Finset.univ.erase w := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact (Finset.mem_erase.mp this).1 h.symm
    obtain ⟨hcl, hsupp, _⟩ := K3_clean_decomp hK3 hwa hwb hab
    let L := [mkP1 (hK3.2 a b hab), mkP2 (hK3.2 a w hwa.symm) (hK3.2 w b hwb) hab]
    have hcard_B0 : B₀.card ≤ 3 := by
      calc B₀.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ B₀
        _ = 3 := hcard
    have hsub : B₀ ∩ evenSupport G L ⊆ B₀.erase w := by
      intro x hx
      rw [Finset.mem_inter, hsupp, Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_erase.mpr ⟨?_, hx.1⟩
      rcases hx.2 with rfl | rfl
      · exact hwa.symm
      · exact hwb.symm
    have hle : (B₀ ∩ evenSupport G L).card ≤ B₀.card - 1 := by
      by_cases hne : B₀.Nonempty
      · have h1 := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (hw hne)] at h1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    constructor
    · intro hnot
      refine ⟨L, hcl, ?_⟩
      have hlt3 : B₀.card < 3 := by
        by_contra hge
        apply hnot
        refine ⟨Or.inl hK3, fun v _ => ?_⟩
        have hEq : B₀ = Finset.univ := Finset.eq_univ_of_card B₀ (by rw [hK3.1]; omega)
        rw [hEq]; exact Finset.mem_univ v
      omega
    · refine ⟨L, hcl, ?_⟩; omega
  · -- `K₅`: pick `z₀, z₁` prioritizing vertices in `B₀`!
    have hcard : (Finset.univ : Finset V).card = 5 := by rw [Finset.card_univ, hK5.1]
    have hchoose : ∃ z₀ z₁ : V, z₀ ≠ z₁ ∧
        (2 ≤ B₀.card → z₀ ∈ B₀ ∧ z₁ ∈ B₀) ∧ (B₀.card = 1 → z₀ ∈ B₀) := by
      by_cases h2 : 2 ≤ B₀.card
      · obtain ⟨z₀, hz₀, z₁, hz₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B₀.card)
        exact ⟨z₀, z₁, hne, fun _ => ⟨hz₀, hz₁⟩, fun h => by omega⟩
      · by_cases h1 : B₀.card = 1
        · obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp h1
          have her : 0 < (Finset.univ.erase z₀).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), hcard]; omega
          obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp her
          exact ⟨z₀, z₁, (Finset.mem_erase.mp hz₁).1.symm, fun h => by omega,
            fun _ => hz₀ ▸ Finset.mem_singleton_self z₀⟩
        · obtain ⟨z₀, _, z₁, _, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset V).card)
          exact ⟨z₀, z₁, hne, fun h => by omega, fun h => by omega⟩
    obtain ⟨z₀, z₁, hz01, h2B0, h1B0⟩ := hchoose
    have hrem : ((Finset.univ.erase z₀).erase z₁).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z₀), hcard]
    obtain ⟨s₀, s₁, s₂, hs01, hs02, hs12, hrem_eq⟩ := exists_three_of_card_three hrem
    have hmem_rem : ∀ s ∈ ({s₀, s₁, s₂} : Finset V), s ≠ z₀ ∧ s ≠ z₁ := by
      intro s hs
      rw [← hrem_eq, Finset.mem_erase, Finset.mem_erase] at hs
      exact ⟨hs.2.1, hs.1⟩
    obtain ⟨hz0s0, hz1s0⟩ := hmem_rem s₀ (by simp)
    obtain ⟨hz0s1, hz1s1⟩ := hmem_rem s₁ (by simp)
    obtain ⟨hz0s2, hz1s2⟩ := hmem_rem s₂ (by simp)
    have hK5d := K5_clean_decomp hK5 hz01 hz0s0.symm hz0s1.symm hz0s2.symm
      hz1s0.symm hz1s1.symm hz1s2.symm hs01 hs02 hs12
    dsimp only at hK5d
    obtain ⟨hcl, hsupp, _, _⟩ := hK5d
    generalize hL_eq : ([mkP4 _ _ _ _ _ _ _ _ _ _, mkP4 _ _ _ _ _ _ _ _ _ _, mkP2 _ _ _] : List (PathPiece G)) = L at hcl hsupp
    clear hL_eq
    have hcard_B0 : B₀.card ≤ 5 := by
      calc B₀.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ B₀
        _ = 5 := hcard
    have hle : (B₀ ∩ evenSupport G L).card ≤ B₀.card - (min B₀.card 2) := by
      have hsub : B₀ ∩ evenSupport G L ⊆ (B₀.erase z₀).erase z₁ := by
        intro x hx
        rw [Finset.mem_inter, hsupp] at hx
        have hne := hmem_rem x hx.2
        exact Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, hx.1⟩⟩
      by_cases h2 : 2 ≤ B₀.card
      · obtain ⟨hz0, hz1⟩ := h2B0 h2
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, hz1⟩),
          Finset.card_erase_of_mem hz0] at h1
        omega
      · by_cases h1 : B₀.card = 1
        · have hz0 := h1B0 h1
          have hsub1 : B₀ ∩ evenSupport G L ⊆ B₀.erase z₀ := fun x hx =>
            (Finset.mem_erase.mp (hsub hx)).2
          have hc := Finset.card_le_card hsub1
          rw [Finset.card_erase_of_mem hz0] at hc
          omega
        · have h0 : B₀ = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [h0]; simp
    constructor
    · intro hnot
      refine ⟨_, hcl, ?_⟩
      have hlt5 : B₀.card < 5 := by
        by_contra hge
        apply hnot
        refine ⟨Or.inr (Or.inl hK5), fun v _ => ?_⟩
        have hEq : B₀ = Finset.univ := Finset.eq_univ_of_card B₀ (by rw [hK5.1]; omega)
        rw [hEq]; exact Finset.mem_univ v
      omega
    · refine ⟨_, hcl, ?_⟩; omega
  · -- `K₅ - e`: 3 even vertices `E`, pick `e₃ ∈ B₀` if `B₀.Nonempty`, else any `e₃ ∈ E`!
    obtain ⟨hcard, oa, ob, hoab, hnadj, hfull⟩ := hK5me
    have hE_card : ((Finset.univ.erase oa).erase ob).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hoab.symm, Finset.mem_univ ob⟩),
        Finset.card_erase_of_mem (Finset.mem_univ oa), Finset.card_univ, hcard]
    let E : Finset V := (Finset.univ.erase oa).erase ob
    have hE_c : E.card = 3 := hE_card
    have hB0_sub_E : B₀ ⊆ E := by
      intro v hv
      have hev := hB₀ v hv
      have hdeg := isK5MinusE_degree hcard hoab hnadj hfull v
      by_cases ho : v = oa ∨ v = ob
      · rw [if_pos ho] at hdeg; rw [hdeg] at hev; exact absurd hev (by decide)
      · push Not at ho
        exact Finset.mem_erase.mpr ⟨ho.2, Finset.mem_erase.mpr ⟨ho.1, Finset.mem_univ v⟩⟩
    obtain ⟨e₃, he3E, he3B0⟩ : ∃ e₃ ∈ E, (B₀.Nonempty → e₃ ∈ B₀) := by
      by_cases hne : B₀.Nonempty
      · obtain ⟨e₃, he3⟩ := hne; exact ⟨e₃, hB0_sub_E he3, fun _ => he3⟩
      · obtain ⟨e₃, he3⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
        exact ⟨e₃, he3, fun h => absurd h hne⟩
    have hrem : (E.erase e₃).card = 2 := by
      rw [Finset.card_erase_of_mem he3E, hE_card]
    obtain ⟨e₁, e₂, he12, hpair⟩ := Finset.card_eq_two.mp hrem
    have hmemE : ∀ x ∈ E, x ≠ oa ∧ x ≠ ob := fun x hx => by
      simp only [E, Finset.mem_erase, Finset.mem_univ, and_true] at hx; exact ⟨hx.2, hx.1⟩
    have he1_in : e₁ ∈ E.erase e₃ := hpair ▸ Finset.mem_insert_self e₁ {e₂}
    have he2_in : e₂ ∈ E.erase e₃ := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
    have he13 : e₁ ≠ e₃ := (Finset.mem_erase.mp he1_in).1
    have he23 : e₂ ≠ e₃ := (Finset.mem_erase.mp he2_in).1
    obtain ⟨hoae1, hobe1⟩ := hmemE e₁ (Finset.mem_erase.mp he1_in).2
    obtain ⟨hoae2, hobe2⟩ := hmemE e₂ (Finset.mem_erase.mp he2_in).2
    obtain ⟨hoae3, hobe3⟩ := hmemE e₃ he3E
    have hK5md := K5MinusE_clean_decomp1 hcard hoab hnadj hfull
      hoae1.symm hoae2.symm hoae3.symm hobe1.symm hobe2.symm hobe3.symm he12 he13 he23
    dsimp only at hK5md
    obtain ⟨hcl, hsupp, _, _, _⟩ := hK5md
    generalize hL_eq : ([mkP2 _ _ _, mkP4 _ _ _ _ _ _ _ _ _ _, mkP3 _ _ _ _ _ _] : List (PathPiece G)) = L at hcl hsupp
    clear hL_eq
    have hcard_B0 : B₀.card ≤ 3 := (Finset.card_le_card hB0_sub_E).trans (le_of_eq hE_card)
    have hle : (B₀ ∩ evenSupport G L).card ≤ B₀.card - 1 := by
      by_cases hne : B₀.Nonempty
      · have hsub : B₀ ∩ evenSupport G L ⊆ B₀.erase e₃ := by
          intro x hx
          rw [Finset.mem_inter, hsupp, Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_erase.mpr ⟨?_, hx.1⟩
          rcases hx.2 with rfl | rfl
          · exact he13
          · exact he23
        have h1 := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (he3B0 hne)] at h1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    constructor
    · intro hnot
      refine ⟨_, hcl, ?_⟩
      have hlt3 : B₀.card < 3 := by
        by_contra hge
        apply hnot
        refine ⟨Or.inr (Or.inr ⟨hcard, oa, ob, hoab, hnadj, hfull⟩), fun v hev => ?_⟩
        have hvE : v ∈ E := by
          have hdeg := isK5MinusE_degree hcard hoab hnadj hfull v
          by_cases ho : v = oa ∨ v = ob
          · rw [if_pos ho] at hdeg; rw [hdeg] at hev; exact absurd hev (by decide)
          · push Not at ho
            exact Finset.mem_erase.mpr ⟨ho.2, Finset.mem_erase.mpr ⟨ho.1, Finset.mem_univ v⟩⟩
        have hEq : B₀ = E := Finset.eq_of_subset_of_card_le hB0_sub_E (by omega)
        rwa [hEq]
      omega
    · refine ⟨_, hcl, ?_⟩; omega

/-! ## 4. All Connected Graphs on `n ≤ 5` Vertices (`halfCleanExc_of_card_le_five`) -/

/-- Helper: every cycle `C` in `evenSubgraph G` has at least 3 distinct vertices, each with `deg_G ≥ 2` and `Even (deg_G)`. -/
private lemma cycle_in_evenSubgraph_three_verts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₀ : V} {C : (evenSubgraph G).Walk v₀ v₀} (hC : C.IsCycle) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      G.Adj a b ∧ G.Adj b c ∧
      Even (G.degree a) ∧ Even (G.degree b) ∧ Even (G.degree c) ∧
      2 ≤ G.degree a ∧ 2 ≤ G.degree b ∧ 2 ≤ G.degree c := by
  have hlen : 3 ≤ C.length := hC.three_le_length
  cases hC_eq : C with
  | nil => simp [hC_eq] at hlen
  | @cons _ b _ hab rest1 =>
    cases hr1 : rest1 with
    | nil => simp [hC_eq, hr1] at hlen
    | @cons _ c _ hbc rest2 =>
      have hpath : (Walk.cons hbc rest2).IsPath := by
        have hp := (hC_eq ▸ hC).support_nodup
        rw [Walk.isPath_def]
        simpa [hr1, Walk.support_cons] using hp
      have hab_ne : v₀ ≠ b := hab.1.ne
      have hbc_ne : b ≠ c := hbc.1.ne
      have hac_ne : v₀ ≠ c := by
        intro heq; subst heq
        have hnd := (hC_eq ▸ hC).isTrail.edges_nodup
        rw [Walk.edges_cons, hr1, Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inl Sym2.eq_swap)
      have hdeg2 : ∀ z ∈ C.support, 2 ≤ G.degree z := by
        intro z hz
        let C' := C.rotate z hz
        have hC' : C'.IsCycle := hC.rotate hz
        have hlen' := hC'.three_le_length
        cases h1 : C' with
        | nil => simp [h1] at hlen'
        | @cons _ w₁ _ hw1 r1 =>
          cases h2 : r1.reverse with
          | nil =>
            have : r1.length = 0 := by rw [← Walk.length_reverse, h2]; rfl
            simp [h1, this] at hlen'
          | @cons _ w₂ _ hw2 _ =>
            have hne12 : w₁ ≠ w₂ := by
              intro heq; subst heq
              have hnd := (h1 ▸ hC').isTrail.edges_nodup
              rw [Walk.edges_cons, List.nodup_cons] at hnd
              have hmem : s(z, w₁) ∈ r1.edges := by
                rw [← List.mem_reverse, ← Walk.edges_reverse, h2, Walk.edges_cons]
                exact List.mem_cons_self
              exact hnd.1 hmem
            rw [← G.card_neighborFinset_eq_degree]
            have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset z := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [mem_neighborFinset]
              rcases hx with rfl | rfl; exact hw1.1; exact hw2.1
            have hle := Finset.card_le_card hsub
            rwa [Finset.card_pair hne12] at hle
      refine ⟨v₀, b, c, hab_ne, hac_ne, hbc_ne, hab.1, hbc.1,
        hab.2.1, hab.2.2, hbc.2.2,
        hdeg2 v₀ (by rw [hC_eq]; simp),
        hdeg2 b (by rw [hC_eq, hr1]; simp),
        hdeg2 c (by rw [hC_eq, hr1]; simp)⟩

/-- Helper: `C₄` (`4`-cycle) has `HasCleanPair`. -/
private lemma hasCleanPair_C4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 4) {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (ha01 : G.Adj v₀ v₁) (ha12 : G.Adj v₁ v₂) (ha23 : G.Adj v₂ v₃) (ha30 : G.Adj v₃ v₀)
    (hn02 : ¬G.Adj v₀ v₂) (hn13 : ¬G.Adj v₁ v₃) :
    HasCleanPair G := by
  have hexh : ∀ x : V, x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ := by
    have hu : ({v₀, v₁, v₂, v₃} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23, hcard]
    intro x; have hx : x ∈ ({v₀, v₁, v₂, v₃} : Finset V) := hu ▸ Finset.mem_univ x; simpa using hx
  have hdeg2 : ∀ x : V, G.degree x = 2 := by
    intro x
    rw [← G.card_neighborFinset_eq_degree]
    rcases hexh x with hx | hx | hx | hx <;> rw [hx]
    · have hnb : G.neighborFinset v₀ = {v₁, v₃} := by
        ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; rcases hexh z with rfl | rfl | rfl | rfl
          · exact absurd rfl hz.ne
          · exact Or.inl rfl
          · exact absurd hz hn02
          · exact Or.inr rfl
        · rintro (rfl | rfl); exact ha01; exact ha30.symm
      rw [hnb, Finset.card_pair h13]
    · have hnb : G.neighborFinset v₁ = {v₀, v₂} := by
        ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; rcases hexh z with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hz.ne
          · exact Or.inr rfl
          · exact absurd hz hn13
        · rintro (rfl | rfl); exact ha01.symm; exact ha12
      rw [hnb, Finset.card_pair h02]
    · have hnb : G.neighborFinset v₂ = {v₁, v₃} := by
        ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; rcases hexh z with rfl | rfl | rfl | rfl
          · exact absurd hz.symm hn02
          · exact Or.inl rfl
          · exact absurd rfl hz.ne
          · exact Or.inr rfl
        · rintro (rfl | rfl); exact ha12.symm; exact ha23
      rw [hnb, Finset.card_pair h13]
    · have hnb : G.neighborFinset v₃ = {v₀, v₂} := by
        ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; rcases hexh z with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz.symm hn13
          · exact Or.inr rfl
          · exact absurd rfl hz.ne
        · rintro (rfl | rfl); exact ha30; exact ha23.symm
      rw [hnb, Finset.card_pair h02]
  let A1 := mkP2 ha01 ha12 h02
  let A2 := mkP2 ha30.symm ha23.symm h02
  let B1 := mkP2 ha12 ha23 h13
  let B2 := mkP2 ha01.symm ha30.symm h13
  have hmk : ∀ (p q r s : V) (h1 : G.Adj p q) (h2 : G.Adj q r) (h3 : G.Adj r s) (h4 : G.Adj s p)
      (hpr : p ≠ r) (hqs : q ≠ s) (hnp : ¬G.Adj p r) (hnq : ¬G.Adj q s)
      (he : ∀ x : V, x = p ∨ x = q ∨ x = r ∨ x = s),
      IsCleanDecomp G [mkP2 h1 h2 hpr, mkP2 h4.symm h3.symm hpr] ∧
      evenSupport G [mkP2 h1 h2 hpr, mkP2 h4.symm h3.symm hpr] = {p, r} := by
    intro p q r s h1 h2 h3 h4 hpr hqs hnp hnq he
    have hpq : p ≠ q := h1.ne; have hqr : q ≠ r := h2.ne
    have hrs : r ≠ s := h3.ne; have hsp : s ≠ p := h4.ne
    let X := mkP2 h1 h2 hpr; let Y := mkP2 h4.symm h3.symm hpr
    have hXe : X.walk.toSubgraph.edgeSet = {s(p, q), s(q, r)} := mkP2_edgeSet _ _ _
    have hYe : Y.walk.toSubgraph.edgeSet = {s(p, s), s(s, r)} := mkP2_edgeSet _ _ _
    have hpd : PairwiseEdgeDisj [X, Y] := pairwiseEdgeDisj_two (by
      rw [hXe, hYe, Set.disjoint_left]
      rintro e (rfl | rfl) (h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    have hu : edgeUnion [X, Y] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, hXe, hYe]
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ((h | h) | (h | h)) <;> rcases sym2_eq_iff_or.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
        · exact h1
        · exact h1.symm
        · exact h2
        · exact h2.symm
        · exact h4.symm
        · exact h4
        · exact h3.symm
        · exact h3
      · intro hxy
        rcases he x with rfl | rfl | rfl | rfl <;> rcases he y with rfl | rfl | rfl | rfl
        · exact absurd rfl hxy.ne
        · exact Or.inl (Or.inl rfl)
        · exact absurd hxy hnp
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact absurd rfl hxy.ne
        · exact Or.inl (Or.inr rfl)
        · exact absurd hxy hnq
        · exact absurd hxy.symm hnp
        · exact Or.inl (Or.inr Sym2.eq_swap)
        · exact absurd rfl hxy.ne
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact absurd hxy.symm hnq
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hxy.ne
    have hend : ∀ z : V, endCount [X, Y] z = if z = p ∨ z = r then 2 else 0 := by
      intro z; simp only [endCount, X, Y, mkP2, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      split_ifs <;> omega
    refine ⟨⟨⟨hpd, hu⟩, fun z hodd => by rw [hdeg2 z] at hodd; exact absurd hodd (by decide),
      fun z _ => by rw [hend z]; split_ifs <;> simp⟩, ?_⟩
    ext z; rw [mem_evenSupport, hend z, Finset.mem_insert, Finset.mem_singleton]
    have hev : Even (G.degree z) := ⟨1, hdeg2 z⟩
    simp only [hev, true_and]; split_ifs with h <;> simp [h]
  obtain ⟨hA_cl, hA_s⟩ := hmk v₀ v₁ v₂ v₃ ha01 ha12 ha23 ha30 h02 h13 hn02 hn13 hexh
  obtain ⟨hB_cl, hB_s⟩ := hmk v₁ v₂ v₃ v₀ ha12 ha23 ha30 ha01 h13 h02.symm hn13 (fun h => hn02 h.symm)
    (fun x => by rcases hexh x with h | h | h | h <;> tauto)
  refine ⟨[A1, A2], [B1, B2], hA_cl, hB_cl, ?_⟩
  rw [hA_s, hB_s, Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
  · exact h01 h
  · exact h03 h
  · exact h12 h.symm
  · exact h23 h

/-- Helper: `C₅` (`5`-cycle) has `HasCleanPair`. -/
private lemma hasCleanPair_C5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hE : G.edgeSet = {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₄), s(v₄, v₀)}) :
    HasCleanPair G := by
  have hadj : ∀ x y : V, G.Adj x y ↔
      s(x, y) = s(v₀, v₁) ∨ s(x, y) = s(v₁, v₂) ∨ s(x, y) = s(v₂, v₃) ∨
      s(x, y) = s(v₃, v₄) ∨ s(x, y) = s(v₄, v₀) := fun x y => by
    change s(x, y) ∈ G.edgeSet ↔ _; rw [hE]; simp
  have ha01 : G.Adj v₀ v₁ := (hadj _ _).mpr (Or.inl rfl)
  have ha12 : G.Adj v₁ v₂ := (hadj _ _).mpr (Or.inr (Or.inl rfl))
  have ha23 : G.Adj v₂ v₃ := (hadj _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have ha34 : G.Adj v₃ v₄ := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have ha40 : G.Adj v₄ v₀ := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hdeg2 : ∀ x : V, G.degree x = 2 := by
    intro x
    have hpair : ∀ a b : V, a ≠ b → (∀ z, G.Adj x z ↔ z = a ∨ z = b) → G.degree x = 2 := by
      intro a b hab hiff
      rw [← G.card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset x = {a, b} := by
        ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; exact hiff z
      rw [hnb, Finset.card_pair hab]
    rcases card5_exhaust hcard h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 x with
      rfl | rfl | rfl | rfl | rfl
    · refine hpair v₁ v₄ h14 (fun z => ?_)
      rw [hadj]; constructor
      · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                | exact absurd hA h01 | exact absurd hA h02 | exact absurd hA h03
                | exact absurd hA h04 | exact absurd hB h01 | exact absurd hB h02
                | exact absurd hB h03 | exact absurd hB h04
      · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · refine hpair v₀ v₂ h02 (fun z => ?_)
      rw [hadj]; constructor
      · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                | exact absurd hA h01.symm | exact absurd hA h12 | exact absurd hA h13
                | exact absurd hA h14 | exact absurd hB h01.symm | exact absurd hB h12
                | exact absurd hB h13 | exact absurd hB h14
      · rintro (rfl | rfl); exact Or.inl Sym2.eq_swap; exact Or.inr (Or.inl rfl)
    · refine hpair v₁ v₃ h13 (fun z => ?_)
      rw [hadj]; constructor
      · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                | exact absurd hA h02.symm | exact absurd hA h12.symm | exact absurd hA h23
                | exact absurd hA h24 | exact absurd hB h02.symm | exact absurd hB h12.symm
                | exact absurd hB h23 | exact absurd hB h24
      · rintro (rfl | rfl); exact Or.inr (Or.inl Sym2.eq_swap); exact Or.inr (Or.inr (Or.inl rfl))
    · refine hpair v₂ v₄ h24 (fun z => ?_)
      rw [hadj]; constructor
      · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                | exact absurd hA h03.symm | exact absurd hA h13.symm | exact absurd hA h23.symm
                | exact absurd hA h34 | exact absurd hB h03.symm | exact absurd hB h13.symm
                | exact absurd hB h23.symm | exact absurd hB h34
      · rintro (rfl | rfl); exact Or.inr (Or.inr (Or.inl Sym2.eq_swap)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine hpair v₃ v₀ h03.symm (fun z => ?_)
      rw [hadj]; constructor
      · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                | exact absurd hA h04.symm | exact absurd hA h14.symm | exact absurd hA h24.symm
                | exact absurd hA h34.symm | exact absurd hB h04.symm | exact absurd hB h14.symm
                | exact absurd hB h24.symm | exact absurd hB h34.symm
      · rintro (rfl | rfl); exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  let A1 := mkP2 ha01 ha12 h02
  let A2 := mkP3 ha40.symm ha34.symm ha23.symm h03 h02 h24.symm
  let B1 := mkP2 ha12 ha23 h13
  let B2 := mkP3 ha01.symm ha40.symm ha34.symm h14 h13 h03
  have hA : IsCleanDecomp G [A1, A2] ∧ evenSupport G [A1, A2] = {v₀, v₂} := by
    have h1e : A1.walk.toSubgraph.edgeSet = {s(v₀, v₁), s(v₁, v₂)} := mkP2_edgeSet _ _ _
    have h2e : A2.walk.toSubgraph.edgeSet = {s(v₀, v₄), s(v₄, v₃), s(v₃, v₂)} := mkP3_edgeSet _ _ _ _ _ _
    have hpd : PairwiseEdgeDisj [A1, A2] := pairwiseEdgeDisj_two (by
      rw [h1e, h2e, Set.disjoint_left]
      rintro e (rfl | rfl) (h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    have hu : edgeUnion [A1, A2] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, h1e, h2e, hE]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := v₀) (b := v₄), Sym2.eq_swap (a := v₄) (b := v₃), Sym2.eq_swap (a := v₃) (b := v₂)]
      tauto
    have hend : ∀ z : V, endCount [A1, A2] z = if z = v₀ ∨ z = v₂ then 2 else 0 := by
      intro z; simp only [endCount, A1, A2, mkP2, mkP3, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      split_ifs <;> omega
    refine ⟨⟨⟨hpd, hu⟩, fun z hodd => by rw [hdeg2 z] at hodd; exact absurd hodd (by decide),
      fun z _ => by rw [hend z]; split_ifs <;> simp⟩, ?_⟩
    ext z; rw [mem_evenSupport, hend z, Finset.mem_insert, Finset.mem_singleton]
    have hev : Even (G.degree z) := ⟨1, hdeg2 z⟩
    simp only [hev, true_and]; split_ifs with h <;> simp [h]
  have hB : IsCleanDecomp G [B1, B2] ∧ evenSupport G [B1, B2] = {v₁, v₃} := by
    have h1e : B1.walk.toSubgraph.edgeSet = {s(v₁, v₂), s(v₂, v₃)} := mkP2_edgeSet _ _ _
    have h2e : B2.walk.toSubgraph.edgeSet = {s(v₁, v₀), s(v₀, v₄), s(v₄, v₃)} := mkP3_edgeSet _ _ _ _ _ _
    have hpd : PairwiseEdgeDisj [B1, B2] := pairwiseEdgeDisj_two (by
      rw [h1e, h2e, Set.disjoint_left]
      rintro e (rfl | rfl) (h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    have hu : edgeUnion [B1, B2] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, h1e, h2e, hE]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := v₁) (b := v₀), Sym2.eq_swap (a := v₀) (b := v₄), Sym2.eq_swap (a := v₄) (b := v₃)]
      tauto
    have hend : ∀ z : V, endCount [B1, B2] z = if z = v₁ ∨ z = v₃ then 2 else 0 := by
      intro z; simp only [endCount, B1, B2, mkP2, mkP3, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      split_ifs <;> omega
    refine ⟨⟨⟨hpd, hu⟩, fun z hodd => by rw [hdeg2 z] at hodd; exact absurd hodd (by decide),
      fun z _ => by rw [hend z]; split_ifs <;> simp⟩, ?_⟩
    ext z; rw [mem_evenSupport, hend z, Finset.mem_insert, Finset.mem_singleton]
    have hev : Even (G.degree z) := ⟨1, hdeg2 z⟩
    simp only [hev, true_and]; split_ifs with h <;> simp [h]
  refine ⟨[A1, A2], [B1, B2], hA.1, hB.1, ?_⟩
  rw [hA.2, hB.2, Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
  · exact h01 h
  · exact h03 h
  · exact h12 h.symm
  · exact h23 h

/-- Helper for `n = 5` graphs with a universal vertex `u` (`deg(u) = 4`):
since `G[V \ {u}]` has 4 vertices, classify `G[V \ {u}]` by its number of edges (`0..6`):
- 0 edges (star) → `IsEvenForest G`
- 1 edge (`(1,1,2,2,4)`) → explicit `HasCleanPair`!
- 2 edges: either 2 disjoint edges (bowtie `(2,2,2,2,4)` → explicit `HasCleanPair`!) or `P₃` (`(1,2,2,3,4)` → `IsEvenForest G`!)
- 3 edges: either `K₃ + iso` (`(1,3,3,3,4)` → `IsEvenForest`!), `K_{1,3}` (`(2,2,2,4,4)` → explicit `HasCleanPair`!), or `P₄` (`(2,2,3,3,4)` → `IsEvenForest`!)
- 4 edges: either `C₄` (`(3,3,3,3,4)` → `IsEvenForest`!) or paw (`(2,3,3,4,4)` → explicit `HasCleanPair`!)
- 5 edges: `K₅ - e` → `IsExcGraph G`!
- 6 edges: `K₅` → `IsExcGraph G`! -/
private lemma hasCleanPair_5_tri_two_leaves {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {u a b x y : V}
    (hua : u ≠ a) (hub : u ≠ b) (hux : u ≠ x) (huy : u ≠ y)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (hE : G.edgeSet = {s(u, a), s(u, b), s(u, x), s(u, y), s(a, b)}) :
    HasCleanPair G := by
  have hadj : ∀ p q : V, G.Adj p q ↔
      s(p, q) = s(u, a) ∨ s(p, q) = s(u, b) ∨ s(p, q) = s(u, x) ∨ s(p, q) = s(u, y) ∨ s(p, q) = s(a, b) :=
    fun p q => by change s(p, q) ∈ G.edgeSet ↔ _; rw [hE]; simp
  have hau : G.Adj u a := (hadj _ _).mpr (Or.inl rfl)
  have hbu : G.Adj u b := (hadj _ _).mpr (Or.inr (Or.inl rfl))
  have hxu : G.Adj u x := (hadj _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hyu : G.Adj u y := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hab' : G.Adj a b := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hdeg : ∀ v : V, G.degree v = if v = u then 4 else if v = a ∨ v = b then 2 else 1 := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    rcases card5_exhaust hcard hua hub hux huy hab hax hay hbx hby hxy v with
      hv | hv | hv | hv | hv <;> rw [hv]
    · have hnb : G.neighborFinset u = {a, b, x, y} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr (Or.inl hB) | exact Or.inr (Or.inr (Or.inl hB))
                  | exact Or.inr (Or.inr (Or.inr hB)) | exact absurd hA hua | exact absurd hA hub
                  | exact absurd hA hux | exact absurd hA huy
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rw [hnb, Finset.card_insert_of_notMem (by simp [hab, hax, hay]),
        Finset.card_insert_of_notMem (by simp [hbx, hby]), Finset.card_pair hxy]; simp
    · have hnb : G.neighborFinset a = {u, b} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA hua.symm | exact absurd hA hab | exact absurd hA hax
                  | exact absurd hA hay
        · rintro (rfl | rfl); exact Or.inl Sym2.eq_swap; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rw [hnb, Finset.card_pair hub]; simp [hua.symm]
    · have hnb : G.neighborFinset b = {u, a} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA hub.symm | exact absurd hA hab.symm | exact absurd hA hbx
                  | exact absurd hA hby
        · rintro (rfl | rfl); exact Or.inr (Or.inl Sym2.eq_swap); exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      rw [hnb, Finset.card_pair hua]; simp [hub.symm]
    · have hnb : G.neighborFinset x = {u} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact hB | exact hA | exact absurd hA hux.symm | exact absurd hA hax.symm
                  | exact absurd hA hbx.symm
        · rintro rfl; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      rw [hnb, Finset.card_singleton]; simp [hux.symm, hax.symm, hbx.symm]
    · have hnb : G.neighborFinset y = {u} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact hB | exact hA | exact absurd hA huy.symm | exact absurd hA hay.symm
                  | exact absurd hA hby.symm
        · rintro rfl; exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      rw [hnb, Finset.card_singleton]; simp [huy.symm, hay.symm, hby.symm]
  -- `L₁ = [[x-u-a-b], [y-u-b]]` (`evenSupport = {b}`), `L₂ = [[x-u-b-a], [y-u-a]]` (`evenSupport = {a}`)!
  have hmk : ∀ (p q : V) (hup : G.Adj u p) (huq : G.Adj u q) (hpq : G.Adj p q)
      (hpx : x ≠ p) (hqx : x ≠ q) (hpy : y ≠ p) (hqy : y ≠ q)
      (hEq : {s(u, p), s(u, q), s(u, x), s(u, y), s(p, q)} = G.edgeSet)
      (hdeg_pq : p = a ∧ q = b ∨ p = b ∧ q = a),
      IsCleanDecomp G [mkP3 hxu.symm hup hpq hpx hqx huq.ne, mkP2 hyu.symm huq hqy] ∧
      evenSupport G [mkP3 hxu.symm hup hpq hpx hqx huq.ne, mkP2 hyu.symm huq hqy] = {q} := by
    intro p q hup huq hpq hpx hqx hpy hqy hEq hdeg_pq
    let P1 := mkP3 hxu.symm hup hpq hpx hqx huq.ne
    let P2 := mkP2 hyu.symm huq hqy
    have h1e : P1.walk.toSubgraph.edgeSet = {s(x, u), s(u, p), s(p, q)} := mkP3_edgeSet _ _ _ _ _ _
    have h2e : P2.walk.toSubgraph.edgeSet = {s(y, u), s(u, q)} := mkP2_edgeSet _ _ _
    have hup_ne : u ≠ p := hup.ne
    have huq_ne : u ≠ q := huq.ne
    have hpq_ne : p ≠ q := hpq.ne
    have hpd : PairwiseEdgeDisj [P1, P2] := pairwiseEdgeDisj_two (by
      rw [h1e, h2e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl) (h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    have hu : edgeUnion [P1, P2] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, h1e, h2e, ← hEq]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := x) (b := u), Sym2.eq_swap (a := y) (b := u)]
      tauto
    have hqu : q ≠ u := huq.ne.symm
    have hend : ∀ z : V, endCount [P1, P2] z =
        if z = q then 2 else if z = x ∨ z = y then 1 else 0 := by
      intro z
      simp only [endCount, P1, P2, mkP3, mkP2, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      by_cases hzq : z = q
      · subst hzq; simp [hqx.symm, hqy.symm]
      · by_cases hzx : z = x
        · subst hzx; simp [hqx, hxy]
        · by_cases hzy : z = y
          · subst hzy; simp [hqy, hxy.symm]
          · simp [hzq, hzx, hzy]
    have hcl : IsCleanDecomp G [P1, P2] := by
      refine ⟨⟨hpd, hu⟩, ?_, ?_⟩
      · intro z hodd
        rw [hdeg z] at hodd
        rw [hend z]
        rcases card5_exhaust hcard hua hub hux huy hab hax hay hbx hby hxy z with
          hz | hz | hz | hz | hz <;> rw [hz] at hodd ⊢
        · simp only [↓reduceIte] at hodd; exact absurd hodd (by decide)
        · simp only [hua.symm, ↓reduceIte, true_or] at hodd; exact absurd hodd (by decide)
        · simp only [hub.symm, ↓reduceIte, or_true] at hodd; exact absurd hodd (by decide)
        · simp [hqx]
        · simp [hqy]
      · intro z hev
        rw [hdeg z] at hev
        rw [hend z]
        rcases card5_exhaust hcard hua hub hux huy hab hax hay hbx hby hxy z with
          hz | hz | hz | hz | hz <;> rw [hz] at hev ⊢
        · simp [hqu.symm, hux, huy]
        · by_cases h : a = q <;> simp [h, hax, hay]
        · by_cases h : b = q <;> simp [h, hbx, hby]
        · simp [hux.symm, hax.symm, hbx.symm] at hev
        · simp [huy.symm, hay.symm, hby.symm] at hev
    refine ⟨hcl, ?_⟩
    ext z; rw [mem_evenSupport, hend z, hdeg z, Finset.mem_singleton]
    rcases hdeg_pq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [hq]
      by_cases hzb : z = b
      · subst hzb; simp [hub.symm, show Even 2 from ⟨1, rfl⟩]
      · simp only [hzb, ↓reduceIte, iff_false]
        rintro ⟨_, h2⟩; split_ifs at h2 <;> omega
    · rw [hq]
      by_cases hza : z = a
      · subst hza; simp [hua.symm, show Even 2 from ⟨1, rfl⟩]
      · simp only [hza, ↓reduceIte, iff_false]
        rintro ⟨_, h2⟩; split_ifs at h2 <;> omega
  obtain ⟨h1_cl, h1_s⟩ := hmk a b hau hbu hab' hax.symm hbx.symm hay.symm hby.symm hE.symm (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨h2_cl, h2_s⟩ := hmk b a hbu hau hab'.symm hbx.symm hax.symm hby.symm hay.symm (by
    rw [hE]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_swap (a := b) (b := a)]; tauto)
    (Or.inr ⟨rfl, rfl⟩)
  refine ⟨_, _, h1_cl, h2_cl, ?_⟩
  rw [h1_s, h2_s, Finset.disjoint_singleton]
  exact hab.symm

/-- Helper for bowtie `(2,2,2,2,4)` on 5 vertices: `HasCleanPair G`. -/
private lemma hasCleanPair_5_bowtie {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {u a b c d : V}
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hE : G.edgeSet = {s(u, a), s(u, b), s(u, c), s(u, d), s(a, b), s(c, d)}) :
    HasCleanPair G := by
  have hadj : ∀ p q : V, G.Adj p q ↔
      s(p, q) = s(u, a) ∨ s(p, q) = s(u, b) ∨ s(p, q) = s(u, c) ∨ s(p, q) = s(u, d) ∨
      s(p, q) = s(a, b) ∨ s(p, q) = s(c, d) :=
    fun p q => by change s(p, q) ∈ G.edgeSet ↔ _; rw [hE]; simp
  have hua' : G.Adj u a := (hadj _ _).mpr (Or.inl rfl)
  have hub' : G.Adj u b := (hadj _ _).mpr (Or.inr (Or.inl rfl))
  have huc' : G.Adj u c := (hadj _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hud' : G.Adj u d := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hab' : G.Adj a b := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hcd' : G.Adj c d := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hdeg_ev : ∀ v : V, Even (G.degree v) := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    rcases card5_exhaust hcard hua hub huc hud hab hac had hbc hbd hcd v with
      hv | hv | hv | hv | hv <;> rw [hv]
    · have hnb : G.neighborFinset u = {a, b, c, d} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr (Or.inl hB) | exact Or.inr (Or.inr (Or.inl hB))
                  | exact Or.inr (Or.inr (Or.inr hB)) | exact absurd hA hua | exact absurd hA hub
                  | exact absurd hA huc | exact absurd hA hud
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rw [hnb, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]; exact ⟨2, rfl⟩
    · have hnb : G.neighborFinset a = {u, b} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA hua.symm | exact absurd hA hab | exact absurd hA hac | exact absurd hA had
        · rintro (rfl | rfl); exact Or.inl Sym2.eq_swap; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rw [hnb, Finset.card_pair hub]; exact ⟨1, rfl⟩
    · have hnb : G.neighborFinset b = {u, a} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA hub.symm | exact absurd hA hab.symm | exact absurd hA hbc | exact absurd hA hbd
        · rintro (rfl | rfl); exact Or.inr (Or.inl Sym2.eq_swap); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      rw [hnb, Finset.card_pair hua]; exact ⟨1, rfl⟩
    · have hnb : G.neighborFinset c = {u, d} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA huc.symm | exact absurd hA hac.symm | exact absurd hA hbc.symm | exact absurd hA hcd
        · rintro (rfl | rfl); exact Or.inr (Or.inr (Or.inl Sym2.eq_swap)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rw [hnb, Finset.card_pair hud]; exact ⟨1, rfl⟩
    · have hnb : G.neighborFinset d = {u, c} := by
        ext z; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA hud.symm | exact absurd hA had.symm | exact absurd hA hbd.symm | exact absurd hA hcd.symm
        · rintro (rfl | rfl); exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      rw [hnb, Finset.card_pair huc]; exact ⟨1, rfl⟩
  -- `L₁ = [[a-b-u-c], [a-u-d-c]]` (`evenSupport = {a, c}`), `L₂ = [[b-a-u-d], [b-u-c-d]]` (`evenSupport = {b, d}`)!
  have hmk : ∀ (p q r s : V) (hup : G.Adj u p) (huq : G.Adj u q) (hur : G.Adj u r) (hus : G.Adj u s)
      (hpq : G.Adj p q) (hrs : G.Adj r s)
      (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
      (hEq : {s(u, p), s(u, q), s(u, r), s(u, s), s(p, q), s(r, s)} = G.edgeSet),
      IsCleanDecomp G [mkP3 hpq huq.symm hur hup.ne.symm hpr hqr,
        mkP3 hup.symm hus hrs.symm hps hpr hur.ne] ∧
      evenSupport G [mkP3 hpq huq.symm hur hup.ne.symm hpr hqr,
        mkP3 hup.symm hus hrs.symm hps hpr hur.ne] = {p, r} := by
    intro p q r s hup huq hur hus hpq hrs hpr hps hqr hqs hEq
    let P1 := mkP3 hpq huq.symm hur hup.ne.symm hpr hqr
    let P2 := mkP3 hup.symm hus hrs.symm hps hpr hur.ne
    have h1e : P1.walk.toSubgraph.edgeSet = {s(p, q), s(q, u), s(u, r)} := mkP3_edgeSet _ _ _ _ _ _
    have h2e : P2.walk.toSubgraph.edgeSet = {s(p, u), s(u, s), s(s, r)} := mkP3_edgeSet _ _ _ _ _ _
    have hup_ne : u ≠ p := hup.ne; have huq_ne : u ≠ q := huq.ne
    have hur_ne : u ≠ r := hur.ne; have hus_ne : u ≠ s := hus.ne
    have hpq_ne : p ≠ q := hpq.ne; have hrs_ne : r ≠ s := hrs.ne
    have hpd : PairwiseEdgeDisj [P1, P2] := pairwiseEdgeDisj_two (by
      rw [h1e, h2e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl) (h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    have hu : edgeUnion [P1, P2] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, h1e, h2e, ← hEq]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := q) (b := u), Sym2.eq_swap (a := p) (b := u), Sym2.eq_swap (a := s) (b := r)]
      tauto
    have hend : ∀ z : V, endCount [P1, P2] z = if z = p ∨ z = r then 2 else 0 := by
      intro z; simp only [endCount, P1, P2, mkP3, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      split_ifs <;> omega
    refine ⟨⟨⟨hpd, hu⟩, fun z hodd => absurd (hdeg_ev z) (Nat.not_even_iff_odd.mpr hodd),
      fun z _ => by rw [hend z]; split_ifs <;> simp⟩, ?_⟩
    ext z; rw [mem_evenSupport, hend z, Finset.mem_insert, Finset.mem_singleton]
    simp only [hdeg_ev z, true_and]; split_ifs with h <;> simp [h]
  obtain ⟨h1_cl, h1_s⟩ := hmk a b c d hua' hub' huc' hud' hab' hcd' hac had hbc hbd hE.symm
  obtain ⟨h2_cl, h2_s⟩ := hmk b a d c hub' hua' hud' huc' hab'.symm hcd'.symm hbd hbc had hac (by
    rw [hE]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := d) (b := c)]; tauto)
  refine ⟨_, _, h1_cl, h2_cl, ?_⟩
  rw [h1_s, h2_s, Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
  · exact hab h
  · exact had h
  · exact hbc h.symm
  · exact hcd h

/-- Helper for `K_{2,3} + e` `(2,2,2,4,4)` on 5 vertices: `HasCleanPair G`. -/
private lemma hasCleanPair_5_K23e {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {u v a b c : V}
    (huv : u ≠ v) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : G.edgeSet = {s(u, v), s(u, a), s(u, b), s(u, c), s(v, a), s(v, b), s(v, c)}) :
    HasCleanPair G := by
  have hadj : ∀ p q : V, G.Adj p q ↔
      s(p, q) = s(u, v) ∨ s(p, q) = s(u, a) ∨ s(p, q) = s(u, b) ∨ s(p, q) = s(u, c) ∨
      s(p, q) = s(v, a) ∨ s(p, q) = s(v, b) ∨ s(p, q) = s(v, c) :=
    fun p q => by change s(p, q) ∈ G.edgeSet ↔ _; rw [hE]; simp
  have huv' : G.Adj u v := (hadj _ _).mpr (Or.inl rfl)
  have hua' : G.Adj u a := (hadj _ _).mpr (Or.inr (Or.inl rfl))
  have hub' : G.Adj u b := (hadj _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have huc' : G.Adj u c := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hva' : G.Adj v a := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hvb' : G.Adj v b := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hvc' : G.Adj v c := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hdeg_ev : ∀ z : V, Even (G.degree z) := by
    intro z
    rw [← G.card_neighborFinset_eq_degree]
    rcases card5_exhaust hcard huv hua hub huc hva hvb hvc hab hac hbc z with
      hz | hz | hz | hz | hz <;> rw [hz]
    · have hnb : G.neighborFinset u = {v, a, b, c} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr (Or.inl hB) | exact Or.inr (Or.inr (Or.inl hB))
                  | exact Or.inr (Or.inr (Or.inr hB)) | exact absurd hA huv | exact absurd hA hua
                  | exact absurd hA hub | exact absurd hA huc
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rw [hnb, Finset.card_insert_of_notMem (by simp [hva, hvb, hvc]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]; exact ⟨2, rfl⟩
    · have hnb : G.neighborFinset v = {u, a, b, c} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr (Or.inl hB) | exact Or.inr (Or.inr (Or.inl hB))
                  | exact Or.inr (Or.inr (Or.inr hB)) | exact absurd hA huv.symm | exact absurd hA hva
                  | exact absurd hA hvb | exact absurd hA hvc
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl Sym2.eq_swap
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      rw [hnb, Finset.card_insert_of_notMem (by simp [hua, hub, huc]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]; exact ⟨2, rfl⟩
    · have hnb : G.neighborFinset a = {u, v} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA hua.symm | exact absurd hA hva.symm | exact absurd hA hab | exact absurd hA hac
        · rintro (rfl | rfl); exact Or.inr (Or.inl Sym2.eq_swap); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      rw [hnb, Finset.card_pair huv]; exact ⟨1, rfl⟩
    · have hnb : G.neighborFinset b = {u, v} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA hub.symm | exact absurd hA hvb.symm | exact absurd hA hab.symm | exact absurd hA hbc
        · rintro (rfl | rfl); exact Or.inr (Or.inr (Or.inl Sym2.eq_swap)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
      rw [hnb, Finset.card_pair huv]; exact ⟨1, rfl⟩
    · have hnb : G.neighborFinset c = {u, v} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA huc.symm | exact absurd hA hvc.symm | exact absurd hA hac.symm | exact absurd hA hbc.symm
        · rintro (rfl | rfl); exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))
      rw [hnb, Finset.card_pair huv]; exact ⟨1, rfl⟩
  -- `L₁ = [[a-u-v-b], [a-v-c-u-b]]` (`evenSupport = {a, b}`)
  -- `L₂ = [[c-u-a-v], [c-v-b-u], [u-v]]` (`evenSupport = {u, v, c}`)
  let A1 := mkP3 hua'.symm huv' hvb' hva.symm hab hub
  let A2 := mkP4 hva'.symm hvc' huc'.symm hub' hac hua.symm hab huv.symm hvb hbc.symm
  let B1 := mkP3 huc'.symm hua' hva'.symm hac.symm hvc.symm huv
  let B2 := mkP3 hvc'.symm hvb' hub'.symm hbc.symm huc.symm huv.symm
  let B3 := mkP1 huv'
  have hA : IsCleanDecomp G [A1, A2] ∧ evenSupport G [A1, A2] = {a, b} := by
    have h1e : A1.walk.toSubgraph.edgeSet = {s(a, u), s(u, v), s(v, b)} := mkP3_edgeSet _ _ _ _ _ _
    have h2e : A2.walk.toSubgraph.edgeSet = {s(a, v), s(v, c), s(c, u), s(u, b)} := mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
    have hpd : PairwiseEdgeDisj [A1, A2] := pairwiseEdgeDisj_two (by
      rw [h1e, h2e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl) (h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    have hu : edgeUnion [A1, A2] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, h1e, h2e, hE]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := a) (b := u), Sym2.eq_swap (a := a) (b := v), Sym2.eq_swap (a := c) (b := u)]
      tauto
    have hend : ∀ z : V, endCount [A1, A2] z = if z = a ∨ z = b then 2 else 0 := by
      intro z; simp only [endCount, A1, A2, mkP3, mkP4, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      split_ifs <;> omega
    refine ⟨⟨⟨hpd, hu⟩, fun z hodd => absurd (hdeg_ev z) (Nat.not_even_iff_odd.mpr hodd),
      fun z _ => by rw [hend z]; split_ifs <;> simp⟩, ?_⟩
    ext z; rw [mem_evenSupport, hend z, Finset.mem_insert, Finset.mem_singleton]
    simp only [hdeg_ev z, true_and]; split_ifs with h <;> simp [h]
  have hB : IsCleanDecomp G [B1, B2, B3] ∧ evenSupport G [B1, B2, B3] = {u, v, c} := by
    have h1e : B1.walk.toSubgraph.edgeSet = {s(c, u), s(u, a), s(a, v)} := mkP3_edgeSet _ _ _ _ _ _
    have h2e : B2.walk.toSubgraph.edgeSet = {s(c, v), s(v, b), s(b, u)} := mkP3_edgeSet _ _ _ _ _ _
    have h3e : B3.walk.toSubgraph.edgeSet = {s(u, v)} := mkP1_edgeSet _
    have h12 : Disjoint B1.walk.toSubgraph.edgeSet B2.walk.toSubgraph.edgeSet := by
      rw [h1e, h2e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl) (h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have h13 : Disjoint B1.walk.toSubgraph.edgeSet B3.walk.toSubgraph.edgeSet := by
      rw [h1e, h3e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl) h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have h23 : Disjoint B2.walk.toSubgraph.edgeSet B3.walk.toSubgraph.edgeSet := by
      rw [h2e, h3e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl) h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have hpd : PairwiseEdgeDisj [B1, B2, B3] := pairwiseEdgeDisj_three h12 h13 h23
    have hu : edgeUnion [B1, B2, B3] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons,
        show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, h1e, h2e, h3e, hE]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := c) (b := u), Sym2.eq_swap (a := a) (b := v),
        Sym2.eq_swap (a := c) (b := v), Sym2.eq_swap (a := b) (b := u)]
      tauto
    have hend : ∀ z : V, endCount [B1, B2, B3] z = if z = u ∨ z = v ∨ z = c then 2 else 0 := by
      intro z
      simp only [endCount, B1, B2, B3, mkP3, mkP1, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      by_cases hzu : z = u
      · subst hzu; simp [huv, huc]
      · by_cases hzv : z = v
        · subst hzv; simp [huv.symm, hvc]
        · by_cases hzc : z = c
          · subst hzc; simp [huc.symm, hvc.symm]
          · simp [hzu, hzv, hzc]
    refine ⟨⟨⟨hpd, hu⟩, fun z hodd => absurd (hdeg_ev z) (Nat.not_even_iff_odd.mpr hodd),
      fun z _ => by rw [hend z]; split_ifs <;> simp⟩, ?_⟩
    ext z; rw [mem_evenSupport, hend z, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    simp only [hdeg_ev z, true_and]; split_ifs with h <;> simp [h]
  refine ⟨[A1, A2], [B1, B2, B3], hA.1, hB.1, ?_⟩
  rw [hA.2, hB.2, Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl | rfl
  · exact hua rfl
  · exact hva rfl
  · exact hac rfl
  · exact hub rfl
  · exact hvb rfl
  · exact hbc rfl

/-- Helper for `K₅ - 2e` `(2,3,3,4,4)` on 5 vertices (missing edges `c-a, c-b`): `HasCleanPair G`. -/
private lemma hasCleanPair_5_K5m2e {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {u v a b c : V}
    (huv : u ≠ v) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : G.edgeSet = {s(u, v), s(u, a), s(u, b), s(u, c), s(v, a), s(v, b), s(v, c), s(a, b)}) :
    HasCleanPair G := by
  have hadj : ∀ p q : V, G.Adj p q ↔
      s(p, q) = s(u, v) ∨ s(p, q) = s(u, a) ∨ s(p, q) = s(u, b) ∨ s(p, q) = s(u, c) ∨
      s(p, q) = s(v, a) ∨ s(p, q) = s(v, b) ∨ s(p, q) = s(v, c) ∨ s(p, q) = s(a, b) :=
    fun p q => by change s(p, q) ∈ G.edgeSet ↔ _; rw [hE]; simp
  have huv' : G.Adj u v := (hadj _ _).mpr (Or.inl rfl)
  have hua' : G.Adj u a := (hadj _ _).mpr (Or.inr (Or.inl rfl))
  have hub' : G.Adj u b := (hadj _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have huc' : G.Adj u c := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hva' : G.Adj v a := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hvb' : G.Adj v b := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hvc' : G.Adj v c := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hab' : G.Adj a b := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  have hdeg : ∀ z : V, G.degree z = if z = a ∨ z = b then 3 else if z = c then 2 else 4 := by
    intro z
    rw [← G.card_neighborFinset_eq_degree]
    rcases card5_exhaust hcard huv hua hub huc hva hvb hvc hab hac hbc z with
      hz | hz | hz | hz | hz <;> rw [hz]
    · have hnb : G.neighborFinset u = {v, a, b, c} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr (Or.inl hB) | exact Or.inr (Or.inr (Or.inl hB))
                  | exact Or.inr (Or.inr (Or.inr hB)) | exact absurd hA huv | exact absurd hA hua
                  | exact absurd hA hub | exact absurd hA huc
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rw [hnb, Finset.card_insert_of_notMem (by simp [hva, hvb, hvc]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]; simp [hua, hub, huc]
    · have hnb : G.neighborFinset v = {u, a, b, c} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr (Or.inl hB) | exact Or.inr (Or.inr (Or.inl hB))
                  | exact Or.inr (Or.inr (Or.inr hB)) | exact absurd hA huv.symm | exact absurd hA hva
                  | exact absurd hA hvb | exact absurd hA hvc
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl Sym2.eq_swap
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      rw [hnb, Finset.card_insert_of_notMem (by simp [hua, hub, huc]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]; simp [hva, hvb, hvc]
    · have hnb : G.neighborFinset a = {u, v, b} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr (Or.inl hB) | exact Or.inr (Or.inr hB)
                  | exact Or.inl hA | exact Or.inr (Or.inl hA) | exact Or.inr (Or.inr hA)
                  | exact absurd hA hua.symm | exact absurd hA hva.symm | exact absurd hA hab | exact absurd hA hac
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      rw [hnb, Finset.card_insert_of_notMem (by simp [huv, hub]), Finset.card_pair hvb]; simp
    · have hnb : G.neighborFinset b = {u, v, a} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr (Or.inl hB) | exact Or.inr (Or.inr hB)
                  | exact Or.inl hA | exact Or.inr (Or.inl hA) | exact Or.inr (Or.inr hA)
                  | exact absurd hA hub.symm | exact absurd hA hvb.symm | exact absurd hA hab.symm | exact absurd hA hbc
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))))
      rw [hnb, Finset.card_insert_of_notMem (by simp [huv, hua]), Finset.card_pair hva]; simp
    · have hnb : G.neighborFinset c = {u, v} := by
        ext w; simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            first | exact Or.inl hB | exact Or.inr hB | exact Or.inl hA | exact Or.inr hA
                  | exact absurd hA huc.symm | exact absurd hA hvc.symm | exact absurd hA hac.symm | exact absurd hA hbc.symm
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))))
      rw [hnb, Finset.card_pair huv]; simp [hac.symm, hbc.symm]
  -- `L₁ = [[c-u-a-v-b], [c-v-u-b-a]]` (`evenSupport = {c}`)
  -- `L₂ = [[a-u-c-v-b], [u-v], [u-b-a-v]]` (`evenSupport = {u, v}`)
  let A1 := mkP4 huc'.symm hua' hva'.symm hvb' hac.symm hvc.symm hbc.symm huv hub hab
  let A2 := mkP4 hvc'.symm huv'.symm hub' hab'.symm huc.symm hbc.symm hac.symm hvb hva hua
  let B1 := mkP4 hua'.symm huc' hvc'.symm hvb' hac hva.symm hab huv hub hbc.symm
  let B2 := mkP1 huv'
  let B3 := mkP3 hub' hab'.symm hva'.symm hua huv hvb.symm
  have hA : IsCleanDecomp G [A1, A2] ∧ evenSupport G [A1, A2] = {c} := by
    have h1e : A1.walk.toSubgraph.edgeSet = {s(c, u), s(u, a), s(a, v), s(v, b)} := mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
    have h2e : A2.walk.toSubgraph.edgeSet = {s(c, v), s(v, u), s(u, b), s(b, a)} := mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
    have hpd : PairwiseEdgeDisj [A1, A2] := pairwiseEdgeDisj_two (by
      rw [h1e, h2e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    have hu : edgeUnion [A1, A2] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, h1e, h2e, hE]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := c) (b := u), Sym2.eq_swap (a := a) (b := v),
        Sym2.eq_swap (a := c) (b := v), Sym2.eq_swap (a := v) (b := u), Sym2.eq_swap (a := b) (b := a)]
      tauto
    have hend : ∀ z : V, endCount [A1, A2] z = if z = c then 2 else if z = a ∨ z = b then 1 else 0 := by
      intro z; simp only [endCount, A1, A2, mkP4, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      by_cases hzc : z = c
      · subst hzc; simp [hac.symm, hbc.symm]
      · by_cases hza : z = a
        · subst hza; simp [hac, hab]
        · by_cases hzb : z = b
          · subst hzb; simp [hbc, hab.symm]
          · simp [hzc, hza, hzb]
    have hcl : IsCleanDecomp G [A1, A2] := by
      refine ⟨⟨hpd, hu⟩, ?_, ?_⟩
      · intro z hodd; rw [hdeg z] at hodd; rw [hend z]
        split_ifs at hodd with hab' hc'
        · rcases hab' with rfl | rfl <;> simp [hac, hbc]
        · exact absurd hodd (by decide)
        · exact absurd hodd (by decide)
      · intro z hev; rw [hdeg z] at hev; rw [hend z]
        split_ifs at hev with hab' hc'
        · exact absurd hev (by decide)
        · simp [hc']
        · simp [hab', hc']
    refine ⟨hcl, ?_⟩
    ext z; rw [mem_evenSupport, hend z, hdeg z, Finset.mem_singleton]
    by_cases hzc : z = c
    · subst hzc; simp [hac.symm, hbc.symm, show Even 2 from ⟨1, rfl⟩]
    · simp only [hzc, ↓reduceIte, iff_false]
      rintro ⟨_, h2⟩; split_ifs at h2 <;> omega
  have hB : IsCleanDecomp G [B1, B2, B3] ∧ evenSupport G [B1, B2, B3] = {u, v} := by
    have h1e : B1.walk.toSubgraph.edgeSet = {s(a, u), s(u, c), s(c, v), s(v, b)} := mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
    have h2e : B2.walk.toSubgraph.edgeSet = {s(u, v)} := mkP1_edgeSet _
    have h3e : B3.walk.toSubgraph.edgeSet = {s(u, b), s(b, a), s(a, v)} := mkP3_edgeSet _ _ _ _ _ _
    have h12 : Disjoint B1.walk.toSubgraph.edgeSet B2.walk.toSubgraph.edgeSet := by
      rw [h1e, h2e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl | rfl) h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have h13 : Disjoint B1.walk.toSubgraph.edgeSet B3.walk.toSubgraph.edgeSet := by
      rw [h1e, h3e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl | rfl) (h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have h23 : Disjoint B2.walk.toSubgraph.edgeSet B3.walk.toSubgraph.edgeSet := by
      rw [h2e, h3e, Set.disjoint_left]
      rintro e rfl (h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have hpd : PairwiseEdgeDisj [B1, B2, B3] := pairwiseEdgeDisj_three h12 h13 h23
    have hu : edgeUnion [B1, B2, B3] = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons,
        show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion],
        Set.union_empty, h1e, h2e, h3e, hE]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := a) (b := u), Sym2.eq_swap (a := c) (b := v),
        Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := a) (b := v)]
      tauto
    have hend : ∀ z : V, endCount [B1, B2, B3] z = if z = u ∨ z = v then 2 else if z = a ∨ z = b then 1 else 0 := by
      intro z
      simp only [endCount, B1, B2, B3, mkP4, mkP1, mkP3, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      by_cases hzu : z = u
      · subst hzu; simp [hua, hub]
      · by_cases hzv : z = v
        · subst hzv; simp [hva, hvb]
        · by_cases hza : z = a
          · subst hza; simp [hua.symm, hva.symm, hab]
          · by_cases hzb : z = b
            · subst hzb; simp [hub.symm, hvb.symm, hab.symm]
            · simp [hzu, hzv, hza, hzb]
    have hcl : IsCleanDecomp G [B1, B2, B3] := by
      refine ⟨⟨hpd, hu⟩, ?_, ?_⟩
      · intro z hodd; rw [hdeg z] at hodd; rw [hend z]
        split_ifs at hodd with hab' hc'
        · rcases hab' with rfl | rfl <;> simp [hua.symm, hva.symm, hub.symm, hvb.symm]
        · exact absurd hodd (by decide)
        · exact absurd hodd (by decide)
      · intro z hev; rw [hdeg z] at hev; rw [hend z]
        split_ifs at hev with hab' hc'
        · exact absurd hev (by decide)
        · simp [hc', huc.symm, hvc.symm, hac.symm, hbc.symm]
        · by_cases huv' : z = u ∨ z = v <;> simp [huv', hab']
    refine ⟨hcl, ?_⟩
    ext z; rw [mem_evenSupport, hend z, hdeg z, Finset.mem_insert, Finset.mem_singleton]
    by_cases hzu : z = u ∨ z = v
    · simp only [hzu, ↓reduceIte, iff_true]
      rcases hzu with rfl | rfl
      · simp [hua, hub, huc, show Even 4 from ⟨2, rfl⟩]
      · simp [hva, hvb, hvc, show Even 4 from ⟨2, rfl⟩]
    · simp only [hzu, ↓reduceIte, iff_false]
      rintro ⟨_, h2⟩; split_ifs at h2 <;> omega
  refine ⟨[A1, A2], [B1, B2, B3], hA.1, hB.1, ?_⟩
  rw [hA.2, hB.2, Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  subst hz1
  rcases hz2 with h | h
  · exact huc h.symm
  · exact hvc h.symm

/-- Helper: if `G` is connected on `5` vertices, has NO vertex of degree 4, and is NOT `IsEvenForest G`,
then `G` is a 5-cycle `C₅`! -/
private lemma connected_five_no_deg4_is_C5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) (hconn : G.Connected)
    (hno4 : ∀ v : V, G.degree v ≠ 4) (hnfor : ¬ IsEvenForest G) :
    HasCleanPair G := by
  -- Every even-degree vertex has `deg ≤ 3` (since `deg ≤ 4` and `deg ≠ 4`), hence `deg ∈ {0, 2}`!
  -- Since `¬ IsEvenForest G`, `evenSubgraph G` has a cycle `C`, every vertex on `C` has `deg_G = 2`,
  -- so `C` is a connected component of `G`; by connectedness, `C` spans all 5 vertices ⇒ `C₅`!
  have hdeg_le4 : ∀ v : V, G.degree v ≤ 4 := fun v => by
    have := G.degree_lt_card_verts v; omega
  unfold IsEvenForest SimpleGraph.IsAcyclic at hnfor
  push Not at hnfor
  obtain ⟨v₀, C, hC⟩ := hnfor
  have hdeg2_C : ∀ z ∈ C.support, G.degree z = 2 := by
    intro z hz
    let C' := C.rotate z hz
    have hC' : C'.IsCycle := hC.rotate hz
    have hlen' := hC'.three_le_length
    have hge2 : 2 ≤ G.degree z := by
      cases h1 : C' with
      | nil => simp [h1] at hlen'
      | @cons _ w₁ _ hw1 r1 =>
        cases h2 : r1.reverse with
        | nil =>
          have : r1.length = 0 := by rw [← Walk.length_reverse, h2]; rfl
          simp [h1, this] at hlen'
        | @cons _ w₂ _ hw2 _ =>
          have hne12 : w₁ ≠ w₂ := by
            intro heq; subst heq
            have hnd := (h1 ▸ hC').isTrail.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1 (by rw [← List.mem_reverse, ← Walk.edges_reverse, h2, Walk.edges_cons]; exact List.mem_cons_self)
          rw [← G.card_neighborFinset_eq_degree]
          have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset z := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hw1.1; exact hw2.1
          have hle := Finset.card_le_card hsub; rwa [Finset.card_pair hne12] at hle
    have hev : Even (G.degree z) := by
      cases h1 : C' with
      | nil => simp [h1] at hlen'
      | @cons _ w₁ _ hw1 _ => exact hw1.2.1
    have h4 := hdeg_le4 z
    have hne4 := hno4 z
    obtain ⟨k, hk⟩ := hev
    omega
  -- Every neighbor in `G` of any `z ∈ C.support` MUST lie in `C.support` (since `deg_G z = 2` and `z` already has 2 distinct neighbors in `C.support`!)
  have hclosed : ∀ z ∈ C.support, ∀ w : V, G.Adj z w → w ∈ C.support := by
    intro z hz w hzw
    let C' := C.rotate z hz
    have hC' : C'.IsCycle := hC.rotate hz
    have hlen' := hC'.three_le_length
    have hsupp : ∀ x, x ∈ C'.support ↔ x ∈ C.support := fun x => Walk.mem_support_rotate_iff C z hz
    cases h1 : C' with
    | nil => simp [h1] at hlen'
    | @cons _ w₁ _ hw1 r1 =>
      cases h2 : r1.reverse with
      | nil =>
        have : r1.length = 0 := by rw [← Walk.length_reverse, h2]; rfl
        simp [h1, this] at hlen'
      | @cons _ w₂ _ hw2 _ =>
        have hne12 : w₁ ≠ w₂ := by
          intro heq; subst heq
          have hnd := (h1 ▸ hC').isTrail.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 (by rw [← List.mem_reverse, ← Walk.edges_reverse, h2, Walk.edges_cons]; exact List.mem_cons_self)
        have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset z := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hw1.1; exact hw2.1
        have hEq : ({w₁, w₂} : Finset V) = G.neighborFinset z :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12, G.card_neighborFinset_eq_degree, hdeg2_C z hz])
        have hw_mem : w ∈ ({w₁, w₂} : Finset V) := hEq.symm ▸ (mem_neighborFinset G z w).mpr hzw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        rcases hw_mem with rfl | rfl
        · exact (hsupp w).mp (by rw [h1, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support r1))
        · exact (hsupp w).mp (by
            rw [h1, Walk.support_cons]
            apply List.mem_cons_of_mem
            rw [← List.mem_reverse, ← Walk.support_reverse, h2, Walk.support_cons]
            exact List.mem_cons_of_mem _ (Walk.start_mem_support _))
  -- By connectedness, EVERY vertex `x : V` lies in `C.support`!
  have hall_C : ∀ x : V, x ∈ C.support := by
    intro x
    obtain ⟨p⟩ := hconn v₀ x
    have hwalk_mem : ∀ {a b : V} (W : G.Walk a b), a ∈ C.support → b ∈ C.support := by
      intro a b W
      induction W with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
    exact hwalk_mem p (Walk.start_mem_support C)
  -- Therefore `C.support.tail.Nodup` has length 5, so `C.length = 5`!
  have hlen5 : C.length = 5 := by
    have hnd : C.support.tail.Nodup := hC.support_nodup
    have hsub : Finset.univ ⊆ C.support.tail.toFinset := by
      intro x _
      rw [List.mem_toFinset]
      have hx := hall_C x
      cases hC_eq : C with
      | nil => exact absurd (hC_eq ▸ hC) (by simp)
      | @cons _ b _ hab rest =>
        rw [Walk.support_cons, List.tail_cons]
        rw [hC_eq, Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact Walk.end_mem_support rest
        · exact hrest
    have hge : 5 ≤ C.support.tail.length := by
      rw [← hcard, ← Finset.card_univ, ← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card hsub
    have hle : C.support.tail.length ≤ 5 := by
      rw [← List.toFinset_card_of_nodup hnd, ← hcard]
      exact Finset.card_le_univ _
    have hl : C.support.tail.length = C.length := by
      rw [List.length_tail, Walk.length_support]; omega
    omega
  -- Unroll the length-5 cycle `C = v₀ - v₁ - v₂ - v₃ - v₄ - v₀`!
  cases hC_eq : C with
  | nil => simp [hC_eq] at hlen5
  | @cons _ v₁ _ h01 r1 =>
    cases hr1 : r1 with
    | nil => simp [hC_eq, hr1] at hlen5
    | @cons _ v₂ _ h12 r2 =>
      cases hr2 : r2 with
      | nil => simp [hC_eq, hr1, hr2] at hlen5
      | @cons _ v₃ _ h23 r3 =>
        cases hr3 : r3 with
        | nil => simp [hC_eq, hr1, hr2, hr3] at hlen5
        | @cons _ v₄ _ h34 r4 =>
          cases hr4 : r4 with
          | nil => simp [hC_eq, hr1, hr2, hr3, hr4] at hlen5
          | @cons _ v₅ _ h45 r5 =>
            cases hr5 : r5 with
            | cons _ _ => simp [hC_eq, hr1, hr2, hr3, hr4, hr5] at hlen5
            | nil =>
              have hnd := (hC_eq ▸ hC).support_nodup
              simp only [hr1, hr2, hr3, hr4, hr5, Walk.support_cons, Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
              obtain ⟨⟨hd12, hd13, hd14, hd10⟩, ⟨hd23, hd24, hd20⟩, ⟨hd34, hd30⟩, hd40, _⟩ := hnd
              refine hasCleanPair_C5 hcard (Ne.symm hd10) (Ne.symm hd20) (Ne.symm hd30) (Ne.symm hd40)
                hd12 hd13 hd14 hd23 hd24 hd34 ?_
              -- Every vertex has `G.degree = 2`, and `C` already provides 2 distinct incident edges at every vertex!
              have hdeg2_all : ∀ x : V, G.degree x = 2 := fun x => hdeg2_C x (hall_C x)
              ext e; induction e using Sym2.ind with | _ a b =>
              simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · intro hab
                -- At `a`, its 2 neighbors on `C` exhaust `G.neighborFinset a`!
                have hnbr_eq : ∀ (x y₁ y₂ : V), y₁ ≠ y₂ → G.Adj x y₁ → G.Adj x y₂ →
                    G.Adj x b → b = y₁ ∨ b = y₂ := by
                  intro x y₁ y₂ hne hy1 hy2 hxb
                  have hsub : ({y₁, y₂} : Finset V) ⊆ G.neighborFinset x := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact hy1; exact hy2
                  have hEq := Finset.eq_of_subset_of_card_le hsub
                    (by rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hdeg2_all x])
                  have hm : b ∈ ({y₁, y₂} : Finset V) := hEq.symm ▸ (mem_neighborFinset G x b).mpr hxb
                  simpa using hm
                rcases card5_exhaust hcard (Ne.symm hd10) (Ne.symm hd20) (Ne.symm hd30) (Ne.symm hd40)
                    hd12 hd13 hd14 hd23 hd24 hd34 a with ha | ha | ha | ha | ha <;> rw [ha] at hab ⊢
                · rcases hnbr_eq v₀ v₁ v₄ hd14 h01.1 h45.1.symm hab with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                · rcases hnbr_eq v₁ v₀ v₂ (Ne.symm hd20) h01.1.symm h12.1 hab with rfl | rfl
                  · exact Or.inl Sym2.eq_swap
                  · exact Or.inr (Or.inl rfl)
                · rcases hnbr_eq v₂ v₁ v₃ hd13 h12.1.symm h23.1 hab with rfl | rfl
                  · exact Or.inr (Or.inl Sym2.eq_swap)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                · rcases hnbr_eq v₃ v₂ v₄ hd24 h23.1.symm h34.1 hab with rfl | rfl
                  · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · rcases hnbr_eq v₄ v₃ v₀ hd30 h34.1.symm h45.1 hab with rfl | rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h01.1
                · exact h01.1.symm
                · exact h12.1
                · exact h12.1.symm
                · exact h23.1
                · exact h23.1.symm
                · exact h34.1
                · exact h34.1.symm
                · exact h45.1
                · exact h45.1.symm

/-- Helper: if `G` is on `5` vertices and has a universal vertex `u` (`deg(u) = 4`), then
`IsEvenForest G ∨ IsExcGraph G ∨ HasCleanPair G`! -/
private lemma five_with_universal_classified {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {u : V} (hu4 : G.degree u = 4) :
    IsEvenForest G ∨ IsExcGraph G ∨ HasCleanPair G := by
  -- Extract the 4 other vertices `{a, b, c, d}` = `G.neighborFinset u`!
  have hnb_u : G.neighborFinset u = Finset.univ.erase u := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; exact Finset.mem_erase.mpr ⟨((mem_neighborFinset G u z).mp hz).ne.symm, Finset.mem_univ z⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
        G.card_neighborFinset_eq_degree, hu4]
  have hu_adj : ∀ z : V, z ≠ u → G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hnb_u ▸ Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)
  -- Enumerate the 4 vertices of `Finset.univ.erase u`
  have h4 : (Finset.univ.erase u).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase u).card)
  have h3 : ((Finset.univ.erase u).erase a).card = 3 := by
    rw [Finset.card_erase_of_mem ha_mem, h4]
  obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := exists_three_of_card_three h3
  have hua : u ≠ a := (Finset.mem_erase.mp ha_mem).1.symm
  have hmem_bcd : ∀ z ∈ ({b, c, d} : Finset V), z ≠ u ∧ z ≠ a := by
    intro z hz; rw [← hbcd, Finset.mem_erase, Finset.mem_erase] at hz; exact ⟨hz.2.1, hz.1⟩
  obtain ⟨hub, hab⟩ := hmem_bcd b (by simp)
  obtain ⟨huc, hac⟩ := hmem_bcd c (by simp)
  obtain ⟨hud, had⟩ := hmem_bcd d (by simp)
  have hexh := card5_exhaust hcard hua hub.symm huc.symm hud.symm hab.symm hac.symm had.symm hbc hbd hcd
  let S4 : Finset V := {a, b, c, d}
  -- Define degrees inside `S4`: `d4 x := (G.neighborFinset x ∩ S4).card`, so `G.degree x = d4 x + 1`!
  have hd_rel : ∀ x ∈ S4, G.degree x = (G.neighborFinset x ∩ S4).card + 1 := by
    intro x hx
    have hxu : x ≠ u := by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact hua.symm; exact hub; exact huc; exact hud
    rw [← G.card_neighborFinset_eq_degree]
    have hu_in : u ∈ G.neighborFinset x := (mem_neighborFinset G x u).mpr (hu_adj x hxu).symm
    have hEq : (G.neighborFinset x).erase u = G.neighborFinset x ∩ S4 := by
      ext z; simp only [Finset.mem_erase, Finset.mem_inter, mem_neighborFinset, S4,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzu, hxz⟩
        refine ⟨hxz, ?_⟩
        rcases hexh z with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hzu
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro ⟨hxz, h4'⟩
        refine ⟨?_, hxz⟩
        rcases h4' with rfl | rfl | rfl | rfl; exact hua.symm; exact hub; exact huc; exact hud
    rw [← hEq, Finset.card_erase_of_mem hu_in]
    have hpos : 0 < (G.neighborFinset x).card := Finset.card_pos.mpr ⟨u, hu_in⟩
    omega
  -- Notice: `x ∈ S4` has `Even (G.degree x)` iff **`Odd (d4 x)`**, i.e., `d4 x ∈ {1, 3}`!!
  -- AND `evenSubgraph G` has a cycle ONLY IF at least 2 vertices of `S4` have `Odd (d4 x)` AND are ADJACENT!
  -- WAIT A SECOND!! CHECK THAT!!
  -- Every vertex `x ∈ S4` is adjacent to `u`, so `evenSubgraph G` is a forest UNLESS there is an edge `(p, q)`
  -- INSIDE `S4` with BOTH `d4 p` AND `d4 q` ODD (`∈ {1, 3}`)!!
  by_cases hex_edge : ∃ p ∈ S4, ∃ q ∈ S4, G.Adj p q ∧ Even (G.degree p) ∧ Even (G.degree q)
  · rcases hex_edge with ⟨p, hpS, q, hqS, hpq, hpe, hqe⟩
    -- Extract the OTHER two vertices `r, s` of `S4 \ {p, q}`!
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.symm, hac.symm, had.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have hpq_ne : p ≠ q := hpq.ne
    have hrem2 : ((S4.erase p).erase q).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq_ne.symm, hqS⟩),
        Finset.card_erase_of_mem hpS, hS4_card]
    obtain ⟨r, s, hrs, hrs_eq⟩ := Finset.card_eq_two.mp hrem2
    have hmem_S4 : ∀ x : V, x ∈ S4 ↔ x ≠ u := by
      intro x; simp only [S4, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl); exact hua.symm; exact hub; exact huc; exact hud
      · intro hxu; rcases hexh x with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hxu
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hpu : u ≠ p := ((hmem_S4 p).mp hpS).symm
    have hqu : u ≠ q := ((hmem_S4 q).mp hqS).symm
    have hr_in : r ∈ (S4.erase p).erase q := hrs_eq ▸ Finset.mem_insert_self r {s}
    have hs_in : s ∈ (S4.erase p).erase q := hrs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
    have hrS : r ∈ S4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_in).2).2
    have hsS : s ∈ S4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs_in).2).2
    have hru : u ≠ r := ((hmem_S4 r).mp hrS).symm
    have hsu : u ≠ s := ((hmem_S4 s).mp hsS).symm
    have hpr : p ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_in).2).1.symm
    have hps : p ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hs_in).2).1.symm
    have hqr : q ≠ r := (Finset.mem_erase.mp hr_in).1.symm
    have hqs : q ≠ s := (Finset.mem_erase.mp hs_in).1.symm
    have hexh2 := card5_exhaust hcard hpu hqu hru hsu hpq_ne hpr hps hqr hqs hrs
    have hother_pq : ∀ z ∈ S4, z ≠ p → z ≠ q → z = r ∨ z = s := by
      intro z hzS hzp hzq
      have hm : z ∈ (S4.erase p).erase q := Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzp, hzS⟩⟩
      rw [hrs_eq, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have hp_cases : (G.Adj p r ∧ G.Adj p s) ∨ (¬G.Adj p r ∧ ¬G.Adj p s) := by
      by_cases hpr_a : G.Adj p r <;> by_cases hps_a : G.Adj p s
      · exact Or.inl ⟨hpr_a, hps_a⟩
      · exfalso
        have hnb : G.neighborFinset p ∩ S4 = {q, r} := by
          ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hpz, hzS⟩
            by_cases hzq : z = q
            · exact Or.inl hzq
            · rcases hother_pq z hzS hpz.ne.symm hzq with rfl | rfl
              · exact Or.inr rfl
              · exact absurd hpz hps_a
          · rintro (rfl | rfl); exact ⟨hpq, hqS⟩; exact ⟨hpr_a, hrS⟩
        have hc := hd_rel p hpS; rw [hnb, Finset.card_pair hqr] at hc; rw [hc] at hpe; exact absurd hpe (by decide)
      · exfalso
        have hnb : G.neighborFinset p ∩ S4 = {q, s} := by
          ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hpz, hzS⟩
            by_cases hzq : z = q
            · exact Or.inl hzq
            · rcases hother_pq z hzS hpz.ne.symm hzq with rfl | rfl
              · exact absurd hpz hpr_a
              · exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨hpq, hqS⟩; exact ⟨hps_a, hsS⟩
        have hc := hd_rel p hpS; rw [hnb, Finset.card_pair hqs] at hc; rw [hc] at hpe; exact absurd hpe (by decide)
      · exact Or.inr ⟨hpr_a, hps_a⟩
    have hq_cases : (G.Adj q r ∧ G.Adj q s) ∨ (¬G.Adj q r ∧ ¬G.Adj q s) := by
      by_cases hqr_a : G.Adj q r <;> by_cases hqs_a : G.Adj q s
      · exact Or.inl ⟨hqr_a, hqs_a⟩
      · exfalso
        have hnb : G.neighborFinset q ∩ S4 = {p, r} := by
          ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hqz, hzS⟩
            by_cases hzp : z = p
            · exact Or.inl hzp
            · rcases hother_pq z hzS hzp hqz.ne.symm with rfl | rfl
              · exact Or.inr rfl
              · exact absurd hqz hqs_a
          · rintro (rfl | rfl); exact ⟨hpq.symm, hpS⟩; exact ⟨hqr_a, hrS⟩
        have hc := hd_rel q hqS; rw [hnb, Finset.card_pair hpr] at hc; rw [hc] at hqe; exact absurd hqe (by decide)
      · exfalso
        have hnb : G.neighborFinset q ∩ S4 = {p, s} := by
          ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hqz, hzS⟩
            by_cases hzp : z = p
            · exact Or.inl hzp
            · rcases hother_pq z hzS hzp hqz.ne.symm with rfl | rfl
              · exact absurd hqz hqr_a
              · exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨hpq.symm, hpS⟩; exact ⟨hqs_a, hsS⟩
        have hc := hd_rel q hqS; rw [hnb, Finset.card_pair hps] at hc; rw [hc] at hqe; exact absurd hqe (by decide)
      · exact Or.inr ⟨hqr_a, hqs_a⟩
    -- NOW ONLY **2 × 2 × 2 = 8** TINY CASES (`hp_cases` × `hq_cases` × `G.Adj r s`)!!
    -- EVERY SINGLE ONE IS ONE OF `{K₅, K₅-e, tri+2leaves, bowtie, K_{2,3}+e, K₅-2e}`!
    rcases hp_cases with ⟨hpr_a, hps_a⟩ | ⟨hnpr, hnps⟩ <;>
      rcases hq_cases with ⟨hqr_a, hqs_a⟩ | ⟨hnqr, hnqs⟩ <;>
      by_cases hrs_a : G.Adj r s
    · -- All 6 edges in `S4` ⇒ `K₅` (`IsExcGraph`)!
      right; left; right; left
      refine ⟨hcard, fun x y hxy => ?_⟩
      rcases hexh2 x with rfl | rfl | rfl | rfl | rfl <;>
        rcases hexh2 y with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact hu_adj _ hpu.symm | exact hu_adj _ hqu.symm
                      | exact hu_adj _ hru.symm | exact hu_adj _ hsu.symm
                      | exact (hu_adj _ hpu.symm).symm | exact (hu_adj _ hqu.symm).symm
                      | exact (hu_adj _ hru.symm).symm | exact (hu_adj _ hsu.symm).symm
                      | exact hpq | exact hpq.symm | exact hpr_a | exact hpr_a.symm
                      | exact hps_a | exact hps_a.symm | exact hqr_a | exact hqr_a.symm
                      | exact hqs_a | exact hqs_a.symm | exact hrs_a | exact hrs_a.symm
    · -- Missing ONLY `(r, s)` ⇒ `K₅ - e` (`IsExcGraph`)!
      right; left; right; right
      refine ⟨hcard, r, s, hrs, hrs_a, fun x y hxy hne => ?_⟩
      rcases hexh2 x with rfl | rfl | rfl | rfl | rfl <;>
        rcases hexh2 y with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact absurd rfl hne | exact absurd Sym2.eq_swap hne
                      | exact hu_adj _ hpu.symm | exact hu_adj _ hqu.symm
                      | exact hu_adj _ hru.symm | exact hu_adj _ hsu.symm
                      | exact (hu_adj _ hpu.symm).symm | exact (hu_adj _ hqu.symm).symm
                      | exact (hu_adj _ hru.symm).symm | exact (hu_adj _ hsu.symm).symm
                      | exact hpq | exact hpq.symm | exact hpr_a | exact hpr_a.symm
                      | exact hps_a | exact hps_a.symm | exact hqr_a | exact hqr_a.symm
                      | exact hqs_a | exact hqs_a.symm
    · -- `p` adj to `q, r, s`, `q` NOT adj to `r, s`, `r` adj to `s` ⇒ `K₅ - 2e` (universal `u, p`, deg-2 `q`, deg-3 `r, s`)!
      right; right
      refine hasCleanPair_5_K5m2e hcard hpu hru hsu hqu hpr hps hpq_ne hrs hqr.symm hqs.symm ?_
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxy
        rcases hexh2 x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hexh2 y with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy.ne | exact absurd hxy hnqr | exact absurd hxy.symm hnqr
                        | exact absurd hxy hnqs | exact absurd hxy.symm hnqs
                        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
                        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
                        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))))
      · rintro (h | h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | exact hu_adj _ hpu.symm | exact (hu_adj _ hpu.symm).symm
                        | exact hu_adj _ hqu.symm | exact (hu_adj _ hqu.symm).symm
                        | exact hu_adj _ hru.symm | exact (hu_adj _ hru.symm).symm
                        | exact hu_adj _ hsu.symm | exact (hu_adj _ hsu.symm).symm
                        | exact hpq | exact hpq.symm | exact hpr_a | exact hpr_a.symm
                        | exact hps_a | exact hps_a.symm | exact hrs_a | exact hrs_a.symm
    · -- `p` adj to `q, r, s`, `q` NOT adj to `r, s`, `¬Adj r s` ⇒ `K_{2,3} + e` (`u, p` deg 4, `q, r, s` deg 2)!
      right; right
      refine hasCleanPair_5_K23e hcard hpu hqu hru hsu hpq_ne hpr hps hqr hqs hrs ?_
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxy
        rcases hexh2 x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hexh2 y with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy.ne | exact absurd hxy hnqr | exact absurd hxy.symm hnqr
                        | exact absurd hxy hnqs | exact absurd hxy.symm hnqs
                        | exact absurd hxy hrs_a | exact absurd hxy.symm hrs_a
                        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
                        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
                        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))
      · rintro (h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | exact hu_adj _ hpu.symm | exact (hu_adj _ hpu.symm).symm
                        | exact hu_adj _ hqu.symm | exact (hu_adj _ hqu.symm).symm
                        | exact hu_adj _ hru.symm | exact (hu_adj _ hru.symm).symm
                        | exact hu_adj _ hsu.symm | exact (hu_adj _ hsu.symm).symm
                        | exact hpq | exact hpq.symm | exact hpr_a | exact hpr_a.symm
                        | exact hps_a | exact hps_a.symm
    · -- `q` adj to `p, r, s`, `p` NOT adj to `r, s`, `r` adj to `s` ⇒ `K₅ - 2e` (`u, q` deg 4, `p` deg 2, `r, s` deg 3)!
      right; right
      refine hasCleanPair_5_K5m2e hcard hqu hru hsu hpu hqr hqs hpq_ne.symm hrs hpr.symm hps.symm ?_
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxy
        rcases hexh2 x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hexh2 y with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy.ne | exact absurd hxy hnpr | exact absurd hxy.symm hnpr
                        | exact absurd hxy hnps | exact absurd hxy.symm hnps
                        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
                        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
                        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))))
      · rintro (h | h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | exact hu_adj _ hpu.symm | exact (hu_adj _ hpu.symm).symm
                        | exact hu_adj _ hqu.symm | exact (hu_adj _ hqu.symm).symm
                        | exact hu_adj _ hru.symm | exact (hu_adj _ hru.symm).symm
                        | exact hu_adj _ hsu.symm | exact (hu_adj _ hsu.symm).symm
                        | exact hpq | exact hpq.symm | exact hqr_a | exact hqr_a.symm
                        | exact hqs_a | exact hqs_a.symm | exact hrs_a | exact hrs_a.symm
    · -- `q` adj to `p, r, s`, `p` NOT adj to `r, s`, `¬Adj r s` ⇒ `K_{2,3} + e` (`u, q` deg 4, `p, r, s` deg 2)!
      right; right
      refine hasCleanPair_5_K23e hcard hqu hpu hru hsu hpq_ne.symm hqr hqs hpr hps hrs ?_
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxy
        rcases hexh2 x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hexh2 y with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy.ne | exact absurd hxy hnpr | exact absurd hxy.symm hnpr
                        | exact absurd hxy hnps | exact absurd hxy.symm hnps
                        | exact absurd hxy hrs_a | exact absurd hxy.symm hrs_a
                        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
                        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
                        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))
      · rintro (h | h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | exact hu_adj _ hpu.symm | exact (hu_adj _ hpu.symm).symm
                        | exact hu_adj _ hqu.symm | exact (hu_adj _ hqu.symm).symm
                        | exact hu_adj _ hru.symm | exact (hu_adj _ hru.symm).symm
                        | exact hu_adj _ hsu.symm | exact (hu_adj _ hsu.symm).symm
                        | exact hpq | exact hpq.symm | exact hqr_a | exact hqr_a.symm
                        | exact hqs_a | exact hqs_a.symm
    · -- `p, q` NOT adj to `r, s`, `r` adj to `s` ⇒ bowtie `(2,2,2,2,4)`!
      right; right
      refine hasCleanPair_5_bowtie hcard hpu hqu hru hsu hpq_ne hpr hps hqr hqs hrs ?_
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxy
        rcases hexh2 x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hexh2 y with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy.ne | exact absurd hxy hnpr | exact absurd hxy.symm hnpr
                        | exact absurd hxy hnps | exact absurd hxy.symm hnps
                        | exact absurd hxy hnqr | exact absurd hxy.symm hnqr
                        | exact absurd hxy hnqs | exact absurd hxy.symm hnqs
                        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
                        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
                        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · rintro (h | h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | exact hu_adj _ hpu.symm | exact (hu_adj _ hpu.symm).symm
                        | exact hu_adj _ hqu.symm | exact (hu_adj _ hqu.symm).symm
                        | exact hu_adj _ hru.symm | exact (hu_adj _ hru.symm).symm
                        | exact hu_adj _ hsu.symm | exact (hu_adj _ hsu.symm).symm
                        | exact hpq | exact hpq.symm | exact hrs_a | exact hrs_a.symm
    · -- `p, q` NOT adj to `r, s`, `¬Adj r s` ⇒ triangle + 2 leaves `(1,1,2,2,4)`!
      right; right
      refine hasCleanPair_5_tri_two_leaves hcard hpu hqu hru hsu hpq_ne hpr hps hqr hqs hrs ?_
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxy
        rcases hexh2 x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hexh2 y with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy.ne | exact absurd hxy hnpr | exact absurd hxy.symm hnpr
                        | exact absurd hxy hnps | exact absurd hxy.symm hnps
                        | exact absurd hxy hnqr | exact absurd hxy.symm hnqr
                        | exact absurd hxy hnqs | exact absurd hxy.symm hnqs
                        | exact absurd hxy hrs_a | exact absurd hxy.symm hrs_a
                        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
                        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
                        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                        | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · rintro (h | h | h | h | h) <;> rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | exact hu_adj _ hpu.symm | exact (hu_adj _ hpu.symm).symm
                        | exact hu_adj _ hqu.symm | exact (hu_adj _ hqu.symm).symm
                        | exact hu_adj _ hru.symm | exact (hu_adj _ hru.symm).symm
                        | exact hu_adj _ hsu.symm | exact (hu_adj _ hsu.symm).symm
                        | exact hpq | exact hpq.symm
  · -- NO edge inside `S4` between two even-degree vertices ⇒ `evenSubgraph G` is a STAR centered at `u` ⇒ `IsEvenForest G`!
    left
    intro v₀ C hC
    -- Every edge of `C` must be incident to `u`! Hence `C` alternates `u - x - u` (impossible for a cycle of length ≥ 3)!
    push Not at hex_edge
    have hinc_u : ∀ {x y : V}, (evenSubgraph G).Adj x y → x = u ∨ y = u := by
      intro x y hxy
      by_contra hnu
      push Not at hnu
      have hxS : x ∈ S4 := by
        rcases hexh x with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnu.1
        · simp [S4]
        · simp [S4]
        · simp [S4]
        · simp [S4]
      have hyS : y ∈ S4 := by
        rcases hexh y with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnu.2
        · simp [S4]
        · simp [S4]
        · simp [S4]
        · simp [S4]
      exact hex_edge x hxS y hyS hxy.1 hxy.2.1 hxy.2.2
    -- Rotate `C` to start at `u` (some vertex of `C` is `u` since `C` has ≥ 1 edge!)
    have hu_in_C : u ∈ C.support := by
      cases hC_eq : C with
      | nil => exact absurd (hC_eq ▸ hC) (by simp)
      | @cons _ b _ hab rest =>
        rcases hinc_u hab with rfl | rfl
        · simp
        · simp
    let C' := C.rotate u hu_in_C
    have hC' : C'.IsCycle := hC.rotate hu_in_C
    have hlen' := hC'.three_le_length
    cases h1 : C' with
    | nil => simp [h1] at hlen'
    | @cons _ x₁ _ hx1 r1 =>
      cases h2 : r1 with
      | nil => simp [h1, h2] at hlen'
      | @cons _ x₂ _ hx2 r2 =>
        have hx1_ne : x₁ ≠ u := hx1.1.ne.symm
        rcases hinc_u hx2 with h | rfl
        · exact hx1_ne h
        · -- `x₂ = u` after only 2 steps ⇒ `u` appears twice in `C'.support.tail`, or `r2 = nil` (length 2 < 3)!
          cases h3 : r2 with
          | nil => simp [h1, h2, h3] at hlen'
          | @cons _ x₃ _ _ r3 =>
            have hnd := (h1 ▸ hC').support_nodup
            simp only [h2, h3, Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.2.1 (Walk.end_mem_support r3)

/-- **Master `n ≤ 5` Base Theorem (`halfCleanExc_of_card_le_five`):**
EVERY connected graph `G` on `≤ 5` vertices satisfies `HalfCleanExc G`! -/
theorem halfCleanExc_of_card_le_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : Fintype.card V ≤ 5) :
    HalfCleanExc G := by
  by_cases hfor : IsEvenForest G
  · exact halfClean_implies_halfCleanExc (halfClean_of_evenForest G hfor)
  by_cases hexc : IsExcGraph G
  · exact halfCleanExc_of_isExcGraph hexc
  -- Since `¬ IsEvenForest G`, `evenSubgraph G` has a cycle `C`, so `3 ≤ Fintype.card V`!
  have hge3 : 3 ≤ Fintype.card V := by
    unfold IsEvenForest SimpleGraph.IsAcyclic at hfor
    push Not at hfor
    obtain ⟨v₀, C, hC⟩ := hfor
    obtain ⟨a, b, c, hab, hac, hbc, _, _, _, _, _, _, _, _⟩ := cycle_in_evenSubgraph_three_verts hC
    have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, Finset.card_univ] at hle
    exact hle
  have hcases : Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · -- `n = 3` and `¬ IsEvenForest G` ⇒ `G = K₃` ⇒ contradicts `¬ IsExcGraph G`!
    exfalso; apply hexc; left
    unfold IsEvenForest SimpleGraph.IsAcyclic at hfor
    push Not at hfor
    obtain ⟨v₀, C, hC⟩ := hfor
    obtain ⟨a, b, c, hab, hac, hbc, _, _, _, _, _, da, db, dc⟩ := cycle_in_evenSubgraph_three_verts hC
    have hdeg_le2 : ∀ v : V, G.degree v ≤ 2 := fun v => by have := G.degree_lt_card_verts v; omega
    have hdeg2 : ∀ v : V, G.degree v = 2 := fun v => by
      rcases card3_exhaust h3 hab hac hbc v with rfl | rfl | rfl <;>
        have := hdeg_le2 v <;> omega
    refine ⟨h3, fun x y hxy => ?_⟩
    have hEq : G.neighborFinset x = Finset.univ.erase x :=
      Finset.eq_of_subset_of_card_le
        (fun z hz => Finset.mem_erase.mpr ⟨((mem_neighborFinset G x z).mp hz).ne.symm, Finset.mem_univ z⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, h3,
          G.card_neighborFinset_eq_degree, hdeg2 x])
    exact (mem_neighborFinset G x y).mp (hEq ▸ Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
  · -- `n = 4` and `¬ IsEvenForest G` ⇒ `G = C₄` ⇒ `HasCleanPair G`!
    apply hasCleanPair_implies_halfCleanExc
    unfold IsEvenForest SimpleGraph.IsAcyclic at hfor
    push Not at hfor
    obtain ⟨v₀, C, hC⟩ := hfor
    have hdeg_le3 : ∀ v : V, G.degree v ≤ 3 := fun v => by have := G.degree_lt_card_verts v; omega
    have hdeg2_C : ∀ z ∈ C.support, G.degree z = 2 := by
      intro z hz
      let C' := C.rotate z hz
      have hC' : C'.IsCycle := hC.rotate hz
      have hlen' := hC'.three_le_length
      have hge2 : 2 ≤ G.degree z := by
        cases h1 : C' with
        | nil => simp [h1] at hlen'
        | @cons _ w₁ _ hw1 r1 =>
          cases h2 : r1.reverse with
          | nil =>
            have : r1.length = 0 := by rw [← Walk.length_reverse, h2]; rfl
            simp [h1, this] at hlen'
          | @cons _ w₂ _ hw2 _ =>
            have hne12 : w₁ ≠ w₂ := by
              intro heq; subst heq
              have hnd := (h1 ▸ hC').isTrail.edges_nodup
              rw [Walk.edges_cons, List.nodup_cons] at hnd
              exact hnd.1 (by rw [← List.mem_reverse, ← Walk.edges_reverse, h2, Walk.edges_cons]; exact List.mem_cons_self)
            rw [← G.card_neighborFinset_eq_degree]
            have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset z := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hw1.1; exact hw2.1
            have hle := Finset.card_le_card hsub; rwa [Finset.card_pair hne12] at hle
      have hev : Even (G.degree z) := by
        cases h1 : C' with
        | nil => simp [h1] at hlen'
        | @cons _ w₁ _ hw1 _ => exact hw1.2.1
      have h3' := hdeg_le3 z; obtain ⟨k, hk⟩ := hev; omega
    have hclosed : ∀ z ∈ C.support, ∀ w : V, G.Adj z w → w ∈ C.support := by
      intro z hz w hzw
      let C' := C.rotate z hz
      have hC' : C'.IsCycle := hC.rotate hz
      have hlen' := hC'.three_le_length
      have hsupp : ∀ x, x ∈ C'.support ↔ x ∈ C.support := fun x => Walk.mem_support_rotate_iff C z hz
      cases h1 : C' with
      | nil => simp [h1] at hlen'
      | @cons _ w₁ _ hw1 r1 =>
        cases h2 : r1.reverse with
        | nil =>
          have : r1.length = 0 := by rw [← Walk.length_reverse, h2]; rfl
          simp [h1, this] at hlen'
        | @cons _ w₂ _ hw2 _ =>
          have hne12 : w₁ ≠ w₂ := by
            intro heq; subst heq
            have hnd := (h1 ▸ hC').isTrail.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1 (by rw [← List.mem_reverse, ← Walk.edges_reverse, h2, Walk.edges_cons]; exact List.mem_cons_self)
          have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset z := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hw1.1; exact hw2.1
          have hEq := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hne12, G.card_neighborFinset_eq_degree, hdeg2_C z hz])
          have hw_mem : w ∈ ({w₁, w₂} : Finset V) := hEq.symm ▸ (mem_neighborFinset G z w).mpr hzw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl
          · exact (hsupp w).mp (by rw [h1, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support r1))
          · exact (hsupp w).mp (by
              rw [h1, Walk.support_cons]; apply List.mem_cons_of_mem
              rw [← List.mem_reverse, ← Walk.support_reverse, h2, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support _))
    have hall_C : ∀ x : V, x ∈ C.support := by
      intro x; obtain ⟨p⟩ := hconn v₀ x
      have hw : ∀ {a b : V} (W : G.Walk a b), a ∈ C.support → b ∈ C.support := by
        intro a b W; induction W with
        | nil => exact id
        | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
      exact hw p (Walk.start_mem_support C)
    have hlen4 : C.length = 4 := by
      have hnd := hC.support_nodup
      have hsub : Finset.univ ⊆ C.support.tail.toFinset := by
        intro x _; rw [List.mem_toFinset]
        have hx := hall_C x
        cases hC_eq : C with
        | nil => exact absurd (hC_eq ▸ hC) (by simp)
        | @cons _ b _ hab rest =>
          rw [Walk.support_cons, List.tail_cons]
          rw [hC_eq, Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hrest; exact Walk.end_mem_support rest; exact hrest
      have hge : 4 ≤ C.support.tail.length := by
        rw [← h4, ← Finset.card_univ, ← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_card hsub
      have hle : C.support.tail.length ≤ 4 := by
        rw [← List.toFinset_card_of_nodup hnd, ← h4]; exact Finset.card_le_univ _
      have hl : C.support.tail.length = C.length := by rw [List.length_tail, Walk.length_support]; omega
      omega
    cases hC_eq : C with
    | nil => simp [hC_eq] at hlen4
    | @cons _ v₁ _ h01 r1 =>
      cases hr1 : r1 with
      | nil => simp [hC_eq, hr1] at hlen4
      | @cons _ v₂ _ h12 r2 =>
        cases hr2 : r2 with
        | nil => simp [hC_eq, hr1, hr2] at hlen4
        | @cons _ v₃ _ h23 r3 =>
          cases hr3 : r3 with
          | nil => simp [hC_eq, hr1, hr2, hr3] at hlen4
          | @cons _ v₄ _ h34 r4 =>
            cases hr4 : r4 with
            | cons _ _ => simp [hC_eq, hr1, hr2, hr3, hr4] at hlen4
            | nil =>
              have hnd := (hC_eq ▸ hC).support_nodup
              simp only [hr1, hr2, hr3, hr4, Walk.support_cons, Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
              obtain ⟨⟨hd12, hd13, hd10⟩, ⟨hd23, hd20⟩, hd30, _⟩ := hnd
              have hdeg2_all : ∀ x : V, G.degree x = 2 := fun x => hdeg2_C x (hall_C x)
              have hn02 : ¬G.Adj v₀ v₂ := by
                intro hadj
                have hsub : ({v₁, v₂, v₃} : Finset V) ⊆ G.neighborFinset v₀ := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl
                  · exact h01.1
                  · exact hadj
                  · exact h34.1.symm
                have hle := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem (by simp [hd12, hd13]), Finset.card_pair hd23,
                  G.card_neighborFinset_eq_degree, hdeg2_all v₀] at hle; omega
              have hn13 : ¬G.Adj v₁ v₃ := by
                intro hadj
                have hsub : ({v₀, v₂, v₃} : Finset V) ⊆ G.neighborFinset v₁ := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl
                  · exact h01.1.symm
                  · exact h12.1
                  · exact hadj
                have hle := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem (by simp [Ne.symm hd20, Ne.symm hd30]), Finset.card_pair hd23,
                  G.card_neighborFinset_eq_degree, hdeg2_all v₁] at hle; omega
              exact hasCleanPair_C4 h4 (Ne.symm hd10) (Ne.symm hd20) (Ne.symm hd30) hd12 hd13 hd23
                h01.1 h12.1 h23.1 h34.1 hn02 hn13
  · -- `n = 5`: either some vertex has degree 4 (`five_with_universal_classified`), OR `C₅` (`connected_five_no_deg4_is_C5`)!
    by_cases hex4 : ∃ u : V, G.degree u = 4
    · obtain ⟨u, hu4⟩ := hex4
      rcases five_with_universal_classified h5 hu4 with h1 | h2 | h3
      · exact absurd h1 hfor
      · exact absurd h2 hexc
      · exact hasCleanPair_implies_halfCleanExc h3
    · push Not at hex4
      exact hasCleanPair_implies_halfCleanExc (connected_five_no_deg4_is_C5 h5 hconn hex4 hfor)

/-! ## 5. Disconnected Component Assembly (`halfCleanExc_disconn`) -/

/-- A connected component `C` of `H` is `exc_full` w.r.t. `B₀` if `H.induce C.supp` is an exception
graph AND every even-degree vertex of `C` lies in `B₀`. -/
def IsExcFullComp {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (B₀ : Finset V)
    (C : H.ConnectedComponent) : Prop :=
  IsExcGraph (H.induce C.supp) ∧ ∀ x : C.supp, Even ((H.induce C.supp).degree x) → x.1 ∈ B₀

/-- Degree of a vertex in `H.induce C.supp` equals its degree in `H`. -/
lemma degree_induce_comp {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (C : H.ConnectedComponent)
    [DecidableRel (H.induce C.supp).Adj] (x : C.supp) :
    (H.induce C.supp).degree x = H.degree x.1 := by
  rw [← (H.induce C.supp).card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : C.supp) _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro w hw; exact (mem_neighborFinset H x.1 w.1).mpr ((mem_neighborFinset (H.induce C.supp) x w).mp hw)
  · intro z hz
    have hxz : H.Adj x.1 z := (mem_neighborFinset H x.1 z).mp hz
    have hzC : z ∈ C.supp := by
      have hxC : H.connectedComponentMk x.1 = C := x.2
      change H.connectedComponentMk z = C
      rw [← hxC]
      exact (ConnectedComponent.eq.mpr hxz.reachable).symm
    exact ⟨⟨z, hzC⟩, (mem_neighborFinset (H.induce C.supp) x ⟨z, hzC⟩).mpr hxz, rfl⟩

open Classical in
/-- **Disconnected Component Assembly (`halfCleanExc_disconn`):**
Given ANY (possibly disconnected!) finite graph `H` where every connected component `C` satisfies
`HalfCleanExc (H.induce C.supp)`, ANY subset `B₀ ⊆ V_E(H)`, and ANY choice of clean decomposition
`custom C` on each `exc_full` component `C` with `2 * |(B₀ ∩ C) ∩ S(custom C)| ≤ |B₀ ∩ C| + 1`:
assembling all components produces a clean decomposition `L` of `H` such that:
1. `IsCleanDecomp H L`,
2. `2 * (B₀ ∩ evenSupport H L).card ≤ B₀.card + (excComps).card`,
3. Every piece `P ∈ L` lies inside a single connected component of `H`,
4. For every `C` with `IsExcFullComp H B₀ C`, every piece of `(custom C).map (indHom H C.supp)` belongs to `L`! -/
theorem halfCleanExc_disconn {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcomp : ∀ C : H.ConnectedComponent, HalfCleanExc (H.induce C.supp))
    (B₀ : Finset V) (hB₀ : ∀ v ∈ B₀, Even (H.degree v))
    (custom : ∀ C : H.ConnectedComponent, IsExcFullComp H B₀ C →
      List (PathPiece (H.induce C.supp)))
    (hcustom : ∀ C (hef : IsExcFullComp H B₀ C),
      IsCleanDecomp (H.induce C.supp) (custom C hef) ∧
      2 * ((Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)) ∩
        evenSupport (H.induce C.supp) (custom C hef)).card ≤
        (Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)).card + 1) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧
      2 * (B₀ ∩ evenSupport H L).card ≤
        B₀.card + ((Finset.univ : Finset H.ConnectedComponent).filter
          (fun C => IsExcFullComp H B₀ C)).card ∧
      (∀ P ∈ L, ∃ C : H.ConnectedComponent, ∀ z ∈ P.walk.support, z ∈ C.supp) ∧
      (∀ C (hef : IsExcFullComp H B₀ C), ∀ Q ∈ custom C hef,
        PathPiece.map (indHom H C.supp) Subtype.val_injective Q ∈ L) := by
  classical
  -- For each component `C`, pick a clean decomposition `Lc C` of `H.induce C.supp`!
  have hchoose_comp : ∀ C : H.ConnectedComponent,
      ∃ Lc : List (PathPiece (H.induce C.supp)),
        IsCleanDecomp (H.induce C.supp) Lc ∧
        (∀ hef : IsExcFullComp H B₀ C, Lc = custom C hef) ∧
        2 * ((Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)) ∩
          evenSupport (H.induce C.supp) Lc).card ≤
          (Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)).card +
            (if IsExcFullComp H B₀ C then 1 else 0) := by
    intro C
    let B0C : Finset C.supp := Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)
    have hB0C_ev : ∀ x ∈ B0C, Even ((H.induce C.supp).degree x) := by
      intro x hx
      rw [degree_induce_comp H C x]
      exact hB₀ x.1 (Finset.mem_filter.mp hx).2
    by_cases hef : IsExcFullComp H B₀ C
    · obtain ⟨hcl, hbd⟩ := hcustom C hef
      exact ⟨custom C hef, hcl, fun _ => rfl, by simp only [hef, ↓reduceIte]; exact hbd⟩
    · have hnot : ¬ (IsExcGraph (H.induce C.supp) ∧
          ∀ x : C.supp, Even ((H.induce C.supp).degree x) → x ∈ B0C) := by
        intro ⟨h1, h2⟩
        apply hef
        exact ⟨h1, fun x hx => (Finset.mem_filter.mp (h2 x hx)).2⟩
      obtain ⟨Lc, hcl, hbd⟩ := (hcomp C B0C hB0C_ev).1 hnot
      exact ⟨Lc, hcl, fun h => absurd h hef, by simp only [hef, ↓reduceIte, add_zero]; exact hbd⟩
  let Lc : ∀ C : H.ConnectedComponent, List (PathPiece (H.induce C.supp)) :=
    fun C => Classical.choose (hchoose_comp C)
  have hLc_spec : ∀ C : H.ConnectedComponent,
      IsCleanDecomp (H.induce C.supp) (Lc C) ∧
      (∀ hef : IsExcFullComp H B₀ C, Lc C = custom C hef) ∧
      2 * ((Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)) ∩
        evenSupport (H.induce C.supp) (Lc C)).card ≤
        (Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)).card +
          (if IsExcFullComp H B₀ C then 1 else 0) :=
    fun C => Classical.choose_spec (hchoose_comp C)
  let liftC : ∀ C : H.ConnectedComponent, List (PathPiece H) :=
    fun C => (Lc C).map (PathPiece.map (indHom H C.supp) Subtype.val_injective)
  let comps : List H.ConnectedComponent := (Finset.univ : Finset H.ConnectedComponent).toList
  have hcomps_nd : comps.Nodup := Finset.nodup_toList _
  have hcomps_mem : ∀ C : H.ConnectedComponent, C ∈ comps := fun C =>
    Finset.mem_toList.mpr (Finset.mem_univ C)
  let L : List (PathPiece H) := comps.flatMap liftC
  -- Key properties of each `liftC C`:
  have hliftC_supp : ∀ C : H.ConnectedComponent, ∀ P ∈ liftC C, ∀ z ∈ P.walk.support, z ∈ C.supp := by
    intro C P hP z hz
    dsimp only [liftC] at hP
    rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    simp only [PathPiece.map, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨x, _, rfl⟩; exact x.2
  have hliftC_edge : ∀ C : H.ConnectedComponent,
      edgeUnion (liftC C) = {e ∈ H.edgeSet | ∀ z ∈ e, z ∈ C.supp} := by
    intro C
    dsimp only [liftC]
    rw [edgeUnion_map (f := indHom H C.supp) (hf := Subtype.val_injective), (hLc_spec C).1.1.2]
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    constructor
    · rintro ⟨e0, he0, heq⟩
      induction e0 using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, sym2_eq_iff_or] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he0, fun z hz => by rcases hz with rfl | rfl; exact x.2; exact y.2⟩
      · exact ⟨he0.symm, fun z hz => by rcases hz with rfl | rfl; exact y.2; exact x.2⟩
    · rintro ⟨hab, hall⟩
      exact ⟨s(⟨a, hall a (Or.inl rfl)⟩, ⟨b, hall b (Or.inr rfl)⟩), hab, rfl⟩
  have hliftC_disj : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ →
      Disjoint (edgeUnion (liftC C₁)) (edgeUnion (liftC C₂)) := by
    intro C₁ C₂ hne
    rw [hliftC_edge C₁, hliftC_edge C₂, Set.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with | _ a b =>
    have ha1 : H.connectedComponentMk a = C₁ := h1.2 a (Sym2.mem_mk_left a b)
    have ha2 : H.connectedComponentMk a = C₂ := h2.2 a (Sym2.mem_mk_left a b)
    exact hne (ha1.symm.trans ha2)
  -- `PairwiseEdgeDisj L` from `comps.Nodup`
  have hpd : PairwiseEdgeDisj L := by
    have hgen : ∀ cs : List H.ConnectedComponent, cs.Nodup →
        PairwiseEdgeDisj (cs.flatMap liftC) := by
      intro cs
      induction cs with
      | nil => intro _; simp [PairwiseEdgeDisj]
      | cons C rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, PairwiseEdgeDisj, List.pairwise_append]
        refine ⟨(hLc_spec C).1.1.1.map (indHom H C.supp) Subtype.val_injective, ih hnd.2, ?_⟩
        intro P hP Q hQ
        rw [List.mem_flatMap] at hQ
        rcases hQ with ⟨C', hC', hQC'⟩
        have hne : C ≠ C' := fun h => hnd.1 (h ▸ hC')
        exact (hliftC_disj C C' hne).mono
          (fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩)
          (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQC', he⟩)
    exact hgen comps hcomps_nd
  -- `edgeUnion L = H.edgeSet`
  have hunion : edgeUnion L = H.edgeSet := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [edgeUnion, L, Set.mem_iUnion, List.mem_flatMap, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨P, ⟨C, _, hPC⟩, heP⟩
      have h1 : s(a, b) ∈ edgeUnion (liftC C) := Set.mem_iUnion₂.mpr ⟨P, hPC, heP⟩
      rw [hliftC_edge C] at h1
      exact h1.1
    · intro hab
      let C := H.connectedComponentMk a
      have haC : a ∈ C.supp := rfl
      have hbC : b ∈ C.supp := (ConnectedComponent.eq.mpr hab.reachable).symm
      have heC : s(a, b) ∈ edgeUnion (liftC C) := by
        rw [hliftC_edge C]
        exact ⟨hab, fun z hz => by
          simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact haC; exact hbC⟩
      rcases Set.mem_iUnion₂.mp heC with ⟨P, hPC, heP⟩
      exact ⟨P, ⟨C, hcomps_mem C, hPC⟩, heP⟩
  -- `endCount L z = endCount (Lc (H.connectedComponentMk z)) ⟨z, rfl⟩`!
  have hend : ∀ z : V,
      endCount L z = endCount (Lc (H.connectedComponentMk z)) ⟨z, rfl⟩ := by
    intro z
    let Cz := H.connectedComponentMk z
    have hgen : ∀ cs : List H.ConnectedComponent, cs.Nodup →
        endCount (cs.flatMap liftC) z =
          if Cz ∈ cs then endCount (Lc Cz) ⟨z, rfl⟩ else 0 := by
      intro cs
      induction cs with
      | nil => intro _; simp [endCount]
      | cons C rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, C5BlockReduction.endCount_append, ih hnd.2]
        by_cases hCz : C = Cz
        · rw [hCz] at hnd ⊢
          have hnot : Cz ∉ rest := hnd.1
          rw [if_pos List.mem_cons_self, if_neg hnot, add_zero]
          exact endCount_map_apply (indHom H Cz.supp) Subtype.val_injective (Lc Cz) ⟨z, rfl⟩
        · have h0 : endCount (liftC C) z = 0 := by
            refine endCount_map_of_notMem_range (indHom H C.supp) Subtype.val_injective (Lc C) ?_
            rintro ⟨x, hx⟩
            have h1 : H.connectedComponentMk x.1 = C := x.2
            exact hCz (h1.symm.trans (congrArg H.connectedComponentMk hx))
          rw [h0, zero_add]
          by_cases hmem : Cz ∈ rest
          · rw [if_pos (List.mem_cons_of_mem C hmem), if_pos hmem]
          · have hnotc : Cz ∉ C :: rest := by
              rw [List.mem_cons, not_or]; exact ⟨Ne.symm hCz, hmem⟩
            rw [if_neg hnotc, if_neg hmem]
    rw [hgen comps hcomps_nd, if_pos (hcomps_mem Cz)]
  have hcl : IsCleanDecomp H L := by
    refine ⟨⟨hpd, hunion⟩, ?_, ?_⟩
    · intro z hodd
      rw [hend z]
      exact (hLc_spec (H.connectedComponentMk z)).1.2.1 ⟨z, rfl⟩
        (by rw [degree_induce_comp H _ ⟨z, rfl⟩]; exact hodd)
    · intro z hev
      rw [hend z]
      exact (hLc_spec (H.connectedComponentMk z)).1.2.2 ⟨z, rfl⟩
        (by rw [degree_induce_comp H _ ⟨z, rfl⟩]; exact hev)
  -- Partition `B₀` and `B₀ ∩ evenSupport H L` across components `C : H.ConnectedComponent`!
  have hcard_B0 : B₀.card =
      ∑ C : H.ConnectedComponent, (Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)).card := by
    have hpart : B₀.card = ∑ C : H.ConnectedComponent,
        (B₀.filter (fun v => H.connectedComponentMk v = C)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro C₁ _ C₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    refine Finset.sum_congr rfl fun C _ => ?_
    refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩
    · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
    · intro x hx
      exact ⟨x.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩, rfl⟩
  have hcard_inter : (B₀ ∩ evenSupport H L).card =
      ∑ C : H.ConnectedComponent,
        ((Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀)) ∩
          evenSupport (H.induce C.supp) (Lc C)).card := by
    have hpart : (B₀ ∩ evenSupport H L).card = ∑ C : H.ConnectedComponent,
        ((B₀ ∩ evenSupport H L).filter (fun v => H.connectedComponentMk v = C)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro C₁ _ C₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    refine Finset.sum_congr rfl fun C _ => ?_
    refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter, Finset.mem_inter] at hv
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1.1⟩, ?_⟩
      rw [mem_evenSupport] at hv ⊢
      have hCeq : H.connectedComponentMk v = C := hv.2
      refine ⟨by rw [degree_induce_comp H C ⟨v, hCeq⟩]; exact hv.1.2.1, ?_⟩
      have h1 := hend v
      cases hCeq
      simpa [h1] using hv.1.2.2
    · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
    · rintro ⟨v, hvC⟩ hx
      rw [Finset.mem_inter, Finset.mem_filter, mem_evenSupport] at hx
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1.2, ?_⟩, hvC⟩, rfl⟩
      rw [mem_evenSupport]
      refine ⟨by rw [← degree_induce_comp H C ⟨v, hvC⟩]; exact hx.2.1, ?_⟩
      have h1 := hend v
      have hCeq : H.connectedComponentMk v = C := hvC
      cases hCeq
      simpa [h1] using hx.2.2
  have hbound : 2 * (B₀ ∩ evenSupport H L).card ≤
      B₀.card + ((Finset.univ : Finset H.ConnectedComponent).filter
        (fun C => IsExcFullComp H B₀ C)).card := by
    rw [hcard_inter, hcard_B0, Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C _ => (hLc_spec C).2.2
  refine ⟨L, hcl, hbound, ?_, ?_⟩
  · intro P hP
    rw [List.mem_flatMap] at hP
    rcases hP with ⟨C, _, hPC⟩
    exact ⟨C, hliftC_supp C P hPC⟩
  · intro C hef Q hQ
    rw [List.mem_flatMap]
    refine ⟨C, hcomps_mem C, ?_⟩
    dsimp only [liftC]
    rw [(hLc_spec C).2.1 hef]
    exact List.mem_map_of_mem hQ

end Erdos583.C1HCBase
