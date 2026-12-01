import C6Api

/-!
# Erdős Problem 583 — Complete Cut-Vertex & Block-Cut Tree Reduction (Coworker 5)

Proves:
- **Theorem A (`pDagger_cutVertex`):** Exact closure of the strengthened endpoint-deficit invariant
  `PDagger G y` (`2 * p ≤ n + 1 ∧ 2 * p + 1 ≤ n + e_y`) under single cut-vertex gluing,
  resolving the `#501745` endpoint-starvation obstruction with zero parity splits and zero slack loss.
- **Theorem B (`pDagger_of_pTree_twoConnected` / `erdos_583_of_pTree_twoConnected`):**
  Complete reduction of `Erdos583.erdos_583` (Gallai's Path Decomposition Conjecture) over
  arbitrary block-cut trees to the demand-matching block invariant `PTree B` on 2-connected graphs
  `B` (`|V(B)| ≥ 3`).
- **`pTree_of_card_two`:** Unconditional proof of `PTree` for `K₂`, so Theorem B immediately
  implies Gallai's Conjecture for all trees (and any graph whose 2-connected blocks satisfy `PTree`).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api

namespace Erdos583.C5BlockReduction

/-! ## 1. Non-trivial Simple Path Pieces & Endpoint Bookkeeping -/

/-- A non-trivial simple path in `G` with explicit distinct endpoints `fst ≠ snd`. -/
structure PathPiece {V : Type*} (G : SimpleGraph V) where
  fst : V
  snd : V
  walk : G.Walk fst snd
  isPath : walk.IsPath
  ne_ends : fst ≠ snd

/-- Reverse the orientation of a `PathPiece`. -/
def PathPiece.reverse {V : Type*} {G : SimpleGraph V} (P : PathPiece G) : PathPiece G where
  fst := P.snd
  snd := P.fst
  walk := P.walk.reverse
  isPath := P.isPath.reverse
  ne_ends := P.ne_ends.symm

@[simp]
lemma PathPiece.reverse_edgeSet {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    P.reverse.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  simp [PathPiece.reverse, Walk.toSubgraph_reverse]

@[simp]
lemma PathPiece.reverse_support {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    P.reverse.walk.support = P.walk.support.reverse := by
  simp [PathPiece.reverse, Walk.support_reverse]

/-- Map a `PathPiece` along an injective graph homomorphism. -/
def PathPiece.map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) : PathPiece G' where
  fst := f P.fst
  snd := f P.snd
  walk := P.walk.map f
  isPath := P.isPath.map hf
  ne_ends := hf.ne P.ne_ends

lemma PathPiece.map_edgeSet {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) :
    (P.map f hf).walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  change (P.walk.map f).toSubgraph.edgeSet = _
  rw [Walk.toSubgraph_map, Subgraph.edgeSet_map]

lemma PathPiece.map_support {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) :
    (P.map f hf).walk.support = P.walk.support.map f := by
  simp [PathPiece.map, Walk.support_map]

/-- Number of paths in `L` having `v` as one of their two endpoints. -/
def endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) : ℕ :=
  L.countP (fun P => decide (v = P.fst ∨ v = P.snd))

@[simp]
lemma endCount_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v : V) :
    endCount ([] : List (PathPiece G)) v = 0 := rfl

lemma endCount_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L v := by
  by_cases h : v = P.fst ∨ v = P.snd <;> simp [endCount, h, Nat.add_comm]

lemma endCount_append {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L₁ L₂ : List (PathPiece G)) (v : V) :
    endCount (L₁ ++ L₂) v = endCount L₁ v + endCount L₂ v := by
  simp [endCount, List.countP_append]

lemma endCount_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) :
    endCount L v ≤ L.length := by
  exact List.countP_le_length

/-- Handshaking lemma for path lists: the sum of endpoint counts over all vertices equals `2 * |L|`. -/
lemma sum_endCount_eq_two_mul_length {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) :
    (∑ v : V, endCount L v) = 2 * L.length := by
  induction L with
  | nil => simp
  | cons P L ih =>
    simp only [endCount_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have hP : (∑ v : V, if v = P.fst ∨ v = P.snd then (1 : ℕ) else 0) = 2 := by
      have hset : (Finset.univ.filter (fun v : V => v = P.fst ∨ v = P.snd)) = {P.fst, P.snd} := by
        ext v; simp
      rw [← Finset.card_filter, hset, Finset.card_pair P.ne_ends]
    omega

lemma endCount_map_apply {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) (v : V) :
    endCount (L.map (PathPiece.map f hf)) (f v) = endCount L v := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    simp only [List.map_cons, endCount_cons, PathPiece.map, ih]
    have hiff : (f v = f P.fst ∨ f v = f P.snd) ↔ (v = P.fst ∨ v = P.snd) := by
      simp [hf.eq_iff]
    simp [hiff]

lemma endCount_map_of_notMem_range {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) {w : W}
    (hw : w ∉ Set.range f) :
    endCount (L.map (PathPiece.map f hf)) w = 0 := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    simp only [List.map_cons, endCount_cons, PathPiece.map, ih, add_zero]
    have h1 : w ≠ f P.fst := fun h => hw ⟨P.fst, h.symm⟩
    have h2 : w ≠ f P.snd := fun h => hw ⟨P.snd, h.symm⟩
    simp [h1, h2]

/-- Edge union of a list of path pieces. -/
def edgeUnion {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Set (Sym2 V) :=
  ⋃ P ∈ L, P.walk.toSubgraph.edgeSet

@[simp]
lemma edgeUnion_nil {V : Type*} {G : SimpleGraph V} :
    edgeUnion ([] : List (PathPiece G)) = ∅ := by
  simp [edgeUnion]

lemma edgeUnion_cons {V : Type*} {G : SimpleGraph V} (P : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (P :: L) = P.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e; simp [edgeUnion]

lemma edgeUnion_append {V : Type*} {G : SimpleGraph V} (L₁ L₂ : List (PathPiece G)) :
    edgeUnion (L₁ ++ L₂) = edgeUnion L₁ ∪ edgeUnion L₂ := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨P, h1 | h2, he⟩
    · exact Or.inl ⟨P, h1, he⟩
    · exact Or.inr ⟨P, h2, he⟩
  · rintro (⟨P, h1, he⟩ | ⟨P, h2, he⟩)
    · exact ⟨P, Or.inl h1, he⟩
    · exact ⟨P, Or.inr h2, he⟩

/-- Pairwise edge-disjointness of a list of path pieces. -/
def PairwiseEdgeDisj {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Prop :=
  L.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet)

/-- A list of non-trivial simple paths that edge-disjointly partitions `E(G)`. -/
def IsPathListDecomp {V : Type*} (G : SimpleGraph V) (L : List (PathPiece G)) : Prop :=
  PairwiseEdgeDisj L ∧ edgeUnion L = G.edgeSet

/-- Convert a `PathPiece` decomposition list `L` into a `Finset G.Subgraph` decomposition
of cardinality `≤ L.length`. -/
lemma IsPathListDecomp.toFinset_decomp {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ L.length := by
  classical
  let D : Finset G.Subgraph := (L.map (fun P => P.walk.toSubgraph)).toFinset
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    simp only [D, List.mem_toFinset, List.mem_map] at hH
    rcases hH with ⟨P, _, rfl⟩
    exact ⟨P.fst, P.snd, P.walk, P.isPath, rfl⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH₁ hH₂
    rcases hH₁ with ⟨P₁, hP₁, rfl⟩
    rcases hH₂ with ⟨P₂, hP₂, rfl⟩
    have hPne : P₁ ≠ P₂ := fun h => hne (by subst h; rfl)
    rcases List.mem_iff_getElem.mp hP₁ with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hP₂ with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hPne (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hL.1 i j hi hj hlt
    · exact (List.pairwise_iff_getElem.mp hL.1 j i hj hi hgt).symm
  · rw [← hL.2]
    ext e
    simp only [D, edgeUnion, Set.mem_iUnion, List.mem_toFinset, List.mem_map, exists_prop]
    constructor
    · rintro ⟨H, ⟨P, hPL, rfl⟩, he⟩
      exact ⟨P, hPL, he⟩
    · rintro ⟨P, hPL, he⟩
      exact ⟨P.walk.toSubgraph, ⟨P, hPL, rfl⟩, he⟩
  · calc D.card ≤ (L.map (fun P => P.walk.toSubgraph)).length := List.toFinset_card_le _
      _ = L.length := List.length_map _

lemma PairwiseEdgeDisj.map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {L : List (PathPiece G)}
    (hL : PairwiseEdgeDisj L) :
    PairwiseEdgeDisj (L.map (PathPiece.map f hf)) := by
  rw [PairwiseEdgeDisj, List.pairwise_map]
  refine hL.imp ?_
  intro P Q hd
  rw [PathPiece.map_edgeSet, PathPiece.map_edgeSet]
  exact Set.disjoint_image_of_injective (sym2_map_injective hf) hd

lemma edgeUnion_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) :
    edgeUnion (L.map (PathPiece.map f hf)) = Sym2.map f '' edgeUnion L := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨P, hPL, rfl⟩, he⟩
    rw [PathPiece.map_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨P, hPL, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨P, hPL, he₀⟩, rfl⟩
    refine ⟨P.map f hf, ⟨P, hPL, rfl⟩, ?_⟩
    rw [PathPiece.map_edgeSet]
    exact ⟨e₀, he₀, rfl⟩

/-! ## 2. Exact Cut-Vertex Path Merging (`exists_merge_at`) -/

/-- Helper: extract a path piece satisfying `p` from a list, preserving `PairwiseEdgeDisj`,
`edgeUnion`, support containment, length, and `endCount`. -/
lemma extract_piece {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (p : PathPiece G → Bool)
    (hpos : 0 < L.countP p) :
    ∃ (P : PathPiece G) (L' : List (PathPiece G)),
      p P = true ∧
      (∀ Q ∈ L', Q ∈ L) ∧
      P ∈ L ∧
      (PairwiseEdgeDisj L → PairwiseEdgeDisj L' ∧
        Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L')) ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∪ edgeUnion L' ∧
      L.length = L'.length + 1 ∧
      ∀ v : V, endCount L v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L' v := by
  induction L with
  | nil => simp at hpos
  | cons A L ih =>
    by_cases hA : p A = true
    · refine ⟨A, L, hA, fun Q hQ => List.mem_cons_of_mem A hQ, List.mem_cons_self, ?_, ?_, ?_, ?_⟩
      · intro hpd
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
        refine ⟨hpd.2, ?_⟩
        rw [Set.disjoint_left]
        intro e heA heL
        simp only [edgeUnion, Set.mem_iUnion] at heL
        rcases heL with ⟨Q, hQL, heQ⟩
        exact Set.disjoint_left.mp (hpd.1 Q hQL) heA heQ
      · exact edgeUnion_cons A L
      · simp
      · intro v; exact endCount_cons A L v
    · have hAfalse : p A = false := Bool.eq_false_iff.mpr hA
      have hpos' : 0 < L.countP p := by
        rw [List.countP_cons, hAfalse] at hpos
        simpa using hpos
      obtain ⟨P, L', hpP, hsub, hPL, hpd_fn, hunion, hlen, hend⟩ := ih hpos'
      refine ⟨P, A :: L', hpP, ?_, List.mem_cons_of_mem A hPL, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem A (hsub Q hQ')
      · intro hpd
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
        obtain ⟨hpdL', hdisjPL'⟩ := hpd_fn hpd.2
        refine ⟨?_, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          exact ⟨fun Q hQ => hpd.1 Q (hsub Q hQ), hpdL'⟩
        · rw [edgeUnion_cons]
          exact Disjoint.union_right (hpd.1 P hPL).symm hdisjPL'
      · rw [edgeUnion_cons, edgeUnion_cons, hunion]
        ext e; simp only [Set.mem_union]; tauto
      · simp [hlen]
      · intro v
        rw [endCount_cons, endCount_cons, hend v]
        omega

lemma orient_snd {V : Type*} {G : SimpleGraph V} (P : PathPiece G) (x : V)
    (hx : x = P.fst ∨ x = P.snd) :
    ∃ P' : PathPiece G,
      P'.snd = x ∧
      P'.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ v, v ∈ P'.walk.support ↔ v ∈ P.walk.support) ∧
      (∀ v, (v = P'.fst ∨ v = P'.snd) ↔ (v = P.fst ∨ v = P.snd)) := by
  rcases hx with rfl | rfl
  · exact ⟨P.reverse, rfl, P.reverse_edgeSet, fun v => by simp, fun v => by simp [PathPiece.reverse, or_comm]⟩
  · exact ⟨P, rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

lemma orient_fst {V : Type*} {G : SimpleGraph V} (Q : PathPiece G) (x : V)
    (hx : x = Q.fst ∨ x = Q.snd) :
    ∃ Q' : PathPiece G,
      Q'.fst = x ∧
      Q'.walk.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet ∧
      (∀ v, v ∈ Q'.walk.support ↔ v ∈ Q.walk.support) ∧
      (∀ v, (v = Q'.fst ∨ v = Q'.snd) ↔ (v = Q.fst ∨ v = Q.snd)) := by
  rcases hx with rfl | rfl
  · exact ⟨Q, rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · exact ⟨Q.reverse, rfl, Q.reverse_edgeSet, fun v => by simp, fun v => by simp [PathPiece.reverse, or_comm]⟩

lemma walk_start_notMem_support_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.IsPath) : u ∉ w.support.tail := by
  cases w with
  | nil => simp
  | cons hadj rest =>
    have hnd := hw.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    simpa [Walk.support_cons] using hnd.1

/-- Merge `m` pairs of `x`-endpoint paths between two edge-disjoint path collections `L₁`
(supported in `S₁`) and `L₂` (supported in `S₂`) where `S₁ ∩ S₂ ⊆ {x}`. -/
theorem exists_merge_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (x : V) (S₁ S₂ : Set V) (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = x)
    (L₁ L₂ : List (PathPiece G))
    (hpd₁ : PairwiseEdgeDisj L₁) (hpd₂ : PairwiseEdgeDisj L₂)
    (hdisj₁₂ : Disjoint (edgeUnion L₁) (edgeUnion L₂))
    (hsupp₁ : ∀ P ∈ L₁, ∀ v ∈ P.walk.support, v ∈ S₁)
    (hsupp₂ : ∀ Q ∈ L₂, ∀ v ∈ Q.walk.support, v ∈ S₂)
    (m : ℕ) (hm₁ : m ≤ endCount L₁ x) (hm₂ : m ≤ endCount L₂ x) :
    ∃ L : List (PathPiece G),
      PairwiseEdgeDisj L ∧
      edgeUnion L = edgeUnion L₁ ∪ edgeUnion L₂ ∧
      (∀ P ∈ L, ∀ v ∈ P.walk.support, v ∈ S₁ ∪ S₂) ∧
      L.length + m = L₁.length + L₂.length ∧
      endCount L x + 2 * m = endCount L₁ x + endCount L₂ x ∧
      (∀ v, v ≠ x → endCount L v = endCount L₁ v + endCount L₂ v) := by
  induction m generalizing L₁ L₂ with
  | zero =>
    refine ⟨L₁ ++ L₂, ?_, edgeUnion_append L₁ L₂, ?_, by simp, by simp [endCount_append], ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_append]
      refine ⟨hpd₁, hpd₂, ?_⟩
      intro P hP Q hQ
      refine hdisj₁₂.mono ?_ ?_
      · intro e he; exact Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
      · intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
    · intro P hP v hv
      rcases List.mem_append.mp hP with h1 | h2
      · exact Or.inl (hsupp₁ P h1 v hv)
      · exact Or.inr (hsupp₂ P h2 v hv)
    · intro v _; exact endCount_append L₁ L₂ v
  | succ m ih =>
    have hpos₁ : 0 < L₁.countP (fun P => decide (x = P.fst ∨ x = P.snd)) := by
      change 0 < endCount L₁ x; omega
    have hpos₂ : 0 < L₂.countP (fun P => decide (x = P.fst ∨ x = P.snd)) := by
      change 0 < endCount L₂ x; omega
    obtain ⟨P, L₁', hpP, hsub₁, hPL₁, hpd₁_fn, hunion₁, hlen₁, hend₁⟩ :=
      extract_piece L₁ _ hpos₁
    obtain ⟨Q, L₂', hpQ, hsub₂, hQL₂, hpd₂_fn, hunion₂, hlen₂, hend₂⟩ :=
      extract_piece L₂ _ hpos₂
    obtain ⟨hpd₁', hdisjPL₁'⟩ := hpd₁_fn hpd₁
    obtain ⟨hpd₂', hdisjQL₂'⟩ := hpd₂_fn hpd₂
    have hPx : x = P.fst ∨ x = P.snd := by simpa using hpP
    have hQx : x = Q.fst ∨ x = Q.snd := by simpa using hpQ
    obtain ⟨P', hP'_snd, hP'_edge, hP'_supp_iff, hP'_ends⟩ := orient_snd P x hPx
    obtain ⟨Q', hQ'_fst, hQ'_edge, hQ'_supp_iff, hQ'_ends⟩ := orient_fst Q x hQx
    have hP'_supp : ∀ v ∈ P'.walk.support, v ∈ S₁ :=
      fun v hv => hsupp₁ P hPL₁ v ((hP'_supp_iff v).mp hv)
    have hQ'_supp : ∀ v ∈ Q'.walk.support, v ∈ S₂ :=
      fun v hv => hsupp₂ Q hQL₂ v ((hQ'_supp_iff v).mp hv)
    -- Build merged path PQ from P'.fst to Q'.snd via x
    let wP : G.Walk P'.fst x := P'.walk.copy rfl hP'_snd
    let wQ : G.Walk x Q'.snd := Q'.walk.copy hQ'_fst rfl
    have hwP_path : wP.IsPath := by simpa [wP] using P'.isPath
    have hwQ_path : wQ.IsPath := by simpa [wQ] using Q'.isPath
    have hwP_supp : wP.support = P'.walk.support := Walk.support_copy _ _ _
    have hwQ_supp : wQ.support = Q'.walk.support := Walk.support_copy _ _ _
    have hdisj_supp : wP.support.Disjoint wQ.support.tail := by
      intro v hvP hvQ
      rw [hwP_supp] at hvP
      have hvQ_mem : v ∈ wQ.support := List.mem_of_mem_tail hvQ
      rw [hwQ_supp] at hvQ_mem
      have hvx : v = x := hinter v (hP'_supp v hvP) (hQ'_supp v hvQ_mem)
      rw [hvx] at hvQ
      exact walk_start_notMem_support_tail wQ hwQ_path hvQ
    have hPQ_ne : P'.fst ≠ Q'.snd := by
      intro heq
      have h1 : P'.fst ∈ S₁ := hP'_supp P'.fst (Walk.start_mem_support P'.walk)
      have h2 : Q'.snd ∈ S₂ := hQ'_supp Q'.snd (Walk.end_mem_support Q'.walk)
      have hfx : P'.fst = x := hinter P'.fst h1 (heq ▸ h2)
      exact P'.ne_ends (hfx.trans hP'_snd.symm)
    let PQ : PathPiece G :=
      { fst := P'.fst
        snd := Q'.snd
        walk := wP.append wQ
        isPath := isPath_append_of_disjoint hwP_path hwQ_path hdisj_supp
        ne_ends := hPQ_ne }
    have hPQ_edge : PQ.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet := by
      have hm := (path_merge_at_common_endpoint hwP_path hwQ_path hdisj_supp).2
      change (wP.append wQ).toSubgraph.edgeSet = _
      rw [hm]
      have heP : wP.toSubgraph.edgeSet = P'.walk.toSubgraph.edgeSet := by
        ext e; simp [wP]
      have heQ : wQ.toSubgraph.edgeSet = Q'.walk.toSubgraph.edgeSet := by
        ext e; simp [wQ]
      rw [heP, heQ, hP'_edge, hQ'_edge]
    have hPQ_supp : ∀ v ∈ PQ.walk.support, v ∈ S₁ ∪ S₂ := by
      intro v hv
      change v ∈ (wP.append wQ).support at hv
      rw [Walk.support_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · rw [hwP_supp] at h1; exact Or.inl (hP'_supp v h1)
      · have h2' : v ∈ wQ.support := List.mem_of_mem_tail h2
        rw [hwQ_supp] at h2'; exact Or.inr (hQ'_supp v h2')
    have hdisj₁₂' : Disjoint (edgeUnion L₁') (edgeUnion L₂') := by
      refine hdisj₁₂.mono ?_ ?_
      · rw [hunion₁]; exact Set.subset_union_right
      · rw [hunion₂]; exact Set.subset_union_right
    have hm₁' : m ≤ endCount L₁' x := by
      have := hend₁ x; simp [hPx] at this; omega
    have hm₂' : m ≤ endCount L₂' x := by
      have := hend₂ x; simp [hQx] at this; omega
    obtain ⟨Lrest, hpd_r, hunion_r, hsupp_r, hlen_r, hendx_r, hendv_r⟩ :=
      ih L₁' L₂' hpd₁' hpd₂' hdisj₁₂'
        (fun A hA => hsupp₁ A (hsub₁ A hA))
        (fun B hB => hsupp₂ B (hsub₂ B hB))
        hm₁' hm₂'
    refine ⟨PQ :: Lrest, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨?_, hpd_r⟩
      intro R hR
      rw [hPQ_edge]
      have hRsub : R.walk.toSubgraph.edgeSet ⊆ edgeUnion L₁' ∪ edgeUnion L₂' := by
        rw [← hunion_r]; intro e he; exact Set.mem_iUnion₂.mpr ⟨R, hR, he⟩
      have hPdisj : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L₁' ∪ edgeUnion L₂') :=
        Disjoint.union_right hdisjPL₁' (hdisj₁₂.mono
          (by rw [hunion₁]; exact Set.subset_union_left)
          (by rw [hunion₂]; exact Set.subset_union_right))
      have hQdisj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L₁' ∪ edgeUnion L₂') :=
        Disjoint.union_right (hdisj₁₂.symm.mono
          (by rw [hunion₂]; exact Set.subset_union_left)
          (by rw [hunion₁]; exact Set.subset_union_right)) hdisjQL₂'
      exact (Disjoint.union_left hPdisj hQdisj).mono_right hRsub
    · rw [edgeUnion_cons, hPQ_edge, hunion_r, hunion₁, hunion₂]
      ext e; simp only [Set.mem_union]; tauto
    · intro R hR v hv
      rcases List.mem_cons.mp hR with rfl | hR'
      · exact hPQ_supp v hv
      · exact hsupp_r R hR' v hv
    · simp only [List.length_cons]
      omega
    · rw [endCount_cons]
      have hPQ_notx : ¬ (x = PQ.fst ∨ x = PQ.snd) := by
        rintro (h1 | h2)
        · exact P'.ne_ends (h1.symm.trans hP'_snd.symm)
        · exact Q'.ne_ends (hQ'_fst.trans h2)
      simp only [hPQ_notx, ↓reduceIte, zero_add]
      have h1 := hend₁ x; simp [hPx] at h1
      have h2 := hend₂ x; simp [hQx] at h2
      omega
    · intro v hvx
      rw [endCount_cons, hendv_r v hvx, hend₁ v, hend₂ v]
      have h1 : (v = P.fst ∨ v = P.snd) ↔ v = P'.fst := by
        rw [← hP'_ends v, hP'_snd]
        exact ⟨fun h => h.resolve_right hvx, Or.inl⟩
      have h2 : (v = Q.fst ∨ v = Q.snd) ↔ v = Q'.snd := by
        rw [← hQ'_ends v, hQ'_fst]
        exact ⟨fun h => h.resolve_left hvx, Or.inr⟩
      have hne_PQ : P'.fst ≠ Q'.snd := hPQ_ne
      change (if v = P'.fst ∨ v = Q'.snd then 1 else 0) + _ = _
      simp only [h1, h2]
      by_cases hv1 : v = P'.fst <;> by_cases hv2 : v = Q'.snd
      · exact absurd (hv1.symm.trans hv2) hne_PQ
      · simp [hv1, hne_PQ]; omega
      · simp [hv2, hne_PQ.symm]; omega
      · simp [hv1, hv2]

/-! ## 3. Core Invariants: `PDagger`, `PTree`, `IsTwoConnected` & Theorem A -/

/-- The cut-vertex-closed strengthened invariant `P†(G, y)`:
`G` admits a path decomposition `L` with `2 * |L| ≤ n + 1` and `2 * |L| + 1 ≤ n + e_y`. -/
def PDagger {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (y : V) : Prop :=
  ∃ L : List (PathPiece G),
    IsPathListDecomp G L ∧
    2 * L.length ≤ Fintype.card V + 1 ∧
    2 * L.length + 1 ≤ Fintype.card V + endCount L y

/-- The block-cut-tree demand-matching invariant `P_tree(B)`:
for every root `y ∈ V(B)` and demand vector `t : V(B) → {0, 1, 2}`, there is a path
decomposition `L` of `B` with `∑_{v ≠ y} |e_v - t_v| + 1 ≤ |V(B)|` and
`e_y + ∑_{v ≠ y} |e_v - t_v| ≤ |V(B)| + 1`. -/
def PTree {W : Type*} [Fintype W] [DecidableEq W] (B : SimpleGraph W) : Prop :=
  ∀ (y : W) (t : W → ℕ), (∀ v, v ≠ y → t v ≤ 2) →
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card W + 1

/-- Standard 2-connectivity: `|V| ≥ 3`, connected, and deleting any vertex preserves connectivity. -/
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧
  ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

/-- `PDagger G y` immediately implies Gallai's bound `erdos_583` for `G`. -/
theorem erdos_583_of_pDagger {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {y : V} (h : PDagger G y) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  rcases h with ⟨L, hdec, hlen, _⟩
  obtain ⟨D, hP, hD, hcard⟩ := hdec.toFinset_decomp
  refine ⟨D, hP, hD, ?_⟩
  rw [ceil_div_two_eq]
  omega

/-- `PTree B` implies `PDagger B y` (simply set `t ≡ 0`). -/
theorem pDagger_of_pTree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} (h : PTree B) (y : W) :
    PDagger B y := by
  obtain ⟨L, hdec, hsum, htot⟩ := h y (fun _ => 0) (fun _ _ => Nat.zero_le 2)
  have hdist : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) 0) =
      ∑ v ∈ Finset.univ.erase y, endCount L v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Nat.dist]
  have hhand : endCount L y + ∑ v ∈ Finset.univ.erase y, endCount L v = 2 * L.length := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    exact sum_endCount_eq_two_mul_length L
  rw [hdist] at hsum htot
  refine ⟨L, hdec, ?_, ?_⟩ <;> omega

@[simp]
lemma indHom_apply {V : Type*} (G : SimpleGraph V) (S : Set V) (u : S) :
    indHom G S u = u.1 := rfl

lemma image_indHom_edgeSet_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (a b : V) :
    s(a, b) ∈ Sym2.map (indHom G S) '' (G.induce S).edgeSet ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  constructor
  · rintro ⟨e, he, heq⟩
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    simp only [Sym2.map_mk, indHom_apply, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he, u.2, v.2⟩
    · exact ⟨he.symm, v.2, u.2⟩
  · rintro ⟨hab, ha, hb⟩
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩

/-- **Theorem A (Single Cut-Vertex Closure of `PDagger`):**
If `G` splits at cut-vertex `y` into two induced subgraphs on `S₁, S₂` with `S₁ ∩ S₂ = {y}`,
`S₁ ∪ S₂ = univ`, and `E(G) = E(G[S₁]) ∪ E(G[S₂])`, then
`PDagger (G.induce S₁) ⟨y, _⟩ ∧ PDagger (G.induce S₂) ⟨y, _⟩ → PDagger G y`. -/
theorem pDagger_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (y : V) (S₁ S₂ : Set V) [Fintype S₁] [Fintype S₂]
    (hy₁ : y ∈ S₁) (hy₂ : y ∈ S₂)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = y)
    (hcover : ∀ v, v ∈ S₁ ∨ v ∈ S₂)
    (hedges : ∀ u v, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    (h₁ : PDagger (G.induce S₁) ⟨y, hy₁⟩)
    (h₂ : PDagger (G.induce S₂) ⟨y, hy₂⟩) :
    PDagger G y := by
  rcases h₁ with ⟨L₁, hdec₁, hlen₁, hdef₁⟩
  rcases h₂ with ⟨L₂, hdec₂, hlen₂, hdef₂⟩
  -- Lift L₁ and L₂ into G via indHom
  let M₁ := L₁.map (PathPiece.map (indHom G S₁) (indHom_injective G S₁))
  let M₂ := L₂.map (PathPiece.map (indHom G S₂) (indHom_injective G S₂))
  have hpd₁ : PairwiseEdgeDisj M₁ := hdec₁.1.map _ _
  have hpd₂ : PairwiseEdgeDisj M₂ := hdec₂.1.map _ _
  have hsupp₁ : ∀ P ∈ M₁, ∀ v ∈ P.walk.support, v ∈ S₁ := by
    intro P hP v hv
    rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
    rw [PathPiece.map_support, List.mem_map] at hv
    rcases hv with ⟨u, _, rfl⟩
    exact u.2
  have hsupp₂ : ∀ Q ∈ M₂, ∀ v ∈ Q.walk.support, v ∈ S₂ := by
    intro Q hQ v hv
    rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
    rw [PathPiece.map_support, List.mem_map] at hv
    rcases hv with ⟨u, _, rfl⟩
    exact u.2
  have hdisj₁₂ : Disjoint (edgeUnion M₁) (edgeUnion M₂) := by
    rw [edgeUnion_map, edgeUnion_map, hdec₁.2, hdec₂.2, Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ a b =>
    rw [image_indHom_edgeSet_iff] at he₁ he₂
    exact he₁.1.ne ((hinter a he₁.2.1 he₂.2.1).trans (hinter b he₁.2.2 he₂.2.2).symm)
  have hunion : edgeUnion M₁ ∪ edgeUnion M₂ = G.edgeSet := by
    rw [edgeUnion_map, edgeUnion_map, hdec₁.2, hdec₂.2]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, image_indHom_edgeSet_iff, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1),
      fun hab => (hedges a b hab).elim (fun h1 => Or.inl ⟨hab, h1⟩) (fun h2 => Or.inr ⟨hab, h2⟩)⟩
  have he₁ : endCount M₁ y = endCount L₁ ⟨y, hy₁⟩ :=
    endCount_map_apply (indHom G S₁) (indHom_injective G S₁) L₁ ⟨y, hy₁⟩
  have he₂ : endCount M₂ y = endCount L₂ ⟨y, hy₂⟩ :=
    endCount_map_apply (indHom G S₂) (indHom_injective G S₂) L₂ ⟨y, hy₂⟩
  -- Merge m = min e₁ e₂ pairs at y!
  let m := min (endCount M₁ y) (endCount M₂ y)
  obtain ⟨L, hpdL, hunionL, _, hlenL, hendxL, _⟩ :=
    exists_merge_at y S₁ S₂ hinter M₁ M₂ hpd₁ hpd₂ hdisj₁₂ hsupp₁ hsupp₂ m
      (min_le_left _ _) (min_le_right _ _)
  -- Vertex cardinality arithmetic: |S₁| + |S₂| = |V| + 1
  have hcard_sum : Fintype.card S₁ + Fintype.card S₂ = Fintype.card V + 1 := by
    classical
    have h1 : Fintype.card S₁ = (Finset.univ.filter (· ∈ S₁)).card := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (· ∈ S₁)) (by simp)]
    have h2 : Fintype.card S₂ = (Finset.univ.filter (· ∈ S₂)).card := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (· ∈ S₂)) (by simp)]
    rw [h1, h2, ← Finset.card_union_add_card_inter]
    have hu : Finset.univ.filter (· ∈ S₁) ∪ Finset.univ.filter (· ∈ S₂) = Finset.univ := by
      ext v; simp [hcover v]
    have hi : Finset.univ.filter (· ∈ S₁) ∩ Finset.univ.filter (· ∈ S₂) = {y} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨hv1, hv2⟩ => hinter v hv1 hv2, fun h => h ▸ ⟨hy₁, hy₂⟩⟩
    rw [hu, hi, Finset.card_univ, Finset.card_singleton]
  have hM₁_len : M₁.length = L₁.length := List.length_map _
  have hM₂_len : M₂.length = L₂.length := List.length_map _
  refine ⟨L, ⟨hpdL, hunionL.trans hunion⟩, ?_, ?_⟩ <;> omega

/-! ## 4. Base Cases (`|V| = 1`, `K₂`) & Isomorphism Transfer of `PTree` -/

lemma pDagger_of_card_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 1) (y : V) :
    PDagger G y := by
  refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, by simp, by simp [hcard]⟩
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [edgeUnion_nil, Set.mem_empty_iff_false, SimpleGraph.mem_edgeSet, false_iff]
  intro hab
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  exact hab.ne (Subsingleton.elim a b)

/-- Unconditional proof of `PTree` for `K₂` (any connected graph on 2 vertices). -/
theorem pTree_of_card_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) (hcard : Fintype.card W = 2) (hB : B.Connected) :
    PTree B := by
  intro y t ht
  have herase_card : (Finset.univ.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp herase_card
  have hzy : z ≠ y := by
    have hz_mem : z ∈ Finset.univ.erase y := by rw [hz_eq]; exact Finset.mem_singleton_self z
    exact (Finset.mem_erase.mp hz_mem).1
  have hall : ∀ v : W, v = y ∨ v = z := by
    intro v
    by_cases hvy : v = y
    · exact Or.inl hvy
    · right
      have hv_mem : v ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ v⟩
      rw [hz_eq, Finset.mem_singleton] at hv_mem
      exact hv_mem
  have hadj : B.Adj y z := by
    obtain ⟨w⟩ := hB y z
    cases w with
    | nil => exact absurd rfl hzy.symm
    | cons h rest =>
      rename_i u
      rcases hall u with rfl | rfl
      · exact absurd rfl h.ne
      · exact h
  let P : PathPiece B :=
    { fst := y
      snd := z
      walk := Walk.cons hadj Walk.nil
      isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hzy.symm])
      ne_ends := hzy.symm }
  refine ⟨[P], ⟨List.pairwise_singleton _ _, ?_⟩, ?_, ?_⟩
  · ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [edgeUnion_cons, edgeUnion_nil, Set.union_empty, Walk.mem_edges_toSubgraph,
      SimpleGraph.mem_edgeSet, P, Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
    constructor
    · intro h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hab
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
      · exact absurd rfl hab.ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab.ne
  · rw [hz_eq, Finset.sum_singleton]
    have hez : endCount [P] z = 1 := by simp [endCount_cons, P]
    have htz : t z ≤ 2 := ht z hzy
    rw [hez, hcard]
    unfold Nat.dist
    omega
  · rw [hz_eq, Finset.sum_singleton]
    have hey : endCount [P] y = 1 := by simp [endCount_cons, P]
    have hez : endCount [P] z = 1 := by simp [endCount_cons, P]
    have htz : t z ≤ 2 := ht z hzy
    rw [hey, hez, hcard]
    unfold Nat.dist
    omega

/-- Transfer `PTree` backwards across a graph isomorphism `e : B ≃g B'`. -/
lemma pTree_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {B : SimpleGraph V} {B' : SimpleGraph W} (e : B ≃g B') (hB' : PTree B') :
    PTree B := by
  intro y t ht
  let t' : W → ℕ := fun w => t (e.symm w)
  have ht' : ∀ w, w ≠ e y → t' w ≤ 2 := by
    intro w hw
    apply ht (e.symm w)
    intro heq
    apply hw
    have := congrArg e heq
    simpa using this
  obtain ⟨L', hdec', hsum', htot'⟩ := hB' (e y) t' ht'
  let L := L'.map (PathPiece.map e.symm.toHom e.symm.injective)
  have hend_eq : ∀ v : V, endCount L v = endCount L' (e v) := by
    intro v
    have h := endCount_map_apply e.symm.toHom e.symm.injective L' (e v)
    simpa [L] using h
  have hsum_eq : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
      ∑ w ∈ Finset.univ.erase (e y), Nat.dist (endCount L' w) (t' w) := by
    refine Finset.sum_bij (fun v _ => e v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
      exact e.injective.ne hv
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro w hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      intro h
      exact hw (by simpa using congrArg e h)
    · intro v _
      simp [hend_eq v, t']
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨L, ⟨hdec'.1.map _ _, ?_⟩, ?_, ?_⟩
  · rw [edgeUnion_map, hdec'.2]
    exact edgeSet_iso_image e.symm
  · rw [hsum_eq, hcard]; exact hsum'
  · rw [hend_eq y, hsum_eq, hcard]; exact htot'

/-! ## 5. Walk Lifting, Cut-Vertex Splits, and Block Convexity -/

/-- Lift a walk in `G` whose entire support lies in `S` to a walk in `G.induce S`. -/
def liftWalk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ S),
      (G.induce S).Walk ⟨u, hw u (Walk.start_mem_support w)⟩
        ⟨v, hw v (Walk.end_mem_support w)⟩
  | _, _, .nil, _ => .nil
  | _, _, @Walk.cons _ _ a b _ h rest, hw =>
    have hb : b ∈ S := hw b (by simp [Walk.support_cons])
    have hadj : (G.induce S).Adj ⟨a, hw a (Walk.start_mem_support (.cons h rest))⟩ ⟨b, hb⟩ := h
    .cons hadj (liftWalk rest (fun z hz => hw z (by simp [Walk.support_cons, hz])))

/-- If `G` is connected and `U ⊆ {y}ᶜ` is closed under adjacency away from `y`, then
`G.induce (insert y U)` is connected. -/
lemma connected_induce_insert_of_closed {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (y : V) (U : Set V) (hyU : y ∉ U)
    (hclosed : ∀ u ∈ U, ∀ v, G.Adj u v → v ≠ y → v ∈ U) :
    (G.induce (insert y U)).Connected := by
  have hy_mem : y ∈ insert y U := Set.mem_insert y U
  have hreach_y : ∀ u (hu : u ∈ U),
      (G.induce (insert y U)).Reachable ⟨u, Set.mem_insert_of_mem y hu⟩ ⟨y, hy_mem⟩ := by
    intro u hu
    obtain ⟨w⟩ := hG u y
    have hwalk : ∀ {a b : V} (p : G.Walk a b), b = y → ∀ (ha : a ∈ U),
        (G.induce (insert y U)).Reachable ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨y, hy_mem⟩ := by
      intro a b p
      induction p with
      | nil => intro hby ha; exact absurd (hby ▸ ha) hyU
      | @cons a c b h rest ih =>
        intro hby ha
        by_cases hcy : c = y
        · have hay : G.Adj a y := hcy ▸ h
          exact Adj.reachable (show (G.induce (insert y U)).Adj
            ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨y, hy_mem⟩ from hay)
        · have hcU : c ∈ U := hclosed a ha c h hcy
          exact (Adj.reachable (show (G.induce (insert y U)).Adj
            ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨c, Set.mem_insert_of_mem y hcU⟩ from h)).trans
            (ih hby hcU)
    exact hwalk w rfl hu
  have : Nonempty (insert y U : Set V) := ⟨⟨y, hy_mem⟩⟩
  refine ⟨fun a b => ?_⟩
  have hto_y : ∀ x : (insert y U : Set V), (G.induce (insert y U)).Reachable x ⟨y, hy_mem⟩ := by
    rintro ⟨x, hx⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxU
    · exact Reachable.refl _
    · exact hreach_y x hxU
  exact (hto_y a).trans (hto_y b).symm

/-- Splitting a connected graph on `≥ 3` vertices at a cut-vertex `y`. -/
lemma exists_cutVertex_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (y : V) (hcut : ¬ (G.induce ({y}ᶜ : Set V)).Connected) :
    ∃ (S₁ S₂ : Set V),
      y ∈ S₁ ∧ y ∈ S₂ ∧
      (∀ v, v ∈ S₁ → v ∈ S₂ → v = y) ∧
      (∀ v, v ∈ S₁ ∨ v ∈ S₂) ∧
      (∀ u v, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂)) ∧
      (G.induce S₁).Connected ∧
      (G.induce S₂).Connected ∧
      (∀ [Fintype S₁], Fintype.card S₁ < Fintype.card V) ∧
      (∀ [Fintype S₂], Fintype.card S₂ < Fintype.card V) := by
  classical
  have hne_compl : ({y}ᶜ : Set V).Nonempty := by
    have : 1 < Fintype.card V := by omega
    obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card this y
    exact ⟨u, hu⟩
  obtain ⟨u₀, hu₀⟩ := hne_compl
  have hu₀_ne : u₀ ≠ y := hu₀
  let C : Set V := {v : V | ∃ hv : v ≠ y, (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩}
  have hu₀C : u₀ ∈ C := ⟨hu₀_ne, Reachable.refl _⟩
  have hnot_all : ∃ w : V, w ≠ y ∧ w ∉ C := by
    by_contra hall
    push Not at hall
    apply hcut
    have : Nonempty ({y}ᶜ : Set V) := ⟨⟨u₀, hu₀⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ a := by
      rcases hall a.1 a.2 with ⟨_, h⟩; exact h
    have hb : (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ b := by
      rcases hall b.1 b.2 with ⟨_, h⟩; exact h
    exact ha.symm.trans hb
  obtain ⟨w₀, hw₀_ne, hw₀_notC⟩ := hnot_all
  let U₂ : Set V := {v : V | v ≠ y ∧ v ∉ C}
  let S₁ : Set V := insert y C
  let S₂ : Set V := insert y U₂
  have hyC : y ∉ C := fun ⟨h, _⟩ => h rfl
  have hyU₂ : y ∉ U₂ := fun ⟨h, _⟩ => h rfl
  have hC_closed : ∀ u ∈ C, ∀ v, G.Adj u v → v ≠ y → v ∈ C := by
    rintro u ⟨hu, hru⟩ v huv hvy
    exact ⟨hvy, hru.trans (Adj.reachable (show (G.induce ({y}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hvy⟩ from huv))⟩
  have hU₂_closed : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ≠ y → v ∈ U₂ := by
    rintro u ⟨hu, huC⟩ v huv hvy
    refine ⟨hvy, fun hvC => huC ?_⟩
    rcases hvC with ⟨_, hrv⟩
    exact ⟨hu, hrv.trans (Adj.reachable (show (G.induce ({y}ᶜ : Set V)).Adj ⟨v, hvy⟩ ⟨u, hu⟩ from huv.symm))⟩
  refine ⟨S₁, S₂, Set.mem_insert y C, Set.mem_insert y U₂, ?_, ?_, ?_,
    connected_induce_insert_of_closed hG y C hyC hC_closed,
    connected_induce_insert_of_closed hG y U₂ hyU₂ hU₂_closed, ?_, ?_⟩
  · intro v hv₁ hv₂
    rcases Set.mem_insert_iff.mp hv₁ with rfl | hvC
    · rfl
    · rcases Set.mem_insert_iff.mp hv₂ with rfl | ⟨_, hvnotC⟩
      · rfl
      · exact absurd hvC hvnotC
  · intro v
    by_cases hvy : v = y
    · exact Or.inl (hvy ▸ Set.mem_insert y C)
    · by_cases hvC : v ∈ C
      · exact Or.inl (Set.mem_insert_of_mem y hvC)
      · exact Or.inr (Set.mem_insert_of_mem y ⟨hvy, hvC⟩)
  · intro u v huv
    by_cases huy : u = y
    · rw [huy]
      by_cases hvC : v ∈ C
      · exact Or.inl ⟨Set.mem_insert y C, Set.mem_insert_of_mem y hvC⟩
      · exact Or.inr ⟨Set.mem_insert y U₂, Set.mem_insert_of_mem y ⟨(huy ▸ huv).ne.symm, hvC⟩⟩
    · by_cases hvy : v = y
      · rw [hvy]
        by_cases huC : u ∈ C
        · exact Or.inl ⟨Set.mem_insert_of_mem y huC, Set.mem_insert y C⟩
        · exact Or.inr ⟨Set.mem_insert_of_mem y ⟨huy, huC⟩, Set.mem_insert y U₂⟩
      · by_cases huC : u ∈ C
        · exact Or.inl ⟨Set.mem_insert_of_mem y huC, Set.mem_insert_of_mem y (hC_closed u huC v huv hvy)⟩
        · exact Or.inr ⟨Set.mem_insert_of_mem y ⟨huy, huC⟩,
            Set.mem_insert_of_mem y (hU₂_closed u ⟨huy, huC⟩ v huv hvy)⟩
  · intro _
    have hnot : w₀ ∉ S₁ := by
      rintro (rfl | h)
      · exact hw₀_ne rfl
      · exact hw₀_notC h
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hnot)
  · intro _
    have hnot : u₀ ∉ S₂ := by
      rintro (rfl | ⟨_, h⟩)
      · exact hu₀_ne rfl
      · exact h hu₀C
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hnot)

/-- The vertex set of the unique block containing a non-cut-vertex `y`:
vertices `v` that stay on the `y`-side of every cut-vertex `c` of `G`. -/
def blockSet {V : Type*} (G : SimpleGraph V) (y : V) : Set V :=
  {v : V | ∀ c : V, ¬ (G.induce ({c}ᶜ : Set V)).Connected →
    ∀ (hvc : v ≠ c) (hyc : y ≠ c),
      (G.induce ({c}ᶜ : Set V)).Reachable ⟨v, hvc⟩ ⟨y, hyc⟩}

lemma mem_blockSet_self {V : Type*} (G : SimpleGraph V) (y : V) : y ∈ blockSet G y :=
  fun _ _ _ _ => Reachable.refl _

lemma mem_blockSet_of_adj {V : Type*} {G : SimpleGraph V} {y w : V} (h : G.Adj y w) :
    w ∈ blockSet G y :=
  fun _ _ _ _ => Adj.reachable h.symm

lemma two_le_card_blockSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (y : V) [Fintype (blockSet G y)] :
    2 ≤ Fintype.card (blockSet G y) := by
  have h1 : 1 < Fintype.card V := by omega
  obtain ⟨u, huy⟩ := Fintype.exists_ne_of_one_lt_card h1 y
  obtain ⟨w⟩ := hG y u
  cases w with
  | nil => exact absurd rfl huy
  | @cons _ v _ hadj _ =>
    have hyB : y ∈ blockSet G y := mem_blockSet_self G y
    have hvB : v ∈ blockSet G y := mem_blockSet_of_adj hadj
    have hne : (⟨y, hyB⟩ : blockSet G y) ≠ ⟨v, hvB⟩ := by
      intro h; exact hadj.ne (congrArg Subtype.val h)
    exact Fintype.one_lt_card_iff.mpr ⟨⟨y, hyB⟩, ⟨v, hvB⟩, hne⟩

/-- **Key Convexity Lemma:** Every simple path in `G` with both endpoints in `blockSet G y`
lies entirely inside `blockSet G y`. -/
lemma mem_blockSet_of_mem_path_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {y u w : V}
    {p : G.Walk u w} (hp : p.IsPath) (hu : u ∈ blockSet G y) (hw : w ∈ blockSet G y)
    {v : V} (hv : v ∈ p.support) :
    v ∈ blockSet G y := by
  intro c hcut hvc hyc
  let p₁ := p.takeUntil v hv
  let p₂ := p.dropUntil v hv
  have hdisj : c ∉ p₁.support ∨ c ∉ p₂.support := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hc₁, hc₂⟩
    have hc₂_tail : c ∈ p₂.support.tail := by
      cases hp2 : p₂ with
      | nil =>
        rw [hp2, Walk.support_nil, List.mem_singleton] at hc₂
        exact absurd hc₂.symm hvc
      | cons h rest =>
        rw [hp2, Walk.support_cons, List.mem_cons] at hc₂
        rcases hc₂ with rfl | hrest
        · exact absurd rfl hvc
        · simpa [hp2, Walk.support_cons] using hrest
    have hnd : p.support.Nodup := hp.support_nodup
    rw [← p.take_spec hv, Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 c hc₁ c hc₂_tail rfl
  rcases hdisj with hc₁ | hc₂
  · have hsub : ∀ z ∈ p₁.reverse.support, z ∈ ({c}ᶜ : Set V) := by
      intro z hz hzc
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact hc₁ (hzc ▸ hz)
    have huc : u ≠ c := hsub u (by simp [p₁])
    have hreach : (G.induce ({c}ᶜ : Set V)).Reachable ⟨v, hvc⟩ ⟨u, huc⟩ :=
      ⟨liftWalk p₁.reverse hsub⟩
    exact hreach.trans (hu c hcut huc hyc)
  · have hsub : ∀ z ∈ p₂.support, z ∈ ({c}ᶜ : Set V) := by
      intro z hz hzc
      exact hc₂ (hzc ▸ hz)
    have hwc : w ≠ c := hsub w (Walk.end_mem_support p₂)
    have hreach : (G.induce ({c}ᶜ : Set V)).Reachable ⟨v, hvc⟩ ⟨w, hwc⟩ :=
      ⟨liftWalk p₂ hsub⟩
    exact hreach.trans (hw c hcut hwc hyc)

lemma connected_induce_blockSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (y : V) :
    (G.induce (blockSet G y)).Connected := by
  have hyB : y ∈ blockSet G y := mem_blockSet_self G y
  have hto_y : ∀ a : blockSet G y, (G.induce (blockSet G y)).Reachable a ⟨y, hyB⟩ := by
    rintro ⟨u, hu⟩
    obtain ⟨w⟩ := hG u y
    let p := w.toPath
    have hsupp : ∀ z ∈ p.1.support, z ∈ blockSet G y :=
      fun z hz => mem_blockSet_of_mem_path_support p.2 hu hyB hz
    exact ⟨liftWalk p.1 hsupp⟩
  have : Nonempty (blockSet G y) := ⟨⟨y, hyB⟩⟩
  exact ⟨fun a b => (hto_y a).trans (hto_y b).symm⟩

/-- When `y` is not a cut-vertex and `|blockSet G y| ≥ 3`, `G.induce (blockSet G y)` is 2-connected! -/
lemma isTwoConnected_induce_blockSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (y : V)
    (hy_not_cut : (G.induce ({y}ᶜ : Set V)).Connected)
    [Fintype (blockSet G y)] (hcard : 3 ≤ Fintype.card (blockSet G y)) :
    IsTwoConnected (G.induce (blockSet G y)) := by
  refine ⟨hcard, connected_induce_blockSet hG y, ?_⟩
  intro a
  have : Nonempty ({b : blockSet G y // b ∈ ({a}ᶜ : Set (blockSet G y))}) := by
    have : 1 < Fintype.card (blockSet G y) := by omega
    obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card this a
    exact ⟨⟨b, hba⟩⟩
  refine ⟨fun u v => ?_⟩
  have hne_u : u.1.1 ≠ a.1 := fun h => u.2 (Subtype.ext h)
  have hne_v : v.1.1 ≠ a.1 := fun h => v.2 (Subtype.ext h)
  have hreach_Ga : (G.induce ({a.1}ᶜ : Set V)).Reachable ⟨u.1.1, hne_u⟩ ⟨v.1.1, hne_v⟩ := by
    by_cases ha_conn : (G.induce ({a.1}ᶜ : Set V)).Connected
    · exact ha_conn ⟨u.1.1, hne_u⟩ ⟨v.1.1, hne_v⟩
    · have hya : y ≠ a.1 := fun h => ha_conn (h ▸ hy_not_cut)
      exact (u.1.2 a.1 ha_conn hne_u hya).trans (v.1.2 a.1 ha_conn hne_v hya).symm
  obtain ⟨w⟩ := hreach_Ga
  let p := w.toPath
  let q := p.1.map (indHom G ({a.1}ᶜ : Set V))
  have hq_path : q.IsPath := p.2.map (indHom_injective G ({a.1}ᶜ : Set V))
  have hq_supp_B : ∀ z ∈ q.support, z ∈ blockSet G y :=
    fun z hz => mem_blockSet_of_mem_path_support hq_path u.1.2 v.1.2 hz
  -- Lift p.1 into (G.induce (blockSet G y)).induce ({a}ᶜ)
  have hsupp_all : ∀ z : ({a.1}ᶜ : Set V), z ∈ p.1.support → z.1 ∈ blockSet G y := by
    intro z hz
    have hmem : indHom G ({a.1}ᶜ : Set V) z ∈ q.support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hz
    exact hq_supp_B z.1 hmem
  have hwalk_build :
      ∀ {s t : ({a.1}ᶜ : Set V)} (walk : (G.induce ({a.1}ᶜ : Set V)).Walk s t)
        (hs : ∀ z ∈ walk.support, z.1 ∈ blockSet G y),
        ((G.induce (blockSet G y)).induce ({a}ᶜ : Set (blockSet G y))).Reachable
          ⟨⟨s.1, hs s (Walk.start_mem_support walk)⟩, fun h => s.2 (congrArg Subtype.val h)⟩
          ⟨⟨t.1, hs t (Walk.end_mem_support walk)⟩, fun h => t.2 (congrArg Subtype.val h)⟩ := by
    intro s t walk
    induction walk with
    | nil => intro _; exact Reachable.refl _
    | @cons s₁ s₂ t₁ hadj rest ih =>
      intro hs
      have hrest : ∀ z ∈ rest.support, z.1 ∈ blockSet G y :=
        fun z hz => hs z (by simp [Walk.support_cons, hz])
      have hadj' : ((G.induce (blockSet G y)).induce ({a}ᶜ : Set (blockSet G y))).Adj
          ⟨⟨s₁.1, hs s₁ (Walk.start_mem_support (.cons hadj rest))⟩,
            fun h => s₁.2 (congrArg Subtype.val h)⟩
          ⟨⟨s₂.1, hrest s₂ (Walk.start_mem_support rest)⟩,
            fun h => s₂.2 (congrArg Subtype.val h)⟩ := hadj
      exact (Adj.reachable hadj').trans (ih hrest)
  exact hwalk_build p.1 hsupp_all

/-! ## 6. Unique-Attachment Partition of `V \ blockSet G y` & Theorem B -/

/-- For `x ∈ blockSet G y`, the attached child subgraph `attachSet G y x` consists of `x`
together with all components of `G - blockSet G y` adjacent to `x`. -/
def attachSet {V : Type*} (G : SimpleGraph V) (y x : V) : Set V :=
  insert x {w : V | ∃ (hw : w ∉ blockSet G y) (u : V) (hu : u ∉ blockSet G y),
    G.Adj u x ∧ (G.induce (blockSet G y)ᶜ).Reachable ⟨w, hw⟩ ⟨u, hu⟩}

lemma mem_attachSet_self {V : Type*} (G : SimpleGraph V) (y x : V) : x ∈ attachSet G y x :=
  Set.mem_insert x _

lemma attachSet_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V} {y x₁ x₂ w : V}
    (hx₁ : x₁ ∈ blockSet G y) (hx₂ : x₂ ∈ blockSet G y) (hw : w ∉ blockSet G y)
    (hw₁ : w ∈ attachSet G y x₁) (hw₂ : w ∈ attachSet G y x₂) :
    x₁ = x₂ := by
  by_contra hne
  have h1 : ∃ (u₁ : V) (hu₁ : u₁ ∉ blockSet G y),
      G.Adj u₁ x₁ ∧ (G.induce (blockSet G y)ᶜ).Reachable ⟨w, hw⟩ ⟨u₁, hu₁⟩ := by
    rcases Set.mem_insert_iff.mp hw₁ with rfl | ⟨_, u₁, hu₁, hadj₁, hr₁⟩
    · exact absurd hx₁ hw
    · exact ⟨u₁, hu₁, hadj₁, hr₁⟩
  have h2 : ∃ (u₂ : V) (hu₂ : u₂ ∉ blockSet G y),
      G.Adj u₂ x₂ ∧ (G.induce (blockSet G y)ᶜ).Reachable ⟨w, hw⟩ ⟨u₂, hu₂⟩ := by
    rcases Set.mem_insert_iff.mp hw₂ with rfl | ⟨_, u₂, hu₂, hadj₂, hr₂⟩
    · exact absurd hx₂ hw
    · exact ⟨u₂, hu₂, hadj₂, hr₂⟩
  rcases h1 with ⟨u₁, hu₁, hadj₁, hr₁⟩
  rcases h2 with ⟨u₂, hu₂, hadj₂, hr₂⟩
  obtain ⟨q₀⟩ := hr₁.symm.trans hr₂
  let q := q₀.toPath
  let qG := q.1.map (indHom G (blockSet G y)ᶜ)
  have hqG_path : qG.IsPath := q.2.map (indHom_injective G (blockSet G y)ᶜ)
  have hqG_out : ∀ z ∈ qG.support, z ∉ blockSet G y := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨a, _, rfl⟩
    exact a.2
  have hx₂_not : x₂ ∉ qG.support := fun h => hqG_out x₂ h hx₂
  have hadj₂' : G.Adj (indHom G (blockSet G y)ᶜ ⟨u₂, hu₂⟩) x₂ := hadj₂
  have hcat_path : (qG.concat hadj₂').IsPath := isPath_concat_of_notMem hqG_path hadj₂' hx₂_not
  have hx₁_not : x₁ ∉ (qG.concat hadj₂').support := by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hqG_out x₁ h hx₁
    · exact hne h
  have hadj₁' : G.Adj x₁ (indHom G (blockSet G y)ᶜ ⟨u₁, hu₁⟩) := hadj₁.symm
  have hp_path : (Walk.cons hadj₁' (qG.concat hadj₂')).IsPath :=
    Walk.IsPath.cons hcat_path hx₁_not
  have hu₁_supp : u₁ ∈ (Walk.cons hadj₁' (qG.concat hadj₂')).support :=
    List.mem_cons_of_mem x₁ (Walk.start_mem_support (qG.concat hadj₂'))
  exact hu₁ (mem_blockSet_of_mem_path_support hp_path hx₁ hx₂ hu₁_supp)

lemma attachSet_y_eq_singleton {V : Type*} {G : SimpleGraph V} (y : V) :
    attachSet G y y = {y} := by
  ext w
  simp only [attachSet, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨_, u, hu, hadj, _⟩)
    · rfl
    · exact absurd (mem_blockSet_of_adj hadj.symm) hu
  · intro h; exact Or.inl h

lemma exists_attachSet_of_notMem {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (y : V) {w : V} (hw : w ∉ blockSet G y) :
    ∃ x ∈ blockSet G y, x ≠ y ∧ w ∈ attachSet G y x := by
  obtain ⟨p⟩ := hG w y
  have hwalk : ∀ {a b : V} (walk : G.Walk a b), b = y → a ∉ blockSet G y →
      ∃ x ∈ blockSet G y, x ≠ y ∧ a ∈ attachSet G y x := by
    intro a b walk
    induction walk with
    | nil => intro hby ha; exact absurd (hby ▸ mem_blockSet_self G y) ha
    | @cons a c b hadj rest ih =>
      intro hby ha
      by_cases hc : c ∈ blockSet G y
      · refine ⟨c, hc, ?_, Set.mem_insert_of_mem c ⟨ha, a, ha, hadj, Reachable.refl _⟩⟩
        intro hcy; subst hcy
        exact ha (mem_blockSet_of_adj hadj.symm)
      · obtain ⟨x, hxB, hxy, hcx⟩ := ih hby hc
        rcases Set.mem_insert_iff.mp hcx with rfl | ⟨_, u, hu, hadju, hru⟩
        · exact absurd hxB hc
        · have hadj_out : (G.induce ((blockSet G y)ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hadj
          exact ⟨x, hxB, hxy,
            Set.mem_insert_of_mem x ⟨ha, u, hu, hadju, (Adj.reachable hadj_out).trans hru⟩⟩
  exact hwalk p rfl hw

lemma connected_induce_attachSet {V : Type*} {G : SimpleGraph V} (y x : V) :
    (G.induce (attachSet G y x)).Connected := by
  have hxA : x ∈ attachSet G y x := mem_attachSet_self G y x
  have hto_x : ∀ a : attachSet G y x, (G.induce (attachSet G y x)).Reachable a ⟨x, hxA⟩ := by
    rintro ⟨w, hw⟩
    rcases Set.mem_insert_iff.mp hw with rfl | ⟨hwB, u, huB, hadj, hr⟩
    · exact Reachable.refl _
    · obtain ⟨q⟩ := hr
      have hwalk : ∀ {s t : ((blockSet G y)ᶜ : Set V)}
          (walk : (G.induce ((blockSet G y)ᶜ : Set V)).Walk s t)
          (ht : t = ⟨u, huB⟩),
          (G.induce (attachSet G y x)).Reachable
            ⟨s.1, Set.mem_insert_of_mem x ⟨s.2, u, huB, hadj, ht ▸ ⟨walk⟩⟩⟩ ⟨x, hxA⟩ := by
        intro s t walk
        induction walk with
        | @nil s₀ =>
          intro ht
          have hsu : G.Adj s₀.1 x := by rw [ht]; exact hadj
          exact Adj.reachable (show (G.induce (attachSet G y x)).Adj _ ⟨x, hxA⟩ from hsu)
        | @cons s₁ s₂ t₁ hstep rest ih =>
          intro ht
          have hadj' : (G.induce (attachSet G y x)).Adj
              ⟨s₁.1, Set.mem_insert_of_mem x ⟨s₁.2, u, huB, hadj, ht ▸ ⟨Walk.cons hstep rest⟩⟩⟩
              ⟨s₂.1, Set.mem_insert_of_mem x ⟨s₂.2, u, huB, hadj, ht ▸ ⟨rest⟩⟩⟩ := hstep
          exact (Adj.reachable hadj').trans (ih ht)
      exact hwalk q rfl
  have : Nonempty (attachSet G y x) := ⟨⟨x, hxA⟩⟩
  exact ⟨fun a b => (hto_x a).trans (hto_x b).symm⟩

lemma attachSet_disjoint_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V} {y x₁ x₂ : V}
    (hx₁ : x₁ ∈ blockSet G y) (hx₂ : x₂ ∈ blockSet G y) (hne : x₁ ≠ x₂) :
    Disjoint (attachSet G y x₁) (attachSet G y x₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  by_cases hwB : w ∈ blockSet G y
  · rcases Set.mem_insert_iff.mp hw₁ with rfl | ⟨hnot, _⟩
    · rcases Set.mem_insert_iff.mp hw₂ with h | ⟨hnot, _⟩
      · exact hne h
      · exact hnot hwB
    · exact hnot hwB
  · exact hne (attachSet_unique hx₁ hx₂ hwB hw₁ hw₂)

lemma attachSet_inter_blockSet {V : Type*} {G : SimpleGraph V} {y x : V}
    (hx : x ∈ blockSet G y) :
    ∀ v, v ∈ blockSet G y → v ∈ attachSet G y x → v = x := by
  intro v hvB hvA
  rcases Set.mem_insert_iff.mp hvA with rfl | ⟨hvNotB, _⟩
  · rfl
  · exact absurd hvB hvNotB

lemma adj_mem_blockSet_or_attachSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (y : V) {a b : V} (hab : G.Adj a b) :
    (a ∈ blockSet G y ∧ b ∈ blockSet G y) ∨
    ∃ x ∈ blockSet G y, x ≠ y ∧ a ∈ attachSet G y x ∧ b ∈ attachSet G y x := by
  by_cases ha : a ∈ blockSet G y
  · by_cases hb : b ∈ blockSet G y
    · exact Or.inl ⟨ha, hb⟩
    · right
      refine ⟨a, ha, ?_, mem_attachSet_self G y a,
        Set.mem_insert_of_mem a ⟨hb, b, hb, hab.symm, Reachable.refl _⟩⟩
      intro hay; subst hay; exact hb (mem_blockSet_of_adj hab)
  · by_cases hb : b ∈ blockSet G y
    · right
      refine ⟨b, hb, ?_,
        Set.mem_insert_of_mem b ⟨ha, a, ha, hab, Reachable.refl _⟩, mem_attachSet_self G y b⟩
      intro hby; subst hby; exact ha (mem_blockSet_of_adj hab.symm)
    · right
      obtain ⟨x, hxB, hxy, hax⟩ := exists_attachSet_of_notMem hG y ha
      rcases Set.mem_insert_iff.mp hax with rfl | ⟨_, u, hu, hadj, hr⟩
      · exact absurd hxB ha
      · have hba_out : (G.induce ((blockSet G y)ᶜ : Set V)).Adj ⟨b, hb⟩ ⟨a, ha⟩ := hab.symm
        exact ⟨x, hxB, hxy, hax,
          Set.mem_insert_of_mem x ⟨hb, u, hu, hadj, (Adj.reachable hba_out).trans hr⟩⟩

lemma card_attachSet_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {y x : V}
    (hxy : x ≠ y) [Fintype (attachSet G y x)] :
    Fintype.card (attachSet G y x) < Fintype.card V := by
  have hy_not : y ∉ attachSet G y x := by
    rintro (h | ⟨hyNotB, _⟩)
    · exact hxy h.symm
    · exact hyNotB (mem_blockSet_self G y)
  exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hy_not)

lemma nat_add_eq_dist_add_two_min (a b : ℕ) : a + b = Nat.dist a b + 2 * min a b := by
  unfold Nat.dist; omega

/-- **Theorem B (Complete Block-Cut Tree Reduction to 2-Connected Blocks):**
Assuming `PTree B` holds for every 2-connected graph `B : SimpleGraph (Fin k)` (`k ≥ 3`),
`PDagger G y` holds for EVERY finite connected graph `G` and EVERY root `y ∈ V(G)`! -/
theorem pDagger_of_pTree_twoConnected.{u}
    (hTwoConn : ∀ (k : ℕ) (B : SimpleGraph (Fin k)), IsTwoConnected B → PTree B) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → ∀ y : V, PDagger G y := by
  -- Strong induction on n = Fintype.card V
  have hMain : ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → ∀ y : V, PDagger G y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G hcard hG y
      by_cases h1 : n ≤ 1
      · have hn1 : Fintype.card V = 1 := by
          have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
          omega
        exact pDagger_of_card_one G hn1 y
      by_cases h2 : n = 2
      · have hn2 : Fintype.card V = 2 := by omega
        exact pDagger_of_pTree (pTree_of_card_two G hn2 hG) y
      have hge3 : 3 ≤ Fintype.card V := by omega
      -- Case 1: y is a cut-vertex of G -> Theorem A!
      by_cases hy_conn : (G.induce ({y}ᶜ : Set V)).Connected
      · -- Case 2: y is NOT a cut-vertex! Extract the unique block B = G[blockSet G y].
        classical
        let Bset : Set V := blockSet G y
        have hyB : y ∈ Bset := mem_blockSet_self G y
        have hB_conn : (G.induce Bset).Connected := connected_induce_blockSet hG y
        have hB_ge2 : 2 ≤ Fintype.card Bset := two_le_card_blockSet hG (by omega) y
        -- B satisfies PTree! (either |B| = 2 -> K₂, or |B| ≥ 3 -> 2-connected -> hTwoConn)
        have hB_PTree : PTree (G.induce Bset) := by
          by_cases hB2 : Fintype.card Bset = 2
          · exact pTree_of_card_two (G.induce Bset) hB2 hB_conn
          · have hB3 : 3 ≤ Fintype.card Bset := by omega
            have h2c : IsTwoConnected (G.induce Bset) :=
              isTwoConnected_induce_blockSet hG y hy_conn hB3
            let eqv : Bset ≃ Fin (Fintype.card Bset) := Fintype.equivFin Bset
            let Bfin : SimpleGraph (Fin (Fintype.card Bset)) := (G.induce Bset).comap eqv.symm
            let iso : G.induce Bset ≃g Bfin :=
              { toEquiv := eqv
                map_rel_iff' := by intro a b; simp [Bfin] }
            have h2c_fin : IsTwoConnected Bfin := by
              refine ⟨by rw [Fintype.card_fin]; exact h2c.1,
                h2c.2.1.map iso.toHom iso.surjective, ?_⟩
              intro v
              have hconn := h2c.2.2 (iso.symm v)
              let iso_del : (G.induce Bset).induce ({iso.symm v}ᶜ : Set Bset) →g
                  Bfin.induce ({v}ᶜ : Set (Fin (Fintype.card Bset))) :=
                { toFun := fun a => ⟨iso a.1, fun h => a.2 (by simpa using congrArg iso.symm h)⟩
                  map_rel' := fun h => iso.map_rel_iff.mpr h }
              have hsurj : Function.Surjective iso_del := by
                intro b
                refine ⟨⟨iso.symm b.1, fun h => b.2 (by simpa using congrArg iso h)⟩, ?_⟩
                exact Subtype.ext (iso.apply_symm_apply b.1)
              exact hconn.map iso_del hsurj
            exact pTree_of_iso iso (hTwoConn (Fintype.card Bset) Bfin h2c_fin)
        -- For every x ∈ Bset \ {y}, apply strong IH to G[attachSet G y x]!
        have hchild : ∀ x : Bset, x ≠ ⟨y, hyB⟩ →
            PDagger (G.induce (attachSet G y x.1)) ⟨x.1, mem_attachSet_self G y x.1⟩ := by
          intro x hxy
          have hne : x.1 ≠ y := fun h => hxy (Subtype.ext h)
          have hlt : Fintype.card (attachSet G y x.1) < n := by
            rw [← hcard]; exact card_attachSet_lt hne
          exact ih (Fintype.card (attachSet G y x.1)) hlt (G.induce (attachSet G y x.1)) rfl
            (connected_induce_attachSet y x.1) ⟨x.1, mem_attachSet_self G y x.1⟩
        -- Choose decomposition L_x for each x ≠ y and define demand t(x) ∈ {0, 1, 2}!
        let L_of : ∀ x : Bset, x ≠ ⟨y, hyB⟩ →
            List (PathPiece (G.induce (attachSet G y x.1))) :=
          fun x hxy => (hchild x hxy).choose
        have hL_spec : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            IsPathListDecomp (G.induce (attachSet G y x.1)) (L_of x hxy) ∧
            2 * (L_of x hxy).length ≤ Fintype.card (attachSet G y x.1) + 1 ∧
            2 * (L_of x hxy).length + 1 ≤
              Fintype.card (attachSet G y x.1) +
              endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ :=
          fun x hxy => (hchild x hxy).choose_spec
        let t : Bset → ℕ := fun x =>
          if hxy : x = ⟨y, hyB⟩ then 0
          else
            let len := (L_of x hxy).length
            let sz := Fintype.card (attachSet G y x.1)
            if 2 * len + 1 ≤ sz then 0
            else if 2 * len = sz then 1
            else 2
        have ht_le2 : ∀ x : Bset, x ≠ ⟨y, hyB⟩ → t x ≤ 2 := by
          intro x hxy
          dsimp only [t]
          rw [dif_neg hxy]
          split_ifs <;> omega
        have ht_len : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            2 * (L_of x hxy).length + 1 ≤ Fintype.card (attachSet G y x.1) + t x := by
          intro x hxy
          have hspec := (hL_spec x hxy).2.1
          dsimp only [t]
          rw [dif_neg hxy]
          split_ifs <;> omega
        have ht_end : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            t x ≤ endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ := by
          intro x hxy
          have hspec1 := (hL_spec x hxy).2.1
          have hspec2 := (hL_spec x hxy).2.2
          dsimp only [t]
          rw [dif_neg hxy]
          split_ifs <;> omega
        -- Apply PTree to B with root ⟨y, hyB⟩ and demand t!
        obtain ⟨L_B, hdecB, hsumB, htotB⟩ := hB_PTree ⟨y, hyB⟩ t ht_le2
        -- Lift L_B to G
        let M_B := L_B.map (PathPiece.map (indHom G Bset) (indHom_injective G Bset))
        -- Lift each child L_of x hxy to G
        let M_of : ∀ (x : Bset), x ≠ ⟨y, hyB⟩ → List (PathPiece G) :=
          fun x hxy =>
            (L_of x hxy).map
              (PathPiece.map (indHom G (attachSet G y x.1)) (indHom_injective G (attachSet G y x.1)))
        -- Iteratively merge M_B with M_of x for all x ∈ F ⊆ Finset.univ.erase ⟨y, hyB⟩!
        have hmerge_iter : ∀ F : Finset Bset, ⟨y, hyB⟩ ∉ F →
            ∃ L : List (PathPiece G),
              PairwiseEdgeDisj L ∧
              edgeUnion L =
                Sym2.map (indHom G Bset) '' (G.induce Bset).edgeSet ∪
                ⋃ x ∈ F, Sym2.map (indHom G (attachSet G y x.1)) ''
                  (G.induce (attachSet G y x.1)).edgeSet ∧
              (∀ P ∈ L, ∀ v ∈ P.walk.support, v ∈ Bset ∪ ⋃ x ∈ F, attachSet G y x.1) ∧
              (∀ z : Bset, z ∉ F → endCount L z.1 = endCount L_B z) ∧
              2 * L.length + (∑ x ∈ F, 2 * min (endCount L_B x) (t x)) ≤
                2 * L_B.length +
                ∑ x ∈ F, ((Fintype.card (attachSet G y x.1) - 1) + t x) := by
          intro F
          induction F using Finset.induction_on with
          | empty =>
            intro _
            refine ⟨M_B, hdecB.1.map _ _, ?_, ?_, ?_, ?_⟩
            · rw [edgeUnion_map, hdecB.2]; simp
            · intro P hP v hv
              rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
              rw [PathPiece.map_support, List.mem_map] at hv
              rcases hv with ⟨u, _, rfl⟩
              exact Or.inl u.2
            · intro z _
              exact endCount_map_apply (indHom G Bset) (indHom_injective G Bset) L_B z
            · simp [M_B]
          | @insert x F hxF ih =>
            intro hy_not
            have hxy : x ≠ ⟨y, hyB⟩ := fun h => hy_not (h ▸ Finset.mem_insert_self x F)
            have hy_notF : ⟨y, hyB⟩ ∉ F := fun h => hy_not (Finset.mem_insert_of_mem h)
            obtain ⟨L₀, hpd₀, hunion₀, hsupp₀, hend₀, hlen₀⟩ := ih hy_notF
            let Mx := M_of x hxy
            have hpdx : PairwiseEdgeDisj Mx := (hL_spec x hxy).1.1.map _ _
            have hunionx : edgeUnion Mx =
                Sym2.map (indHom G (attachSet G y x.1)) ''
                  (G.induce (attachSet G y x.1)).edgeSet := by
              rw [edgeUnion_map, (hL_spec x hxy).1.2]
            have hsuppx : ∀ Q ∈ Mx, ∀ v ∈ Q.walk.support, v ∈ attachSet G y x.1 := by
              intro Q hQ v hv
              rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
              rw [PathPiece.map_support, List.mem_map] at hv
              rcases hv with ⟨u, _, rfl⟩
              exact u.2
            let S₁ : Set V := Bset ∪ ⋃ z ∈ F, attachSet G y z.1
            let S₂ : Set V := attachSet G y x.1
            have hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = x.1 := by
              intro v hv₁ hv₂
              rcases hv₁ with hvB | hvF
              · exact attachSet_inter_blockSet x.2 v hvB hv₂
              · simp only [Set.mem_iUnion, exists_prop] at hvF
                rcases hvF with ⟨z, hzF, hvz⟩
                have hzx : z.1 ≠ x.1 := fun h => hxF (by rwa [Subtype.ext h] at hzF)
                exact absurd hv₂ (Set.disjoint_left.mp (attachSet_disjoint_of_ne z.2 x.2 hzx) hvz)
            have hdisj : Disjoint (edgeUnion L₀) (edgeUnion Mx) := by
              rw [hunion₀, hunionx, Set.disjoint_left]
              intro e he₁ he₂
              induction e using Sym2.ind with | _ a b =>
              rw [image_indHom_edgeSet_iff] at he₂
              rcases he₁ with heB | heF
              · rw [image_indHom_edgeSet_iff] at heB
                have ha : a = x.1 := attachSet_inter_blockSet x.2 a heB.2.1 he₂.2.1
                have hb : b = x.1 := attachSet_inter_blockSet x.2 b heB.2.2 he₂.2.2
                exact he₂.1.ne (ha.trans hb.symm)
              · simp only [Set.mem_iUnion, exists_prop] at heF
                rcases heF with ⟨z, hzF, hez⟩
                rw [image_indHom_edgeSet_iff] at hez
                have hzx : z.1 ≠ x.1 := fun h => hxF (by rwa [Subtype.ext h] at hzF)
                exact Set.disjoint_left.mp (attachSet_disjoint_of_ne z.2 x.2 hzx) hez.2.1 he₂.2.1
            have heL₀_x : endCount L₀ x.1 = endCount L_B x := hend₀ x hxF
            have heMx_x : endCount Mx x.1 =
                endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ :=
              endCount_map_apply (indHom G (attachSet G y x.1))
                (indHom_injective G (attachSet G y x.1)) (L_of x hxy)
                ⟨x.1, mem_attachSet_self G y x.1⟩
            let m := min (endCount L_B x) (t x)
            have hm₁ : m ≤ endCount L₀ x.1 := by rw [heL₀_x]; exact min_le_left _ _
            have hm₂ : m ≤ endCount Mx x.1 := by
              rw [heMx_x]; exact le_trans (min_le_right _ _) (ht_end x hxy)
            obtain ⟨L₁, hpd₁, hunion₁, hsupp₁, hlen₁, _, hendv₁⟩ :=
              exists_merge_at x.1 S₁ S₂ hinter L₀ Mx hpd₀ hpdx hdisj hsupp₀ hsuppx m hm₁ hm₂
            refine ⟨L₁, hpd₁, ?_, ?_, ?_, ?_⟩
            · rw [hunion₁, hunion₀, hunionx]
              ext e
              simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
              constructor
              · rintro ((hB | ⟨z, hzF, hz⟩) | hx_e)
                · exact Or.inl hB
                · exact Or.inr ⟨z, Or.inr hzF, hz⟩
                · exact Or.inr ⟨x, Or.inl rfl, hx_e⟩
              · rintro (hB | ⟨z, rfl | hzF, hz⟩)
                · exact Or.inl (Or.inl hB)
                · exact Or.inr hz
                · exact Or.inl (Or.inr ⟨z, hzF, hz⟩)
            · intro P hP v hv
              have hv12 := hsupp₁ P hP v hv
              rcases hv12 with (hvB | hvF) | hvx
              · exact Or.inl hvB
              · simp only [Set.mem_iUnion, exists_prop] at hvF
                rcases hvF with ⟨z, hzF, hvz⟩
                exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_insert_of_mem hzF, hvz⟩)
              · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_insert_self x F, hvx⟩)
            · intro z hz_not
              have hzx : z.1 ≠ x.1 := fun h => hz_not (Subtype.ext h ▸ Finset.mem_insert_self x F)
              have hz_notF : z ∉ F := fun h => hz_not (Finset.mem_insert_of_mem h)
              rw [hendv₁ z.1 hzx, hend₀ z hz_notF]
              have hz_not_range : z.1 ∉ Set.range (indHom G (attachSet G y x.1)) := by
                rintro ⟨u, hu⟩
                have hzx' : z.1 = x.1 := attachSet_inter_blockSet x.2 z.1 z.2 (hu ▸ u.2)
                exact hzx hzx'
              have h0 : endCount Mx z.1 = 0 :=
                endCount_map_of_notMem_range _ _ _ hz_not_range
              omega
            · rw [Finset.sum_insert hxF, Finset.sum_insert hxF]
              have hMx_len : Mx.length = (L_of x hxy).length := List.length_map _
              have hsz_pos : 1 ≤ Fintype.card (attachSet G y x.1) :=
                Fintype.card_pos_iff.mpr ⟨⟨x.1, mem_attachSet_self G y x.1⟩⟩
              have htx_len := ht_len x hxy
              omega
        -- Instantiate F = Finset.univ.erase ⟨y, hyB⟩!
        let F_all : Finset Bset := Finset.univ.erase ⟨y, hyB⟩
        have hy_not_Fall : ⟨y, hyB⟩ ∉ F_all := Finset.notMem_erase _ _
        obtain ⟨L, hpdL, hunionL, _, hendL, hlenL⟩ := hmerge_iter F_all hy_not_Fall
        -- Show edgeUnion L = G.edgeSet
        have hunion_G : edgeUnion L = G.edgeSet := by
          rw [hunionL]
          ext e
          induction e using Sym2.ind with | _ a b =>
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop, image_indHom_edgeSet_iff,
            SimpleGraph.mem_edgeSet]
          constructor
          · rintro (hB | ⟨x, _, hx⟩)
            · exact hB.1
            · exact hx.1
          · intro hab
            rcases adj_mem_blockSet_or_attachSet hG y hab with hB | ⟨x, hxB, hxy, ha, hb⟩
            · exact Or.inl ⟨hab, hB⟩
            · refine Or.inr ⟨⟨x, hxB⟩, Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Subtype.val h),
                Finset.mem_univ _⟩, hab, ha, hb⟩
        -- Vertex partition identity: |Bset| + ∑_{x ∈ F_all} (|attachSet x| - 1) = |V|
        have hcard_part :
            Fintype.card Bset + ∑ x ∈ F_all, (Fintype.card (attachSet G y x.1) - 1) =
              Fintype.card V := by
          let Bfin : Finset V := Finset.univ.filter (· ∈ Bset)
          let Afin : Bset → Finset V := fun x =>
            Finset.univ.filter (fun v => v ∈ attachSet G y x.1 ∧ v ≠ x.1)
          have hBcard : Fintype.card Bset = Bfin.card :=
            Fintype.card_of_subtype Bfin (by simp [Bfin])
          have hAcard : ∀ x : Bset, Fintype.card (attachSet G y x.1) - 1 = (Afin x).card := by
            intro x
            have h1 : Fintype.card (attachSet G y x.1) =
                (Finset.univ.filter (· ∈ attachSet G y x.1)).card :=
              Fintype.card_of_subtype _ (by simp)
            have h2 : Afin x = (Finset.univ.filter (· ∈ attachSet G y x.1)).erase x.1 := by
              ext v; simp [Afin, and_comm]
            have hmem : x.1 ∈ Finset.univ.filter (· ∈ attachSet G y x.1) := by
              simp [mem_attachSet_self]
            rw [h1, h2, Finset.card_erase_of_mem hmem]
          rw [hBcard, Finset.sum_congr rfl (fun x _ => hAcard x)]
          have hdisj_biU : (F_all : Set Bset).PairwiseDisjoint Afin := by
            intro x₁ _ x₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro v hv₁ hv₂
            simp only [Afin, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
            have hne' : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
            exact Set.disjoint_left.mp (attachSet_disjoint_of_ne x₁.2 x₂.2 hne') hv₁.1 hv₂.1
          rw [← Finset.card_biUnion hdisj_biU]
          have hdisj_BA : Disjoint Bfin (F_all.biUnion Afin) := by
            rw [Finset.disjoint_left]
            intro v hvB hvA
            simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
            simp only [Finset.mem_biUnion, Afin, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
            rcases hvA with ⟨x, _, hvAx, hvne⟩
            exact hvne (attachSet_inter_blockSet x.2 v hvB hvAx)
          rw [← Finset.card_union_of_disjoint hdisj_BA]
          have huniv : Bfin ∪ F_all.biUnion Afin = Finset.univ := by
            ext v
            simp only [Finset.mem_union, Bfin, Finset.mem_biUnion, Afin, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true]
            by_cases hvB : v ∈ Bset
            · exact Or.inl hvB
            · right
              obtain ⟨x, hxB, hxy, hvx⟩ := exists_attachSet_of_notMem hG y hvB
              refine ⟨⟨x, hxB⟩, Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Subtype.val h),
                Finset.mem_univ _⟩, hvx, fun h => hvB (h ▸ hxB)⟩
          rw [huniv, Finset.card_univ]
        -- Final arithmetic: handshaking on L_B + dist identity!
        have hhand_B : endCount L_B ⟨y, hyB⟩ + ∑ x ∈ F_all, endCount L_B x = 2 * L_B.length := by
          dsimp only [F_all]
          rw [Finset.add_sum_erase Finset.univ (fun x : Bset => endCount L_B x)
            (Finset.mem_univ (⟨y, hyB⟩ : Bset))]
          exact sum_endCount_eq_two_mul_length L_B
        have hdist_sum :
            (∑ x ∈ F_all, endCount L_B x) + (∑ x ∈ F_all, t x) =
              (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) +
              (∑ x ∈ F_all, 2 * min (endCount L_B x) (t x)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => nat_add_eq_dist_add_two_min (endCount L_B x) (t x)
        have hsum_split :
            (∑ x ∈ F_all, ((Fintype.card (attachSet G y x.1) - 1) + t x)) =
              (∑ x ∈ F_all, (Fintype.card (attachSet G y x.1) - 1)) + ∑ x ∈ F_all, t x :=
          Finset.sum_add_distrib
        have hey_L : endCount L y = endCount L_B ⟨y, hyB⟩ := hendL ⟨y, hyB⟩ hy_not_Fall
        change (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) + 1 ≤ Fintype.card Bset at hsumB
        change endCount L_B ⟨y, hyB⟩ + (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) ≤
          Fintype.card Bset + 1 at htotB
        refine ⟨L, ⟨hpdL, hunion_G⟩, ?_, ?_⟩
        · omega
        · omega
      · -- Case 1: y IS a cut-vertex of G!
        obtain ⟨S₁, S₂, hy₁, hy₂, hinter, hcover, hedges, hconn₁, hconn₂, hlt₁, hlt₂⟩ :=
          exists_cutVertex_split G hG hge3 y hy_conn
        classical
        have h₁ : PDagger (G.induce S₁) ⟨y, hy₁⟩ :=
          ih (Fintype.card S₁) (hcard ▸ hlt₁) (G.induce S₁) rfl hconn₁ ⟨y, hy₁⟩
        have h₂ : PDagger (G.induce S₂) ⟨y, hy₂⟩ :=
          ih (Fintype.card S₂) (hcard ▸ hlt₂) (G.induce S₂) rfl hconn₂ ⟨y, hy₂⟩
        exact pDagger_cutVertex G y S₁ S₂ hy₁ hy₂ hinter hcover hedges h₁ h₂
  intro V _ _ G hG y
  exact hMain (Fintype.card V) G rfl hG y

/-- **Complete Reduction of `Erdos583.erdos_583` to `PTree` on 2-Connected Graphs (`|V| ≥ 3`).** -/
theorem erdos_583_of_pTree_twoConnected
    (hTwoConn : ∀ (k : ℕ) (B : SimpleGraph (Fin k)), IsTwoConnected B → PTree B) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  intro V _ G hG
  classical
  obtain ⟨y⟩ := hG.nonempty
  exact erdos_583_of_pDagger (pDagger_of_pTree_twoConnected hTwoConn G hG y)

end Erdos583.C5BlockReduction
