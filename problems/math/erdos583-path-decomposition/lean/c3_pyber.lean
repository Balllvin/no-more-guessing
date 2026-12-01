import C6Api
import C6LovaszBase

/-!
# Erdős Problem 583 — Cycle `P_tree`, Complete Bipartite Graphs, and Pyber Forest Theorems (Coworker 3)

Contains (zero `sorry`, standard axioms only):
1. **`pTree_of_hamiltonianCycle` & `pTree_of_cycleGraph`**: Unconditional proof of Coworker 5's
   demand-matching block invariant `PTree B` for every cycle graph `C_k` (`k ≥ 3`), via exact
   walk/cycle splitting (`split_cycle_at_two`, `split_path_at_finset`, `split_cycle_at_finset`).
   Combined with Coworker 5's block-cut tree closure, this immediately proves Gallai's conjecture
   for all cactus graphs.
2. **`erdos_583_completeBipartite`**: Unconditional proof of Gallai's conjecture for all complete
   bipartite graphs `K_{a, b}` (`a, b ≥ 1`) via explicit shifted zigzag paths, Hamilton-cycle
   splitting, and Walecki paths.
3. **Pyber Forest-of-Even-Vertices Theorems**: Conditional on `Lovasz1968` (Coworker 6),
   proves the `|V_E| ≤ 1` base, the all-even forest edgeless lemma, the cycle-odd-vertex
   characterization, the even-to-odd leaf reduction (`n = 2k → 2k+1`), and single-step
   cycle absorption (`absorb_cycle_at_fresh_neighbor`).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz

namespace Erdos583.C3Pyber

/-! ## 0. PathPiece & PTree Definitions (matching `C5BlockReduction`) -/

/-- A non-trivial simple path in `G` with explicit distinct endpoints `fst ≠ snd`. -/
structure PathPiece {V : Type*} (G : SimpleGraph V) where
  fst : V
  snd : V
  walk : G.Walk fst snd
  isPath : walk.IsPath
  ne_ends : fst ≠ snd

/-- Number of paths in `L` having `v` as one of their two endpoints. -/
def endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) : ℕ :=
  L.countP (fun P => decide (v = P.fst ∨ v = P.snd))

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

/-- Edge union of a list of path pieces. -/
def edgeUnion {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Set (Sym2 V) :=
  ⋃ P ∈ L, P.walk.toSubgraph.edgeSet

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

lemma PairwiseEdgeDisj.append {V : Type*} {G : SimpleGraph V} {L₁ L₂ : List (PathPiece G)}
    (h₁ : PairwiseEdgeDisj L₁) (h₂ : PairwiseEdgeDisj L₂)
    (hd : Disjoint (edgeUnion L₁) (edgeUnion L₂)) :
    PairwiseEdgeDisj (L₁ ++ L₂) := by
  rw [PairwiseEdgeDisj, List.pairwise_append]
  refine ⟨h₁, h₂, fun P hP Q hQ => ?_⟩
  exact hd.mono (fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩)
                (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩)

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

/-- The block-cut-tree demand-matching invariant `P_tree(B)` (exact signature of `C5BlockReduction`). -/
def PTree {W : Type*} [Fintype W] [DecidableEq W] (B : SimpleGraph W) : Prop :=
  ∀ (y : W) (t : W → ℕ), (∀ v, v ≠ y → t v ≤ 2) →
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card W + 1

/-- Shorthand: `G` has a path decomposition into at most `k` simple paths. -/
def HasPathDecomp {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
    IsDecomposition G D ∧
    D.card ≤ k

/-! ## 1. Exact Cycle & Path Splitting + `PTree` for ALL Cycle Graphs (`C_k`, `k ≥ 3`) -/

/-- Helper: in any non-nil walk `q : B.Walk a b` with `a ≠ b`, the endpoint `b` lies in
`q.support.tail`. -/
lemma end_mem_support_tail_of_ne {W : Type*} {B : SimpleGraph W} {a b : W}
    (q : B.Walk a b) (hab : a ≠ b) : b ∈ q.support.tail := by
  cases q with
  | nil => exact absurd rfl hab
  | cons _ q' => exact Walk.end_mem_support q'

/-- Helper: for a simple path `p : B.Walk u v` and `x ∈ p.support`, any vertex `w ∈ p.support`
with `w ≠ x` lies in `(p.takeUntil x hx).support` or `(p.dropUntil x hx).support`, and NOT both. -/
lemma mem_support_split_iff {W : Type*} [DecidableEq W] {B : SimpleGraph W} {u v x : W}
    (p : B.Walk u v) (hp : p.IsPath) (hx : x ∈ p.support) {w : W} (hwx : w ≠ x) :
    (w ∈ p.support ↔ w ∈ (p.takeUntil x hx).support ∨ w ∈ (p.dropUntil x hx).support) ∧
    ¬ (w ∈ (p.takeUntil x hx).support ∧ w ∈ (p.dropUntil x hx).support) := by
  have hspec := p.take_spec hx
  have hsupp : p.support = (p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail := by
    conv_lhs => rw [← hspec]
    exact Walk.support_append _ _
  have hnodup : ((p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail).Nodup := by
    rw [← hsupp]; exact hp.support_nodup
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have hdrop_eq : (p.dropUntil x hx).support = x :: (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil => simp
    | cons _ _ => simp
  have hmem_drop : w ∈ (p.dropUntil x hx).support ↔ w ∈ (p.dropUntil x hx).support.tail := by
    rw [hdrop_eq, List.mem_cons]
    exact ⟨fun h => h.resolve_left hwx, Or.inr⟩
  constructor
  · rw [hsupp, List.mem_append, hmem_drop]
  · rintro ⟨h1, h2⟩
    exact hdisj w h1 w (hmem_drop.mp h2) rfl

/-- **Cycle 2-Split Lemma**: Any cycle `c : B.Walk y y` and any vertex `z ∈ c.support` with `z ≠ y`
split `c` into two edge-disjoint simple paths `P₁ : y ⇝ z` and `P₂ : z ⇝ y` covering
`c.toSubgraph.edgeSet`, whose internal vertex sets are disjoint and partition `c.support \ {y, z}`. -/
theorem split_cycle_at_two {W : Type*} [DecidableEq W] {B : SimpleGraph W} {y z : W}
    (c : B.Walk y y) (hc : c.IsCycle) (hz : z ∈ c.support) (hzy : z ≠ y) :
    ∃ (P₁ P₂ : PathPiece B),
      P₁.fst = y ∧ P₁.snd = z ∧ P₂.fst = z ∧ P₂.snd = y ∧
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = c.toSubgraph.edgeSet ∧
      ∀ w : W, w ≠ y → w ≠ z →
        (w ∈ c.support ↔ w ∈ P₁.walk.support ∨ w ∈ P₂.walk.support) ∧
        ¬ (w ∈ P₁.walk.support ∧ w ∈ P₂.walk.support) := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | cons h p =>
    rename_i u
    have hiff := (Walk.cons_isCycle_iff p h).mp hc
    have hp : p.IsPath := hiff.1
    have hnot_e : s(y, u) ∉ p.edges := hiff.2
    have hzp : z ∈ p.support := by
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.resolve_left hzy
    obtain ⟨hp₁, hp₂, hdisj₁₂, hunion₁₂⟩ := path_split_at_vertex p hp hzp
    let p₁ := p.takeUntil z hzp
    let p₂ := p.dropUntil z hzp
    have hy_not_p₁ : y ∉ p₁.support := by
      have hspec := p.take_spec hzp
      have hsupp : p.support = p₁.support ++ p₂.support.tail := by
        conv_lhs => rw [← hspec]
        exact Walk.support_append p₁ p₂
      have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
        rw [← hsupp]; exact hp.support_nodup
      have hyt : y ∈ p₂.support.tail := end_mem_support_tail_of_ne p₂ hzy
      intro hy1
      exact (List.nodup_append.mp hnodup).2.2 y hy1 y hyt rfl
    have hP₁_path : (Walk.cons h p₁).IsPath := (Walk.cons_isPath_iff h p₁).mpr ⟨hp₁, hy_not_p₁⟩
    let P₁ : PathPiece B := ⟨y, z, Walk.cons h p₁, hP₁_path, hzy.symm⟩
    let P₂ : PathPiece B := ⟨z, y, p₂, hp₂, hzy⟩
    have hP₁_edge : P₁.walk.toSubgraph.edgeSet = insert s(y, u) p₁.toSubgraph.edgeSet := by
      ext e
      simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
    have hnot_p₂ : s(y, u) ∉ p₂.toSubgraph.edgeSet := by
      intro hm
      have hsub : p₂.toSubgraph.edgeSet ⊆ p.toSubgraph.edgeSet := by
        rw [← hunion₁₂]; exact Set.subset_union_right
      exact hnot_e ((Walk.mem_edges_toSubgraph p).mp (hsub hm))
    refine ⟨P₁, P₂, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [hP₁_edge, Set.disjoint_insert_left]
      exact ⟨hnot_p₂, hdisj₁₂⟩
    · rw [hP₁_edge]
      ext e
      have hc_e : (Walk.cons h p).toSubgraph.edgeSet = insert s(y, u) p.toSubgraph.edgeSet := by
        ext x
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
      rw [hc_e, ← hunion₁₂]
      simp only [Set.mem_union, Set.mem_insert_iff]
      tauto
    · intro w hwy hwz
      have hsplit := mem_support_split_iff p hp hzp hwz
      have h1 : w ∈ (Walk.cons h p).support ↔ w ∈ p.support := by
        simp [Walk.support_cons, hwy]
      have h2 : w ∈ P₁.walk.support ↔ w ∈ p₁.support := by
        simp [P₁, Walk.support_cons, hwy]
      rw [h1, h2]
      exact hsplit

/-- **Path Finset-Split Lemma**: Any non-trivial simple path `P` and any finite set `S : Finset W`
can be split at every internal vertex `x ∈ S` into a pairwise edge-disjoint list of simple paths
covering `P.walk.toSubgraph.edgeSet`, with endpoint count `1` at `P.fst, P.snd`, `2` at internal
vertices in `S`, and `0` elsewhere. -/
theorem split_path_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (P : PathPiece B) (S : Finset W) :
    ∃ L : List (PathPiece B),
      PairwiseEdgeDisj L ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∧
      ∀ w : W, endCount L w =
        (if w = P.fst ∨ w = P.snd then 1 else 0) +
        (if w ∈ S ∧ w ∈ P.walk.support ∧ w ≠ P.fst ∧ w ≠ P.snd then 2 else 0) := by
  -- Strong induction on `n = P.walk.length`
  suffices ∀ (n : ℕ) (P : PathPiece B), P.walk.length = n →
      ∃ L : List (PathPiece B),
        PairwiseEdgeDisj L ∧
        edgeUnion L = P.walk.toSubgraph.edgeSet ∧
        ∀ w : W, endCount L w =
          (if w = P.fst ∨ w = P.snd then 1 else 0) +
          (if w ∈ S ∧ w ∈ P.walk.support ∧ w ≠ P.fst ∧ w ≠ P.snd then 2 else 0) by
    exact this P.walk.length P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hlen
    by_cases hex : ∃ x ∈ S, x ∈ P.walk.support ∧ x ≠ P.fst ∧ x ≠ P.snd
    · rcases hex with ⟨x, hxS, hxsupp, hxfst, hxsnd⟩
      obtain ⟨hp₁, hp₂, hdisj₁₂, hunion₁₂⟩ := path_split_at_vertex P.walk P.isPath hxsupp
      let P₁ : PathPiece B := ⟨P.fst, x, P.walk.takeUntil x hxsupp, hp₁, hxfst.symm⟩
      let P₂ : PathPiece B := ⟨x, P.snd, P.walk.dropUntil x hxsupp, hp₂, hxsnd⟩
      have hlen_sum : P₁.walk.length + P₂.walk.length = P.walk.length := by
        have hspec := P.walk.take_spec hxsupp
        rw [← Walk.length_append, hspec]
      have hpos₁ : 0 < P₁.walk.length := by
        cases hq : P₁.walk with
        | nil => exact absurd rfl P₁.ne_ends
        | cons _ _ => simp
      have hpos₂ : 0 < P₂.walk.length := by
        cases hq : P₂.walk with
        | nil => exact absurd rfl P₂.ne_ends
        | cons _ _ => simp
      obtain ⟨L₁, hpd₁, hu₁, he₁⟩ := ih P₁.walk.length (by omega) P₁ rfl
      obtain ⟨L₂, hpd₂, hu₂, he₂⟩ := ih P₂.walk.length (by omega) P₂ rfl
      refine ⟨L₁ ++ L₂, hpd₁.append hpd₂ (by rw [hu₁, hu₂]; exact hdisj₁₂), ?_, ?_⟩
      · rw [edgeUnion_append, hu₁, hu₂, hunion₁₂]
      · intro w
        rw [endCount_append, he₁ w, he₂ w]
        by_cases hwx : w = x
        · subst hwx
          have h1 : (w = P₁.fst ∨ w = P₁.snd) := Or.inr rfl
          have h2 : (w = P₂.fst ∨ w = P₂.snd) := Or.inl rfl
          simp [P₁, P₂, hxfst, hxsnd, hxS, hxsupp]
        · have hsp := mem_support_split_iff P.walk P.isPath hxsupp hwx
          have hf_not₂ : P.fst ∉ P₂.walk.support := by
            have h1 := Walk.start_mem_support P₁.walk
            intro h2
            exact (mem_support_split_iff P.walk P.isPath hxsupp hxfst.symm).2 ⟨h1, h2⟩
          have hs_not₁ : P.snd ∉ P₁.walk.support := by
            have h2 := Walk.end_mem_support P₂.walk
            intro h1
            exact (mem_support_split_iff P.walk P.isPath hxsupp hxsnd.symm).2 ⟨h1, h2⟩
          by_cases hwf : w = P.fst
          · subst hwf
            simp [P₁, P₂, P.ne_ends, hxfst.symm, hf_not₂]
          · by_cases hws : w = P.snd
            · subst hws
              simp [P₁, P₂, P.ne_ends.symm, hxsnd.symm, hs_not₁]
            · -- `w ∉ {P.fst, P.snd, x}`
              have h1e : ¬ (w = P₁.fst ∨ w = P₁.snd) := by simp [P₁, hwf, hwx]
              have h2e : ¬ (w = P₂.fst ∨ w = P₂.snd) := by simp [P₂, hwx, hws]
              have hpe : ¬ (w = P.fst ∨ w = P.snd) := by simp [hwf, hws]
              simp only [h1e, h2e, hpe, ↓reduceIte, zero_add]
              by_cases hwS : w ∈ S
              · by_cases hwP₁ : w ∈ P₁.walk.support
                · have hwP₂ : w ∉ P₂.walk.support := fun h2 => hsp.2 ⟨hwP₁, h2⟩
                  have hwP : w ∈ P.walk.support := hsp.1.mpr (Or.inl hwP₁)
                  simp [P₁, P₂, hwS, hwP₁, hwP₂, hwP, hwf, hws, hwx]
                · by_cases hwP₂ : w ∈ P₂.walk.support
                  · have hwP : w ∈ P.walk.support := hsp.1.mpr (Or.inr hwP₂)
                    simp [P₁, P₂, hwS, hwP₁, hwP₂, hwP, hwf, hws, hwx]
                  · have hwP : w ∉ P.walk.support := fun h =>
                      (hsp.1.mp h).elim hwP₁ hwP₂
                    simp [P₁, P₂, hwS, hwP₁, hwP₂, hwP, hwf, hws, hwx]
              · simp [hwS]
    · push Not at hex
      refine ⟨[P], by simp [PairwiseEdgeDisj], by simp [edgeUnion], ?_⟩
      intro w
      rw [endCount_cons, endCount_nil, add_zero]
      have hnone : ¬ (w ∈ S ∧ w ∈ P.walk.support ∧ w ≠ P.fst ∧ w ≠ P.snd) := by
        rintro ⟨h1, h2, h3, h4⟩
        exact h4 (hex w h1 h2 h3)
      simp [hnone]

/-- **Cycle Finset-Split Lemma**: Given any cycle `c` in `B` and any `S : Finset W` with
`2 ≤ S.card` and `∀ w ∈ S, w ∈ c.support`, `c.toSubgraph.edgeSet` admits a pairwise edge-disjoint
path decomposition `L` whose endpoint count is `2` on `S` and `0` outside `S`. -/
theorem split_cycle_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W} {v₀ : W}
    (c : B.Walk v₀ v₀) (hc : c.IsCycle) (S : Finset W)
    (hS_card : 2 ≤ S.card) (hS_sub : ∀ w ∈ S, w ∈ c.support) :
    ∃ L : List (PathPiece B),
      PairwiseEdgeDisj L ∧
      edgeUnion L = c.toSubgraph.edgeSet ∧
      ∀ w : W, endCount L w = if w ∈ S then 2 else 0 := by
  obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let c' := c.rotate a (hS_sub a haS)
  have hc' : c'.IsCycle := hc.rotate (hS_sub a haS)
  have hsupp_eq : ∀ w : W, w ∈ c'.support ↔ w ∈ c.support := fun w =>
    Walk.mem_support_rotate_iff c a (hS_sub a haS)
  have hedge_eq : c'.toSubgraph.edgeSet = c.toSubgraph.edgeSet := by
    rw [Walk.toSubgraph_rotate c (hS_sub a haS)]
  have hb_c' : b ∈ c'.support := (hsupp_eq b).mpr (hS_sub b hbS)
  obtain ⟨P₁, P₂, h1f, h1s, h2f, h2s, hdisj₁₂, hunion₁₂, hpart⟩ :=
    split_cycle_at_two c' hc' hb_c' hab.symm
  obtain ⟨L₁, hpd₁, hu₁, he₁⟩ := split_path_at_finset P₁ S
  obtain ⟨L₂, hpd₂, hu₂, he₂⟩ := split_path_at_finset P₂ S
  refine ⟨L₁ ++ L₂, hpd₁.append hpd₂ (by rw [hu₁, hu₂]; exact hdisj₁₂), ?_, ?_⟩
  · rw [edgeUnion_append, hu₁, hu₂, hunion₁₂, hedge_eq]
  · intro w
    rw [endCount_append, he₁ w, he₂ w]
    simp only [h1f, h1s, h2f, h2s]
    by_cases hwa : w = a
    · subst hwa; simp [haS]
    · by_cases hwb : w = b
      · subst hwb; simp [hbS]
      · have hp := hpart w hwa hwb
        simp only [hwa, hwb, or_self, ↓reduceIte, zero_add]
        by_cases hwS : w ∈ S
        · have hwc' : w ∈ c'.support := (hsupp_eq w).mpr (hS_sub w hwS)
          rcases hp.1.mp hwc' with h1 | h2
          · have hn2 : w ∉ P₂.walk.support := fun h2 => hp.2 ⟨h1, h2⟩
            simp [hwS, h1, hn2, hwa, hwb]
          · have hn1 : w ∉ P₁.walk.support := fun h1 => hp.2 ⟨h1, h2⟩
            simp [hwS, h2, hn1, hwa, hwb]
        · simp [hwS]

/-- **`PTree` for Every Cycle Graph (`pTree_of_hamiltonianCycle`)**:
Any graph `B` on `W` (`|W| ≥ 3`) whose edges are traced by a single Hamiltonian cycle
satisfies Coworker 5's block-cut-tree demand-matching invariant `PTree B`! -/
theorem pTree_of_hamiltonianCycle {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) (hcard : 3 ≤ Fintype.card W)
    {v₀ : W} (c : B.Walk v₀ v₀) (hc : c.IsCycle)
    (hedge : c.toSubgraph.edgeSet = B.edgeSet)
    (hham : ∀ w : W, w ∈ c.support) :
    PTree B := by
  intro y t ht
  let S2 : Finset W := (Finset.univ.erase y).filter (fun v => t v = 2)
  by_cases hS2 : 2 ≤ S2.card
  · -- Case 1: At least two non-root vertices demand `2`. Cut the cycle at `S2` (`e_y = 0`)!
    obtain ⟨L, hpd, hu, hend⟩ := split_cycle_at_finset c hc S2 hS2 (fun w _ => hham w)
    have hdec : IsPathListDecomp B L := ⟨hpd, hu.trans hedge⟩
    have hey : endCount L y = 0 := by
      rw [hend y]
      have hy_not : y ∉ S2 := by simp [S2]
      simp [hy_not]
    have hsum_le : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        (Finset.univ.erase y).card - S2.card := by
      have hterm : ∀ v ∈ Finset.univ.erase y,
          Nat.dist (endCount L v) (t v) ≤ if v ∈ S2 then 0 else 1 := by
        intro v hv
        have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
        have htv : t v ≤ 2 := ht v hvy
        rw [hend v]
        by_cases hvS : v ∈ S2
        · have ht2 : t v = 2 := (Finset.mem_filter.mp hvS).2
          simp [hvS, ht2]
        · have ht_ne2 : t v ≠ 2 := fun h => hvS (Finset.mem_filter.mpr ⟨hv, h⟩)
          simp only [hvS, ↓reduceIte, Nat.dist_zero_left]
          omega
      calc (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v))
          ≤ ∑ v ∈ Finset.univ.erase y, (if v ∈ S2 then 0 else 1) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase y).filter (fun v => v ∉ S2)).card := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
        _ = (Finset.univ.erase y).card - S2.card := by
            have hsub : S2 ⊆ Finset.univ.erase y := Finset.filter_subset _ _
            have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase y) (p := (· ∈ S2))
            have hfeq : (Finset.univ.erase y).filter (· ∈ S2) = S2 := by
              ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [hfeq] at hpart
            omega
    have herase : (Finset.univ.erase y).card = Fintype.card W - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    refine ⟨L, hdec, ?_, ?_⟩ <;> omega
  · -- Case 2: At most one non-root vertex demands `2` (`S2.card ≤ 1`).
    -- Pick `z ≠ y` (preferring the unique vertex with `t z = 2`, else one with `t z = 1`, else any `z ≠ y`)
    -- and cut the cycle at `{y, z}` (`e_y = 2, e_z = 2`, all others `0`)!
    have hex_non_y : (Finset.univ.erase y).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := congrArg Finset.card hemp
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Finset.card_empty] at this
      omega
    have hex_z : ∃ z ∈ Finset.univ.erase y,
        (∀ v ∈ Finset.univ.erase y, v ≠ z → t v ≤ 1) ∧
        ((∃ v ∈ Finset.univ.erase y, 1 ≤ t v) → 1 ≤ t z) := by
      by_cases h2 : S2.Nonempty
      · rcases h2 with ⟨z, hzS2⟩
        have hz_er : z ∈ Finset.univ.erase y := (Finset.mem_filter.mp hzS2).1
        have htz2 : t z = 2 := (Finset.mem_filter.mp hzS2).2
        refine ⟨z, hz_er, ?_, fun _ => by omega⟩
        intro v hv hvz
        have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
        have htv : t v ≤ 2 := ht v hvy
        by_contra hgt
        have htv2 : t v = 2 := by omega
        have hvS2 : v ∈ S2 := Finset.mem_filter.mpr ⟨hv, htv2⟩
        have hpair : ({v, z} : Finset W) ⊆ S2 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hpair
        rw [Finset.card_pair hvz] at hle
        exact hS2 hle
      · rw [Finset.not_nonempty_iff_eq_empty] at h2
        have hall1 : ∀ v ∈ Finset.univ.erase y, t v ≤ 1 := by
          intro v hv
          have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
          have htv : t v ≤ 2 := ht v hvy
          by_contra hgt
          have hvS2 : v ∈ S2 := Finset.mem_filter.mpr ⟨hv, by omega⟩
          rw [h2] at hvS2
          exact Finset.notMem_empty v hvS2
        by_cases h1 : ∃ v ∈ Finset.univ.erase y, 1 ≤ t v
        · rcases h1 with ⟨z, hz, htz⟩
          exact ⟨z, hz, fun v hv _ => hall1 v hv, fun _ => htz⟩
        · rcases hex_non_y with ⟨z, hz⟩
          exact ⟨z, hz, fun v hv _ => hall1 v hv, fun h => absurd h h1⟩
    rcases hex_z with ⟨z, hz_er, hrest_le1, htz_pos⟩
    have hzy : z ≠ y := (Finset.mem_erase.mp hz_er).1
    let S : Finset W := {y, z}
    have hS_card : 2 ≤ S.card := by rw [Finset.card_pair hzy.symm]
    obtain ⟨L, hpd, hu, hend⟩ := split_cycle_at_finset c hc S hS_card (fun w _ => hham w)
    have hdec : IsPathListDecomp B L := ⟨hpd, hu.trans hedge⟩
    have hey : endCount L y = 2 := by rw [hend y]; simp [S]
    have hez : endCount L z = 2 := by rw [hend z]; simp [S]
    have herase : (Finset.univ.erase y).card = Fintype.card W - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hsum_split :
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
        Nat.dist 2 (t z) + ∑ v ∈ (Finset.univ.erase y).erase z, Nat.dist 0 (t v) := by
      rw [← Finset.add_sum_erase _ _ hz_er, hez]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvz : v ≠ z := (Finset.mem_erase.mp hv).1
      have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      rw [hend v]
      have hvS : v ∉ S := by simp [S, hvy, hvz]
      simp [hvS]
    have hsum_le : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤ Fintype.card W - 1 := by
      rw [hsum_split]
      by_cases hpos : ∃ v ∈ Finset.univ.erase y, 1 ≤ t v
      · have htz1 : 1 ≤ t z := htz_pos hpos
        have htz2 : t z ≤ 2 := ht z hzy
        have hdz : Nat.dist 2 (t z) ≤ 1 := by
          unfold Nat.dist; omega
        have hrest : (∑ v ∈ (Finset.univ.erase y).erase z, Nat.dist 0 (t v)) ≤
            ((Finset.univ.erase y).erase z).card := by
          calc (∑ v ∈ (Finset.univ.erase y).erase z, Nat.dist 0 (t v))
              ≤ ∑ _v ∈ (Finset.univ.erase y).erase z, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have h1 := hrest_le1 v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1
                simp only [Nat.dist_zero_left]; exact h1
            _ = ((Finset.univ.erase y).erase z).card := by simp
        have hcard2 : ((Finset.univ.erase y).erase z).card = Fintype.card W - 2 := by
          rw [Finset.card_erase_of_mem hz_er, herase]; omega
        omega
      · push Not at hpos
        have htz0 : t z = 0 := by have := hpos z hz_er; omega
        have hrest0 : (∑ v ∈ (Finset.univ.erase y).erase z, Nat.dist 0 (t v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          have := hpos v (Finset.mem_erase.mp hv).2
          simp only [Nat.dist_zero_left]; omega
        rw [htz0, hrest0, add_zero]
        simp only [Nat.dist_zero_right]
        omega
    refine ⟨L, hdec, ?_, ?_⟩ <;> omega

/-! ### Explicit `PTree` for the Standard Cycle Graph `C_k` on `Fin k` (`k ≥ 3`) -/

/-- The standard cycle graph `C_k` on `Fin k` (`k ≥ 3`): `i` and `j` are adjacent iff
`(i + 1) % k = j` or `(j + 1) % k = i`. -/
def cycleGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma cycleGraph_adj_succ (k : ℕ) (i : ℕ) (hi : i + 1 < k) :
    (cycleGraph k).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  refine ⟨by intro h; simp only [Fin.mk.injEq] at h; omega, Or.inl ?_⟩
  simp [Nat.mod_eq_of_lt hi]

/-- Helper walk along `C_k` from vertex `i` to vertex `i + d` (`i + d < k`) visiting
`i, i+1, ..., i+d`. -/
def cyclePathWalk (k : ℕ) (hk : 3 ≤ k) :
    ∀ (d i : ℕ) (hi : i + d < k),
      (cycleGraph k).Walk ⟨i, by omega⟩ ⟨i + d, hi⟩
  | 0, i, hi => Walk.nil
  | d + 1, i, hi =>
    Walk.cons (cycleGraph_adj_succ k i (by omega))
      ((cyclePathWalk k hk d (i + 1) (by omega)).copy rfl (by ext; simp; omega))

lemma cyclePathWalk_support (k : ℕ) (hk : 3 ≤ k) :
    ∀ (d i : ℕ) (hi : i + d < k),
      ((cyclePathWalk k hk d i hi).support.map Fin.val) = List.range' i (d + 1)
  | 0, i, hi => by simp [cyclePathWalk]
  | d + 1, i, hi => by
    have ih := cyclePathWalk_support k hk d (i + 1) (by omega)
    dsimp only [cyclePathWalk]
    rw [Walk.support_cons, List.map_cons, Walk.support_copy, ih]
    rfl

lemma cyclePathWalk_isPath (k : ℕ) (hk : 3 ≤ k) (d i : ℕ) (hi : i + d < k) :
    (cyclePathWalk k hk d i hi).IsPath := by
  rw [Walk.isPath_def]
  have hnodup : ((cyclePathWalk k hk d i hi).support.map Fin.val).Nodup := by
    rw [cyclePathWalk_support k hk d i hi]
    exact List.nodup_range'
  exact List.Nodup.of_map Fin.val hnodup

lemma mem_edges_cyclePathWalk_iff (k : ℕ) (hk : 3 ≤ k) :
    ∀ (d i : ℕ) (hi : i + d < k) (e : Sym2 (Fin k)),
      e ∈ (cyclePathWalk k hk d i hi).edges ↔
        ∃ t : ℕ, ∃ ht : t < d, e = s(⟨i + t, by omega⟩, ⟨i + t + 1, by omega⟩)
  | 0, i, hi, e => by simp [cyclePathWalk]
  | d + 1, i, hi, e => by
    dsimp only [cyclePathWalk]
    rw [Walk.edges_cons, List.mem_cons, Walk.edges_copy,
      mem_edges_cyclePathWalk_iff k hk d (i + 1) (by omega) e]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · refine ⟨t + 1, by omega, ?_⟩
        congr 1 <;> ext <;> simp <;> omega
    · rintro ⟨t, ht, rfl⟩
      rcases t with _ | t
      · left; simp
      · right
        refine ⟨t, by omega, ?_⟩
        congr 1 <;> ext <;> simp <;> omega

/-- Every standard cycle graph `cycleGraph k` (`k ≥ 3`) satisfies Coworker 5's `PTree` invariant! -/
theorem pTree_of_cycleGraph (k : ℕ) (hk : 3 ≤ k) : PTree (cycleGraph k) := by
  let p := cyclePathWalk k hk (k - 1) 0 (by omega)
  have hp : p.IsPath := cyclePathWalk_isPath k hk (k - 1) 0 (by omega)
  have hadj_close : (cycleGraph k).Adj ⟨0, by omega⟩ ⟨0 + (k - 1), by omega⟩ := by
    refine ⟨by intro h; simp only [Fin.mk.injEq] at h; omega, Or.inr ?_⟩
    have hsum : k - 1 + 1 = k := by omega
    simp only [Nat.zero_add, hsum, Nat.mod_self]
  let c : (cycleGraph k).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ := Walk.cons hadj_close p.reverse
  have hnot_e : s((⟨0, by omega⟩ : Fin k), ⟨0 + (k - 1), by omega⟩) ∉ p.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, mem_edges_cyclePathWalk_iff k hk (k - 1) 0 (by omega)]
    rintro ⟨t, ht, heq⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Fin.mk.injEq] at heq
    omega
  have hc : c.IsCycle := (Walk.cons_isCycle_iff p.reverse hadj_close).mpr ⟨hp.reverse, hnot_e⟩
  have hham : ∀ w : Fin k, w ∈ c.support := by
    intro w
    have hmap : w.val ∈ p.support.map Fin.val := by
      rw [cyclePathWalk_support k hk (k - 1) 0 (by omega), List.mem_range']
      exact ⟨w.val, by omega, by omega⟩
    rcases List.mem_map.mp hmap with ⟨u, hu, huw⟩
    have hwu : w = u := Fin.ext huw.symm
    subst hwu
    simp only [c, Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse]
    exact Or.inr hu
  have hedge : c.toSubgraph.edgeSet = (cycleGraph k).edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Walk.mem_edges_toSubgraph, SimpleGraph.mem_edgeSet]
    constructor
    · intro he
      exact Walk.adj_of_mem_edges c he
    · intro hab
      simp only [c, Walk.edges_cons, Walk.edges_reverse, List.mem_cons, List.mem_reverse]
      rw [mem_edges_cyclePathWalk_iff k hk (k - 1) 0 (by omega)]
      rcases hab.2 with h1 | h2
      · by_cases hlast : a.val + 1 = k
        · left
          have hb0 : b.val = 0 := by rw [← h1, hlast, Nat.mod_self]
          have ha_eq : a = ⟨0 + (k - 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have hb_eq : b = ⟨0, by omega⟩ := Fin.ext hb0
          rw [ha_eq, hb_eq, Sym2.eq_swap]
        · right
          have hlt : a.val + 1 < k := by omega
          have hbv : b.val = a.val + 1 := by rw [← h1, Nat.mod_eq_of_lt hlt]
          refine ⟨a.val, by omega, ?_⟩
          have ha_eq : a = ⟨0 + a.val, by omega⟩ := Fin.ext (by simp)
          have hb_eq : b = ⟨0 + a.val + 1, by omega⟩ := Fin.ext (by simp [hbv])
          exact congrArg₂ (fun x y => s(x, y)) ha_eq hb_eq
      · by_cases hlast : b.val + 1 = k
        · left
          have ha0 : a.val = 0 := by rw [← h2, hlast, Nat.mod_self]
          have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
          have hb_eq : b = ⟨0 + (k - 1), by omega⟩ := Fin.ext (by dsimp; omega)
          exact congrArg₂ (fun x y => s(x, y)) ha_eq hb_eq
        · right
          have hlt : b.val + 1 < k := by omega
          have hav : a.val = b.val + 1 := by rw [← h2, Nat.mod_eq_of_lt hlt]
          refine ⟨b.val, by omega, ?_⟩
          have ha_eq : a = ⟨0 + b.val + 1, by omega⟩ := Fin.ext (by simp [hav])
          have hb_eq : b = ⟨0 + b.val, by omega⟩ := Fin.ext (by simp)
          rw [Sym2.eq_swap]
          exact congrArg₂ (fun x y => s(x, y)) hb_eq ha_eq
  exact pTree_of_hamiltonianCycle (cycleGraph k) (by simpa using hk) c hc hedge hham

/-! ## 2. Pyber Forest-of-Even-Vertices Structural Theorems (Conditional on `Lovasz1968`) -/

/-- Statement of Lovász's 1968 Path-and-Cycle Decomposition Theorem (being proved in `c6_lovasz.lean`). -/
def Lovasz1968.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathOrCycle H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2

/-- The finite set of even-degree vertices of `G`. -/
def evenVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => Even (G.degree v))

/-- A graph `G` is a forest (acyclic) if it contains no simple cycle. -/
def IsForest {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), ¬ c.IsCycle

lemma walk_map_indHom_induce {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (S : Set V) (h : ∀ w ∈ p.support, w ∈ S) :
    (p.induce S h).map (indHom G S) = p := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [Walk.induce, Walk.map_cons]
    congr 1
    exact ih _

lemma card_oddVerts_add_card_evenVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (oddVerts G).card + (evenVerts G).card = Fintype.card V := by
  classical
  have hdisj : Disjoint (oddVerts G) (evenVerts G) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [oddVerts, evenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact Nat.not_even_iff_odd.mpr hv1 hv2
  have hunion : oddVerts G ∪ evenVerts G = Finset.univ := by
    ext v
    simp only [Finset.mem_union, oddVerts, evenVerts, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact (Nat.even_or_odd (G.degree v)).symm
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- **Pyber's Equivalence**: Every cycle in `G` contains at least one odd-degree vertex iff the
subgraph induced by the even-degree vertices of `G` is a forest. -/
theorem cycle_hits_odd_iff_even_isForest {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ v ∈ c.support, Odd (G.degree v)) ↔
      IsForest (G.induce {v : V | Even (G.degree v)}) := by
  constructor
  · intro hhits u c hc
    let f : G.induce {v : V | Even (G.degree v)} →g G := indHom G _
    have hcG : (c.map f).IsCycle := hc.map (indHom_injective G _)
    obtain ⟨v, hv, hodd⟩ := hhits (f u) (c.map f) hcG
    rw [Walk.support_map, List.mem_map] at hv
    rcases hv with ⟨x, _, rfl⟩
    exact Nat.not_even_iff_odd.mpr hodd x.property
  · intro hfor u c hc
    by_contra hno
    push Not at hno
    have hall : ∀ v ∈ c.support, Even (G.degree v) := fun v hv =>
      Nat.not_odd_iff_even.mp (hno v hv)
    let S : Set V := {v : V | Even (G.degree v)}
    let c' : (G.induce S).Walk ⟨u, hall u (Walk.start_mem_support c)⟩
        ⟨u, hall u (Walk.start_mem_support c)⟩ :=
      c.induce S hall
    have hmap : c'.map (indHom G S) = c := walk_map_indHom_induce c S hall
    have hc' : c'.IsCycle := Walk.IsCycle.of_map (by rw [hmap]; exact hc)
    exact hfor _ c' hc'

/-- **Longest-Path Forest Lemma**: Any finite forest in which every vertex has even degree is
edgeless (hence admits the empty 0-path decomposition). -/
theorem edgeless_of_all_even_isForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfor : IsForest G) (heven : ∀ v : V, Even (G.degree v)) :
    G.edgeSet = ∅ := by
  classical
  by_contra hne
  have hne' : G.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  rcases hne' with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeSet] at he
  -- There exists a simple path of length ≥ 1; pick one of maximum length (bounded by `Fintype.card V`).
  let P_lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k)
  have h1_mem : 1 ∈ P_lens := by
    simp only [P_lens, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, a, b, Walk.cons he Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
    have hcard2 : 2 ≤ Fintype.card V := by
      have hpair : ({a, b} : Finset V).card = 2 := Finset.card_pair he.ne
      rw [← hpair]
      exact Finset.card_le_univ _
    omega
  have hne_lens : P_lens.Nonempty := ⟨1, h1_mem⟩
  let m := P_lens.max' hne_lens
  have hm_mem : m ∈ P_lens := Finset.max'_mem P_lens hne_lens
  have hm_ge1 : 1 ≤ m := Finset.le_max' P_lens 1 h1_mem
  simp only [P_lens, Finset.mem_filter, Finset.mem_range] at hm_mem
  rcases hm_mem.2 with ⟨u, v, p, hp, hlen⟩
  -- Since `p.length ≥ 1`, `p.reverse` starts with an edge `v - w`.
  cases hpr : p.reverse with
  | nil =>
    have h0 : p.length = 0 := by
      have := congrArg Walk.length hpr
      simp only [Walk.length_reverse, Walk.length_nil] at this
      exact this
    omega
  | cons hvw q =>
    rename_i w
    -- `v` has neighbor `w` and even degree, so `G.degree v ≥ 2`, hence `v` has another neighbor `z ≠ w`!
    have hdeg_pos : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (mem_neighborFinset G v w).mpr hvw⟩
    have hdeg_ge2 : 2 ≤ G.degree v := by
      rcases heven v with ⟨r, hr⟩
      omega
    have hne_erase : ((G.neighborFinset v).erase w).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ((mem_neighborFinset G v w).mpr hvw),
        G.card_neighborFinset_eq_degree]
      omega
    rcases hne_erase with ⟨z, hz_er⟩
    have hzw : z ≠ w := (Finset.mem_erase.mp hz_er).1
    have hvz : G.Adj v z := (mem_neighborFinset G v z).mp (Finset.mem_erase.mp hz_er).2
    by_cases hzp : z ∈ p.support
    · -- `z` already lies on `p`: closing `p.dropUntil z hzp` via `hvz` gives a cycle!
      let rwalk : G.Walk z v := p.dropUntil z hzp
      have hrpath : rwalk.IsPath := hp.dropUntil hzp
      have hnot_e : s(v, z) ∉ rwalk.edges := by
        -- Every edge of `rwalk` is an edge of `p`, and the ONLY edge of `p` incident to `v` is `s(v, w)`!
        intro hmem
        have hmem_p : s(v, z) ∈ p.edges := by
          have hspec := p.take_spec hzp
          rw [← hspec, Walk.edges_append, List.mem_append]
          exact Or.inr hmem
        have hmem_rev : s(v, z) ∈ p.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]; exact hmem_p
        rw [hpr, Walk.edges_cons, List.mem_cons] at hmem_rev
        rcases hmem_rev with heq | hmem_q
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hzw h
          · exact hvw.ne h
        · have hv_q : v ∈ q.support := Walk.fst_mem_support_of_mem_edges q hmem_q
          have hp_rev : p.reverse.IsPath := hp.reverse
          rw [hpr] at hp_rev
          exact ((Walk.cons_isPath_iff hvw q).mp hp_rev).2 hv_q
      have hcyc : (Walk.cons hvz rwalk).IsCycle :=
        (Walk.cons_isCycle_iff rwalk hvz).mpr ⟨hrpath, hnot_e⟩
      exact hfor v (Walk.cons hvz rwalk) hcyc
    · -- `z ∉ p.support`: `p.concat hvz` is a strictly longer simple path!
      have hcat : (p.concat hvz).IsPath := isPath_concat_of_notMem hp hvz hzp
      have hcat_len : (p.concat hvz).length = m + 1 := by simp [hlen]
      have hlt_card : (p.concat hvz).length < Fintype.card V := hcat.length_lt
      have hm1_mem : m + 1 ∈ P_lens := by
        simp only [P_lens, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, u, z, p.concat hvz, hcat, hcat_len⟩
      have hle : m + 1 ≤ m := Finset.le_max' P_lens (m + 1) hm1_mem
      omega

/-- Corollary: If `V_O(G) = ∅` and `G[V_E]` is a forest, then `G` has a 0-path decomposition. -/
theorem pyber_of_all_even_forest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v))
    (hfor : IsForest (G.induce {v : V | Even (G.degree v)})) :
    HasPathDecomp G ((Fintype.card V + 1) / 2) := by
  have hforG : IsForest G := by
    intro u c hc
    let S : Set V := {v : V | Even (G.degree v)}
    let c' : (G.induce S).Walk ⟨u, heven u⟩ ⟨u, heven u⟩ := c.induce S (fun v _ => heven v)
    have hmap : c'.map (indHom G S) = c := walk_map_indHom_induce c S (fun v _ => heven v)
    have hc' : c'.IsCycle := Walk.IsCycle.of_map (by rw [hmap]; exact hc)
    exact hfor _ c' hc'
  have hemp : G.edgeSet = ∅ := edgeless_of_all_even_isForest G hforG heven
  refine ⟨∅, by simp, ⟨by simp [Set.PairwiseDisjoint, Set.Pairwise], by simp [hemp]⟩, by simp⟩

/-- **Pyber Base (`|V_E| ≤ 1`)**: Conditional on `Lovasz1968`, every graph with at most one
even-degree vertex admits a pure path decomposition of size `≤ n / 2 ≤ (n + 1) / 2`. -/
theorem pyber_of_card_even_le_one.{u} (hLov : Lovasz1968.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : (evenVerts G).card ≤ 1) :
    HasPathDecomp G (Fintype.card V / 2) := by
  obtain ⟨D, hPC, hD, hCard⟩ := hLov G
  have hsum := card_oddVerts_add_card_evenVerts G
  have hodd_many : Fintype.card V - 1 ≤ (oddVerts G).card := by omega
  exact ⟨D, all_paths_of_lovasz_decomp G hodd_many hPC hD hCard, hD, hCard⟩

/-- **Single-Step Cycle Absorption Lemma** (Pyber/Fan switching step):
If a path-and-cycle decomposition `D` contains a non-trivial path `p : u ⇝ v` and a cycle
`c = cons h q` through `v` whose first neighbor `w` is NOT on `p`, then switching `s(v, w)` from
`c` onto `p` produces a path-and-cycle decomposition `D'` with `D'.card ≤ D.card` and strictly
fewer cycles. -/
theorem absorb_cycle_at_fresh_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset G.Subgraph}
    [DecidablePred (IsCycleSubgraph (G := G))]
    (hPC : ∀ H ∈ D, IsPathOrCycle H)
    (hD : IsDecomposition G D)
    {u v w : V} (p : G.Walk u v) (hp : p.IsPath)
    (h : G.Adj v w) (q : G.Walk w v) (hc : (Walk.cons h q).IsCycle)
    (hpD : p.toSubgraph ∈ D) (hcD : (Walk.cons h q).toSubgraph ∈ D)
    (hw : w ∉ p.support) :
    ∃ D' : Finset G.Subgraph,
      (∀ H ∈ D', IsPathOrCycle H) ∧
      IsDecomposition G D' ∧
      D'.card ≤ D.card ∧
      (D'.filter IsCycleSubgraph).card < (D.filter IsCycleSubgraph).card := by
  classical
  have hne_pc : p.toSubgraph ≠ (Walk.cons h q).toSubgraph := by
    intro heq
    exact not_isPathSubgraph_of_isCycleSubgraph ⟨v, Walk.cons h q, hc, rfl⟩
      ⟨u, v, p, hp, heq.symm⟩
  have hed : Disjoint p.toSubgraph.edgeSet (Walk.cons h q).toSubgraph.edgeSet :=
    hD.1 hpD hcD hne_pc
  obtain ⟨hp', hq', hdisj', hunion'⟩ := edge_switch_path_cycle p hp h q hc hed hw
  let D₀ := (D.erase (Walk.cons h q).toSubgraph).erase p.toSubgraph
  let P' := (p.concat h).toSubgraph
  let Q' := q.toSubgraph
  let D' := insert P' (insert Q' D₀)
  have hD₀_sub : ∀ H ∈ D₀, H ∈ D ∧ H ≠ p.toSubgraph ∧ H ≠ (Walk.cons h q).toSubgraph := by
    intro H hH
    simp only [D₀, Finset.mem_erase] at hH
    exact ⟨hH.2.2, hH.1, hH.2.1⟩
  have hdisj_D₀ : ∀ H ∈ D₀,
      Disjoint P'.edgeSet H.edgeSet ∧ Disjoint Q'.edgeSet H.edgeSet := by
    intro H hH
    obtain ⟨hHD, hHp, hHc⟩ := hD₀_sub H hH
    have hd1 := hD.1 hpD hHD (Ne.symm hHp)
    have hd2 := hD.1 hcD hHD (Ne.symm hHc)
    have hdU : Disjoint (P'.edgeSet ∪ Q'.edgeSet) H.edgeSet := by
      rw [hunion']
      exact Disjoint.union_left hd1 hd2
    exact ⟨hdU.mono_left Set.subset_union_left, hdU.mono_left Set.subset_union_right⟩
  have hPC' : ∀ H ∈ D', IsPathOrCycle H := by
    intro H hH
    simp only [D', Finset.mem_insert] at hH
    rcases hH with rfl | rfl | hH₀
    · exact Or.inl ⟨u, w, p.concat h, hp', rfl⟩
    · exact Or.inl ⟨w, v, q, hq', rfl⟩
    · exact hPC H (hD₀_sub H hH₀).1
  have hD' : IsDecomposition G D' := by
    constructor
    · intro H₁ hH₁ H₂ hH₂ hne
      simp only [D', Finset.mem_coe, Finset.mem_insert] at hH₁ hH₂
      rcases hH₁ with rfl | rfl | h1 <;> rcases hH₂ with rfl | rfl | h2
      · exact absurd rfl hne
      · exact hdisj'
      · exact (hdisj_D₀ H₂ h2).1
      · exact hdisj'.symm
      · exact absurd rfl hne
      · exact (hdisj_D₀ H₂ h2).2
      · exact (hdisj_D₀ H₁ h1).1.symm
      · exact (hdisj_D₀ H₁ h1).2.symm
      · exact hD.1 (hD₀_sub H₁ h1).1 (hD₀_sub H₂ h2).1 hne
    · rw [← hD.2]
      ext e
      simp only [D', Set.mem_iUnion, Finset.mem_insert, exists_prop]
      constructor
      · rintro ⟨H, rfl | rfl | hH₀, he⟩
        · have : e ∈ p.toSubgraph.edgeSet ∪ (Walk.cons h q).toSubgraph.edgeSet := by
            rw [← hunion']; exact Or.inl he
          rcases this with h1 | h2
          · exact ⟨p.toSubgraph, hpD, h1⟩
          · exact ⟨(Walk.cons h q).toSubgraph, hcD, h2⟩
        · have : e ∈ p.toSubgraph.edgeSet ∪ (Walk.cons h q).toSubgraph.edgeSet := by
            rw [← hunion']; exact Or.inr he
          rcases this with h1 | h2
          · exact ⟨p.toSubgraph, hpD, h1⟩
          · exact ⟨(Walk.cons h q).toSubgraph, hcD, h2⟩
        · exact ⟨H, (hD₀_sub H hH₀).1, he⟩
      · rintro ⟨H, hHD, he⟩
        by_cases h1 : H = p.toSubgraph
        · subst h1
          have : e ∈ P'.edgeSet ∪ Q'.edgeSet := by rw [hunion']; exact Or.inl he
          rcases this with ha | hb
          · exact ⟨P', Or.inl rfl, ha⟩
          · exact ⟨Q', Or.inr (Or.inl rfl), hb⟩
        · by_cases h2 : H = (Walk.cons h q).toSubgraph
          · subst h2
            have : e ∈ P'.edgeSet ∪ Q'.edgeSet := by rw [hunion']; exact Or.inr he
            rcases this with ha | hb
            · exact ⟨P', Or.inl rfl, ha⟩
            · exact ⟨Q', Or.inr (Or.inl rfl), hb⟩
          · exact ⟨H, Or.inr (Or.inr (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, hHD⟩⟩)), he⟩
  have hD₀_card : D₀.card + 2 = D.card := by
    have hp_in : p.toSubgraph ∈ D.erase (Walk.cons h q).toSubgraph :=
      Finset.mem_erase.mpr ⟨hne_pc, hpD⟩
    have h1 : D₀.card + 1 = (D.erase (Walk.cons h q).toSubgraph).card :=
      Finset.card_erase_add_one hp_in
    have h2 : (D.erase (Walk.cons h q).toSubgraph).card + 1 = D.card :=
      Finset.card_erase_add_one hcD
    omega
  have hCard' : D'.card ≤ D.card := by
    have h1 : D'.card ≤ (insert Q' D₀).card + 1 := Finset.card_insert_le P' _
    have h2 : (insert Q' D₀).card ≤ D₀.card + 1 := Finset.card_insert_le Q' D₀
    omega
  have hCyc_lt : (D'.filter IsCycleSubgraph).card < (D.filter IsCycleSubgraph).card := by
    have hsub : D'.filter IsCycleSubgraph ⊆ (D.filter IsCycleSubgraph).erase (Walk.cons h q).toSubgraph := by
      intro H hH
      simp only [D', Finset.mem_filter, Finset.mem_insert] at hH
      rcases hH with ⟨rfl | rfl | hH₀, hHcyc⟩
      · exact absurd ⟨u, w, p.concat h, hp', rfl⟩ (not_isPathSubgraph_of_isCycleSubgraph hHcyc)
      · exact absurd ⟨w, v, q, hq', rfl⟩ (not_isPathSubgraph_of_isCycleSubgraph hHcyc)
      · obtain ⟨hHD, _, hHc⟩ := hD₀_sub H hH₀
        exact Finset.mem_erase.mpr ⟨hHc, Finset.mem_filter.mpr ⟨hHD, hHcyc⟩⟩
    have hmem_c : (Walk.cons h q).toSubgraph ∈ D.filter IsCycleSubgraph :=
      Finset.mem_filter.mpr ⟨hcD, ⟨v, Walk.cons h q, hc, rfl⟩⟩
    calc (D'.filter IsCycleSubgraph).card
        ≤ ((D.filter IsCycleSubgraph).erase (Walk.cons h q).toSubgraph).card :=
          Finset.card_le_card hsub
      _ < (D.filter IsCycleSubgraph).card := Finset.card_erase_lt_of_mem hmem_c
  exact ⟨D', hPC', hD', hCard', hCyc_lt⟩

/-! ## 3. Complete Bipartite Graphs `K_{a, b}`: Unconditional Proof of `Erdos583` -/

/-- The complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b`. -/
def completeBipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj x y := match x, y with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

lemma completeBipartite_adj_lr {a b : ℕ} (i : Fin a) (j : Fin b) :
    (completeBipartite a b).Adj (Sum.inl i) (Sum.inr j) := trivial

lemma completeBipartite_adj_rl {a b : ℕ} (j : Fin b) (i : Fin a) :
    (completeBipartite a b).Adj (Sum.inr j) (Sum.inl i) := trivial

lemma hasPathDecomp_completeBipartite_symm {a b k : ℕ}
    (h : HasPathDecomp (completeBipartite a b) k) :
    HasPathDecomp (completeBipartite b a) k := by
  classical
  rcases h with ⟨D, hP, hDec, hCard⟩
  let iso : completeBipartite a b ≃g completeBipartite b a :=
    { toEquiv := Equiv.sumComm (Fin a) (Fin b)
      map_rel_iff' := by
        intro x y
        cases x <;> cases y <;> simp [completeBipartite] }
  refine ⟨D.image (Subgraph.map iso.toHom), ?_, isDecomposition_map_iso iso hDec,
    le_trans Finset.card_image_le hCard⟩
  intro H hH
  rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
  exact IsPathSubgraph.map_of_injective iso.toHom iso.injective (hP H₀ hH₀)

lemma walk_isPath_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath := by
  subst hu; subst hv; exact hp

lemma walk_toSubgraph_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).toSubgraph = p.toSubgraph := by
  subst hu; subst hv; rfl

/-- Helper modular injectivity: if `t₁, t₂ < m` and `(s + t₁) % m = (s + t₂) % m`, then `t₁ = t₂`. -/
lemma mod_add_left_cancel {m s t₁ t₂ : ℕ} (ht₁ : t₁ < m) (ht₂ : t₂ < m)
    (h : (s + t₁) % m = (s + t₂) % m) : t₁ = t₂ := by
  have hm : 0 < m := by omega
  have h1 : (s % m + t₁) % m = (s % m + t₂) % m := by
    rw [Nat.mod_add_mod, h, ← Nat.mod_add_mod]
  have hsm : s % m < m := Nat.mod_lt s hm
  by_cases c1 : s % m + t₁ < m <;> by_cases c2 : s % m + t₂ < m
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · have hge2 : m ≤ s % m + t₂ := by omega
    have hlt2 : s % m + t₂ - m < m := by omega
    have hr : (s % m + t₂) % m = s % m + t₂ - m := by
      rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]
    rw [Nat.mod_eq_of_lt c1, hr] at h1; omega
  · have hge1 : m ≤ s % m + t₁ := by omega
    have hlt1 : s % m + t₁ - m < m := by omega
    have hl : (s % m + t₁) % m = s % m + t₁ - m := by
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1]
    rw [hl, Nat.mod_eq_of_lt c2] at h1; omega
  · have hge1 : m ≤ s % m + t₁ := by omega
    have hge2 : m ≤ s % m + t₂ := by omega
    have hlt1 : s % m + t₁ - m < m := by omega
    have hlt2 : s % m + t₂ - m < m := by omega
    have hl : (s % m + t₁) % m = s % m + t₁ - m := by
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1]
    have hr : (s % m + t₂) % m = s % m + t₂ - m := by
      rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]
    rw [hl, hr] at h1; omega

/-- Helper modular subtraction injectivity: if `t₁, t₂ < m` and `(s + m - t₁) % m = (s + m - t₂) % m`,
then `t₁ = t₂`. -/
lemma mod_sub_left_cancel {m s t₁ t₂ : ℕ} (ht₁ : t₁ < m) (ht₂ : t₂ < m)
    (h : (s + (m - t₁)) % m = (s + (m - t₂)) % m) : t₁ = t₂ := by
  have h' : (s + (m - 1 - t₁) + 1) % m = (s + (m - 1 - t₂) + 1) % m := by
    have e1 : s + (m - 1 - t₁) + 1 = s + (m - t₁) := by omega
    have e2 : s + (m - 1 - t₂) + 1 = s + (m - t₂) := by omega
    rw [e1, e2]; exact h
  have h'' : ((s + 1) + (m - 1 - t₁)) % m = ((s + 1) + (m - 1 - t₂)) % m := by
    have e1 : (s + 1) + (m - 1 - t₁) = s + (m - 1 - t₁) + 1 := by omega
    have e2 : (s + 1) + (m - 1 - t₂) = s + (m - 1 - t₂) + 1 := by omega
    rw [e1, e2]; exact h'
  have eq := mod_add_left_cancel (m := m) (s := s + 1) (by omega) (by omega) h''
  omega

/-- Helper: star decomposition of all edges incident to `Sum.inr j` in `K_{a, b}` into
`(a + 1) / 2` pairwise edge-disjoint `PathPiece`s. -/
lemma star_paths_right (a b : ℕ) (j : Fin b) :
    ∃ L : List (PathPiece (completeBipartite a b)),
      PairwiseEdgeDisj L ∧
      edgeUnion L = {e | ∃ i : Fin a, e = s(Sum.inl i, Sum.inr j)} ∧
      L.length = (a + 1) / 2 := by
  -- Induction on `n ≤ a`, decomposing `{s(inl i, inr j) | i.val < n}` into `(n + 1) / 2` paths
  suffices ∀ (n : ℕ) (hn : n ≤ a),
      ∃ L : List (PathPiece (completeBipartite a b)),
        PairwiseEdgeDisj L ∧
        edgeUnion L = {e | ∃ (i : Fin a), i.val < n ∧ e = s(Sum.inl i, Sum.inr j)} ∧
        L.length = (n + 1) / 2 by
    obtain ⟨L, hpd, hu, hlen⟩ := this a le_rfl
    refine ⟨L, hpd, ?_, hlen⟩
    rw [hu]; ext e; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | _ | m
    · refine ⟨[], by simp [PairwiseEdgeDisj], ?_, rfl⟩
      ext e; simp [edgeUnion]
    · -- `n = 1`: single 1-edge path `inl 0 - inr j`
      let P : PathPiece (completeBipartite a b) :=
        ⟨Sum.inl ⟨0, by omega⟩, Sum.inr j,
         Walk.cons (completeBipartite_adj_lr _ _) Walk.nil,
         Walk.IsPath.cons Walk.IsPath.nil (by simp), by simp⟩
      refine ⟨[P], by simp [PairwiseEdgeDisj], ?_, rfl⟩
      ext e
      simp only [edgeUnion, List.mem_singleton, Set.iUnion_iUnion_eq_left,
        Walk.mem_edges_toSubgraph, P, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
        Set.mem_ofPred_eq]
      constructor
      · intro h; exact ⟨⟨0, by omega⟩, by dsimp; omega, h⟩
      · rintro ⟨i, hi, rfl⟩
        have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]
    · -- `n = m + 2`: pair `inl m - inr j - inl (m + 1)` + IH on `m`
      obtain ⟨L', hpd', hu', hlen'⟩ := ih m (by omega) (by omega)
      let u₁ : Fin a := ⟨m, by omega⟩
      let u₂ : Fin a := ⟨m + 1, by omega⟩
      have hu12 : u₁ ≠ u₂ := by intro h; simp [u₁, u₂] at h
      let w : (completeBipartite a b).Walk (Sum.inl u₁) (Sum.inl u₂) :=
        Walk.cons (completeBipartite_adj_lr u₁ j)
          (Walk.cons (completeBipartite_adj_rl j u₂) Walk.nil)
      have hw : w.IsPath := by
        refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) ?_
        simp [hu12]
      let P : PathPiece (completeBipartite a b) := ⟨Sum.inl u₁, Sum.inl u₂, w, hw, by simp [hu12]⟩
      have hP_edge : P.walk.toSubgraph.edgeSet =
          {s(Sum.inl u₁, Sum.inr j), s(Sum.inl u₂, Sum.inr j)} := by
        ext e
        simp only [P, w, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [Sym2.eq_swap (a := Sum.inr j) (b := Sum.inl u₂)]
      have hdisjP : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L') := by
        rw [hP_edge, hu', Set.disjoint_left]
        intro e heP heL
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heP
        rcases heL with ⟨i, hi, rfl⟩
        rcases heP with heq | heq <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
            Sum.inl.injEq, reduceCtorEq, and_false, or_false] at heq
          have := congrArg Fin.val heq.1
          dsimp [u₁, u₂] at this
          omega
      refine ⟨P :: L', ?_, ?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => hdisjP.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩), hpd'⟩
      · rw [edgeUnion_cons, hP_edge, hu']
        ext e
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ((rfl | rfl) | ⟨i, hi, rfl⟩)
          · exact ⟨u₁, by simp [u₁], rfl⟩
          · exact ⟨u₂, by simp [u₂], rfl⟩
          · exact ⟨i, by omega, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          by_cases h1 : i.val < m
          · exact Or.inr ⟨i, h1, rfl⟩
          · by_cases h2 : i.val = m
            · left; left; congr 1; congr 1; exact Fin.ext h2
            · left; right; congr 1; congr 1; exact Fin.ext (by dsimp [u₂]; omega)
      · simp [hlen']; omega

/-- Shifted zigzag walk in `K_{a, b}` (`0 < b`) of length `2 * d`:
`inr ((s+i)%b) - inl i - inr ((s+i+1)%b) - ... - inl (i+d-1) - inr ((s+i+d)%b)`. -/
def zigzagWalk (a b : ℕ) (hb : 0 < b) (s : ℕ) :
    ∀ (d i : ℕ) (_hi : i + d ≤ a),
      (completeBipartite a b).Walk
        (Sum.inr ⟨(s + i) % b, Nat.mod_lt _ hb⟩)
        (Sum.inr ⟨(s + i + d) % b, Nat.mod_lt _ hb⟩)
  | 0, i, _ => Walk.nil
  | d + 1, i, hi =>
    Walk.cons (completeBipartite_adj_rl _ ⟨i, by omega⟩)
      (Walk.cons (completeBipartite_adj_lr ⟨i, by omega⟩ ⟨(s + i + 1) % b, Nat.mod_lt _ hb⟩)
        ((zigzagWalk a b hb s d (i + 1) (by omega)).copy
          rfl
          (by congr 1; ext; dsimp; congr 1; omega)))

lemma mem_support_zigzagWalk_iff (a b : ℕ) (hb : 0 < b) (s : ℕ) :
    ∀ (d i : ℕ) (hi : i + d ≤ a) (x : Fin a ⊕ Fin b),
      x ∈ (zigzagWalk a b hb s d i hi).support ↔
        (∃ (t : ℕ) (_ht : t < d), x = Sum.inl ⟨i + t, by omega⟩) ∨
        (∃ (t : ℕ), t ≤ d ∧ x = Sum.inr ⟨(s + i + t) % b, Nat.mod_lt _ hb⟩)
  | 0, i, hi, x => by
    simp [zigzagWalk]
  | d + 1, i, hi, x => by
    dsimp only [zigzagWalk]
    rw [Walk.support_cons, Walk.support_cons, Walk.support_copy, List.mem_cons, List.mem_cons,
      mem_support_zigzagWalk_iff a b hb s d (i + 1) (by omega) x]
    constructor
    · rintro (rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Or.inr ⟨0, by omega, by simp⟩
      · exact Or.inl ⟨0, by omega, by simp⟩
      · exact Or.inl ⟨t + 1, by omega, by congr 1; ext; dsimp; omega⟩
      · exact Or.inr ⟨t + 1, by omega, by congr 1; ext; dsimp; congr 1; omega⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · rcases t with _ | t
        · right; left; simp
        · right; right; left; exact ⟨t, by omega, by congr 1; ext; dsimp; omega⟩
      · rcases t with _ | t
        · left; simp
        · right; right; right; exact ⟨t, by omega, by congr 1; ext; dsimp; congr 1; omega⟩

lemma zigzagWalk_isPath (a b : ℕ) (hb : 0 < b) (s : ℕ) :
    ∀ (d i : ℕ) (hi : i + d ≤ a) (_hdb : d < b),
      (zigzagWalk a b hb s d i hi).IsPath
  | 0, i, hi, _ => Walk.IsPath.nil
  | d + 1, i, hi, hdb => by
    have ih := zigzagWalk_isPath a b hb s d (i + 1) (by omega) (by omega)
    dsimp only [zigzagWalk]
    refine Walk.IsPath.cons (Walk.IsPath.cons (walk_isPath_copy ih _ _) ?_) ?_
    · rw [Walk.support_copy, mem_support_zigzagWalk_iff a b hb s d (i + 1) (by omega)]
      rintro (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
      · simp only [Sum.inl.injEq, Fin.mk.injEq] at heq; omega
      · simp at heq
    · rw [Walk.support_cons, List.mem_cons, Walk.support_copy,
        mem_support_zigzagWalk_iff a b hb s d (i + 1) (by omega)]
      rintro (heq | ⟨t, _, heq⟩ | ⟨t, ht, heq⟩)
      · simp at heq
      · simp at heq
      · simp only [Sum.inr.injEq, Fin.mk.injEq] at heq
        have heq' : ((s + i) + 0) % b = ((s + i) + (t + 1)) % b := by
          have e1 : (s + i) + 0 = s + i := by omega
          have e2 : (s + i) + (t + 1) = s + (i + 1) + t := by omega
          rw [e1, e2]; exact heq
        have := mod_add_left_cancel (m := b) (s := s + i) (by omega) (by omega) heq'
        omega

lemma mem_edges_zigzagWalk_iff (a b : ℕ) (hb : 0 < b) (s : ℕ) :
    ∀ (d i : ℕ) (hi : i + d ≤ a) (e : Sym2 (Fin a ⊕ Fin b)),
      e ∈ (zigzagWalk a b hb s d i hi).edges ↔
        ∃ t : ℕ, ∃ ht : t < d,
          e = s(Sum.inl ⟨i + t, by omega⟩, Sum.inr ⟨(s + i + t) % b, Nat.mod_lt _ hb⟩) ∨
          e = s(Sum.inl ⟨i + t, by omega⟩, Sum.inr ⟨(s + i + t + 1) % b, Nat.mod_lt _ hb⟩)
  | 0, i, hi, e => by simp [zigzagWalk]
  | d + 1, i, hi, e => by
    dsimp only [zigzagWalk]
    rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_copy, List.mem_cons, List.mem_cons,
      mem_edges_zigzagWalk_iff a b hb s d (i + 1) (by omega) e]
    constructor
    · rintro (rfl | rfl | ⟨t, ht, h1 | h2⟩)
      · exact ⟨0, by omega, Or.inl (by rw [Sym2.eq_swap]; simp)⟩
      · exact ⟨0, by omega, Or.inr (by simp)⟩
      · refine ⟨t + 1, by omega, Or.inl ?_⟩
        rw [h1]; congr 1
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; congr 1; omega
      · refine ⟨t + 1, by omega, Or.inr ?_⟩
        rw [h2]; congr 1
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; congr 1; omega
    · rintro ⟨t, ht, h1 | h2⟩
      · rcases t with _ | t
        · left; rw [h1, Sym2.eq_swap]; simp
        · right; right; refine ⟨t, by omega, Or.inl ?_⟩
          rw [h1]; congr 1
          · congr 1; ext; dsimp; omega
          · congr 1; ext; dsimp; congr 1; omega
      · rcases t with _ | t
        · right; left; rw [h2]; simp
        · right; right; refine ⟨t, by omega, Or.inr ?_⟩
          rw [h2]; congr 1
          · congr 1; ext; dsimp; omega
          · congr 1; ext; dsimp; congr 1; omega

/-- Helper: given `s = 2 * j` with `j < r`, `K_{a, 2r}` (`1 ≤ a < 2r`) decomposes into `r`
shifted zigzag paths! -/
lemma decomp_completeBipartite_even_gt (a r : ℕ) (_ha1 : 1 ≤ a) (hab : a < 2 * r) :
    HasPathDecomp (completeBipartite a (2 * r)) r := by
  classical
  have h2r : 0 < 2 * r := by omega
  let P : Fin r → (completeBipartite a (2 * r)).Subgraph := fun j =>
    (zigzagWalk a (2 * r) h2r (2 * j.val) a 0 (by omega)).toSubgraph
  let D : Finset (completeBipartite a (2 * r)).Subgraph := Finset.univ.image P
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨j, _, rfl⟩
    exact ⟨_, _, zigzagWalk a (2 * r) h2r (2 * j.val) a 0 (by omega),
      zigzagWalk_isPath a (2 * r) h2r (2 * j.val) a 0 (by omega) hab, rfl⟩
  · -- Pairwise edge-disjointness
    intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hH₁ hH₂
    rcases hH₁ with ⟨j₁, rfl⟩
    rcases hH₂ with ⟨j₂, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    change Disjoint (P j₁).edgeSet (P j₂).edgeSet
    rw [Set.disjoint_left]
    intro e he1 he2
    dsimp only [P] at he1 he2
    rw [Walk.mem_edges_toSubgraph, mem_edges_zigzagWalk_iff] at he1 he2
    rcases he1 with ⟨t₁, ht₁, h1 | h1⟩ <;> rcases he2 with ⟨t₂, ht₂, h2 | h2⟩
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq,
        Nat.zero_add, Nat.add_zero] at h2
      rcases h2 with ⟨rfl, hmod⟩
      have hm : (t₁ + 2 * j₁.val) % (2 * r) = (t₁ + 2 * j₂.val) % (2 * r) := by
        simpa [Nat.add_comm] using hmod
      have := mod_add_left_cancel (m := 2 * r) (s := t₁) (by omega) (by omega) hm
      exact hjne (Fin.ext (by omega))
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq,
        Nat.zero_add, Nat.add_zero] at h2
      rcases h2 with ⟨rfl, hmod⟩
      have hm : (t₁ + 2 * j₁.val) % (2 * r) = (t₁ + (2 * j₂.val + 1)) % (2 * r) := by
        convert hmod using 2 <;> omega
      have := mod_add_left_cancel (m := 2 * r) (s := t₁) (by omega) (by omega) hm
      omega
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq,
        Nat.zero_add, Nat.add_zero] at h2
      rcases h2 with ⟨rfl, hmod⟩
      have hm : (t₁ + (2 * j₁.val + 1)) % (2 * r) = (t₁ + 2 * j₂.val) % (2 * r) := by
        convert hmod using 2 <;> omega
      have := mod_add_left_cancel (m := 2 * r) (s := t₁) (by omega) (by omega) hm
      omega
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq,
        Nat.zero_add, Nat.add_zero] at h2
      rcases h2 with ⟨rfl, hmod⟩
      have hm : (t₁ + (2 * j₁.val + 1)) % (2 * r) = (t₁ + (2 * j₂.val + 1)) % (2 * r) := by
        convert hmod using 2 <;> omega
      have := mod_add_left_cancel (m := 2 * r) (s := t₁) (by omega) (by omega) hm
      exact hjne (Fin.ext (by omega))
  · -- Edge union = `E(K_{a, 2r})`
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [D, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, he⟩
      exact Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp he)
    · intro hxy
      have hcover : ∀ (u : Fin a) (v : Fin (2 * r)),
          ∃ j : Fin r, s(Sum.inl u, Sum.inr v) ∈ (P j).edgeSet := by
        intro u v
        let δ := (v.val + 2 * r - u.val) % (2 * r)
        have hδ_lt : δ < 2 * r := Nat.mod_lt _ h2r
        let j : Fin r := ⟨δ / 2, by omega⟩
        refine ⟨j, ?_⟩
        dsimp only [P]
        rw [Walk.mem_edges_toSubgraph, mem_edges_zigzagWalk_iff]
        refine ⟨u.val, u.isLt, ?_⟩
        have hsum_mod : (δ + u.val) % (2 * r) = v.val := by
          dsimp only [δ]
          rw [Nat.mod_add_mod]
          have hadd : v.val + 2 * r - u.val + u.val = v.val + 2 * r := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
        by_cases hpar : δ % 2 = 0
        · left
          congr 1
          · congr 1; ext; simp
          · congr 1; ext; dsimp only [j]
            have h2j : 2 * (δ / 2) + 0 + u.val = δ + u.val := by omega
            rw [h2j, hsum_mod]
        · right
          congr 1
          · congr 1; ext; simp
          · congr 1; ext; dsimp only [j]
            have h2j : 2 * (δ / 2) + 0 + u.val + 1 = δ + u.val := by omega
            rw [h2j, hsum_mod]
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact absurd hxy (by simp [completeBipartite])
        | inr v =>
          obtain ⟨j, hj⟩ := hcover u v
          exact ⟨P j, ⟨j, rfl⟩, hj⟩
      | inr v =>
        cases y with
        | inl u =>
          obtain ⟨j, hj⟩ := hcover u v
          rw [Sym2.eq_swap]
          exact ⟨P j, ⟨j, rfl⟩, hj⟩
        | inr _ => exact absurd hxy (by simp [completeBipartite])
  · calc D.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp

/-- **Hamilton Cycle Decomposition of `K_{2r, 2r}`** (`1 ≤ r`):
`K_{2r, 2r}` decomposes into `r` edge-disjoint Hamiltonian cycles `C_0, ..., C_{r-1}`! -/
lemma hamCycles_completeBipartite_even (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : Fin r → (completeBipartite (2 * r) (2 * r)).Walk
        (Sum.inl ⟨2 * r - 1, by omega⟩) (Sum.inl ⟨2 * r - 1, by omega⟩),
      (∀ j, (C j).IsCycle) ∧
      (∀ j w, w ∈ (C j).support) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        Disjoint (C j₁).toSubgraph.edgeSet (C j₂).toSubgraph.edgeSet) ∧
      (⋃ j : Fin r, (C j).toSubgraph.edgeSet) = (completeBipartite (2 * r) (2 * r)).edgeSet := by
  have h2r : 0 < 2 * r := by omega
  let z : Fin (2 * r) ⊕ Fin (2 * r) := Sum.inl ⟨2 * r - 1, by omega⟩
  let p := fun j : Fin r =>
    zigzagWalk (2 * r) (2 * r) h2r (2 * j.val) (2 * r - 1) 0 (by omega)
  have hp_path : ∀ j, (p j).IsPath := fun j =>
    zigzagWalk_isPath (2 * r) (2 * r) h2r (2 * j.val) (2 * r - 1) 0 (by omega) (by omega)
  have hp_ne : ∀ j : Fin r,
      (Sum.inr ⟨(2 * j.val + 0) % (2 * r), Nat.mod_lt _ h2r⟩ : Fin (2 * r) ⊕ Fin (2 * r)) ≠
      Sum.inr ⟨(2 * j.val + 0 + (2 * r - 1)) % (2 * r), Nat.mod_lt _ h2r⟩ := by
    intro j heq
    simp only [Sum.inr.injEq, Fin.mk.injEq] at heq
    have heq' : (2 * j.val + 0) % (2 * r) = (2 * j.val + (2 * r - 1)) % (2 * r) := by
      simpa only [Nat.add_zero] using heq
    have := mod_add_left_cancel (m := 2 * r) (s := 2 * j.val) (t₁ := 0) (t₂ := 2 * r - 1)
      (by omega) (by omega) heq'
    omega
  have hz_not : ∀ j, z ∉ (p j).support := by
    intro j hm
    rw [mem_support_zigzagWalk_iff] at hm
    rcases hm with ⟨t, ht, heq⟩ | ⟨t, _, heq⟩
    · simp only [z, Sum.inl.injEq, Fin.mk.injEq] at heq; omega
    · simp [z] at heq
  let C : Fin r → (completeBipartite (2 * r) (2 * r)).Walk z z := fun j =>
    Walk.cons (completeBipartite_adj_lr _ _) ((p j).concat (completeBipartite_adj_rl _ _))
  have hC_prop : ∀ j, (C j).IsCycle ∧
      (C j).toSubgraph.edgeSet =
        insert s(z, Sum.inr ⟨(2 * j.val + 0) % (2 * r), Nat.mod_lt _ h2r⟩)
          (insert s(Sum.inr ⟨(2 * j.val + 0 + (2 * r - 1)) % (2 * r), Nat.mod_lt _ h2r⟩, z)
            (p j).toSubgraph.edgeSet) := by
    intro j
    have hcl := close_path_by_fresh_vertex (p j) (hp_path j) (hp_ne j) (hz_not j)
      (completeBipartite_adj_lr _ _) (completeBipartite_adj_rl _ _)
    exact ⟨hcl.1, hcl.2.2.2.2⟩
  -- Clean exact characterization of edges of `C j`:
  -- ALL `t < 2*r`, both `s(inl t, inr ((2j + t) % 2r))` and `s(inl t, inr ((2j + t + 1) % 2r))`!
  have hC_edge_iff : ∀ (j : Fin r) (e : Sym2 (Fin (2 * r) ⊕ Fin (2 * r))),
      e ∈ (C j).toSubgraph.edgeSet ↔
        ∃ t : ℕ, ∃ ht : t < 2 * r,
          e = s(Sum.inl ⟨t, ht⟩, Sum.inr ⟨(2 * j.val + t) % (2 * r), Nat.mod_lt _ h2r⟩) ∨
          e = s(Sum.inl ⟨t, ht⟩, Sum.inr ⟨(2 * j.val + t + 1) % (2 * r), Nat.mod_lt _ h2r⟩) := by
    intro j e
    rw [(hC_prop j).2, Set.mem_insert_iff, Set.mem_insert_iff,
      Walk.mem_edges_toSubgraph, mem_edges_zigzagWalk_iff]
    constructor
    · rintro (rfl | rfl | ⟨t, ht, h1 | h2⟩)
      · refine ⟨2 * r - 1, by omega, Or.inr ?_⟩
        congr 1; congr 1; ext; dsimp
        have hadd : 2 * j.val + (2 * r - 1) + 1 = 2 * j.val + 2 * r := by omega
        rw [hadd, Nat.add_mod_right]
      · refine ⟨2 * r - 1, by omega, Or.inl ?_⟩
        rw [Sym2.eq_swap]; rfl
      · exact ⟨t, by omega, Or.inl (by rw [h1]; congr 1; congr 1; ext; simp)⟩
      · exact ⟨t, by omega, Or.inr (by rw [h2]; congr 1; congr 1; ext; simp)⟩
    · rintro ⟨t, ht, h1 | h2⟩
      · by_cases hlast : t = 2 * r - 1
        · subst hlast
          right; left
          rw [h1, Sym2.eq_swap]; rfl
        · right; right
          exact ⟨t, by omega, Or.inl (by rw [h1]; congr 1; congr 1; ext; simp)⟩
      · by_cases hlast : t = 2 * r - 1
        · subst hlast
          left
          rw [h2]; congr 1; congr 1; ext; dsimp
          have hadd : 2 * j.val + (2 * r - 1) + 1 = 2 * j.val + 2 * r := by omega
          rw [hadd, Nat.add_mod_right]
        · right; right
          exact ⟨t, by omega, Or.inr (by rw [h2]; congr 1; congr 1; ext; simp)⟩
  refine ⟨C, fun j => (hC_prop j).1, ?_, ?_, ?_⟩
  · -- Every vertex `w` lies in `(C j).support`
    intro j w
    simp only [C, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
    cases w with
    | inl u =>
      by_cases hlast : u.val = 2 * r - 1
      · left; exact (Sum.inl.injEq _ _).mpr (Fin.ext hlast)
      · right; left
        rw [mem_support_zigzagWalk_iff]
        exact Or.inl ⟨u.val, by omega, by congr 1; ext; simp⟩
    | inr v =>
      right; left
      rw [mem_support_zigzagWalk_iff]
      let t := (v.val + 2 * r - (2 * j.val % (2 * r))) % (2 * r)
      have ht_le : t ≤ 2 * r - 1 := by
        have := Nat.mod_lt (v.val + 2 * r - (2 * j.val % (2 * r))) h2r; omega
      refine Or.inr ⟨t, ht_le, ?_⟩
      congr 1; ext; dsimp only [t]
      rw [Nat.add_zero, Nat.add_mod_mod, ← Nat.mod_add_mod]
      have hadd : 2 * j.val % (2 * r) + (v.val + 2 * r - 2 * j.val % (2 * r)) = v.val + 2 * r := by
        have := Nat.mod_lt (2 * j.val) h2r; omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  · -- Pairwise edge-disjointness of `C j₁, C j₂`
    intro j₁ j₂ hjne
    rw [Set.disjoint_left]
    intro e he1 he2
    rw [hC_edge_iff] at he1 he2
    rcases he1 with ⟨t₁, ht₁, h1 | h1⟩ <;> rcases he2 with ⟨t₂, ht₂, h2 | h2⟩
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq] at h2
      rcases h2 with ⟨ht_eq, hmod⟩; subst ht_eq
      have hm : (t₁ + 2 * j₁.val) % (2 * r) = (t₁ + 2 * j₂.val) % (2 * r) := by
        have e1 : t₁ + 2 * j₁.val = 2 * j₁.val + t₁ := by omega
        have e2 : t₁ + 2 * j₂.val = 2 * j₂.val + t₁ := by omega
        rw [e1, e2]; exact hmod
      exact hjne (Fin.ext (by have := mod_add_left_cancel (m := 2 * r) (s := t₁) (by omega) (by omega) hm; omega))
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq] at h2
      rcases h2 with ⟨ht_eq, hmod⟩; subst ht_eq
      have hm : (t₁ + 2 * j₁.val) % (2 * r) = (t₁ + (2 * j₂.val + 1)) % (2 * r) := by
        have e1 : t₁ + 2 * j₁.val = 2 * j₁.val + t₁ := by omega
        have e2 : t₁ + (2 * j₂.val + 1) = 2 * j₂.val + t₁ + 1 := by omega
        rw [e1, e2]; exact hmod
      have := mod_add_left_cancel (m := 2 * r) (s := t₁) (by omega) (by omega) hm; omega
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq] at h2
      rcases h2 with ⟨ht_eq, hmod⟩; subst ht_eq
      have hm : (t₁ + (2 * j₁.val + 1)) % (2 * r) = (t₁ + 2 * j₂.val) % (2 * r) := by
        have e1 : t₁ + (2 * j₁.val + 1) = 2 * j₁.val + t₁ + 1 := by omega
        have e2 : t₁ + 2 * j₂.val = 2 * j₂.val + t₁ := by omega
        rw [e1, e2]; exact hmod
      have := mod_add_left_cancel (m := 2 * r) (s := t₁) (by omega) (by omega) hm; omega
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq] at h2
      rcases h2 with ⟨ht_eq, hmod⟩; subst ht_eq
      have hm : (t₁ + (2 * j₁.val + 1)) % (2 * r) = (t₁ + (2 * j₂.val + 1)) % (2 * r) := by
        have e1 : t₁ + (2 * j₁.val + 1) = 2 * j₁.val + t₁ + 1 := by omega
        have e2 : t₁ + (2 * j₂.val + 1) = 2 * j₂.val + t₁ + 1 := by omega
        rw [e1, e2]; exact hmod
      exact hjne (Fin.ext (by have := mod_add_left_cancel (m := 2 * r) (s := t₁) (by omega) (by omega) hm; omega))
  · -- Edge union = `E(K_{2r, 2r})`
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_iUnion, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨j, he⟩
      exact Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp he)
    · intro hxy
      have hcov : ∀ (u v : Fin (2 * r)), ∃ j : Fin r, s(Sum.inl u, Sum.inr v) ∈ (C j).toSubgraph.edgeSet := by
        intro u v
        let δ := (v.val + 2 * r - u.val) % (2 * r)
        have hδ_lt : δ < 2 * r := Nat.mod_lt _ h2r
        refine ⟨⟨δ / 2, by omega⟩, ?_⟩
        rw [hC_edge_iff]
        refine ⟨u.val, u.isLt, ?_⟩
        have hsum_mod : (δ + u.val) % (2 * r) = v.val := by
          dsimp only [δ]
          rw [Nat.mod_add_mod]
          have hadd : v.val + 2 * r - u.val + u.val = v.val + 2 * r := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
        by_cases hpar : δ % 2 = 0
        · left; congr 1; congr 1; ext; dsimp
          have : 2 * (δ / 2) + u.val = δ + u.val := by omega
          rw [this, hsum_mod]
        · right; congr 1; congr 1; ext; dsimp
          have : 2 * (δ / 2) + u.val + 1 = δ + u.val := by omega
          rw [this, hsum_mod]
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact absurd hxy (by simp [completeBipartite])
        | inr v => exact hcov u v
      | inr v =>
        cases y with
        | inl u => rw [Sym2.eq_swap]; exact hcov u v
        | inr _ => exact absurd hxy (by simp [completeBipartite])

/-- `K_{2r, 2r}` (`1 ≤ r`) decomposes into `2 * r` simple paths (split each of the `r` Hamilton
cycles into 2 simple paths using `split_cycle_at_two`). -/
lemma decomp_completeBipartite_even_eq (r : ℕ) (hr : 1 ≤ r) :
    HasPathDecomp (completeBipartite (2 * r) (2 * r)) (2 * r) := by
  classical
  obtain ⟨C, hC_cyc, hC_ham, hC_disj, hC_union⟩ := hamCycles_completeBipartite_even r hr
  let u0 : Fin (2 * r) ⊕ Fin (2 * r) := Sum.inl ⟨0, by omega⟩
  let z : Fin (2 * r) ⊕ Fin (2 * r) := Sum.inl ⟨2 * r - 1, by omega⟩
  have huz : u0 ≠ z := by intro h; simp only [u0, z, Sum.inl.injEq, Fin.mk.injEq] at h; omega
  have hsplit : ∀ j : Fin r, ∃ (P₁ P₂ : PathPiece (completeBipartite (2 * r) (2 * r))),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = (C j).toSubgraph.edgeSet := by
    intro j
    obtain ⟨P₁, P₂, _, _, _, _, hd, hu, _⟩ := split_cycle_at_two (C j) (hC_cyc j) (hC_ham j u0) huz
    exact ⟨P₁, P₂, hd, hu⟩
  choose P₁ P₂ hdisj12 hunion12 using hsplit
  let f : Fin r ⊕ Fin r → (completeBipartite (2 * r) (2 * r)).Subgraph :=
    Sum.elim (fun j => (P₁ j).walk.toSubgraph) (fun j => (P₂ j).walk.toSubgraph)
  let D := Finset.univ.image f
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨s, _, rfl⟩
    cases s with
    | inl j => exact ⟨_, _, (P₁ j).walk, (P₁ j).isPath, rfl⟩
    | inr j => exact ⟨_, _, (P₂ j).walk, (P₂ j).isPath, rfl⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hH₁ hH₂
    rcases hH₁ with ⟨s₁, rfl⟩
    rcases hH₂ with ⟨s₂, rfl⟩
    have hsne : s₁ ≠ s₂ := fun h => hne (by subst h; rfl)
    have hsub : ∀ s : Fin r ⊕ Fin r, (f s).edgeSet ⊆ (C (Sum.elim id id s)).toSubgraph.edgeSet := by
      intro s; cases s with
      | inl j => dsimp only [f, Sum.elim_inl, id_eq]; rw [← hunion12 j]; exact Set.subset_union_left
      | inr j => dsimp only [f, Sum.elim_inr, id_eq]; rw [← hunion12 j]; exact Set.subset_union_right
    by_cases hsame : Sum.elim id id s₁ = Sum.elim id id s₂
    · cases s₁ with
      | inl j₁ =>
        cases s₂ with
        | inl j₂ => exact absurd (by simpa using hsame) (fun h => hsne (by rw [h]))
        | inr j₂ =>
          have hj : j₁ = j₂ := by simpa using hsame
          subst hj; exact hdisj12 j₁
      | inr j₁ =>
        cases s₂ with
        | inl j₂ =>
          have hj : j₁ = j₂ := by simpa using hsame
          subst hj; exact (hdisj12 j₁).symm
        | inr j₂ => exact absurd (by simpa using hsame) (fun h => hsne (by rw [h]))
    · exact (hC_disj _ _ hsame).mono (hsub s₁) (hsub s₂)
  · rw [← hC_union]
    ext e
    simp only [D, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, he⟩
      cases s with
      | inl j => exact ⟨j, by rw [← hunion12 j]; exact Or.inl he⟩
      | inr j => exact ⟨j, by rw [← hunion12 j]; exact Or.inr he⟩
    · rintro ⟨j, he⟩
      rw [← hunion12 j] at he
      rcases he with h1 | h2
      · exact ⟨f (Sum.inl j), ⟨Sum.inl j, rfl⟩, h1⟩
      · exact ⟨f (Sum.inr j), ⟨Sum.inr j, rfl⟩, h2⟩
  · calc D.card ≤ (Finset.univ : Finset (Fin r ⊕ Fin r)).card := Finset.card_image_le
      _ = 2 * r := by simp; omega

/-- `K_{2r, 2r+1}` (`1 ≤ r`) decomposes into `2 * r ≤ 2 * r + 1` simple paths:
embed the `r` Hamilton cycles `C_0, ..., C_{r-1}` of `K_{2r, 2r}`, split `C_j` at
`{inl (2j), inl (2j+1)}` into `X_j, Y_j`, and extend `X_j` and `Y_j` to the fresh vertex
`inr (2r)`! -/
lemma decomp_completeBipartite_even_succ (r : ℕ) (hr : 1 ≤ r) :
    HasPathDecomp (completeBipartite (2 * r) (2 * r + 1)) (2 * r) := by
  classical
  obtain ⟨C, hC_cyc, hC_ham, hC_disj, hC_union⟩ := hamCycles_completeBipartite_even r hr
  let emb : completeBipartite (2 * r) (2 * r) →g completeBipartite (2 * r) (2 * r + 1) :=
    { toFun := Sum.map id Fin.castSucc
      map_rel' := by intro x y h; cases x <;> cases y <;> exact h }
  have hemb_inj : Function.Injective emb := Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective _⟩
  let w_last : Fin (2 * r) ⊕ Fin (2 * r + 1) := Sum.inr (Fin.last (2 * r))
  have hw_not_range : ∀ x, emb x ≠ w_last := by
    intro x h
    cases x with
    | inl _ => simp [emb, w_last] at h
    | inr v =>
      change Sum.inr (Fin.castSucc v) = Sum.inr (Fin.last (2 * r)) at h
      exact Fin.castSucc_ne_last v (Sum.inr.inj h)
  -- For each `j : Fin r`, split `C j` at `a_j = inl (2j)` and `b_j = inl (2j+1)`, map into `K_{2r, 2r+1}`,
  -- and extend each piece by one edge to `w_last`!
  have hbuild : ∀ j : Fin r,
      ∃ (Q₁ Q₂ : (completeBipartite (2 * r) (2 * r + 1)).Subgraph),
        Erdos583.IsPathSubgraph Q₁ ∧ Erdos583.IsPathSubgraph Q₂ ∧
        Disjoint Q₁.edgeSet Q₂.edgeSet ∧
        Q₁.edgeSet ∪ Q₂.edgeSet =
          insert s(Sum.inl ⟨2 * j.val, by omega⟩, w_last)
            (insert s(Sum.inl ⟨2 * j.val + 1, by omega⟩, w_last)
              (Sym2.map emb '' (C j).toSubgraph.edgeSet)) := by
    intro j
    let a : Fin (2 * r) ⊕ Fin (2 * r) := Sum.inl ⟨2 * j.val, by omega⟩
    let b : Fin (2 * r) ⊕ Fin (2 * r) := Sum.inl ⟨2 * j.val + 1, by omega⟩
    have hab : b ≠ a := by intro h; simp only [a, b, Sum.inl.injEq, Fin.mk.injEq] at h; omega
    let Cj := (C j).rotate a (hC_ham j a)
    have hCj_cyc : Cj.IsCycle := (hC_cyc j).rotate (hC_ham j a)
    have hCj_edge : Cj.toSubgraph.edgeSet = (C j).toSubgraph.edgeSet := by
      rw [Walk.toSubgraph_rotate (C j) (hC_ham j a)]
    have hb_in : b ∈ Cj.support := (Walk.mem_support_rotate_iff (C j) a (hC_ham j a)).mpr (hC_ham j b)
    obtain ⟨P₁, P₂, h1f, h1s, h2f, h2s, hdisj12, hunion12, _⟩ :=
      split_cycle_at_two Cj hCj_cyc hb_in hab
    -- Map `P₁` and `P₂` via `emb`, copy endpoints to `emb a` and `emb b`
    let p₁ := (P₁.walk.copy h1f h1s).map emb
    let p₂ := (P₂.walk.copy h2f h2s).map emb
    have hp₁ : p₁.IsPath := (walk_isPath_copy P₁.isPath h1f h1s).map hemb_inj
    have hp₂ : p₂.IsPath := (walk_isPath_copy P₂.isPath h2f h2s).map hemb_inj
    have hw1 : w_last ∉ p₁.support := by
      rw [Walk.support_map, List.mem_map]; rintro ⟨x, _, hx⟩; exact hw_not_range x hx
    have hw2 : w_last ∉ p₂.support := by
      rw [Walk.support_map, List.mem_map]; rintro ⟨x, _, hx⟩; exact hw_not_range x hx
    have hext1 := extend_path_by_fresh_vertex p₁ hp₁ (completeBipartite_adj_lr _ _) hw1
    have hext2 := extend_path_by_fresh_vertex p₂ hp₂ (completeBipartite_adj_lr _ _) hw2
    have hp1_e : p₁.toSubgraph.edgeSet = Sym2.map emb '' P₁.walk.toSubgraph.edgeSet := by
      change ((P₁.walk.copy h1f h1s).map emb).toSubgraph.edgeSet = _
      rw [Walk.toSubgraph_map, Subgraph.edgeSet_map, walk_toSubgraph_copy]
    have hp2_e : p₂.toSubgraph.edgeSet = Sym2.map emb '' P₂.walk.toSubgraph.edgeSet := by
      change ((P₂.walk.copy h2f h2s).map emb).toSubgraph.edgeSet = _
      rw [Walk.toSubgraph_map, Subgraph.edgeSet_map, walk_toSubgraph_copy]
    have hdisj_p : Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet := by
      rw [hp1_e, hp2_e]
      exact Set.disjoint_image_of_injective (sym2_map_injective hemb_inj) hdisj12
    have hnot_img : ∀ (u : Fin (2 * r)) (S : Set (Sym2 _)),
        s(Sum.inl u, w_last) ∉ Sym2.map emb '' S := by
      intro u S hm
      rcases hm with ⟨e₀, _, heq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hw_not_range y h
      · exact hw_not_range x h
    have hne_w : s(emb b, w_last) ≠ s(emb a, w_last) := by
      intro h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab (hemb_inj h1)
      · exact hw_not_range b h1
    refine ⟨(p₁.concat (completeBipartite_adj_lr _ _)).toSubgraph,
            (p₂.concat (completeBipartite_adj_lr _ _)).toSubgraph,
            ⟨_, _, _, hext1.1, rfl⟩, ⟨_, _, _, hext2.1, rfl⟩, ?_, ?_⟩
    · rw [hext1.2.2, hext2.2.2, Set.disjoint_insert_left, Set.disjoint_insert_right]
      refine ⟨?_, ?_, hdisj_p⟩
      · rw [Set.mem_insert_iff]; push Not
        exact ⟨hne_w, by rw [hp2_e]; exact hnot_img _ _⟩
      · rw [hp1_e]; exact hnot_img _ _
    · rw [hext1.2.2, hext2.2.2, hp1_e, hp2_e]
      have hun : Sym2.map emb '' P₁.walk.toSubgraph.edgeSet ∪
          Sym2.map emb '' P₂.walk.toSubgraph.edgeSet =
          Sym2.map emb '' (C j).toSubgraph.edgeSet := by
        rw [← Set.image_union, hunion12, hCj_edge]
      have ea : emb a = Sum.inl ⟨2 * j.val, by omega⟩ := rfl
      have eb : emb b = Sum.inl ⟨2 * j.val + 1, by omega⟩ := rfl
      rw [ea, eb]
      rw [Set.insert_union, Set.union_insert, ← Set.insert_comm, hun]
  choose Q₁ Q₂ hQ1P hQ2P hQdisj hQunion using hbuild
  let f : Fin r ⊕ Fin r → (completeBipartite (2 * r) (2 * r + 1)).Subgraph :=
    Sum.elim Q₁ Q₂
  let D := Finset.univ.image f
  have hnot_img2 : ∀ (u : Fin (2 * r)) (j : Fin r),
      s(Sum.inl u, w_last) ∉ Sym2.map emb '' (C j).toSubgraph.edgeSet := by
    intro u j hm
    rcases hm with ⟨e₀, _, heq⟩
    induction e₀ using Sym2.ind with | _ x y =>
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hw_not_range y h
    · exact hw_not_range x h
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨s, _, rfl⟩
    cases s with
    | inl j => exact hQ1P j
    | inr j => exact hQ2P j
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hH₁ hH₂
    rcases hH₁ with ⟨s₁, rfl⟩
    rcases hH₂ with ⟨s₂, rfl⟩
    have hsne : s₁ ≠ s₂ := fun h => hne (by subst h; rfl)
    change Disjoint (f s₁).edgeSet (f s₂).edgeSet
    by_cases hsame : Sum.elim id id s₁ = Sum.elim id id s₂
    · cases s₁ with
      | inl j₁ =>
        cases s₂ with
        | inl j₂ => exact absurd (by simpa using hsame) (fun h => hsne (by rw [h]))
        | inr j₂ =>
          have hj : j₁ = j₂ := by simpa using hsame
          subst hj; exact hQdisj j₁
      | inr j₁ =>
        cases s₂ with
        | inl j₂ =>
          have hj : j₁ = j₂ := by simpa using hsame
          subst hj; exact (hQdisj j₁).symm
        | inr j₂ => exact absurd (by simpa using hsame) (fun h => hsne (by rw [h]))
    · let j₁ := Sum.elim id id s₁
      let j₂ := Sum.elim id id s₂
      have hsub1 : (f s₁).edgeSet ⊆ (Q₁ j₁).edgeSet ∪ (Q₂ j₁).edgeSet := by
        cases s₁ <;> [exact Set.subset_union_left; exact Set.subset_union_right]
      have hsub2 : (f s₂).edgeSet ⊆ (Q₁ j₂).edgeSet ∪ (Q₂ j₂).edgeSet := by
        cases s₂ <;> [exact Set.subset_union_left; exact Set.subset_union_right]
      refine Disjoint.mono hsub1 hsub2 ?_
      rw [hQunion j₁, hQunion j₂, Set.disjoint_left]
      intro e he1 he2
      have hjne : j₁ ≠ j₂ := hsame
      simp only [Set.mem_insert_iff] at he1 he2
      rcases he1 with rfl | rfl | h1 <;> rcases he2 with h2 | h2 | h2
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          Sum.inl.injEq, Fin.mk.injEq, reduceCtorEq, and_false, or_false] at h2
        exact hjne (Fin.ext (by omega))
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          Sum.inl.injEq, Fin.mk.injEq, reduceCtorEq, and_false, or_false] at h2
        omega
      · exact hnot_img2 _ j₂ h2
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          Sum.inl.injEq, Fin.mk.injEq, reduceCtorEq, and_false, or_false] at h2
        omega
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          Sum.inl.injEq, Fin.mk.injEq, reduceCtorEq, and_false, or_false] at h2
        exact hjne (Fin.ext (by omega))
      · exact hnot_img2 _ j₂ h2
      · exact hnot_img2 _ j₁ (h2 ▸ h1)
      · exact hnot_img2 _ j₁ (h2 ▸ h1)
      · exact Set.disjoint_left.mp
          (Set.disjoint_image_of_injective (sym2_map_injective hemb_inj) (hC_disj j₁ j₂ hjne)) h1 h2
  · ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [D, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, he⟩
      have hsub : (f s).edgeSet ⊆ (Q₁ (Sum.elim id id s)).edgeSet ∪ (Q₂ (Sum.elim id id s)).edgeSet := by
        cases s <;> [exact Set.subset_union_left; exact Set.subset_union_right]
      have hm := hsub he
      rw [hQunion] at hm
      simp only [Set.mem_insert_iff] at hm
      have hadj_of_eq : ∀ {u : Fin (2 * r)}, s(x, y) = s(Sum.inl u, w_last) →
          (completeBipartite (2 * r) (2 * r + 1)).Adj x y := by
        intro u h
        change s(x, y) ∈ (completeBipartite (2 * r) (2 * r + 1)).edgeSet
        rw [h]; exact completeBipartite_adj_lr u (Fin.last (2 * r))
      rcases hm with h1 | h1 | ⟨e₀, he₀, heq⟩
      · exact hadj_of_eq h1
      · exact hadj_of_eq h1
      · induction e₀ using Sym2.ind with | _ a b =>
        have hadj : (completeBipartite (2 * r) (2 * r)).Adj a b :=
          Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp he₀)
        have hmap := emb.map_rel hadj
        have : s(emb a, emb b) = s(x, y) := heq
        change s(x, y) ∈ (completeBipartite (2 * r) (2 * r + 1)).edgeSet
        rw [← this]; exact hmap
    · intro hxy
      have hcov : ∀ (u : Fin (2 * r)) (v : Fin (2 * r + 1)),
          ∃ s : Fin r ⊕ Fin r, s(Sum.inl u, Sum.inr v) ∈ (f s).edgeSet := by
        intro u v
        by_cases hlast : v = Fin.last (2 * r)
        · subst hlast
          let j : Fin r := ⟨u.val / 2, by omega⟩
          have hm : s(Sum.inl u, w_last) ∈ (Q₁ j).edgeSet ∪ (Q₂ j).edgeSet := by
            rw [hQunion j]
            by_cases hpar : u.val % 2 = 0
            · left; congr 1; congr 1; exact Fin.ext (by dsimp [j]; omega)
            · right; left; congr 1; congr 1; exact Fin.ext (by dsimp [j]; omega)
          rcases hm with h1 | h2
          · exact ⟨Sum.inl j, h1⟩
          · exact ⟨Sum.inr j, h2⟩
        · have hv_lt : v.val < 2 * r := by
            have := v.isLt
            have hne : v.val ≠ 2 * r := fun h => hlast (Fin.ext h)
            omega
          let v' : Fin (2 * r) := ⟨v.val, hv_lt⟩
          have he0 : s(Sum.inl u, Sum.inr v') ∈ (completeBipartite (2 * r) (2 * r)).edgeSet := trivial
          rw [← hC_union, Set.mem_iUnion] at he0
          rcases he0 with ⟨j, hj⟩
          have hm : s(Sum.inl u, Sum.inr v) ∈ (Q₁ j).edgeSet ∪ (Q₂ j).edgeSet := by
            rw [hQunion j]; right; right
            refine ⟨s(Sum.inl u, Sum.inr v'), hj, ?_⟩
            simp [emb, v']
          rcases hm with h1 | h2
          · exact ⟨Sum.inl j, h1⟩
          · exact ⟨Sum.inr j, h2⟩
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact absurd hxy (by simp [completeBipartite])
        | inr v => obtain ⟨s, hs⟩ := hcov u v; exact ⟨f s, ⟨s, rfl⟩, hs⟩
      | inr v =>
        cases y with
        | inl u => obtain ⟨s, hs⟩ := hcov u v; rw [Sym2.eq_swap]; exact ⟨f s, ⟨s, rfl⟩, hs⟩
        | inr _ => exact absurd hxy (by simp [completeBipartite])
  · calc D.card ≤ (Finset.univ : Finset (Fin r ⊕ Fin r)).card := Finset.card_image_le
      _ = 2 * r := by simp; omega

/-- Walecki zigzag walk in `K_{2r+1, 2r+1}` of length `2 * d + 1` from `inl (j % m)` to
`inr ((j + d) % m)` (`m = 2*r + 1`), visiting
`inl(j) - inr(j) - inl(j-1) - inr(j+1) - ... - inl(j-d) - inr(j+d)` (mod `m`). -/
def waleckiWalk (r : ℕ) (j : ℕ) :
    ∀ (d : ℕ) (_hd : d ≤ r),
      (completeBipartite (2 * r + 1) (2 * r + 1)).Walk
        (Sum.inl ⟨j % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)
        (Sum.inr ⟨(j + d) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)
  | 0, _ =>
    (Walk.cons (completeBipartite_adj_lr _ ⟨j % (2 * r + 1), Nat.mod_lt _ (by omega)⟩) Walk.nil).copy
      rfl rfl
  | d + 1, hd =>
    ((waleckiWalk r j d (by omega)).concat
      (completeBipartite_adj_rl _ ⟨(j + (2 * r + 1 - (d + 1))) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)).concat
      (completeBipartite_adj_lr _ ⟨(j + (d + 1)) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)

lemma mem_support_waleckiWalk_iff (r j : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ r) (x : Fin (2 * r + 1) ⊕ Fin (2 * r + 1)),
      x ∈ (waleckiWalk r j d hd).support ↔
        (∃ t : ℕ, t ≤ d ∧ x = Sum.inl ⟨(j + (2 * r + 1 - t)) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩) ∨
        (∃ t : ℕ, t ≤ d ∧ x = Sum.inr ⟨(j + t) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)
  | 0, hd, x => by
    dsimp only [waleckiWalk]
    rw [Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton]
    simp only [Nat.le_zero, exists_eq_left, Nat.sub_zero, Nat.add_mod_right, add_zero]
  | d + 1, hd, x => by
    dsimp only [waleckiWalk]
    rw [Walk.support_concat, Walk.support_concat,
      List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton,
      mem_support_waleckiWalk_iff r j d (by omega) x]
    constructor
    · rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl) | rfl)
      · exact Or.inl ⟨t, by omega, rfl⟩
      · exact Or.inr ⟨t, by omega, rfl⟩
      · exact Or.inl ⟨d + 1, le_rfl, rfl⟩
      · exact Or.inr ⟨d + 1, le_rfl, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · by_cases hlast : t = d + 1
        · subst hlast; left; right; rfl
        · left; left; left; exact ⟨t, by omega, rfl⟩
      · by_cases hlast : t = d + 1
        · subst hlast; right; rfl
        · left; left; right; exact ⟨t, by omega, rfl⟩

lemma waleckiWalk_isPath (r j : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ r), (waleckiWalk r j d hd).IsPath
  | 0, _ => by
    dsimp only [waleckiWalk]
    exact walk_isPath_copy (Walk.IsPath.cons Walk.IsPath.nil (by simp)) _ _
  | d + 1, hd => by
    have ih := waleckiWalk_isPath r j d (by omega)
    dsimp only [waleckiWalk]
    have hnot_l : Sum.inl ⟨(j + (2 * r + 1 - (d + 1))) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ ∉
        (waleckiWalk r j d (by omega)).support := by
      rw [mem_support_waleckiWalk_iff]
      rintro (⟨t, ht, heq⟩ | ⟨t, _, heq⟩)
      · simp only [Sum.inl.injEq, Fin.mk.injEq] at heq
        have := mod_sub_left_cancel (m := 2 * r + 1) (s := j) (by omega) (by omega) heq
        omega
      · simp at heq
    have hp1 := isPath_concat_of_notMem ih (completeBipartite_adj_rl _ _) hnot_l
    have hnot_r : Sum.inr ⟨(j + (d + 1)) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ ∉
        ((waleckiWalk r j d (by omega)).concat
          (completeBipartite_adj_rl _ ⟨(j + (2 * r + 1 - (d + 1))) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)).support := by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton,
        mem_support_waleckiWalk_iff]
      rintro ((⟨t, _, heq⟩ | ⟨t, ht, heq⟩) | heq)
      · simp at heq
      · simp only [Sum.inr.injEq, Fin.mk.injEq] at heq
        have := mod_add_left_cancel (m := 2 * r + 1) (s := j) (by omega) (by omega) heq
        omega
      · simp at heq
    exact isPath_concat_of_notMem hp1 (completeBipartite_adj_lr _ _) hnot_r

lemma mem_edges_waleckiWalk_iff (r j : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ r) (e : Sym2 (Fin (2 * r + 1) ⊕ Fin (2 * r + 1))),
      e ∈ (waleckiWalk r j d hd).edges ↔
        (∃ t : ℕ, t ≤ d ∧
          e = s(Sum.inl ⟨(j + (2 * r + 1 - t)) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩,
                Sum.inr ⟨(j + t) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)) ∨
        (∃ t : ℕ, t < d ∧
          e = s(Sum.inl ⟨(j + (2 * r + 1 - (t + 1))) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩,
                Sum.inr ⟨(j + t) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩))
  | 0, hd, e => by
    dsimp only [waleckiWalk]
    rw [Walk.edges_copy, Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
    simp only [Nat.le_zero, exists_eq_left, Nat.sub_zero, Nat.add_mod_right, add_zero,
      Nat.not_lt_zero, false_and, exists_false, or_false]
  | d + 1, hd, e => by
    dsimp only [waleckiWalk]
    rw [Walk.edges_concat, Walk.edges_concat, List.concat_eq_append, List.concat_eq_append,
      List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton,
      mem_edges_waleckiWalk_iff r j d (by omega) e]
    constructor
    · rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl) | rfl)
      · exact Or.inl ⟨t, by omega, rfl⟩
      · exact Or.inr ⟨t, by omega, rfl⟩
      · exact Or.inr ⟨d, by omega, Sym2.eq_swap⟩
      · exact Or.inl ⟨d + 1, le_rfl, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · by_cases hlast : t = d + 1
        · subst hlast; right; rfl
        · left; left; left; exact ⟨t, by omega, rfl⟩
      · by_cases hlast : t = d
        · subst hlast; left; right; exact Sym2.eq_swap
        · left; left; right; exact ⟨t, by omega, rfl⟩

/-- `K_{2r+1, 2r+1}` decomposes into `2 * r + 1` Walecki zigzag simple paths! -/
lemma decomp_completeBipartite_odd_eq (r : ℕ) :
    HasPathDecomp (completeBipartite (2 * r + 1) (2 * r + 1)) (2 * r + 1) := by
  classical
  let m := 2 * r + 1
  have hm : 0 < m := by omega
  let P : Fin m → (completeBipartite m m).Subgraph := fun j =>
    (waleckiWalk r j.val r le_rfl).toSubgraph
  let D := Finset.univ.image P
  have hdiff_even : ∀ (j t : ℕ), t ≤ r →
      (((j + t) % m + m - (j + (m - t)) % m) % m) = 2 * t := by
    intro j t ht
    have hsub : ((j + (m - t)) % m + 2 * t) % m = (j + t) % m := by
      rw [Nat.mod_add_mod]
      have heq : j + (m - t) + 2 * t = j + t + m := by omega
      rw [heq, Nat.add_mod_right]
    have hlt1 : (j + (m - t)) % m < m := Nat.mod_lt _ hm
    have hlt2 : (j + t) % m < m := Nat.mod_lt _ hm
    have h2t : 2 * t < m := by omega
    have hlhs : ((j + (m - t)) % m + ((j + t) % m + m - (j + (m - t)) % m) % m) % m = (j + t) % m := by
      rw [Nat.add_mod_mod]
      have : (j + (m - t)) % m + ((j + t) % m + m - (j + (m - t)) % m) = (j + t) % m + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    exact mod_add_left_cancel (m := m) (s := (j + (m - t)) % m) (Nat.mod_lt _ hm) h2t
      (hlhs.trans hsub.symm)
  have hdiff_odd : ∀ (j t : ℕ), t < r →
      (((j + t) % m + m - (j + (m - (t + 1))) % m) % m) = 2 * t + 1 := by
    intro j t ht
    have hsub : ((j + (m - (t + 1))) % m + (2 * t + 1)) % m = (j + t) % m := by
      rw [Nat.mod_add_mod]
      have heq : j + (m - (t + 1)) + (2 * t + 1) = j + t + m := by omega
      rw [heq, Nat.add_mod_right]
    have hlt1 : (j + (m - (t + 1))) % m < m := Nat.mod_lt _ hm
    have hlt2 : (j + t) % m < m := Nat.mod_lt _ hm
    have h2t : 2 * t + 1 < m := by omega
    have hlhs : ((j + (m - (t + 1))) % m + ((j + t) % m + m - (j + (m - (t + 1))) % m) % m) % m = (j + t) % m := by
      rw [Nat.add_mod_mod]
      have : (j + (m - (t + 1))) % m + ((j + t) % m + m - (j + (m - (t + 1))) % m) = (j + t) % m + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    exact mod_add_left_cancel (m := m) (s := (j + (m - (t + 1))) % m) (Nat.mod_lt _ hm) h2t
      (hlhs.trans hsub.symm)
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨j, _, rfl⟩
    exact ⟨_, _, waleckiWalk r j.val r le_rfl, waleckiWalk_isPath r j.val r le_rfl, rfl⟩
  · -- Pairwise edge-disjointness
    intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hH₁ hH₂
    rcases hH₁ with ⟨j₁, rfl⟩
    rcases hH₂ with ⟨j₂, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    change Disjoint (P j₁).edgeSet (P j₂).edgeSet
    rw [Set.disjoint_left]
    intro e he1 he2
    dsimp only [P] at he1 he2
    rw [Walk.mem_edges_toSubgraph, mem_edges_waleckiWalk_iff] at he1 he2
    rcases he1 with ⟨t₁, ht₁, h1⟩ | ⟨t₁, ht₁, h1⟩ <;> rcases he2 with ⟨t₂, ht₂, h2⟩ | ⟨t₂, ht₂, h2⟩
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq] at h2
      rcases h2 with ⟨hl, hr⟩
      have hd1 := hdiff_even j₁.val t₁ ht₁
      have hd2 := hdiff_even j₂.val t₂ ht₂
      dsimp only [m] at hd1 hd2
      rw [hl, hr] at hd1
      have ht : t₁ = t₂ := by omega
      subst ht
      have hr' : (t₁ + j₁.val) % m = (t₁ + j₂.val) % m := by
        dsimp only [m]; rw [Nat.add_comm t₁, Nat.add_comm t₁]; exact hr
      have hj : j₁.val = j₂.val :=
        mod_add_left_cancel (m := m) (s := t₁) j₁.isLt j₂.isLt hr'
      exact hjne (Fin.ext hj)
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq] at h2
      rcases h2 with ⟨hl, hr⟩
      have hd1 := hdiff_even j₁.val t₁ ht₁
      have hd2 := hdiff_odd j₂.val t₂ ht₂
      dsimp only [m] at hd1 hd2
      rw [hl, hr] at hd1
      omega
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq] at h2
      rcases h2 with ⟨hl, hr⟩
      have hd1 := hdiff_odd j₁.val t₁ ht₁
      have hd2 := hdiff_even j₂.val t₂ ht₂
      dsimp only [m] at hd1 hd2
      rw [hl, hr] at hd1
      omega
    · rw [h1] at h2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Fin.mk.injEq] at h2
      rcases h2 with ⟨hl, hr⟩
      have hd1 := hdiff_odd j₁.val t₁ ht₁
      have hd2 := hdiff_odd j₂.val t₂ ht₂
      dsimp only [m] at hd1 hd2
      rw [hl, hr] at hd1
      have ht : t₁ = t₂ := by omega
      subst ht
      have hr' : (t₁ + j₁.val) % m = (t₁ + j₂.val) % m := by
        dsimp only [m]; rw [Nat.add_comm t₁, Nat.add_comm t₁]; exact hr
      have hj : j₁.val = j₂.val :=
        mod_add_left_cancel (m := m) (s := t₁) j₁.isLt j₂.isLt hr'
      exact hjne (Fin.ext hj)
  · -- Edge union = `E(K_{m, m})`
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [D, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, he⟩
      exact Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp he)
    · intro hxy
      have hcov : ∀ (u v : Fin m), ∃ j : Fin m, s(Sum.inl u, Sum.inr v) ∈ (P j).edgeSet := by
        intro u v
        let δ := (v.val + m - u.val) % m
        have hδ : δ < m := Nat.mod_lt _ hm
        have hsum_v : (u.val + δ) % m = v.val := by
          dsimp [δ]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u.val + (v.val + m - u.val) = v.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
        by_cases hpar : δ % 2 = 0
        · let t := δ / 2
          let j : Fin m := ⟨(u.val + t) % m, Nat.mod_lt _ hm⟩
          refine ⟨j, ?_⟩
          dsimp only [P]
          rw [Walk.mem_edges_toSubgraph, mem_edges_waleckiWalk_iff]
          left
          refine ⟨t, by omega, ?_⟩
          congr 1
          · congr 1; ext; dsimp only [j, t]
            rw [Nat.mod_add_mod]
            have : u.val + δ / 2 + (2 * r + 1 - δ / 2) = u.val + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
          · congr 1; ext; dsimp only [j, t]
            rw [Nat.mod_add_mod]
            have : u.val + δ / 2 + δ / 2 = u.val + δ := by omega
            rw [this, hsum_v]
        · let t := δ / 2
          let j : Fin m := ⟨(u.val + t + 1) % m, Nat.mod_lt _ hm⟩
          refine ⟨j, ?_⟩
          dsimp only [P]
          rw [Walk.mem_edges_toSubgraph, mem_edges_waleckiWalk_iff]
          right
          refine ⟨t, by omega, ?_⟩
          congr 1
          · congr 1; ext; dsimp only [j, t]
            rw [Nat.mod_add_mod]
            have : u.val + δ / 2 + 1 + (2 * r + 1 - (δ / 2 + 1)) = u.val + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
          · congr 1; ext; dsimp only [j, t]
            rw [Nat.mod_add_mod]
            have : u.val + δ / 2 + 1 + δ / 2 = u.val + δ := by omega
            rw [this, hsum_v]
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact absurd hxy (by simp [completeBipartite])
        | inr v => obtain ⟨j, hj⟩ := hcov u v; exact ⟨P j, ⟨j, rfl⟩, hj⟩
      | inr v =>
        cases y with
        | inl u => obtain ⟨j, hj⟩ := hcov u v; rw [Sym2.eq_swap]; exact ⟨P j, ⟨j, rfl⟩, hj⟩
        | inr _ => exact absurd hxy (by simp [completeBipartite])
  · calc D.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = 2 * r + 1 := by simp [m]

/-- **Main Theorem (Complete Bipartite Graphs)**: Every complete bipartite graph `K_{a, b}`
(`a, b : ℕ`) admits a simple path decomposition of size `≤ ⌈(a + b) / 2⌉ = (a + b + 1) / 2`. -/
theorem erdos_583_completeBipartite (a b : ℕ) :
    HasPathDecomp (completeBipartite a b) ((a + b + 1) / 2) := by
  classical
  -- Reduce to `a ≤ b` by symmetry
  suffices hle : ∀ a b : ℕ, a ≤ b → HasPathDecomp (completeBipartite a b) ((a + b + 1) / 2) by
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · have h := hasPathDecomp_completeBipartite_symm (hle b a hba)
      rwa [Nat.add_comm b a] at h
  intro a b hab
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨∅, by simp, ⟨by simp [Set.PairwiseDisjoint, Set.Pairwise], ?_⟩, by simp⟩
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_iUnion, Finset.notMem_empty, SimpleGraph.mem_edgeSet]
    simp only [IsEmpty.exists_iff]
    cases x with
    | inl u => exact Fin.elim0 u
    | inr _ =>
      cases y with
      | inl u => exact Fin.elim0 u
      | inr _ => simp [completeBipartite]
  have ha1 : 1 ≤ a := by omega
  rcases Nat.even_or_odd b with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- `b = 2 * r` (even)
    have hb2 : b = 2 * r := by omega
    subst hb2
    by_cases hlt : a < 2 * r
    · obtain ⟨D, hP, hDec, hCard⟩ := decomp_completeBipartite_even_gt a r ha1 hlt
      exact ⟨D, hP, hDec, le_trans hCard (by omega)⟩
    · have heq : a = 2 * r := by omega
      subst heq
      obtain ⟨D, hP, hDec, hCard⟩ := decomp_completeBipartite_even_eq r (by omega)
      exact ⟨D, hP, hDec, le_trans hCard (by omega)⟩
  · -- `b = 2 * r + 1` (odd)
    subst hr
    by_cases hlt : a < 2 * r
    · -- `1 ≤ a < 2 * r`: embed `K_{a, 2r}` (`r` paths) + star at `inr (2r)` (`(a + 1)/2` paths)
      obtain ⟨D₁, hP₁, hDec₁, hCard₁⟩ := decomp_completeBipartite_even_gt a r ha1 hlt
      let emb : completeBipartite a (2 * r) →g completeBipartite a (2 * r + 1) :=
        { toFun := Sum.map id Fin.castSucc
          map_rel' := by intro x y h; cases x <;> cases y <;> exact h }
      have hemb_inj : Function.Injective emb :=
        Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective _⟩
      let D₁' : Finset (completeBipartite a (2 * r + 1)).Subgraph := D₁.image (Subgraph.map emb)
      obtain ⟨L₂, hpd₂, hu₂, hlen₂⟩ := star_paths_right a (2 * r + 1) (Fin.last (2 * r))
      let D₂ : Finset (completeBipartite a (2 * r + 1)).Subgraph :=
        (L₂.map (fun P => P.walk.toSubgraph)).toFinset
      have hdisj_12 : Disjoint (⋃ H ∈ D₁', H.edgeSet) (⋃ H ∈ D₂, H.edgeSet) := by
        rw [biUnion_edgeSet_image_map, hDec₁.2]
        have huD₂ : (⋃ H ∈ D₂, H.edgeSet) = edgeUnion L₂ := by
          ext e; simp only [D₂, edgeUnion, Set.mem_iUnion, List.mem_toFinset, List.mem_map, exists_prop]
          exact ⟨fun ⟨_, ⟨P, hP, rfl⟩, he⟩ => ⟨P, hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P.walk.toSubgraph, ⟨P, hP, rfl⟩, he⟩⟩
        rw [huD₂, hu₂, Set.disjoint_left]
        rintro e ⟨e₀, _, rfl⟩ ⟨i, heq⟩
        induction e₀ using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · cases y with
          | inl _ => simp [emb] at h
          | inr v =>
            change Sum.inr (Fin.castSucc v) = Sum.inr (Fin.last (2 * r)) at h
            exact Fin.castSucc_ne_last v (Sum.inr.inj h)
        · cases x with
          | inl _ => simp [emb] at h
          | inr v =>
            change Sum.inr (Fin.castSucc v) = Sum.inr (Fin.last (2 * r)) at h
            exact Fin.castSucc_ne_last v (Sum.inr.inj h)
      have hD₂_disj : (D₂ : Set (completeBipartite a (2 * r + 1)).Subgraph).PairwiseDisjoint Subgraph.edgeSet := by
        intro H₁ hH₁ H₂ hH₂ hne
        simp only [D₂, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH₁ hH₂
        rcases hH₁ with ⟨P₁, hP₁, rfl⟩
        rcases hH₂ with ⟨P₂, hP₂, rfl⟩
        have hPne : P₁ ≠ P₂ := fun h => hne (by subst h; rfl)
        rcases List.mem_iff_getElem.mp hP₁ with ⟨i, hi, rfl⟩
        rcases List.mem_iff_getElem.mp hP₂ with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => hPne (by subst h; rfl)
        rcases lt_or_gt_of_ne hij with hlt' | hgt'
        · exact List.pairwise_iff_getElem.mp hpd₂ i j hi hj hlt'
        · exact (List.pairwise_iff_getElem.mp hpd₂ j i hj hi hgt').symm
      have hD₁'_disj : (D₁' : Set (completeBipartite a (2 * r + 1)).Subgraph).PairwiseDisjoint Subgraph.edgeSet := by
        intro H₁ hH₁ H₂ hH₂ hne
        simp only [D₁', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hH₁ hH₂
        rcases hH₁ with ⟨K₁, hK₁, rfl⟩
        rcases hH₂ with ⟨K₂, hK₂, rfl⟩
        have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
        change Disjoint (Subgraph.map emb K₁).edgeSet (Subgraph.map emb K₂).edgeSet
        rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
        exact Set.disjoint_image_of_injective (sym2_map_injective hemb_inj) (hDec₁.1 hK₁ hK₂ hKne)
      refine ⟨D₁' ∪ D₂, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro H hH
        rcases Finset.mem_union.mp hH with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨K, hK, rfl⟩
          exact IsPathSubgraph.map_of_injective emb hemb_inj (hP₁ K hK)
        · simp only [D₂, List.mem_toFinset, List.mem_map] at h2
          rcases h2 with ⟨P, _, rfl⟩
          exact ⟨P.fst, P.snd, P.walk, P.isPath, rfl⟩
      · intro H₁ hH₁ H₂ hH₂ hne
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hH₁ hH₂
        rcases hH₁ with h1 | h1 <;> rcases hH₂ with h2 | h2
        · exact hD₁'_disj h1 h2 hne
        · exact hdisj_12.mono (fun e he => Set.mem_iUnion₂.mpr ⟨H₁, h1, he⟩)
                              (fun e he => Set.mem_iUnion₂.mpr ⟨H₂, h2, he⟩)
        · exact hdisj_12.symm.mono (fun e he => Set.mem_iUnion₂.mpr ⟨H₁, h1, he⟩)
                                   (fun e he => Set.mem_iUnion₂.mpr ⟨H₂, h2, he⟩)
        · exact hD₂_disj h1 h2 hne
      · ext e
        induction e using Sym2.ind with | _ x y =>
        have hbi : (⋃ H ∈ D₁' ∪ D₂, H.edgeSet) =
            (Sym2.map emb '' (completeBipartite a (2 * r)).edgeSet) ∪
            {e | ∃ i : Fin a, e = s(Sum.inl i, Sum.inr (Fin.last (2 * r)))} := by
          have huD₂ : (⋃ H ∈ D₂, H.edgeSet) = edgeUnion L₂ := by
            ext z; simp only [D₂, edgeUnion, Set.mem_iUnion, List.mem_toFinset, List.mem_map, exists_prop]
            exact ⟨fun ⟨_, ⟨P, hP, rfl⟩, he⟩ => ⟨P, hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P.walk.toSubgraph, ⟨P, hP, rfl⟩, he⟩⟩
          rw [← hDec₁.2, ← biUnion_edgeSet_image_map, ← hu₂, ← huD₂]
          ext z; simp only [D₁', Set.mem_iUnion, Finset.mem_union, Set.mem_union, exists_prop]
          constructor
          · rintro ⟨H, h1 | h2, hz⟩
            · exact Or.inl ⟨H, h1, hz⟩
            · exact Or.inr ⟨H, h2, hz⟩
          · rintro (⟨H, h1, hz⟩ | ⟨H, h2, hz⟩)
            · exact ⟨H, Or.inl h1, hz⟩
            · exact ⟨H, Or.inr h2, hz⟩
        rw [hbi]
        simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
        constructor
        · rintro (⟨e₀, he₀, heq⟩ | ⟨i, heq⟩)
          · induction e₀ using Sym2.ind with | _ u v =>
            simp only [SimpleGraph.mem_edgeSet] at he₀
            have : s(emb u, emb v) = s(x, y) := heq
            change s(x, y) ∈ (completeBipartite a (2 * r + 1)).edgeSet
            rw [← this]; exact emb.map_rel he₀
          · change s(x, y) ∈ (completeBipartite a (2 * r + 1)).edgeSet
            rw [heq]; exact completeBipartite_adj_lr i (Fin.last (2 * r))
        · intro hxy
          have hcov : ∀ (u : Fin a) (v : Fin (2 * r + 1)),
              (∃ e₀ ∈ (completeBipartite a (2 * r)).edgeSet, Sym2.map emb e₀ = s(Sum.inl u, Sum.inr v)) ∨
              (∃ i : Fin a, s(Sum.inl u, Sum.inr v) = s(Sum.inl i, Sum.inr (Fin.last (2 * r)))) := by
            intro u v
            by_cases hlast : v = Fin.last (2 * r)
            · right; exact ⟨u, by rw [hlast]⟩
            · left
              have hv_lt : v.val < 2 * r := by
                have := v.isLt; have hne : v.val ≠ 2 * r := fun h => hlast (Fin.ext h); omega
              refine ⟨s(Sum.inl u, Sum.inr ⟨v.val, hv_lt⟩), trivial, ?_⟩
              simp [emb]
          cases x with
          | inl u =>
            cases y with
            | inl _ => exact absurd hxy (by simp [completeBipartite])
            | inr v => exact hcov u v
          | inr v =>
            cases y with
            | inl u => rw [Sym2.eq_swap]; exact hcov u v
            | inr _ => exact absurd hxy (by simp [completeBipartite])
      · have h1 : D₁'.card ≤ r := le_trans Finset.card_image_le hCard₁
        have h2 : D₂.card ≤ (a + 1) / 2 := by
          calc D₂.card ≤ (L₂.map (fun P => P.walk.toSubgraph)).length := List.toFinset_card_le _
            _ = L₂.length := List.length_map _
            _ = (a + 1) / 2 := hlen₂
        have h3 : (D₁' ∪ D₂).card ≤ D₁'.card + D₂.card := Finset.card_union_le _ _
        omega
    · by_cases heq2r : a = 2 * r
      · subst heq2r
        obtain ⟨D, hP, hDec, hCard⟩ := decomp_completeBipartite_even_succ r (by omega)
        exact ⟨D, hP, hDec, le_trans hCard (by omega)⟩
      · have heq : a = 2 * r + 1 := by omega
        subst heq
        obtain ⟨D, hP, hDec, hCard⟩ := decomp_completeBipartite_odd_eq r
        exact ⟨D, hP, hDec, le_trans hCard (by omega)⟩

end Erdos583.C3Pyber
