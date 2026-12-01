import C1CycleAnnihilate

/-!
# `Δ ≤ 4` Exact Vertex-Piece Exclusivity & Cycle-Endpoint Lock (`C1Delta4VertexLock`)

Imports `C1CycleAnnihilate` (and transitively `C3MinCycleStruct`, `C6LovaszExtremal`, `C3CycleKill`,
`C6LovaszFull`, `C5BlockReduction`). Zero overlap with `C3Delta4Close`!

Main exported theorems (0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):
1. **Exact Incident-Edge Accounting (`Piece` & `IsPieceDecomp`):**
   - `card_incEdges_cycle_eq_two` (`v ∈ C.walk.support → (incEdges C.walk.toSubgraph v).card = 2`)
   - `card_incEdges_path_endpoint_eq_one` (`v = P.fst ∨ v = P.snd → (incEdges P.walk.toSubgraph v).card = 1`)
   - `card_incEdges_path_internal_eq_two` (`v ∈ P.walk.support → v ≠ P.fst → v ≠ P.snd → (incEdges P.walk.toSubgraph v).card = 2`)
   - `card_incEdges_zero_of_not_mem_piece` (`v ∉ pieceSupport P → (incEdges P.toSubgraph v).card = 0`)
   - `sum_piece_incEdges_eq_degree` (`IsPieceDecomp G D → G.degree v = (D.map (fun P => (incEdges P.toSubgraph v).card)).sum`)
2. **Vertex-Piece Exclusivity on Cycles in `Δ ≤ 4` (`IsMinCycleDecomp G B D`, `∀ v, G.degree v ≤ 4`):**
   - `endpoint_on_cycle_deg_three_unique`: Endpoint `u` of `P ∈ D` on `C ∈ D` has **`G.degree u = 3`**,
     touches **NO third piece** `D[m]` (`m ≠ i, k`), and ALL edges of `G` at `u` lie in `P ∪ C`!
   - `internal_on_cycle_deg_four_unique`: Internal vertex `v` of `P ∈ D` on `C ∈ D` has **`G.degree v = 4`**,
     touches **NO third piece** `D[m]` (`m ≠ i, k`), and ALL edges of `G` at `v` lie in `P ∪ C`!
   - `cycle_on_cycle_deg_four_unique`: Shared vertex `v` of two distinct cycles `C₁, C₂ ∈ D` has
     **`G.degree v = 4`**, touches **NO third piece** `D[m]`, and ALL edges of `G` at `v` lie in `C₁ ∪ C₂`!
   - `cycle_vertex_odd_iff_unique_path_endpoint`: On any cycle `C ∈ D`, `Odd (G.degree x)` iff `x`
     is an endpoint of a **unique** path `P ∈ D` (with `G.degree x = 3`); and every even-degree
     vertex on `C` has either `G.degree x = 2` (only `C`) or `G.degree x = 4` (either internal to
     a unique path `P ∈ D`, or on a unique second cycle `C' ∈ D`)!
3. **Immediate `S1` + Exclusivity Consequence & Spanning-Pair Exclusion in `Δ ≤ 4`:**
   - `endpoint_on_cycle_both_cycle_nbrs_in_P`: If `u` is an endpoint of `P ∈ D` on `C ∈ D`, BOTH
     distinct `C`-neighbors `y₁ ≠ y₂` of `u` lie in `P.walk.support`, NEITHER touches any third
     piece `D[m]`, and AT LEAST ONE is an internal vertex of `P` with `G.degree = 4`!
   - `no_spanning_path_cycle_pair_delta4`: In any connected `Δ ≤ 4` graph with `3 ≤ B` (e.g.
     `6 ≤ |V|` at `B ≥ |V|/2`, or `|V| = 5` at `B = 3`), NO `(P, C)` in `IsMinCycleDecomp G B D`
     can have the same vertex set (`∀ v, v ∈ P.walk.support ↔ v ∈ C.walk.support`)!
   - `no_spanning_cycle_cycle_pair_delta4`: In any connected `Δ ≤ 4` graph with `3 ≤ B` (or
     `C₁.walk.length < Fintype.card V`), NO two distinct cycles `(C₁, C₂)` in `IsMinCycleDecomp G B D`
     can have the same vertex set (immediately ruling out `K₅ = C₅ ∪ C₅` for all `6 ≤ |V|`)!
-/

namespace Erdos583.C1Delta4VertexLock

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C6LovaszFull Erdos583.C6LovaszExtremal
  Erdos583.C3CycleKill Erdos583.C3CycleKillExt Erdos583.C3MinCycleStruct
  Erdos583.C1CycleAnnihilate

/- ## 1. Support & Exact Incident-Edge Accounting for `Piece G` -/

/-- The vertex support of a piece `P : Piece G`. -/
def pieceSupport {V : Type*} {G : SimpleGraph V} : Piece G → List V
  | Piece.path P => P.walk.support
  | Piece.cycle C => C.walk.support

@[simp] lemma pieceSupport_path {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    pieceSupport (Piece.path P) = P.walk.support := rfl

@[simp] lemma pieceSupport_cycle {V : Type*} {G : SimpleGraph V} (C : CyclePiece G) :
    pieceSupport (Piece.cycle C) = C.walk.support := rfl

/-- Helper: if `e ∈ p.edges` and `v ∈ e`, then `v ∈ p.support`. -/
private lemma mem_support_of_mem_edges_of_mem {V : Type*} {G : SimpleGraph V} {a b v : V}
    {p : G.Walk a b} {e : Sym2 V} (he : e ∈ p.edges) (hv : v ∈ e) : v ∈ p.support := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Walk.fst_mem_support_of_mem_edges p he
    · exact Walk.snd_mem_support_of_mem_edges p he

/-- For ANY piece `P`, if `v ∉ pieceSupport P`, then `(incEdges P.toSubgraph v).card = 0`. -/
theorem card_incEdges_zero_of_not_mem_piece {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Piece G} {v : V} (hv : v ∉ pieceSupport P) :
    (incEdges P.toSubgraph v).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  cases P with
  | path Q =>
    exact hv (mem_support_of_mem_edges_of_mem ((Walk.mem_edges_toSubgraph Q.walk).mp he.1) he.2)
  | cycle C =>
    exact hv (mem_support_of_mem_edges_of_mem ((Walk.mem_edges_toSubgraph C.walk).mp he.1) he.2)

/-- Helper: in any simple path `p : G.Walk a b` of length `≥ 1` (`a ≠ b`), `a` has EXACTLY 1 incident edge! -/
private lemma card_incEdges_start_of_isPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hab : a ≠ b) :
    (incEdges p.toSubgraph a).card = 1 := by
  classical
  cases hcons : p with
  | nil => exact absurd rfl hab
  | @cons _ y _ hay q =>
    have hnd := hp.support_nodup
    rw [hcons, Walk.support_cons, List.nodup_cons] at hnd
    have ha_not_q : a ∉ q.support := hnd.1
    have hset : incEdges (Walk.cons hay q).toSubgraph a = {s(a, y)} := by
      ext e
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
      constructor
      · rintro ⟨rfl | hq, ha_e⟩
        · rfl
        · exact absurd (mem_support_of_mem_edges_of_mem hq ha_e) ha_not_q
      · rintro rfl
        exact ⟨Or.inl rfl, Sym2.mem_mk_left a y⟩
    rw [hset, Finset.card_singleton]

/-- Every endpoint of a `PathPiece G` has EXACTLY `1` incident edge in `P`. -/
theorem card_incEdges_path_endpoint_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P : PathPiece G) {v : V} (hv : v = P.fst ∨ v = P.snd) :
    (incEdges P.walk.toSubgraph v).card = 1 := by
  classical
  rcases hv with rfl | rfl
  · exact card_incEdges_start_of_isPath P.isPath P.ne_ends
  · have hrev : incEdges P.walk.reverse.toSubgraph P.snd = incEdges P.walk.toSubgraph P.snd := by
      ext e; simp [incEdges]
    rw [← hrev]
    exact card_incEdges_start_of_isPath P.isPath.reverse P.ne_ends.symm

/-- Every internal vertex of a `PathPiece G` has EXACTLY `2` incident edges in `P`. -/
theorem card_incEdges_path_internal_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P : PathPiece G) {v : V}
    (hv : v ∈ P.walk.support) (hv1 : v ≠ P.fst) (hv2 : v ≠ P.snd) :
    (incEdges P.walk.toSubgraph v).card = 2 := by
  classical
  let p₁ := P.walk.takeUntil v hv
  let p₂ := P.walk.dropUntil v hv
  have hspec : p₁.append p₂ = P.walk := Walk.take_spec P.walk hv
  have hp₁ : p₁.IsPath := P.isPath.takeUntil hv
  have hp₂ : p₂.IsPath := P.isPath.dropUntil hv
  have hdisj : Disjoint (incEdges p₁.toSubgraph v) (incEdges p₂.toSubgraph v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Walk.mem_edges_toSubgraph] at h1 h2
    have hnd := P.isPath.isTrail.edges_nodup
    rw [← hspec, Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 e h1.1 e h2.1 rfl
  have hunion : incEdges P.walk.toSubgraph v = incEdges p₁.toSubgraph v ∪ incEdges p₂.toSubgraph v := by
    ext e
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Walk.mem_edges_toSubgraph]
    rw [← hspec, Walk.edges_append, List.mem_append]
    tauto
  have hc1 : (incEdges p₁.toSubgraph v).card = 1 := by
    have hrev : incEdges p₁.reverse.toSubgraph v = incEdges p₁.toSubgraph v := by
      ext e; simp [incEdges]
    rw [← hrev]
    exact card_incEdges_start_of_isPath hp₁.reverse hv1
  have hc2 : (incEdges p₂.toSubgraph v).card = 1 :=
    card_incEdges_start_of_isPath hp₂ hv2
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]

/-- Every vertex on a `CyclePiece G` has EXACTLY `2` incident edges in `C`. -/
theorem card_incEdges_cycle_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : CyclePiece G) {v : V} (hv : v ∈ C.walk.support) :
    (incEdges C.walk.toSubgraph v).card = 2 := by
  classical
  let c' := C.walk.rotate v hv
  have hc' : c'.IsCycle := C.isCycle.rotate hv
  have hinc_eq : incEdges c'.toSubgraph v = incEdges C.walk.toSubgraph v := by
    ext e
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Walk.mem_edges_toSubgraph]
    rw [(C.walk.rotate_edges v hv).mem_iff]
  rw [← hinc_eq]
  cases hcons : c' with
  | nil => exact absurd (hcons ▸ hc') Walk.not_isCycle_nil
  | @cons _ y _ hvy q =>
    have hiff := (Walk.cons_isCycle_iff q hvy).mp (hcons ▸ hc')
    have hq_path : q.IsPath := hiff.1
    have hvy_not_q : s(v, y) ∉ q.edges := hiff.2
    have hvy_ne : v ≠ y := hvy.ne
    have hset : incEdges (Walk.cons hvy q).toSubgraph v =
        insert s(v, y) (incEdges q.toSubgraph v) := by
      ext e
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
      constructor
      · rintro ⟨rfl | hq, hve⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hq, hve⟩
      · rintro (rfl | ⟨hq, hve⟩)
        · exact ⟨Or.inl rfl, Sym2.mem_mk_left v y⟩
        · exact ⟨Or.inr hq, hve⟩
    have hnot_mem : s(v, y) ∉ incEdges q.toSubgraph v := by
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Walk.mem_edges_toSubgraph]
      exact fun h => hvy_not_q h.1
    have hq_card : (incEdges q.toSubgraph v).card = 1 := by
      have hrev : incEdges q.reverse.toSubgraph v = incEdges q.toSubgraph v := by
        ext e; simp [incEdges]
      rw [← hrev]
      exact card_incEdges_start_of_isPath hq_path.reverse hvy_ne
    rw [hset, Finset.card_insert_of_notMem hnot_mem, hq_card]

/-- Every vertex in `pieceSupport P` contributes at least `1` incident edge in `P`. -/
lemma one_le_card_incEdges_of_mem_pieceSupport {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Piece G} {v : V} (hv : v ∈ pieceSupport P) :
    1 ≤ (incEdges P.toSubgraph v).card := by
  cases P with
  | path Q =>
    by_cases h1 : v = Q.fst ∨ v = Q.snd
    · rw [Piece.toSubgraph, card_incEdges_path_endpoint_eq_one Q h1]
    · push Not at h1
      rw [Piece.toSubgraph, card_incEdges_path_internal_eq_two Q hv h1.1 h1.2]; omega
  | cycle C =>
    rw [Piece.toSubgraph, card_incEdges_cycle_eq_two C hv]; omega

/-- **Exact Degree Decomposition:** For ANY `IsPieceDecomp G D` and ANY vertex `v : V`,
`G.degree v` equals the sum of `(incEdges P.toSubgraph v).card` over all `P ∈ D`! -/
theorem sum_piece_incEdges_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : List (Piece G)} (hD : IsPieceDecomp G D) (v : V) :
    (D.map (fun P => (incEdges P.toSubgraph v).card)).sum = G.degree v := by
  classical
  have hsum_eq : ∀ (L : List (Piece G)), PiecePairwiseDisj L →
      (L.map (fun P => (incEdges P.toSubgraph v).card)).sum =
      (L.foldr (fun P acc => incEdges P.toSubgraph v ∪ acc) ∅).card := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L' ih =>
      have ha := List.pairwise_cons.mp hL
      have hdisj : Disjoint (incEdges a.toSubgraph v)
          (L'.foldr (fun P acc => incEdges P.toSubgraph v ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have hex : ∃ P ∈ L', e ∈ incEdges P.toSubgraph v := by
          clear ih ha hL
          induction L' with
          | nil => simp at he2
          | cons q qs ihq =>
            simp only [List.foldr_cons, Finset.mem_union] at he2
            rcases he2 with hq | hqs
            · exact ⟨q, List.mem_cons_self, hq⟩
            · obtain ⟨P, hP, heP⟩ := ihq hqs
              exact ⟨P, List.mem_cons_of_mem _ hP, heP⟩
        rcases hex with ⟨P, hP, heP⟩
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he1 heP
        exact Set.disjoint_left.mp (ha.1 P hP) he1.1 heP.1
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.card_union_of_disjoint hdisj, ih ha.2]
  rw [hsum_eq D hD.1, ← G.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  rw [SimpleGraph.mem_incidenceFinset]
  have hmem_fold : e ∈ D.foldr (fun P acc => incEdges P.toSubgraph v ∪ acc) ∅ ↔
      ∃ P ∈ D, e ∈ incEdges P.toSubgraph v := by
    clear hD hsum_eq
    induction D with
    | nil => simp
    | cons a L' ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨P, hP, heP⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨P, Or.inr hP, heP⟩
      · rintro ⟨P, rfl | hP, heP⟩
        · exact Or.inl heP
        · exact Or.inr ⟨P, hP, heP⟩
  rw [hmem_fold]
  constructor
  · rintro ⟨P, hP, heP⟩
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heP
    refine ⟨?_, heP.2⟩
    rw [← hD.2]
    exact Set.mem_iUnion₂.mpr ⟨P, hP, heP.1⟩
  · rintro ⟨heG, hve⟩
    rw [← hD.2] at heG
    rcases Set.mem_iUnion₂.mp heG with ⟨P, hP, heP⟩
    exact ⟨P, hP, by simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨heP, hve⟩⟩

/-- Helper: extract 2 distinct indices `i ≠ j` from a list sum `≥ a_i + a_j` (and 3 distinct indices `≥ a_i + a_j + a_k`)! -/
private lemma two_le_list_map_sum {α : Type*} (L : List α) (f : α → ℕ)
    {i j : Fin L.length} (hij : i ≠ j) :
    f L[i.val] + f L[j.val] ≤ (L.map f).sum := by
  have h_one : ∀ (M : List α) (k : Fin M.length), f M[k.val] ≤ (M.map f).sum := by
    intro M k
    induction M with
    | nil => exact Fin.elim0 k
    | cons x xs ih =>
      cases k using Fin.cases with
      | zero => simp
      | succ k' =>
        simp only [Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons]
        have := ih k'; omega
  induction L with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
          List.map_cons, List.sum_cons]
        have := h_one xs j'; omega
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
          List.map_cons, List.sum_cons]
        have := h_one xs i'; omega
      | succ j' =>
        simp only [Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons]
        have hne : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
        have := ih hne; omega

private lemma three_le_list_map_sum {α : Type*} (L : List α) (f : α → ℕ)
    {i j k : Fin L.length} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    f L[i.val] + f L[j.val] + f L[k.val] ≤ (L.map f).sum := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        cases k using Fin.cases with
        | zero => exact absurd rfl hik
        | succ k' =>
          simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
            List.map_cons, List.sum_cons]
          have := two_le_list_map_sum xs f (fun h => hjk (congrArg Fin.succ h)); omega
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero => exact absurd rfl hjk
        | succ k' =>
          simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
            List.map_cons, List.sum_cons]
          have := two_le_list_map_sum xs f (fun h => hik (congrArg Fin.succ h)); omega
      | succ j' =>
        cases k using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
            List.map_cons, List.sum_cons]
          have := two_le_list_map_sum xs f (fun h => hij (congrArg Fin.succ h)); omega
        | succ k' =>
          simp only [Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons]
          have := ih (fun h => hij (congrArg Fin.succ h))
            (fun h => hik (congrArg Fin.succ h)) (fun h => hjk (congrArg Fin.succ h))
          omega

/-- Helper: if `f L[m] = 0` for all `m ≠ i, k` (`i ≠ k`), then `(L.map f).sum = f L[i] + f L[k]`! -/
private lemma list_map_sum_eq_two {α : Type*} (L : List α) (f : α → ℕ)
    {i k : Fin L.length} (hik : i ≠ k)
    (hzero : ∀ m : Fin L.length, m ≠ i → m ≠ k → f L[m.val] = 0) :
    (L.map f).sum = f L[i.val] + f L[k.val] := by
  have h_one : ∀ (M : List α) (j : Fin M.length),
      (∀ m : Fin M.length, m ≠ j → f M[m.val] = 0) → (M.map f).sum = f M[j.val] := by
    intro M j hz
    induction M with
    | nil => exact Fin.elim0 j
    | cons x xs ih =>
      cases j using Fin.cases with
      | zero =>
        have hxs : (xs.map f).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro n hn
          rcases List.mem_map.mp hn with ⟨a, ha, rfl⟩
          rw [List.mem_iff_getElem] at ha
          rcases ha with ⟨idx, hidx, rfl⟩
          exact hz (Fin.succ ⟨idx, hidx⟩) (Fin.succ_ne_zero _)
        simp [hxs]
      | succ j' =>
        have hx0 : f x = 0 := hz 0 (Fin.succ_ne_zero j').symm
        simp only [Fin.val_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ, hx0, zero_add]
        exact ih j' (fun m hm => hz m.succ (fun h => hm (Fin.succ_injective _ h)))
  induction L with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact absurd rfl hik
      | succ k' =>
        simp only [Fin.val_zero, Fin.val_succ, List.map_cons, List.sum_cons,
          List.getElem_cons_zero, List.getElem_cons_succ]
        rw [h_one xs k' (fun m hm => hzero m.succ (Fin.succ_ne_zero m) (fun h => hm (Fin.succ_injective _ h)))]
    | succ i' =>
      cases k using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Fin.val_succ, List.map_cons, List.sum_cons,
          List.getElem_cons_zero, List.getElem_cons_succ]
        rw [h_one xs i' (fun m hm => hzero m.succ (fun h => hm (Fin.succ_injective _ h)) (Fin.succ_ne_zero m)), add_comm]
      | succ k' =>
        have hx0 : f x = 0 := hzero 0 (Fin.succ_ne_zero i').symm (Fin.succ_ne_zero k').symm
        simp only [Fin.val_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ, hx0, zero_add]
        exact ih (fun h => hik (congrArg Fin.succ h))
          (fun m hm1 hm2 => hzero m.succ (fun h => hm1 (Fin.succ_injective _ h)) (fun h => hm2 (Fin.succ_injective _ h)))

/-- Helper: if `f L[m] = 0` for all `m ≠ k`, then `(L.map f).sum = f L[k]`! -/
private lemma list_map_sum_eq_one {α : Type*} (L : List α) (f : α → ℕ)
    (k : Fin L.length) (hzero : ∀ m : Fin L.length, m ≠ k → f L[m.val] = 0) :
    (L.map f).sum = f L[k.val] := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons x xs ih =>
    cases k using Fin.cases with
    | zero =>
      have hxs : (xs.map f).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro n hn
        rcases List.mem_map.mp hn with ⟨a, ha, rfl⟩
        rw [List.mem_iff_getElem] at ha
        rcases ha with ⟨idx, hidx, rfl⟩
        exact hzero (Fin.succ ⟨idx, hidx⟩) (Fin.succ_ne_zero _)
      simp [hxs]
    | succ k' =>
      have hx0 : f x = 0 := hzero 0 (Fin.succ_ne_zero k').symm
      simp only [Fin.val_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ, hx0, zero_add]
      exact ih k' (fun m hm => hzero m.succ (fun h => hm (Fin.succ_injective _ h)))

/- ## 2. Vertex-Piece Exclusivity on Cycles in `Δ ≤ 4` -/

/-- **Theorem 1 (`endpoint_on_cycle_deg_three_unique`):**
In ANY `IsMinCycleDecomp G B D` with `∀ v, G.degree v ≤ 4`, if `u ∈ C.walk.support` is an endpoint
of path `P ∈ D` (`D[i] = Piece.path P`, `D[k] = Piece.cycle C`), then:
1. **`G.degree u = 3`** (hence `Odd (G.degree u)`!),
2. **NO third piece `D[m]` (`m ≠ i`, `m ≠ k`) contains `u`** (`u ∉ pieceSupport D[m]`), AND
3. **EVERY edge of `G` incident to `u` lies in `P ∪ C`**! -/
theorem endpoint_on_cycle_deg_three_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hk : D[k.val] = Piece.cycle C)
    {u : V} (hu_end : u = P.fst ∨ u = P.snd) (huC : u ∈ C.walk.support) :
    G.degree u = 3 ∧
    (∀ m : Fin D.length, m ≠ i → m ≠ k → u ∉ pieceSupport D[m.val]) ∧
    (∀ w : V, G.Adj u w → s(u, w) ∈ P.walk.toSubgraph.edgeSet ∨ s(u, w) ∈ C.walk.toSubgraph.edgeSet) := by
  classical
  have hik : i ≠ k := fun h => by subst h; rw [hi] at hk; cases hk
  have hsum := sum_piece_incEdges_eq_degree hmin.decomp u
  have hci : (incEdges D[i.val].toSubgraph u).card = 1 := by
    rw [hi, Piece.toSubgraph]; exact card_incEdges_path_endpoint_eq_one P hu_end
  have hck : (incEdges D[k.val].toSubgraph u).card = 2 := by
    rw [hk, Piece.toSubgraph]; exact card_incEdges_cycle_eq_two C huC
  have hno_third : ∀ m : Fin D.length, m ≠ i → m ≠ k → u ∉ pieceSupport D[m.val] := by
    intro m hmi hmk hu_m
    have hdeg_le := hdeg4 u
    cases hDm : D[m.val] with
    | cycle C' =>
      rw [hDm] at hu_m
      have hcm : (incEdges D[m.val].toSubgraph u).card = 2 := by
        rw [hDm, Piece.toSubgraph]; exact card_incEdges_cycle_eq_two C' hu_m
      have h3 := three_le_list_map_sum D (fun Q => (incEdges Q.toSubgraph u).card) hik hmi.symm hmk.symm
      omega
    | path Q =>
      rw [hDm] at hu_m
      by_cases hQ_end : u = Q.fst ∨ u = Q.snd
      · exact shared_endpoint_kills_cycle_delta4 hdeg4 hmin hmi.symm hi hDm hk hu_end hQ_end huC
      · push Not at hQ_end
        have hcm : (incEdges D[m.val].toSubgraph u).card = 2 := by
          rw [hDm, Piece.toSubgraph]
          exact card_incEdges_path_internal_eq_two Q hu_m hQ_end.1 hQ_end.2
        have h3 := three_le_list_map_sum D (fun Q => (incEdges Q.toSubgraph u).card) hik hmi.symm hmk.symm
        omega
  have hdeg3 : G.degree u = 3 := by
    rw [← hsum, list_map_sum_eq_two D (fun Q => (incEdges Q.toSubgraph u).card) hik
      (fun m hmi hmk => card_incEdges_zero_of_not_mem_piece (hno_third m hmi hmk)), hci, hck]
  refine ⟨hdeg3, hno_third, ?_⟩
  intro w huw
  have heG : s(u, w) ∈ G.edgeSet := huw
  rw [← hmin.decomp.2] at heG
  rcases Set.mem_iUnion₂.mp heG with ⟨piece, hmem, he_p⟩
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨m, hm, rfl⟩
  by_cases hmi : (⟨m, hm⟩ : Fin D.length) = i
  · have hval : m = i.val := congrArg Fin.val hmi
    subst hval; rw [hi] at he_p; exact Or.inl he_p
  · by_cases hmk : (⟨m, hm⟩ : Fin D.length) = k
    · have hval : m = k.val := congrArg Fin.val hmk
      subst hval; rw [hk] at he_p; exact Or.inr he_p
    · exfalso
      have hu_in : u ∈ pieceSupport D[m] := by
        cases hDm : D[m] with
        | path Q =>
          rw [hDm] at he_p
          exact Walk.fst_mem_support_of_mem_edges Q.walk ((Walk.mem_edges_toSubgraph Q.walk).mp he_p)
        | cycle C' =>
          rw [hDm] at he_p
          exact Walk.fst_mem_support_of_mem_edges C'.walk ((Walk.mem_edges_toSubgraph C'.walk).mp he_p)
      exact hno_third ⟨m, hm⟩ hmi hmk hu_in

/-- **Theorem 2 (`internal_on_cycle_deg_four_unique`):**
In ANY `IsMinCycleDecomp G B D` with `∀ v, G.degree v ≤ 4`, if `v ∈ C.walk.support` is an INTERNAL
vertex of path `P ∈ D` (`D[i] = Piece.path P`, `D[k] = Piece.cycle C`), then:
1. **`G.degree v = 4`** (hence `Even (G.degree v)`!),
2. **NO third piece `D[m]` (`m ≠ i`, `m ≠ k`) contains `v`**, AND
3. **EVERY edge of `G` incident to `v` lies in `P ∪ C`**! -/
theorem internal_on_cycle_deg_four_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hk : D[k.val] = Piece.cycle C)
    {v : V} (hvP : v ∈ P.walk.support) (hv1 : v ≠ P.fst) (hv2 : v ≠ P.snd)
    (hvC : v ∈ C.walk.support) :
    G.degree v = 4 ∧
    (∀ m : Fin D.length, m ≠ i → m ≠ k → v ∉ pieceSupport D[m.val]) ∧
    (∀ w : V, G.Adj v w → s(v, w) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, w) ∈ C.walk.toSubgraph.edgeSet) := by
  classical
  have hik : i ≠ k := fun h => by subst h; rw [hi] at hk; cases hk
  have hsum := sum_piece_incEdges_eq_degree hmin.decomp v
  have hci : (incEdges D[i.val].toSubgraph v).card = 2 := by
    rw [hi, Piece.toSubgraph]; exact card_incEdges_path_internal_eq_two P hvP hv1 hv2
  have hck : (incEdges D[k.val].toSubgraph v).card = 2 := by
    rw [hk, Piece.toSubgraph]; exact card_incEdges_cycle_eq_two C hvC
  have hno_third : ∀ m : Fin D.length, m ≠ i → m ≠ k → v ∉ pieceSupport D[m.val] := by
    intro m hmi hmk hv_m
    have hcm : 1 ≤ (incEdges D[m.val].toSubgraph v).card := one_le_card_incEdges_of_mem_pieceSupport hv_m
    have h3 := three_le_list_map_sum D (fun Q => (incEdges Q.toSubgraph v).card) hik hmi.symm hmk.symm
    have hdeg_le := hdeg4 v
    omega
  have hdeg_eq4 : G.degree v = 4 := by
    rw [← hsum, list_map_sum_eq_two D (fun Q => (incEdges Q.toSubgraph v).card) hik
      (fun m hmi hmk => card_incEdges_zero_of_not_mem_piece (hno_third m hmi hmk)), hci, hck]
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hik
    rwa [hi, hk] at this
  exact ⟨hdeg_eq4, hno_third,
    internal_hit_edges_in_union_of_deg_le_four P C.walk C.isCycle hdisj hvP hv1 hv2 hvC (hdeg4 v)⟩

/-- **Theorem 3 (`cycle_on_cycle_deg_four_unique`):**
In ANY `IsMinCycleDecomp G B D` with `∀ v, G.degree v ≤ 4`, if two distinct cycles
`D[i] = Piece.cycle C₁`, `D[k] = Piece.cycle C₂` (`i ≠ k`) share a vertex `v`, then:
1. **`G.degree v = 4`**,
2. **NO third piece `D[m]` (`m ≠ i`, `m ≠ k`) contains `v`**, AND
3. **EVERY edge of `G` incident to `v` lies in `C₁ ∪ C₂`**! -/
theorem cycle_on_cycle_deg_four_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} (hik : i ≠ k) {C₁ C₂ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hk : D[k.val] = Piece.cycle C₂)
    {v : V} (hv1 : v ∈ C₁.walk.support) (hv2 : v ∈ C₂.walk.support) :
    G.degree v = 4 ∧
    (∀ m : Fin D.length, m ≠ i → m ≠ k → v ∉ pieceSupport D[m.val]) ∧
    (∀ w : V, G.Adj v w → s(v, w) ∈ C₁.walk.toSubgraph.edgeSet ∨ s(v, w) ∈ C₂.walk.toSubgraph.edgeSet) := by
  classical
  have hsum := sum_piece_incEdges_eq_degree hmin.decomp v
  have hci : (incEdges D[i.val].toSubgraph v).card = 2 := by
    rw [hi, Piece.toSubgraph]; exact card_incEdges_cycle_eq_two C₁ hv1
  have hck : (incEdges D[k.val].toSubgraph v).card = 2 := by
    rw [hk, Piece.toSubgraph]; exact card_incEdges_cycle_eq_two C₂ hv2
  have hno_third : ∀ m : Fin D.length, m ≠ i → m ≠ k → v ∉ pieceSupport D[m.val] := by
    intro m hmi hmk hv_m
    have hcm : 1 ≤ (incEdges D[m.val].toSubgraph v).card := one_le_card_incEdges_of_mem_pieceSupport hv_m
    have h3 := three_le_list_map_sum D (fun Q => (incEdges Q.toSubgraph v).card) hik hmi.symm hmk.symm
    have hdeg_le := hdeg4 v
    omega
  have hdeg_eq4 : G.degree v = 4 := by
    rw [← hsum, list_map_sum_eq_two D (fun Q => (incEdges Q.toSubgraph v).card) hik
      (fun m hmi hmk => card_incEdges_zero_of_not_mem_piece (hno_third m hmi hmk)), hci, hck]
  refine ⟨hdeg_eq4, hno_third, ?_⟩
  intro w hvw
  have heG : s(v, w) ∈ G.edgeSet := hvw
  rw [← hmin.decomp.2] at heG
  rcases Set.mem_iUnion₂.mp heG with ⟨piece, hmem, he_p⟩
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨m, hm, rfl⟩
  by_cases hmi : (⟨m, hm⟩ : Fin D.length) = i
  · have hval : m = i.val := congrArg Fin.val hmi
    subst hval; rw [hi] at he_p; exact Or.inl he_p
  · by_cases hmk : (⟨m, hm⟩ : Fin D.length) = k
    · have hval : m = k.val := congrArg Fin.val hmk
      subst hval; rw [hk] at he_p; exact Or.inr he_p
    · exfalso
      have hv_in : v ∈ pieceSupport D[m] := by
        cases hDm : D[m] with
        | path Q =>
          rw [hDm] at he_p
          exact Walk.fst_mem_support_of_mem_edges Q.walk ((Walk.mem_edges_toSubgraph Q.walk).mp he_p)
        | cycle C' =>
          rw [hDm] at he_p
          exact Walk.fst_mem_support_of_mem_edges C'.walk ((Walk.mem_edges_toSubgraph C'.walk).mp he_p)
      exact hno_third ⟨m, hm⟩ hmi hmk hv_in

/-- **Theorem 4 (`cycle_vertex_odd_iff_unique_path_endpoint`):**
In ANY `IsMinCycleDecomp G B D` with `∀ v, G.degree v ≤ 4`, for EVERY cycle `D[k] = Piece.cycle C`
and EVERY vertex `x ∈ C.walk.support`:
- `Odd (G.degree x)` iff `x` is an endpoint of a **unique** path `P ∈ D` (with `G.degree x = 3`), AND
- `Even (G.degree x)` iff EITHER `G.degree x = 2` (no other piece touches `x`) OR `G.degree x = 4`
  (`x` is either internal to a unique path `P ∈ D`, or lies on a unique second cycle `C' ∈ D`)! -/
theorem cycle_vertex_odd_iff_unique_path_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {k : Fin D.length} {C : CyclePiece G} (hk : D[k.val] = Piece.cycle C)
    {x : V} (hxC : x ∈ C.walk.support) :
    (Odd (G.degree x) ↔
      ∃ i : Fin D.length, ∃ P : PathPiece G,
        D[i.val] = Piece.path P ∧ (x = P.fst ∨ x = P.snd) ∧
        (∀ m : Fin D.length, m ≠ i → m ≠ k → x ∉ pieceSupport D[m.val])) ∧
    (Even (G.degree x) →
      (G.degree x = 2 ∧ ∀ m : Fin D.length, m ≠ k → x ∉ pieceSupport D[m.val]) ∨
      (G.degree x = 4 ∧
        ((∃ i : Fin D.length, ∃ P : PathPiece G,
            D[i.val] = Piece.path P ∧ x ∈ P.walk.support ∧ x ≠ P.fst ∧ x ≠ P.snd ∧
            ∀ m : Fin D.length, m ≠ i → m ≠ k → x ∉ pieceSupport D[m.val]) ∨
         (∃ i : Fin D.length, ∃ C' : CyclePiece G,
            i ≠ k ∧ D[i.val] = Piece.cycle C' ∧ x ∈ C'.walk.support ∧
            ∀ m : Fin D.length, m ≠ i → m ≠ k → x ∉ pieceSupport D[m.val])))) := by
  classical
  have hsum := sum_piece_incEdges_eq_degree hmin.decomp x
  have hck : (incEdges D[k.val].toSubgraph x).card = 2 := by
    rw [hk, Piece.toSubgraph]; exact card_incEdges_cycle_eq_two C hxC
  constructor
  · constructor
    · intro hodd
      by_cases hex : ∃ i : Fin D.length, i ≠ k ∧ x ∈ pieceSupport D[i.val]
      · rcases hex with ⟨i, hik, hx_i⟩
        cases hDi : D[i.val] with
        | cycle C' =>
          rw [hDi] at hx_i
          have h4 := (cycle_on_cycle_deg_four_unique hdeg4 hmin hik hDi hk hx_i hxC).1
          exact absurd (⟨2, by omega⟩ : Even (G.degree x)) (Nat.not_even_iff_odd.mpr hodd)
        | path P =>
          rw [hDi] at hx_i
          by_cases hP_end : x = P.fst ∨ x = P.snd
          · exact ⟨i, P, hDi, hP_end,
              (endpoint_on_cycle_deg_three_unique hdeg4 hmin hDi hk hP_end hxC).2.1⟩
          · push Not at hP_end
            have h4 := (internal_on_cycle_deg_four_unique hdeg4 hmin hDi hk hx_i hP_end.1 hP_end.2 hxC).1
            exact absurd (⟨2, by omega⟩ : Even (G.degree x)) (Nat.not_even_iff_odd.mpr hodd)
      · push Not at hex
        have hdeg2 : G.degree x = 2 := by
          rw [← hsum, list_map_sum_eq_one D (fun Q => (incEdges Q.toSubgraph x).card) k
            (fun m hmk => card_incEdges_zero_of_not_mem_piece (hex m hmk)), hck]
        exact absurd (⟨1, by omega⟩ : Even (G.degree x)) (Nat.not_even_iff_odd.mpr hodd)
    · rintro ⟨i, P, hDi, hP_end, _⟩
      have h3 := (endpoint_on_cycle_deg_three_unique hdeg4 hmin hDi hk hP_end hxC).1
      exact ⟨1, by omega⟩
  · intro heven
    by_cases hex : ∃ i : Fin D.length, i ≠ k ∧ x ∈ pieceSupport D[i.val]
    · rcases hex with ⟨i, hik, hx_i⟩
      right
      cases hDi : D[i.val] with
      | cycle C' =>
        rw [hDi] at hx_i
        obtain ⟨h4, huniq, _⟩ := cycle_on_cycle_deg_four_unique hdeg4 hmin hik hDi hk hx_i hxC
        exact ⟨h4, Or.inr ⟨i, C', hik, hDi, hx_i, huniq⟩⟩
      | path P =>
        rw [hDi] at hx_i
        by_cases hP_end : x = P.fst ∨ x = P.snd
        · have h3 := (endpoint_on_cycle_deg_three_unique hdeg4 hmin hDi hk hP_end hxC).1
          exact absurd heven (Nat.not_even_iff_odd.mpr ⟨1, by omega⟩)
        · push Not at hP_end
          obtain ⟨h4, huniq, _⟩ :=
            internal_on_cycle_deg_four_unique hdeg4 hmin hDi hk hx_i hP_end.1 hP_end.2 hxC
          exact ⟨h4, Or.inl ⟨i, P, hDi, hx_i, hP_end.1, hP_end.2, huniq⟩⟩
    · push Not at hex
      left
      refine ⟨?_, hex⟩
      rw [← hsum, list_map_sum_eq_one D (fun Q => (incEdges Q.toSubgraph x).card) k
        (fun m hmk => card_incEdges_zero_of_not_mem_piece (hex m hmk)), hck]

/- ## 3. `S1` + Exclusivity Consequence & Spanning-Pair Exclusion in `Δ ≤ 4` -/

/-- Helper: every vertex `u ∈ C.walk.support` of a simple cycle `C` has TWO distinct `C`-neighbors. -/
private lemma exists_two_cycle_nbrs' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : CyclePiece G) {u : V} (hu : u ∈ C.walk.support) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ s(u, y₁) ∈ C.walk.edges ∧ s(u, y₂) ∈ C.walk.edges := by
  let c' := C.walk.rotate u hu
  have hc' : c'.IsCycle := C.isCycle.rotate hu
  cases hcons : c' with
  | nil => exact absurd (hcons ▸ hc') Walk.not_isCycle_nil
  | @cons _ v₁ _ huv₁ p =>
    have huv₁_not_p : s(u, v₁) ∉ p.edges := ((Walk.cons_isCycle_iff p huv₁).mp (hcons ▸ hc')).2
    cases hrev : p.reverse with
    | nil =>
      have hlen := congrArg Walk.length hrev
      rw [Walk.length_reverse] at hlen
      cases p with
      | nil => exact absurd rfl huv₁.ne
      | cons _ _ => simp at hlen
    | @cons _ v₂ _ huv₂ q =>
      have hp_eq : p = q.reverse.concat huv₂.symm := by
        have := congrArg Walk.reverse hrev
        rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
        exact this
      have he1 : s(u, v₁) ∈ C.walk.edges :=
        (C.walk.rotate_edges u hu).mem_iff.mp (by change s(u, v₁) ∈ c'.edges; rw [hcons, Walk.edges_cons]; exact List.mem_cons_self)
      have he2_p : s(u, v₂) ∈ p.edges := by
        rw [hp_eq, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        exact Or.inr Sym2.eq_swap
      have he2 : s(u, v₂) ∈ C.walk.edges :=
        (C.walk.rotate_edges u hu).mem_iff.mp (by change s(u, v₂) ∈ c'.edges; rw [hcons, Walk.edges_cons]; exact List.mem_cons_of_mem _ he2_p)
      exact ⟨v₁, v₂, fun h => huv₁_not_p (h ▸ he2_p), he1, he2⟩

/-- Helper: `S1` applied at an endpoint `u` of `P` on `C` forces EVERY `C`-neighbor `y` of `u` into `P.walk.support`! -/
private lemma cycle_nbr_in_path_of_endpoint' {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} (hik : i ≠ k) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hk : D[k.val] = Piece.cycle C)
    {u y : V} (hu_end : u = P.fst ∨ u = P.snd) (huy : s(u, y) ∈ C.walk.edges) :
    y ∈ P.walk.support := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hik
    rwa [hi, hk] at this
  have hns : NotTwoPathSplittable P C.walk := minimal_notTwoPathSplittable hmin hik hi hk
  have htake_start : ∀ {a b : V} (w : G.Walk a b) (ha : a ∈ w.support), w.takeUntil a ha = Walk.nil := by
    intro a b w ha; cases w with | nil => rfl | cons _ _ => simp [Walk.takeUntil]
  rcases hu_end with rfl | rfl
  · by_contra hy_not
    have hu_mem : P.fst ∈ P.walk.support := Walk.start_mem_support P.walk
    have hfirst : ∀ v ∈ (P.walk.takeUntil P.fst hu_mem).support, v ∈ C.walk.support → v = P.fst := by
      intro v hv _; rw [htake_start] at hv; simpa using hv
    have hy_not_drop : y ∉ (P.walk.dropUntil P.fst hu_mem).support := fun h =>
      hy_not (Walk.support_dropUntil_subset_support P.walk hu_mem h)
    obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
      cycle_path_first_hit_split P C.walk C.isCycle hdisj hu_mem hfirst huy hy_not_drop
    exact hns ⟨P₁, P₂, h12, hcov⟩
  · let Prev : PathPiece G := ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩
    have hPrev_edge : Prev.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
      ext e; simp [Prev]
    have hdisj' : Disjoint Prev.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by rwa [hPrev_edge]
    by_contra hy_not
    have hu_mem : Prev.fst ∈ Prev.walk.support := Walk.start_mem_support Prev.walk
    have hfirst : ∀ v ∈ (Prev.walk.takeUntil Prev.fst hu_mem).support, v ∈ C.walk.support → v = Prev.fst := by
      intro v hv _; rw [htake_start] at hv; simpa using hv
    have hy_not_drop : y ∉ (Prev.walk.dropUntil Prev.fst hu_mem).support := fun h =>
      hy_not (by simpa [Prev] using Walk.support_dropUntil_subset_support Prev.walk hu_mem h)
    obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
      cycle_path_first_hit_split Prev C.walk C.isCycle hdisj' hu_mem hfirst huy hy_not_drop
    rw [hPrev_edge] at hcov
    exact hns ⟨P₁, P₂, h12, hcov⟩

/-- **Theorem 5 (`endpoint_on_cycle_both_cycle_nbrs_in_P`):**
In ANY `IsMinCycleDecomp G B D` with `∀ v, G.degree v ≤ 4`, if `u ∈ C.walk.support` is an endpoint
of `P ∈ D` (`D[i] = Piece.path P`, `D[k] = Piece.cycle C`), then:
1. EVERY `C`-neighbor `y` of `u` lies in `P.walk.support` AND touches **NO third piece**
   `D[m]` (`m ≠ i, m ≠ k`), AND
2. There exist two distinct `C`-neighbors `y₁ ≠ y₂` of `u` in `P.walk.support` such that AT LEAST
   ONE (`y₁`) is an **internal** vertex of `P` with **`G.degree y₁ = 4`**! -/
theorem endpoint_on_cycle_both_cycle_nbrs_in_P {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hk : D[k.val] = Piece.cycle C)
    {u : V} (hu_end : u = P.fst ∨ u = P.snd) (huC : u ∈ C.walk.support) :
    (∀ y : V, s(u, y) ∈ C.walk.edges →
      y ∈ P.walk.support ∧ ∀ m : Fin D.length, m ≠ i → m ≠ k → y ∉ pieceSupport D[m.val]) ∧
    (∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ s(u, y₁) ∈ C.walk.edges ∧ s(u, y₂) ∈ C.walk.edges ∧
      y₁ ∈ P.walk.support ∧ y₁ ≠ P.fst ∧ y₁ ≠ P.snd ∧ G.degree y₁ = 4 ∧
      y₂ ∈ P.walk.support) := by
  have hik : i ≠ k := fun h => by subst h; rw [hi] at hk; cases hk
  have hall_nbr : ∀ y : V, s(u, y) ∈ C.walk.edges →
      y ∈ P.walk.support ∧ ∀ m : Fin D.length, m ≠ i → m ≠ k → y ∉ pieceSupport D[m.val] := by
    intro y huy
    have hyP : y ∈ P.walk.support := cycle_nbr_in_path_of_endpoint' hmin hik hi hk hu_end huy
    have hyC : y ∈ C.walk.support := Walk.snd_mem_support_of_mem_edges C.walk huy
    refine ⟨hyP, ?_⟩
    by_cases hy_end : y = P.fst ∨ y = P.snd
    · exact (endpoint_on_cycle_deg_three_unique hdeg4 hmin hi hk hy_end hyC).2.1
    · push Not at hy_end
      exact (internal_on_cycle_deg_four_unique hdeg4 hmin hi hk hyP hy_end.1 hy_end.2 hyC).2.1
  refine ⟨hall_nbr, ?_⟩
  obtain ⟨a, b, hab, hua, hub⟩ := exists_two_cycle_nbrs' C huC
  have haP : a ∈ P.walk.support := (hall_nbr a hua).1
  have hbP : b ∈ P.walk.support := (hall_nbr b hub).1
  have haC : a ∈ C.walk.support := Walk.snd_mem_support_of_mem_edges C.walk hua
  have hbC : b ∈ C.walk.support := Walk.snd_mem_support_of_mem_edges C.walk hub
  have hua_ne : a ≠ u := (Walk.adj_of_mem_edges C.walk hua).ne.symm
  have hub_ne : b ≠ u := (Walk.adj_of_mem_edges C.walk hub).ne.symm
  by_cases ha_int : a ≠ P.fst ∧ a ≠ P.snd
  · exact ⟨a, b, hab, hua, hub, haP, ha_int.1, ha_int.2,
      (internal_on_cycle_deg_four_unique hdeg4 hmin hi hk haP ha_int.1 ha_int.2 haC).1, hbP⟩
  · have hb_int : b ≠ P.fst ∧ b ≠ P.snd := by
      rcases hu_end with rfl | rfl
      · have ha_snd : a = P.snd := by
          by_contra hne; exact ha_int ⟨hua_ne, hne⟩
        exact ⟨hub_ne, fun h => hab (ha_snd.trans h.symm)⟩
      · have ha_fst : a = P.fst := by
          by_contra hne; exact ha_int ⟨hne, hua_ne⟩
        exact ⟨fun h => hab (ha_fst.trans h.symm), hub_ne⟩
    exact ⟨b, a, hab.symm, hub, hua, hbP, hb_int.1, hb_int.2,
      (internal_on_cycle_deg_four_unique hdeg4 hmin hi hk hbP hb_int.1 hb_int.2 hbC).1, haP⟩

/-- Helper: if a nonempty vertex set `S ⊆ V` has ZERO edges of `G` leaving `S`, and `G` is connected,
then EVERY vertex of `G` lies in `S`! -/
private lemma eq_univ_of_closed_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {S : Set V} {v₀ : V} (hv₀ : v₀ ∈ S)
    (hclosed : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∈ S) :
    ∀ v : V, v ∈ S := by
  intro v
  obtain ⟨w⟩ := hconn v₀ v
  suffices ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S from this w hv₀
  intro a b q ha
  induction q with
  | nil => exact ha
  | @cons x y z hxy q' ih => exact ih (hclosed x ha y hxy)

/-- Helper: in any `IsPieceDecomp G D` of a connected graph `G`, if two distinct pieces `D[i], D[k]`
capture ALL edges of `G` incident to every vertex of `S = pieceSupport D[k]` (with `pieceSupport D[i] ⊆ S`),
then `D.length = 2`! -/
private lemma length_eq_two_of_sealed_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    {D : List (Piece G)} (_hD : IsPieceDecomp G D)
    {i k : Fin D.length} (hik : i ≠ k)
    (hclosed : ∀ u ∈ pieceSupport D[k.val], ∀ w : V, G.Adj u w → w ∈ pieceSupport D[k.val])
    (hno_third : ∀ u ∈ pieceSupport D[k.val], ∀ m : Fin D.length, m ≠ i → m ≠ k → u ∉ pieceSupport D[m.val]) :
    D.length = 2 := by
  have hk_ne : ∃ v₀, v₀ ∈ pieceSupport D[k.val] := by
    cases hDk : D[k.val] with
    | path P => exact ⟨P.fst, Walk.start_mem_support P.walk⟩
    | cycle C => exact ⟨C.base, Walk.start_mem_support C.walk⟩
  rcases hk_ne with ⟨v₀, hv₀⟩
  have hall_in : ∀ v : V, v ∈ pieceSupport D[k.val] :=
    eq_univ_of_closed_of_connected hconn (S := {v | v ∈ pieceSupport D[k.val]}) hv₀ hclosed
  have honly : ∀ m : Fin D.length, m = i ∨ m = k := by
    intro m
    by_contra hnot; push Not at hnot
    have hm_ne : ∃ u, u ∈ pieceSupport D[m.val] := by
      cases hDm : D[m.val] with
      | path P => exact ⟨P.fst, Walk.start_mem_support P.walk⟩
      | cycle C => exact ⟨C.base, Walk.start_mem_support C.walk⟩
    rcases hm_ne with ⟨u, hu⟩
    exact hno_third u (hall_in u) m hnot.1 hnot.2 hu
  have hcard : Fintype.card (Fin D.length) ≤ 2 := by
    have hsub : (Finset.univ : Finset (Fin D.length)) ⊆ {i, k} := by
      intro m _; rcases honly m with rfl | rfl <;> simp
    calc Fintype.card (Fin D.length) = (Finset.univ : Finset (Fin D.length)).card := rfl
      _ ≤ ({i, k} : Finset (Fin D.length)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  simp only [Fintype.card_fin] at hcard
  have hge2 : 2 ≤ D.length := by
    by_contra hlt2
    have h1 : i.val = k.val := by omega
    exact hik (Fin.ext h1)
  omega

/-- **Theorem 6 (`no_spanning_path_cycle_pair_delta4`):**
In ANY connected `Δ(G) ≤ 4` graph `G` with `3 ≤ B` (in particular ANY `6 ≤ |V|` at `B ≥ |V|/2`,
or ANY `|V| = 5` at Gallai budget `B = 3`), in ANY `IsMinCycleDecomp G B D`, NO path `P ∈ D` and
cycle `C ∈ D` can share the exact same vertex set (`∀ v, v ∈ P.walk.support ↔ v ∈ C.walk.support`)! -/
theorem no_spanning_path_cycle_pair_delta4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} (hB3 : 3 ≤ B)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hk : D[k.val] = Piece.cycle C)
    (hspan : ∀ v : V, v ∈ P.walk.support ↔ v ∈ C.walk.support) :
    False := by
  have hik : i ≠ k := fun h => by subst h; rw [hi] at hk; cases hk
  have hclosed : ∀ u ∈ pieceSupport D[k.val], ∀ w : V, G.Adj u w → w ∈ pieceSupport D[k.val] := by
    intro u hu w huw
    rw [hk, pieceSupport_cycle] at hu ⊢
    have huP : u ∈ P.walk.support := (hspan u).mpr hu
    have hedge : s(u, w) ∈ P.walk.toSubgraph.edgeSet ∨ s(u, w) ∈ C.walk.toSubgraph.edgeSet := by
      by_cases hend : u = P.fst ∨ u = P.snd
      · exact (endpoint_on_cycle_deg_three_unique hdeg4 hmin hi hk hend hu).2.2 w huw
      · push Not at hend
        exact (internal_on_cycle_deg_four_unique hdeg4 hmin hi hk huP hend.1 hend.2 hu).2.2 w huw
    rcases hedge with hP | hC
    · exact (hspan w).mp (Walk.snd_mem_support_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph P.walk).mp hP))
    · exact Walk.snd_mem_support_of_mem_edges C.walk ((Walk.mem_edges_toSubgraph C.walk).mp hC)
  have hno_third : ∀ u ∈ pieceSupport D[k.val], ∀ m : Fin D.length, m ≠ i → m ≠ k →
      u ∉ pieceSupport D[m.val] := by
    intro u hu m hmi hmk
    rw [hk, pieceSupport_cycle] at hu
    have huP : u ∈ P.walk.support := (hspan u).mpr hu
    by_cases hend : u = P.fst ∨ u = P.snd
    · exact (endpoint_on_cycle_deg_three_unique hdeg4 hmin hi hk hend hu).2.1 m hmi hmk
    · push Not at hend
      exact (internal_on_cycle_deg_four_unique hdeg4 hmin hi hk huP hend.1 hend.2 hu).2.1 m hmi hmk
  have hlen2 : D.length = 2 := length_eq_two_of_sealed_pair hconn hmin.decomp hik hclosed hno_third
  have hpos : 0 < cycleCount D := (cycleCount_pos_iff D).mpr ⟨k, C, hk⟩
  have hlenB : D.length = B := minimal_no_spare_slot hmin hpos
  omega

/-- **Theorem 7 (`no_spanning_cycle_cycle_pair_delta4`):**
In ANY connected `Δ(G) ≤ 4` graph `G` with `3 ≤ B` (e.g. `6 ≤ |V|` at `B ≥ |V|/2`, or `|V| = 5` at
`B = 3`), in ANY `IsMinCycleDecomp G B D`, NO two distinct cycles `C₁, C₂ ∈ D` can share the exact
same vertex set (`∀ v, v ∈ C₁.walk.support ↔ v ∈ C₂.walk.support`)!
(In particular, rules out `K₅ = C₅ ∪ C₅` inside any connected `Δ ≤ 4` graph with `6 ≤ |V|`!) -/
theorem no_spanning_cycle_cycle_pair_delta4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} (hB3 : 3 ≤ B)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} (hik : i ≠ k) {C₁ C₂ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hk : D[k.val] = Piece.cycle C₂)
    (hspan : ∀ v : V, v ∈ C₁.walk.support ↔ v ∈ C₂.walk.support) :
    False := by
  have hclosed : ∀ u ∈ pieceSupport D[k.val], ∀ w : V, G.Adj u w → w ∈ pieceSupport D[k.val] := by
    intro u hu w huw
    rw [hk, pieceSupport_cycle] at hu ⊢
    have hu1 : u ∈ C₁.walk.support := (hspan u).mpr hu
    rcases (cycle_on_cycle_deg_four_unique hdeg4 hmin hik hi hk hu1 hu).2.2 w huw with h1 | h2
    · exact (hspan w).mp (Walk.snd_mem_support_of_mem_edges C₁.walk ((Walk.mem_edges_toSubgraph C₁.walk).mp h1))
    · exact Walk.snd_mem_support_of_mem_edges C₂.walk ((Walk.mem_edges_toSubgraph C₂.walk).mp h2)
  have hno_third : ∀ u ∈ pieceSupport D[k.val], ∀ m : Fin D.length, m ≠ i → m ≠ k →
      u ∉ pieceSupport D[m.val] := by
    intro u hu m hmi hmk
    rw [hk, pieceSupport_cycle] at hu
    exact (cycle_on_cycle_deg_four_unique hdeg4 hmin hik hi hk ((hspan u).mpr hu) hu).2.1 m hmi hmk
  have hlen2 : D.length = 2 := length_eq_two_of_sealed_pair hconn hmin.decomp hik hclosed hno_third
  have hpos : 0 < cycleCount D := (cycleCount_pos_iff D).mpr ⟨k, C₂, hk⟩
  have hlenB : D.length = B := minimal_no_spare_slot hmin hpos
  omega

end Erdos583.C1Delta4VertexLock
