import C3CycleKillExt
import C6LovaszExtremal

/-!
# Erdős Problem 583 — Universal `C₃` & `C₄` Path-Touch Exclusion in Minimal-Cycle Decompositions (Coworker 3)

Using `C3CycleKill.cycle_path_first_hit_split` (`S1`) and
`C3CycleKillExt.cycle_path_first_hit_posa` (`S4_master`), proves **for ALL graphs `G` of ALL
maximum degrees `Δ`** (powering BOTH `H1` [`Δ ≤ 5`] and `H2` [`Δ ≥ 6`]):

1. **`first_hit_neighbor_pred_in_cycle`** (First-Hit Blocking Theorem):
   If a simple path `P` touches an edge-disjoint simple cycle `c` and `P ∪ c` is not splittable
   into two edge-disjoint simple paths (`NotTwoPathSplittable P c`), then at the first hit `u₁` of
   `P` on `c`, for EVERY `c`-neighbor `v₁` of `u₁`:
   - `v₁` lies strictly after `u₁` on `P`, and
   - the `P`-predecessor `w` of `v₁` satisfies `w ∈ c.support`, `w ≠ v₁`, `s(w, v₁) ∉ c.edges`, and
     `q.support.idxOf w < q.support.idxOf v₁` (where `q = P.walk.dropUntil u₁ hu₁`).
2. **`no_path_touches_C3_of_S1_S4master`** (`c.length = 3` ⇒ `P.walk.support.Disjoint c.support`).
3. **`no_path_touches_C4_of_S1_S4master`** (`c.length = 4` ⇒ `P.walk.support.Disjoint c.support`).
4. **`five_le_cycle_length_of_path_touch`** (`¬P.walk.support.Disjoint c.support → 5 ≤ c.length`).
5. **Direct `C6LovaszExtremal.IsMinCycleDecomp` bridges:**
   `minimal_no_S4_master`, `minimal_notTwoPathSplittable`, `minimal_no_path_touches_C3`,
   `minimal_no_path_touches_C4`, and `minimal_five_le_cycle_length_of_path_touch`.
6. **Bonus `Δ ≤ 4` Structural Closure (`internal_hit_edges_in_union_of_deg_le_four`):**
   If `deg_G(v) ≤ 4` and `v` is an internal vertex of `P` lying on edge-disjoint cycle `c`, then
   EVERY edge of `G` incident to `v` lies in `P.edgeSet ∪ c.edgeSet` (zero external edges!).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C6LovaszFull Erdos583.C6LovaszExtremal
  Erdos583.C3CycleKill Erdos583.C3CycleKillExt

namespace Erdos583.C3MinCycleStruct

/-! ## 1. Pair-Level Non-Splittability & `IsMinCycleDecomp` Bridge -/

/-- `P ∪ c` cannot be decomposed into two edge-disjoint simple paths. -/
def NotTwoPathSplittable {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) {v₀ : V} (c : G.Walk v₀ v₀) : Prop :=
  ¬∃ (P₁ P₂ : PathPiece G),
    Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
    P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet

/-- In any minimal-cycle decomposition `IsMinCycleDecomp G B D`, no `(path, cycle)` pair can be
split into two edge-disjoint simple paths. -/
theorem minimal_notTwoPathSplittable {V : Type*} {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C) :
    NotTwoPathSplittable P C.walk := by
  rintro ⟨P₁, P₂, h12, hcov⟩
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path P₁) (Piece.path P₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- Switch `S4_master` (`cycle_path_first_hit_posa`) is forbidden in any `IsMinCycleDecomp`. -/
theorem minimal_no_S4_master {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {u₁ w v₁ : V} (pA : G.Walk P.fst u₁) (pH : G.Walk u₁ w) (h_wv₁ : G.Adj w v₁)
    (pB : G.Walk v₁ P.snd)
    (hP_eq : P.walk = pA.append (pH.append (Walk.cons h_wv₁ pB)))
    (hA_first : ∀ z ∈ pA.support, z ∈ C.walk.support → z = u₁)
    (he : s(u₁, v₁) ∈ C.walk.edges) (hw_not : w ∉ C.walk.support) :
    False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
    cycle_path_first_hit_posa P C.walk C.isCycle pA pH h_wv₁ pB hP_eq hdisj hA_first he hw_not
  exact minimal_notTwoPathSplittable hmin hij hi hj ⟨P₁, P₂, h12, hcov⟩

/-! ## 2. Path-Predecessor Splitting & First-Hit Blocking Theorem -/

/-- Any walk `q : u ⇝ b` containing a vertex `v ≠ u` splits immediately before `v` as
`q = pH ++ (w → v) ++ pB`. -/
private lemma split_walk_before_vertex {V : Type*} {G : SimpleGraph V} {u b v : V}
    (q : G.Walk u b) (hv : v ∈ q.support) (hvu : v ≠ u) :
    ∃ (w : V) (pH : G.Walk u w) (h_wv : G.Adj w v) (pB : G.Walk v b),
      q = pH.append (Walk.cons h_wv pB) := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact absurd hv hvu
  | @cons u' y b' h_uy rest ih =>
    by_cases hvy : v = y
    · subst hvy
      exact ⟨u', Walk.nil, h_uy, rest, rfl⟩
    · rw [Walk.support_cons, List.mem_cons] at hv
      have hv_rest : v ∈ rest.support := hv.resolve_left hvu
      obtain ⟨w, pH', h_wv, pB, hrest⟩ := ih hv_rest hvy
      exact ⟨w, Walk.cons h_uy pH', h_wv, pB, by rw [Walk.cons_append, ← hrest]⟩

/-- On a simple path `q = pH ++ (w → v) ++ pB`, the index of `w` in `q.support` is strictly less
than the index of `v` in `q.support`. -/
private lemma idxOf_lt_of_append_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u w v b : V} {pH : G.Walk u w} {h_wv : G.Adj w v} {pB : G.Walk v b}
    (hq : (pH.append (Walk.cons h_wv pB)).IsPath) :
    (pH.append (Walk.cons h_wv pB)).support.idxOf w <
      (pH.append (Walk.cons h_wv pB)).support.idxOf v := by
  have hsupp : (pH.append (Walk.cons h_wv pB)).support = pH.support ++ pB.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hnd := hq.support_nodup
  rw [hsupp, List.nodup_append] at hnd
  have hw_in : w ∈ pH.support := Walk.end_mem_support pH
  have hv_not : v ∉ pH.support := fun hvH =>
    hnd.2.2 v hvH v (Walk.start_mem_support pB) rfl
  rw [hsupp, List.idxOf_append_of_mem hw_in, List.idxOf_append_of_notMem hv_not]
  have hlt : pH.support.idxOf w < pH.support.length := List.idxOf_lt_length_of_mem hw_in
  omega

/-- **First-Hit Blocking Theorem (`S1 + S4_master`):**
Suppose `P` is a simple path, `c` is an edge-disjoint simple cycle, `NotTwoPathSplittable P c`,
and `u₁` is the first hit of `P` on `c`. Then for ANY `c`-neighbor `v₁` of `u₁`
(`s(u₁, v₁) ∈ c.edges`), `v₁` lies strictly after `u₁` on `P`, and the `P`-predecessor `w` of `v₁`
satisfies:
- `w ∈ c.support`,
- `w ≠ v₁`,
- `s(w, v₁) ∉ c.edges`, and
- `(P.walk.dropUntil u₁ hu₁).support.idxOf w < (P.walk.dropUntil u₁ hu₁).support.idxOf v₁`! -/
theorem first_hit_neighbor_pred_in_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u₁ v₁ : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hns : NotTwoPathSplittable P c)
    (hu₁ : u₁ ∈ P.walk.support)
    (hfirst : ∀ z ∈ (P.walk.takeUntil u₁ hu₁).support, z ∈ c.support → z = u₁)
    (he : s(u₁, v₁) ∈ c.edges) :
    ∃ w : V,
      w ∈ c.support ∧
      w ≠ v₁ ∧
      s(w, v₁) ∉ c.edges ∧
      (P.walk.dropUntil u₁ hu₁).support.idxOf w <
        (P.walk.dropUntil u₁ hu₁).support.idxOf v₁ := by
  -- Step 1: `S1` forces `v₁ ∈ (P.walk.dropUntil u₁ hu₁).support`
  have hv₁_drop : v₁ ∈ (P.walk.dropUntil u₁ hu₁).support := by
    by_contra hv₁_not
    obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
      cycle_path_first_hit_split P c hc hdisj hu₁ hfirst he hv₁_not
    exact hns ⟨P₁, P₂, h12, hcov⟩
  -- Step 2: `v₁ ≠ u₁` because `s(u₁, v₁) ∈ c.edges`
  have h_adj : G.Adj u₁ v₁ := c.adj_of_mem_edges he
  have hv₁_ne : v₁ ≠ u₁ := h_adj.ne.symm
  -- Step 3: Split `q = P.walk.dropUntil u₁ hu₁` immediately before `v₁`
  obtain ⟨w, pH, h_wv₁, pB, hq_eq⟩ :=
    split_walk_before_vertex (P.walk.dropUntil u₁ hu₁) hv₁_drop hv₁_ne
  have hP_eq : P.walk = (P.walk.takeUntil u₁ hu₁).append (pH.append (Walk.cons h_wv₁ pB)) := by
    rw [← hq_eq, Walk.take_spec]
  -- Step 4: `S4_master` forces `w ∈ c.support`!
  have hw_in_c : w ∈ c.support := by
    by_contra hw_not
    obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
      cycle_path_first_hit_posa P c hc (P.walk.takeUntil u₁ hu₁) pH h_wv₁ pB hP_eq
        hdisj hfirst he hw_not
    exact hns ⟨P₁, P₂, h12, hcov⟩
  -- Step 5: `s(w, v₁) ∈ P.walk.edges` ⇒ `s(w, v₁) ∉ c.edges` by `hdisj`
  have hwv₁_in_P : s(w, v₁) ∈ P.walk.toSubgraph.edgeSet := by
    rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_append, Walk.edges_cons]
    simp
  have hwv₁_not_c : s(w, v₁) ∉ c.edges := fun hmem =>
    Set.disjoint_left.mp hdisj hwv₁_in_P ((Walk.mem_edges_toSubgraph c).mpr hmem)
  -- Step 6: `idxOf w < idxOf v₁` on `P.walk.dropUntil u₁ hu₁`
  have hq_path : (pH.append (Walk.cons h_wv₁ pB)).IsPath := by
    have h := P.isPath
    rw [hP_eq] at h
    exact h.of_append_right
  have hidx : (P.walk.dropUntil u₁ hu₁).support.idxOf w <
      (P.walk.dropUntil u₁ hu₁).support.idxOf v₁ := by
    rw [hq_eq]
    exact idxOf_lt_of_append_cons hq_path
  exact ⟨w, hw_in_c, h_wv₁.ne, hwv₁_not_c, hidx⟩

/-! ## 3. Universal `C₃` and `C₄` Path-Touch Exclusion Theorems (All `Δ`!) -/

/-- **`C₃` Exclusion (`no_path_touches_C3_of_S1_S4master`):**
For ANY graph `G` (any `Δ`), if `P` is a simple path and `c` is an edge-disjoint triangle
(`c.length = 3`) with `NotTwoPathSplittable P c`, then `P` and `c` are **vertex-disjoint**! -/
theorem no_path_touches_C3_of_S1_S4master {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hlen : c.length = 3)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hns : NotTwoPathSplittable P c) :
    P.walk.support.Disjoint c.support := by
  intro x hxP hxC
  obtain ⟨u₁, hu₁P, hu₁C, hfirst⟩ :=
    exists_first_hit P.walk (fun z => z ∈ c.support) ⟨x, hxP, hxC⟩
  -- Rotate `c` to `u₁` and unpack its 3 edges explicitly: `u₁ → v₁ → v₂ → u₁`
  let c₁ : G.Walk u₁ u₁ := c.rotate u₁ hu₁C
  have hc₁_len : c₁.length = 3 := by
    simpa [c₁, Walk.length_rotate] using hlen
  have hc₁_supp : ∀ z : V, z ∈ c₁.support ↔ z ∈ c.support :=
    fun z => Walk.mem_support_rotate_iff c u₁ hu₁C
  have hc₁_edge : ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ c.edges := fun e => by
    rw [← Walk.mem_edges_toSubgraph, Walk.toSubgraph_rotate c hu₁C, Walk.mem_edges_toSubgraph]
  cases hc₁_eq : c₁ with
  | nil => simp [hc₁_eq] at hc₁_len
  | @cons _ v₁ _ h₁ r₁ =>
    cases hr₁ : r₁ with
    | nil => simp [hc₁_eq, hr₁] at hc₁_len
    | @cons _ v₂ _ h₂ r₂ =>
      cases hr₂ : r₂ with
      | nil => simp [hc₁_eq, hr₁, hr₂] at hc₁_len
      | @cons _ v₃ _ h₃ r₃ =>
        cases hr₃ : r₃ with
        | cons _ _ => simp [hc₁_eq, hr₁, hr₂, hr₃] at hc₁_len
        | nil =>
          -- Now `c₁ = u₁ → v₁ → v₂ → u₁` (`v₃ = u₁`)!
          have he_u₁v₁ : s(u₁, v₁) ∈ c.edges := (hc₁_edge _).mp (by simp [hc₁_eq])
          have he_v₁v₂ : s(v₁, v₂) ∈ c.edges := (hc₁_edge _).mp (by simp [hc₁_eq, hr₁])
          obtain ⟨w, hwC, hw_ne_v₁, hw_not_e, _⟩ :=
            first_hit_neighbor_pred_in_cycle P c hc hdisj hns hu₁P hfirst he_u₁v₁
          have hwC₁ : w ∈ c₁.support := (hc₁_supp w).mpr hwC
          rw [hc₁_eq, hr₁, hr₂, hr₃] at hwC₁
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hwC₁
          rcases hwC₁ with rfl | rfl | rfl | rfl
          · exact hw_not_e he_u₁v₁
          · exact hw_ne_v₁ rfl
          · exact hw_not_e (Sym2.eq_swap ▸ he_v₁v₂)
          · exact hw_not_e he_u₁v₁

/-- **`C₄` Exclusion (`no_path_touches_C4_of_S1_S4master`):**
For ANY graph `G` (any `Δ`), if `P` is a simple path and `c` is an edge-disjoint 4-cycle
(`c.length = 4`) with `NotTwoPathSplittable P c`, then `P` and `c` are **vertex-disjoint**! -/
theorem no_path_touches_C4_of_S1_S4master {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hlen : c.length = 4)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hns : NotTwoPathSplittable P c) :
    P.walk.support.Disjoint c.support := by
  intro x hxP hxC
  obtain ⟨u₁, hu₁P, hu₁C, hfirst⟩ :=
    exists_first_hit P.walk (fun z => z ∈ c.support) ⟨x, hxP, hxC⟩
  -- Rotate `c` to `u₁` and unpack its 4 edges explicitly: `u₁ → v₁ → z → v₂ → u₁`
  let c₁ : G.Walk u₁ u₁ := c.rotate u₁ hu₁C
  have hc₁_len : c₁.length = 4 := by
    simpa [c₁, Walk.length_rotate] using hlen
  have hc₁_supp : ∀ y : V, y ∈ c₁.support ↔ y ∈ c.support :=
    fun y => Walk.mem_support_rotate_iff c u₁ hu₁C
  have hc₁_edge : ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ c.edges := fun e => by
    rw [← Walk.mem_edges_toSubgraph, Walk.toSubgraph_rotate c hu₁C, Walk.mem_edges_toSubgraph]
  cases hc₁_eq : c₁ with
  | nil => simp [hc₁_eq] at hc₁_len
  | @cons _ v₁ _ h₁ r₁ =>
    cases hr₁ : r₁ with
    | nil => simp [hc₁_eq, hr₁] at hc₁_len
    | @cons _ z _ h₂ r₂ =>
      cases hr₂ : r₂ with
      | nil => simp [hc₁_eq, hr₁, hr₂] at hc₁_len
      | @cons _ v₂ _ h₃ r₃ =>
        cases hr₃ : r₃ with
        | nil => simp [hc₁_eq, hr₁, hr₂, hr₃] at hc₁_len
        | @cons _ v₄ _ h₄ r₄ =>
          cases hr₄ : r₄ with
          | cons _ _ => simp [hc₁_eq, hr₁, hr₂, hr₃, hr₄] at hc₁_len
          | nil =>
            -- Now `c₁ = u₁ → v₁ → z → v₂ → u₁` (`v₄ = u₁`)!
            have he_u₁v₁ : s(u₁, v₁) ∈ c.edges := (hc₁_edge _).mp (by simp [hc₁_eq])
            have he_v₁z : s(v₁, z) ∈ c.edges := (hc₁_edge _).mp (by simp [hc₁_eq, hr₁])
            have he_zv₂ : s(z, v₂) ∈ c.edges := (hc₁_edge _).mp (by simp [hc₁_eq, hr₁, hr₂])
            have he_v₂u₁ : s(v₂, u₁) ∈ c.edges := (hc₁_edge _).mp (by simp [hc₁_eq, hr₁, hr₂, hr₃])
            -- Apply First-Hit Blocking to BOTH `v₁` and `v₂`!
            obtain ⟨w₁, hw₁C, hw₁_ne, hw₁_not_e, hidx₁⟩ :=
              first_hit_neighbor_pred_in_cycle P c hc hdisj hns hu₁P hfirst he_u₁v₁
            obtain ⟨w₂, hw₂C, hw₂_ne, hw₂_not_e, hidx₂⟩ :=
              first_hit_neighbor_pred_in_cycle P c hc hdisj hns hu₁P hfirst (Sym2.eq_swap ▸ he_v₂u₁)
            -- `w₁ ∈ {u₁, v₁, z, v₂}` and non-adjacent to `v₁` on `c` ⇒ `w₁ = v₂`!
            have hw₁_eq : w₁ = v₂ := by
              have hmem : w₁ ∈ c₁.support := (hc₁_supp w₁).mpr hw₁C
              rw [hc₁_eq, hr₁, hr₂, hr₃, hr₄] at hmem
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl | rfl
              · exact absurd he_u₁v₁ hw₁_not_e
              · exact absurd rfl hw₁_ne
              · exact absurd (Sym2.eq_swap ▸ he_v₁z) hw₁_not_e
              · rfl
              · exact absurd he_u₁v₁ hw₁_not_e
            -- `w₂ ∈ {u₁, v₁, z, v₂}` and non-adjacent to `v₂` on `c` ⇒ `w₂ = v₁`!
            have hw₂_eq : w₂ = v₁ := by
              have hmem : w₂ ∈ c₁.support := (hc₁_supp w₂).mpr hw₂C
              rw [hc₁_eq, hr₁, hr₂, hr₃, hr₄] at hmem
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl | rfl
              · exact absurd (Sym2.eq_swap ▸ he_v₂u₁) hw₂_not_e
              · rfl
              · exact absurd he_zv₂ hw₂_not_e
              · exact absurd rfl hw₂_ne
              · exact absurd (Sym2.eq_swap ▸ he_v₂u₁) hw₂_not_e
            -- Contradiction: `idxOf v₂ < idxOf v₁` AND `idxOf v₁ < idxOf v₂`!
            rw [hw₁_eq] at hidx₁
            rw [hw₂_eq] at hidx₂
            omega

/-- **Universal `5 ≤ c.length` Lower Bound (`five_le_cycle_length_of_path_touch`):**
For ANY graph `G` (any `Δ`), if a simple path `P` and an edge-disjoint simple cycle `c` share a
vertex and `NotTwoPathSplittable P c`, then **`5 ≤ c.length`**! -/
theorem five_le_cycle_length_of_path_touch {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hns : NotTwoPathSplittable P c)
    (htouch : ¬P.walk.support.Disjoint c.support) :
    5 ≤ c.length := by
  have hge3 : 3 ≤ c.length := hc.three_le_length
  by_contra hlt
  have hcases : c.length = 3 ∨ c.length = 4 := by omega
  rcases hcases with h3 | h4
  · exact htouch (no_path_touches_C3_of_S1_S4master P c hc h3 hdisj hns)
  · exact htouch (no_path_touches_C4_of_S1_S4master P c hc h4 hdisj hns)

/-! ## 4. Direct `C6LovaszExtremal.IsMinCycleDecomp` Corollaries -/

/-- No path touches any `C₃` in a minimal-cycle decomposition (for ALL `Δ`!). -/
theorem minimal_no_path_touches_C3 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hlen : C.walk.length = 3) :
    P.walk.support.Disjoint C.walk.support := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  exact no_path_touches_C3_of_S1_S4master P C.walk C.isCycle hlen hdisj
    (minimal_notTwoPathSplittable hmin hij hi hj)

/-- No path touches any `C₄` in a minimal-cycle decomposition (for ALL `Δ`!). -/
theorem minimal_no_path_touches_C4 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hlen : C.walk.length = 4) :
    P.walk.support.Disjoint C.walk.support := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  exact no_path_touches_C4_of_S1_S4master P C.walk C.isCycle hlen hdisj
    (minimal_notTwoPathSplittable hmin hij hi hj)

/-- Every cycle touched by a path in a minimal-cycle decomposition has length `≥ 5` (for ALL `Δ`!). -/
theorem minimal_five_le_cycle_length_of_path_touch {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (htouch : ¬P.walk.support.Disjoint C.walk.support) :
    5 ≤ C.walk.length := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  exact five_le_cycle_length_of_path_touch P C.walk C.isCycle hdisj
    (minimal_notTwoPathSplittable hmin hij hi hj) htouch

/-! ## 5. Bonus `Δ ≤ 4` Degree-Saturation Lemma -/

/-- If `deg_G(v) ≤ 4` and `v` is an internal vertex of simple path `P` (`v ≠ P.fst`, `v ≠ P.snd`)
lying on an edge-disjoint simple cycle `c`, then **EVERY** edge of `G` incident to `v` lies in
`P.edgeSet ∪ c.edgeSet` (zero edges from `v` to any other piece in `G`!). -/
theorem internal_hit_edges_in_union_of_deg_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ v : V}
    (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hvP : v ∈ P.walk.support) (hv_ne1 : v ≠ P.fst) (hv_ne2 : v ≠ P.snd)
    (hvC : v ∈ c.support) (hdeg : G.degree v ≤ 4) :
    ∀ u : V, G.Adj v u →
      s(v, u) ∈ P.walk.toSubgraph.edgeSet ∨ s(v, u) ∈ c.toSubgraph.edgeSet := by
  classical
  -- `incEdges P.walk.toSubgraph v` is non-empty and even, hence has card `≥ 2`
  have hP_ge2 : 2 ≤ (incEdges P.walk.toSubgraph v).card := by
    obtain ⟨w, pH, h_wv, pB, hP_eq⟩ := split_walk_before_vertex P.walk hvP hv_ne1
    have heP : s(w, v) ∈ P.walk.edges := by
      rw [hP_eq, Walk.edges_append, Walk.edges_cons]; simp
    have hpos : 0 < (incEdges P.walk.toSubgraph v).card :=
      Finset.card_pos.mpr ⟨s(w, v), by simp [incEdges, heP]⟩
    obtain ⟨k, hk⟩ := even_incEdges_of_isPath_of_ne_endpoints P.isPath hv_ne1 hv_ne2
    omega
  -- `incEdges c.toSubgraph v` is non-empty and even, hence has card `≥ 2`
  have hC_ge2 : 2 ≤ (incEdges c.toSubgraph v).card := by
    let c₁ := c.rotate v hvC
    have hc₁_len : 3 ≤ c₁.length := by simpa [c₁, Walk.length_rotate] using hc.three_le_length
    have hpos : 0 < (incEdges c.toSubgraph v).card := by
      cases hc₁_eq : c₁ with
      | nil => simp [hc₁_eq] at hc₁_len
      | @cons _ y _ h_vy rest =>
        have heC : s(v, y) ∈ c.edges := by
          rw [← Walk.mem_edges_toSubgraph, ← Walk.toSubgraph_rotate c hvC, Walk.mem_edges_toSubgraph]
          change s(v, y) ∈ c₁.edges
          simp [hc₁_eq]
        exact Finset.card_pos.mpr ⟨s(v, y), by simp [incEdges, heC]⟩
    obtain ⟨k, hk⟩ := even_incEdges_of_isCycle hc v
    omega
  -- Both are disjoint subsets of `G.incidenceFinset v` (card = `G.degree v ≤ 4`)
  have hsubP : incEdges P.walk.toSubgraph v ⊆ G.incidenceFinset v := by
    intro e he
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨P.walk.toSubgraph.edgeSet_subset he.1, he.2⟩
  have hsubC : incEdges c.toSubgraph v ⊆ G.incidenceFinset v := by
    intro e he
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨c.toSubgraph.edgeSet_subset he.1, he.2⟩
  have hdisj_fin : Disjoint (incEdges P.walk.toSubgraph v) (incEdges c.toSubgraph v) := by
    rw [Finset.disjoint_left]
    intro e heP heC
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heP heC
    exact Set.disjoint_left.mp hdisj heP.1 heC.1
  have hcard_union : (incEdges P.walk.toSubgraph v ∪ incEdges c.toSubgraph v).card ≥
      (G.incidenceFinset v).card := by
    rw [Finset.card_union_of_disjoint hdisj_fin, G.card_incidenceFinset_eq_degree]
    omega
  have heq_fin : incEdges P.walk.toSubgraph v ∪ incEdges c.toSubgraph v = G.incidenceFinset v :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hsubP hsubC) hcard_union
  intro u hvu
  have hmem : s(v, u) ∈ incEdges P.walk.toSubgraph v ∪ incEdges c.toSubgraph v := by
    rw [heq_fin, SimpleGraph.mem_incidenceFinset]
    exact ⟨hvu, by simp⟩
  rw [Finset.mem_union] at hmem
  rcases hmem with hP | hC
  · exact Or.inl (by simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hP; exact hP.1)
  · exact Or.inr (by simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hC; exact hC.1)

end Erdos583.C3MinCycleStruct
