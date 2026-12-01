import C3Delta4Close

/-!
# Erdős Problem 583 — Complete `C₅` Contiguity Rigidity (ALL `Δ`) & `Δ ≤ 4` Two-Cycle Saturation (`C3C5Rigidity`) (Coworker 3)

Proves (zero `sorry`, zero warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **The 3 `C₅` Gap-Killing Switches (`C5_gap_split_1a`, `C5_gap_split_1b`, `C5_gap_split_2`):**
   Every non-contiguous traversal of a 5-cycle `c` by an edge-disjoint simple path `P` decomposes
   `P ∪ c` into two edge-disjoint simple paths with `endCount +2` ONLY at an outside gap vertex `g ∉ c`.
2. **`C5_contiguous_of_notTwoPathSplittable` & `minimal_C5_contiguous` (ALL `Δ`!):**
   If a simple path `P` touches an edge-disjoint 5-cycle `c` and `NotTwoPathSplittable P c`, then
   `P` visits **all 5 vertices of `c` contiguously** as a 4-edge chord-path (`pMid.length = 4`,
   `pMid.support ↔ c.support`, ZERO outside gaps!).
3. **`minimal_C5_at_most_two_external_edges_of_deg_le_four` (`Δ ≤ 4` Full `C₅` Lock!):**
   Combining `minimal_C5_contiguous` with `deg_le_four_contiguous_cycle_at_most_two_external_edges`,
   ANY 5-cycle `C` touched by a path `P` in a minimal-cycle decomposition of a `Δ ≤ 4` graph has
   **at most 2 external edges** leaving `C.walk.support` (sealed 2-edge `K₅ - e` block!).
4. **`Δ ≤ 4` Two-Cycle Saturation & Cut-Vertex Exclusion:**
   - `two_cycles_hit_edges_in_union_of_deg_le_four`: Every vertex in `c₁ ∩ c₂` has ZERO external edges.
   - `two_cycles_same_support_spanning_of_deg_le_four`: In a connected `Δ ≤ 4` graph, `c₁.support ↔ c₂.support`
     forces `c₁, c₂` to be **2 spanning Hamiltonian cycles** (`G = c₁ ∪ c₂`).
   - `two_cycles_diff_one_disconnects_of_deg_le_four`: If `c₁.support ⊆ c₂.support` with a unique
     vertex `z ∈ c₂ \ c₁`, then no edge of `G` connects `c₁.support` to `V \ c₂.support` (so `z`
     separates `c₁.support` from `V \ c₂.support` — impossible in any 2-connected graph unless
     `V = c₂.support`!).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C5CleanPair Erdos583.C6LovaszFull Erdos583.C6LovaszExtremal
  Erdos583.C3CycleKill Erdos583.C3CycleKillExt Erdos583.C3MinCycleStruct
  Erdos583.C3Delta4Close

namespace Erdos583.C3C5Rigidity

/-! ## 0. Shared Walk & `Fin 5` Helpers -/

private lemma isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact hdisj hx hy

private lemma edgeSet_append_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).toSubgraph.edgeSet = p.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]

private lemma edgeSet_reverse_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    p.reverse.toSubgraph.edgeSet = p.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]

private lemma edgeSet_cons_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).toSubgraph.edgeSet = insert s(u, v) p.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]

private lemma edgeSet_nil_eq {V : Type*} {G : SimpleGraph V} {u : V} :
    (Walk.nil : G.Walk u u).toSubgraph.edgeSet = ∅ := by
  ext e
  simp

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
      obtain ⟨w, pH', h_wv, pB, hrest⟩ := ih (hv.resolve_left hvu) hvy
      exact ⟨w, Walk.cons h_uy pH', h_wv, pB, by rw [Walk.cons_append, ← hrest]⟩

private lemma walk_nil_of_same_end {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsPath) : p = Walk.nil := by
  cases p with
  | nil => rfl
  | cons h' r' =>
    exfalso
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 (Walk.end_mem_support r')

private def embed5 {V : Type*} (a b c d e : V) : Fin 5 → V
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

private lemma embed5_injective {V : Type*} {a b c d e : V}
    (hnd : ([a, b, c, d, e] : List V).Nodup) : Function.Injective (embed5 a b c d e) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [embed5] at hij <;>
    first
    | rfl
    | exact absurd hij hnd.1.1 | exact absurd hij.symm hnd.1.1
    | exact absurd hij hnd.1.2.1 | exact absurd hij.symm hnd.1.2.1
    | exact absurd hij hnd.1.2.2.1 | exact absurd hij.symm hnd.1.2.2.1
    | exact absurd hij hnd.1.2.2.2 | exact absurd hij.symm hnd.1.2.2.2
    | exact absurd hij hnd.2.1.1 | exact absurd hij.symm hnd.2.1.1
    | exact absurd hij hnd.2.1.2.1 | exact absurd hij.symm hnd.2.1.2.1
    | exact absurd hij hnd.2.1.2.2 | exact absurd hij.symm hnd.2.1.2.2
    | exact absurd hij hnd.2.2.1.1 | exact absurd hij.symm hnd.2.2.1.1
    | exact absurd hij hnd.2.2.1.2 | exact absurd hij.symm hnd.2.2.1.2
    | exact absurd hij hnd.2.2.2 | exact absurd hij.symm hnd.2.2.2

private lemma sym2_embed5_ne {V : Type*} {a b c d e : V}
    (hnd : ([a, b, c, d, e] : List V).Nodup) {i j k l : Fin 5} (h : s(i, j) ≠ s(k, l)) :
    s(embed5 a b c d e i, embed5 a b c d e j) ≠
      s(embed5 a b c d e k, embed5 a b c d e l) := by
  intro heq
  exact h (Sym2.map.injective (embed5_injective hnd) (by simpa only [Sym2.map_mk] using heq))

/-- Reversing a `PathPiece` preserves `NotTwoPathSplittable` and `Disjoint` edge sets. -/
private def reversePiece {V : Type*} {G : SimpleGraph V} (P : PathPiece G) : PathPiece G :=
  ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩

private lemma notTwoPathSplittable_reverse {V : Type*} {G : SimpleGraph V}
    {v₀ : V} {P : PathPiece G} {c : G.Walk v₀ v₀} (hns : NotTwoPathSplittable P c) :
    NotTwoPathSplittable (reversePiece P) c := by
  rintro ⟨P₁, P₂, h12, hcov⟩
  rw [reversePiece, edgeSet_reverse_eq] at hcov
  exact hns ⟨P₁, P₂, h12, hcov⟩

/-! ## 1. The Three `C₅` Gap-Killing Switches (`1a`, `1b`, `2`) -/

/-- **Gap Split `1a`:**
For 5-cycle `c = (u₁ - v₁ - x - y - v₂ - u₁)` and edge-disjoint path
`P = pA(a ⇝ u₁) ++ (u₁ → x) ++ pG₁(x ⇝ g) ++ (g → y) ++ (y → v₁) ++ (v₁ → v₂) ++ pB(v₂ ⇝ b)`
with `g ∉ {u₁, v₁, x, y, v₂}`, replaces `{P, c}` by two edge-disjoint simple paths
`Q₁ = pA ++ (u₁→v₂→y→v₁→x) ++ pG₁ : a ⇝ g` and `Q₂ = (g→y→x→u₁→v₁→v₂) ++ pB : g ⇝ b`! -/
theorem C5_gap_split_1a {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u₁ v₁ x y v₂ g : V} (P : PathPiece G) (c : G.Walk v₀ v₀)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hc_edges : c.toSubgraph.edgeSet = {s(u₁, v₁), s(v₁, x), s(x, y), s(y, v₂), s(v₂, u₁)})
    (h_u₁v₁ : G.Adj u₁ v₁) (h_v₁x : G.Adj v₁ x) (h_xy : G.Adj x y)
    (h_yv₂ : G.Adj y v₂) (h_v₂u₁ : G.Adj v₂ u₁)
    (hnd5 : ([u₁, v₁, x, y, v₂] : List V).Nodup)
    (pA : G.Walk P.fst u₁) (h_u₁x : G.Adj u₁ x) (pG₁ : G.Walk x g) (h_gy : G.Adj g y)
    (h_yv₁ : G.Adj y v₁) (h_v₁v₂ : G.Adj v₁ v₂) (pB : G.Walk v₂ P.snd)
    (hP_eq : P.walk = pA.append (Walk.cons h_u₁x (pG₁.append
      (Walk.cons h_gy (Walk.cons h_yv₁ (Walk.cons h_v₁v₂ pB)))))) :
    ∃ (Q₁ Q₂ : PathPiece G),
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      ∀ z : V, endCount [Q₁, Q₂] z = endCount [P] z + (if z = g then 2 else 0) := by
  have hP_path := hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hrest1_path := hP_path.of_append_right
  have hrest2_path := hrest1_path.of_cons
  have hpG₁_path : pG₁.IsPath := hrest2_path.of_append_left
  have hpB_path : pB.IsPath := hrest2_path.of_append_right.of_cons.of_cons.of_cons
  -- Extract full vertex-support nodup of `P`
  have hsupp_P : P.walk.support = pA.support ++ pG₁.support ++ [y, v₁] ++ pB.support := by
    rw [hP_eq, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_append,
      Walk.support_cons, Walk.support_cons, Walk.support_cons, List.tail_cons]
    simp [List.append_assoc]
  have hndP : (pA.support ++ pG₁.support ++ [y, v₁] ++ pB.support).Nodup :=
    hsupp_P ▸ P.isPath.support_nodup
  -- Pairwise disjointness of the 4 blocks `pA`, `pG₁`, `{y, v₁}`, `pB`
  have hnd_blocks : pA.support.Disjoint pG₁.support ∧
      pA.support.Disjoint [y, v₁] ∧ pA.support.Disjoint pB.support ∧
      pG₁.support.Disjoint [y, v₁] ∧ pG₁.support.Disjoint pB.support ∧
      ([y, v₁] : List V).Disjoint pB.support := by
    simp only [List.nodup_append, List.mem_append] at hndP
    refine ⟨fun z h1 h2 => hndP.1.1.2.2 z h1 z h2 rfl,
      fun z h1 h2 => hndP.1.2.2 z (Or.inl h1) z h2 rfl,
      fun z h1 h2 => hndP.2.2 z (Or.inl (Or.inl h1)) z h2 rfl,
      fun z h1 h2 => hndP.1.2.2 z (Or.inr h1) z h2 rfl,
      fun z h1 h2 => hndP.2.2 z (Or.inl (Or.inr h1)) z h2 rfl,
      fun z h1 h2 => hndP.2.2 z (Or.inr h1) z h2 rfl⟩
  have hu₁_in_A : u₁ ∈ pA.support := Walk.end_mem_support pA
  have hx_in_G₁ : x ∈ pG₁.support := Walk.start_mem_support pG₁
  have hg_in_G₁ : g ∈ pG₁.support := Walk.end_mem_support pG₁
  have hv₂_in_B : v₂ ∈ pB.support := Walk.start_mem_support pB
  -- Build `Q₁ := pA ++ (u₁ → v₂ → y → v₁ → x) ++ pG₁ : P.fst ⇝ g`
  let mid₁ : G.Walk u₁ x :=
    Walk.cons h_v₂u₁.symm (Walk.cons h_yv₂.symm (Walk.cons h_yv₁ (Walk.cons h_v₁x Walk.nil)))
  have hmid₁_path : mid₁.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hn := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    simp [mid₁, Walk.support_cons, hn.1.1, hn.1.2.1, hn.1.2.2.1, hn.1.2.2.2,
      hn.2.1.1, Ne.symm hn.2.1.2.1, Ne.symm hn.2.1.2.2, Ne.symm hn.2.2.1.1,
      Ne.symm hn.2.2.1.2, Ne.symm hn.2.2.2]
  have hmid₁_G₁_path : (mid₁.append pG₁).IsPath := by
    refine isPath_append_of_disjoint hmid₁_path hpG₁_path ?_
    intro z hzM hzG
    have hz_in : z ∈ pG₁.support := List.mem_of_mem_tail hzG
    have hz_ne_x : z ≠ x := by
      have hnd := hpG₁_path.support_nodup
      rw [← Walk.cons_tail_support pG₁, List.nodup_cons] at hnd
      exact fun h => hnd.1 (h ▸ hzG)
    simp only [mid₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzM
    rcases hzM with rfl | rfl | rfl | rfl | rfl
    · exact hnd_blocks.1 hu₁_in_A hz_in
    · exact hnd_blocks.2.2.2.2.1 hz_in hv₂_in_B
    · exact hnd_blocks.2.2.2.1 hz_in (by simp)
    · exact hnd_blocks.2.2.2.1 hz_in (by simp)
    · exact hz_ne_x rfl
  have hQ₁_path : (pA.append (mid₁.append pG₁)).IsPath := by
    refine isPath_append_of_disjoint hpA_path hmid₁_G₁_path ?_
    intro z hzA hzR
    dsimp only [mid₁] at hzR
    rw [Walk.support_append, Walk.support_cons, List.cons_append, List.tail_cons, List.mem_append] at hzR
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzR
    rcases hzR with (rfl | rfl | rfl | rfl) | hzG
    · exact hnd_blocks.2.2.1 hzA hv₂_in_B
    · exact hnd_blocks.2.1 hzA (by simp)
    · exact hnd_blocks.2.1 hzA (by simp)
    · exact hnd_blocks.1 hzA hx_in_G₁
    · exact hnd_blocks.1 hzA (List.mem_of_mem_tail hzG)
  have hne₁ : P.fst ≠ g := fun h => hnd_blocks.1 (h ▸ Walk.start_mem_support pA) hg_in_G₁
  let Q₁ : PathPiece G := ⟨P.fst, g, pA.append (mid₁.append pG₁), hQ₁_path, hne₁⟩
  -- Build `Q₂ := (g → y → x → u₁ → v₁ → v₂) ++ pB : g ⇝ P.snd`
  let head₂ : G.Walk g v₂ :=
    Walk.cons h_gy (Walk.cons h_xy.symm (Walk.cons h_u₁x.symm (Walk.cons h_u₁v₁ (Walk.cons h_v₁v₂ Walk.nil))))
  have hhead₂_path : head₂.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hn := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    have hg_ne_y : g ≠ y := fun h => hnd_blocks.2.2.2.1 hg_in_G₁ (h ▸ by simp)
    have hg_ne_x : g ≠ x := fun h => by
      have : s(x, y) ∈ P.walk.toSubgraph.edgeSet := by
        rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_cons, Walk.edges_append,
          Walk.edges_cons]
        simp [h]
      exact Set.disjoint_left.mp hdisj this (by rw [hc_edges]; simp)
    have hg_ne_u₁ : g ≠ u₁ := fun h => hnd_blocks.1 hu₁_in_A (h ▸ hg_in_G₁)
    have hg_ne_v₁ : g ≠ v₁ := fun h => hnd_blocks.2.2.2.1 hg_in_G₁ (h ▸ by simp)
    have hg_ne_v₂ : g ≠ v₂ := fun h => hnd_blocks.2.2.2.2.1 hg_in_G₁ (h ▸ hv₂_in_B)
    simp [head₂, Walk.support_cons, hg_ne_y, hg_ne_x, hg_ne_u₁, hg_ne_v₁, hg_ne_v₂,
      hn.1.1, hn.1.2.2.2, hn.2.1.2.2, hn.2.2.1.2, hn.2.2.2,
      Ne.symm hn.1.2.1, Ne.symm hn.1.2.2.1, Ne.symm hn.2.1.1, Ne.symm hn.2.1.2.1,
      Ne.symm hn.2.2.1.1]
  have hQ₂_path : (head₂.append pB).IsPath := by
    refine isPath_append_of_disjoint hhead₂_path hpB_path ?_
    intro z hzH hzB
    have hz_in : z ∈ pB.support := List.mem_of_mem_tail hzB
    have hz_ne_v₂ : z ≠ v₂ := by
      have hnd := hpB_path.support_nodup
      rw [← Walk.cons_tail_support pB, List.nodup_cons] at hnd
      exact fun h => hnd.1 (h ▸ hzB)
    simp only [head₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzH
    rcases hzH with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnd_blocks.2.2.2.2.1 hg_in_G₁ hz_in
    · exact hnd_blocks.2.2.2.2.2 (by simp) hz_in
    · exact hnd_blocks.2.2.2.2.1 hx_in_G₁ hz_in
    · exact hnd_blocks.2.2.1 hu₁_in_A hz_in
    · exact hnd_blocks.2.2.2.2.2 (by simp) hz_in
    · exact hz_ne_v₂ rfl
  have hne₂ : g ≠ P.snd := fun h => hnd_blocks.2.2.2.2.1 hg_in_G₁ (h ▸ Walk.end_mem_support pB)
  let Q₂ : PathPiece G := ⟨g, P.snd, head₂.append pB, hQ₂_path, hne₂⟩
  -- Edge decompositions
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ pG₁.toSubgraph.edgeSet ∪ pB.toSubgraph.edgeSet ∪
        {s(u₁, x), s(g, y), s(y, v₁), s(v₁, v₂)} := by
    rw [hP_eq, edgeSet_append_eq, edgeSet_cons_eq, edgeSet_append_eq, edgeSet_cons_eq,
      edgeSet_cons_eq, edgeSet_cons_eq]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hA | rfl | hG | rfl | rfl | rfl | hB)
      · exact Or.inl (Or.inl (Or.inl hA))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl (Or.inr hG))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr hB)
    · rintro ((((hA | hG) | hB) | (rfl | rfl | rfl | rfl)))
      · exact Or.inl hA
      · exact Or.inr (Or.inr (Or.inl hG))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB)))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hQ₁_edge : Q₁.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ pG₁.toSubgraph.edgeSet ∪
        {s(v₂, u₁), s(y, v₂), s(y, v₁), s(v₁, x)} := by
    ext e
    simp only [Q₁, mid₁, edgeSet_append_eq, edgeSet_cons_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, edgeSet_nil_eq, Set.mem_empty_iff_false,
      or_false]
    constructor
    · rintro (hA | (rfl | rfl | rfl | rfl) | hG)
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr hG)
    · rintro ((hA | hG) | (rfl | rfl | rfl | rfl))
      · exact Or.inl hA
      · exact Or.inr (Or.inr hG)
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have hQ₂_edge : Q₂.walk.toSubgraph.edgeSet =
      pB.toSubgraph.edgeSet ∪ {s(g, y), s(x, y), s(u₁, x), s(u₁, v₁), s(v₁, v₂)} := by
    ext e
    simp only [Q₂, head₂, edgeSet_append_eq, edgeSet_cons_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, edgeSet_nil_eq, Set.mem_empty_iff_false,
      or_false]
    constructor
    · rintro ((rfl | rfl | rfl | rfl | rfl) | hB)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl hB
    · rintro (hB | (rfl | rfl | rfl | rfl | rfl))
      · exact Or.inr hB
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hP_nd := hP_path.isTrail.edges_nodup
  rw [Walk.edges_append, Walk.edges_cons, Walk.edges_append, Walk.edges_cons, Walk.edges_cons,
    Walk.edges_cons] at hP_nd
  -- Pull clean disjointness facts between P-edges from `hP_nd`
  have hP_subA : pA.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inl (Or.inl h))
  have hP_subG : pG₁.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inl (Or.inr h))
  have hP_subB : pB.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inr h)
  have hu₁x_inP : s(u₁, x) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hgy_inP : s(g, y) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hyv₁_inP : s(y, v₁) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hv₁v₂_inP : s(v₁, v₂) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hu₁v₁_inC : s(u₁, v₁) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hv₁x_inC : s(v₁, x) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hxy_inC : s(x, y) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hyv₂_inC : s(y, v₂) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hv₂u₁_inC : s(v₂, u₁) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hA_not : ∀ e ∈ pA.toSubgraph.edgeSet,
      e ∉ pB.toSubgraph.edgeSet ∧ e ≠ s(g, y) ∧ e ≠ s(u₁, x) ∧ e ≠ s(v₁, v₂) := by
    intro e heA
    have hmA := (Walk.mem_edges_toSubgraph pA).mp heA
    have hdis := (List.nodup_append.mp hP_nd).2.2 e hmA e
    refine ⟨fun h => hdis (by simp [(Walk.mem_edges_toSubgraph pB).mp h]) rfl,
      fun h => hdis (by simp [h]) rfl,
      fun h => hdis (by simp [h]) rfl,
      fun h => hdis (by simp [h]) rfl⟩
  have hG_not : ∀ e ∈ pG₁.toSubgraph.edgeSet,
      e ∉ pB.toSubgraph.edgeSet ∧ e ≠ s(g, y) ∧ e ≠ s(u₁, x) ∧ e ≠ s(v₁, v₂) := by
    intro e heG
    have hmG := (Walk.mem_edges_toSubgraph pG₁).mp heG
    have h1 := (List.nodup_append.mp hP_nd).2.1
    rw [List.nodup_cons] at h1
    have h2 := (List.nodup_append.mp h1.2).2.2 e hmG e
    refine ⟨fun h => h2 (by simp [(Walk.mem_edges_toSubgraph pB).mp h]) rfl,
      fun h => h2 (by simp [h]) rfl,
      fun h => h1.1 (by simp [h ▸ hmG]),
      fun h => h2 (by simp [h]) rfl⟩
  have hyv₁_not : s(y, v₁) ∉ pB.toSubgraph.edgeSet ∧ s(y, v₁) ≠ s(g, y) ∧
      s(y, v₁) ≠ s(u₁, x) ∧ s(y, v₁) ≠ s(v₁, v₂) := by
    have h1 := (List.nodup_append.mp hP_nd).2.1
    rw [List.nodup_cons] at h1
    have h2 := (List.nodup_append.mp h1.2).2.1
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at h2
    refine ⟨fun h => h2.2.1 (by simp [(Walk.mem_edges_toSubgraph pB).mp h]),
      fun h => h2.1 (by simp [h]),
      fun h => h1.1 (by simp [h.symm]),
      fun h => h2.2.1 (by simp [h])⟩
  refine ⟨Q₁, Q₂, ?_, ?_, ?_⟩
  · rw [hQ₁_edge, hQ₂_edge, Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with (hA | hG) | (rfl | rfl | rfl | rfl)
    · rcases he2 with hB | h | h | h | h | h
      · exact (hA_not e hA).1 hB
      · exact (hA_not e hA).2.1 h
      · exact Set.disjoint_left.mp hdisj (hP_subA hA) (h ▸ hxy_inC)
      · exact (hA_not e hA).2.2.1 h
      · exact Set.disjoint_left.mp hdisj (hP_subA hA) (h ▸ hu₁v₁_inC)
      · exact (hA_not e hA).2.2.2 h
    · rcases he2 with hB | h | h | h | h | h
      · exact (hG_not e hG).1 hB
      · exact (hG_not e hG).2.1 h
      · exact Set.disjoint_left.mp hdisj (hP_subG hG) (h ▸ hxy_inC)
      · exact (hG_not e hG).2.2.1 h
      · exact Set.disjoint_left.mp hdisj (hP_subG hG) (h ▸ hu₁v₁_inC)
      · exact (hG_not e hG).2.2.2 h
    · rcases he2 with hB | h | h | h | h | h
      · exact Set.disjoint_left.mp hdisj (hP_subB hB) hv₂u₁_inC
      · exact Set.disjoint_left.mp hdisj (h ▸ hgy_inP) hv₂u₁_inC
      · exact sym2_embed5_ne hnd5 (i := 4) (j := 0) (k := 2) (l := 3) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hu₁x_inP) hv₂u₁_inC
      · exact sym2_embed5_ne hnd5 (i := 4) (j := 0) (k := 0) (l := 1) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hv₁v₂_inP) hv₂u₁_inC
    · rcases he2 with hB | h | h | h | h | h
      · exact Set.disjoint_left.mp hdisj (hP_subB hB) hyv₂_inC
      · exact Set.disjoint_left.mp hdisj (h ▸ hgy_inP) hyv₂_inC
      · exact sym2_embed5_ne hnd5 (i := 3) (j := 4) (k := 2) (l := 3) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hu₁x_inP) hyv₂_inC
      · exact sym2_embed5_ne hnd5 (i := 3) (j := 4) (k := 0) (l := 1) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hv₁v₂_inP) hyv₂_inC
    · rcases he2 with hB | h | h | h | h | h
      · exact hyv₁_not.1 hB
      · exact hyv₁_not.2.1 h
      · exact Set.disjoint_left.mp hdisj hyv₁_inP (h ▸ hxy_inC)
      · exact hyv₁_not.2.2.1 h
      · exact Set.disjoint_left.mp hdisj hyv₁_inP (h ▸ hu₁v₁_inC)
      · exact hyv₁_not.2.2.2 h
    · rcases he2 with hB | h | h | h | h | h
      · exact Set.disjoint_left.mp hdisj (hP_subB hB) hv₁x_inC
      · exact Set.disjoint_left.mp hdisj (h ▸ hgy_inP) hv₁x_inC
      · exact sym2_embed5_ne hnd5 (i := 1) (j := 2) (k := 2) (l := 3) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hu₁x_inP) hv₁x_inC
      · exact sym2_embed5_ne hnd5 (i := 1) (j := 2) (k := 0) (l := 1) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hv₁v₂_inP) hv₁x_inC
  · rw [hQ₁_edge, hQ₂_edge, hP_edges, hc_edges]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((hA | hG) | (rfl | rfl | rfl | rfl)) | (hB | rfl | rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hG)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr hB))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rintro ((((hA | hG) | hB) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inl (Or.inl hA))
      · exact Or.inl (Or.inl (Or.inr hG))
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
  · intro z
    simp only [endCount_cons, endCount_nil, add_zero, Q₁, Q₂]
    by_cases h1 : z = P.fst
    · subst h1; simp [P.ne_ends, hne₁]
    · by_cases h2 : z = P.snd
      · subst h2; simp [P.ne_ends.symm, hne₂.symm]
      · by_cases h3 : z = g
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

/-- **Gap Split `1b`:**
For 5-cycle `c = (u₁ - v₁ - x - y - v₂ - u₁)` and edge-disjoint path
`P = pA(a ⇝ u₁) ++ (u₁ → y) ++ (y → v₁) ++ pG₁(v₁ ⇝ g) ++ (g → x) ++ (x → v₂) ++ pB(v₂ ⇝ b)`,
replaces `{P, c}` by two edge-disjoint simple paths
`Q₁ = pA ++ (u₁→v₂→x→y→v₁) ++ pG₁ : a ⇝ g` and `Q₂ = (g→x→v₁→u₁→y→v₂) ++ pB : g ⇝ b`! -/
theorem C5_gap_split_1b {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u₁ v₁ x y v₂ g : V} (P : PathPiece G) (c : G.Walk v₀ v₀)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hc_edges : c.toSubgraph.edgeSet = {s(u₁, v₁), s(v₁, x), s(x, y), s(y, v₂), s(v₂, u₁)})
    (h_u₁v₁ : G.Adj u₁ v₁) (h_v₁x : G.Adj v₁ x) (h_xy : G.Adj x y)
    (h_yv₂ : G.Adj y v₂) (h_v₂u₁ : G.Adj v₂ u₁)
    (hnd5 : ([u₁, v₁, x, y, v₂] : List V).Nodup)
    (pA : G.Walk P.fst u₁) (h_u₁y : G.Adj u₁ y) (h_yv₁ : G.Adj y v₁) (pG₁ : G.Walk v₁ g)
    (h_gx : G.Adj g x) (h_xv₂ : G.Adj x v₂) (pB : G.Walk v₂ P.snd)
    (hP_eq : P.walk = pA.append (Walk.cons h_u₁y (Walk.cons h_yv₁
      (pG₁.append (Walk.cons h_gx (Walk.cons h_xv₂ pB)))))) :
    ∃ (Q₁ Q₂ : PathPiece G),
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      ∀ z : V, endCount [Q₁, Q₂] z = endCount [P] z + (if z = g then 2 else 0) := by
  have hP_path := hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hpG₁_path : pG₁.IsPath := hP_path.of_append_right.of_cons.of_cons.of_append_left
  have hpB_path : pB.IsPath := hP_path.of_append_right.of_cons.of_cons.of_append_right.of_cons.of_cons
  have hsupp_P : P.walk.support = pA.support ++ [y] ++ pG₁.support ++ [x] ++ pB.support := by
    rw [hP_eq, Walk.support_append, Walk.support_cons, Walk.support_cons, List.tail_cons,
      Walk.support_append, Walk.support_cons, Walk.support_cons, List.tail_cons]
    simp [List.append_assoc]
  have hndP : (pA.support ++ [y] ++ pG₁.support ++ [x] ++ pB.support).Nodup :=
    hsupp_P ▸ P.isPath.support_nodup
  have hdisj_all :
      y ∉ pA.support ∧ y ∉ pG₁.support ∧ y ∉ pB.support ∧
      x ∉ pA.support ∧ x ∉ pG₁.support ∧ x ∉ pB.support ∧
      pA.support.Disjoint pG₁.support ∧ pA.support.Disjoint pB.support ∧
      pG₁.support.Disjoint pB.support := by
    simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hndP
    refine ⟨fun h => hndP.1.1.1.2.2 y h y rfl rfl,
      fun h => hndP.1.1.2.2 y (Or.inr rfl) y h rfl,
      fun h => hndP.2.2 y (Or.inl (Or.inl (Or.inr rfl))) y h rfl,
      fun h => hndP.1.2.2 x (Or.inl (Or.inl h)) x rfl rfl,
      fun h => hndP.1.2.2 x (Or.inr h) x rfl rfl,
      fun h => hndP.2.2 x (Or.inr rfl) x h rfl,
      fun z h1 h2 => hndP.1.1.2.2 z (Or.inl h1) z h2 rfl,
      fun z h1 h2 => hndP.2.2 z (Or.inl (Or.inl (Or.inl h1))) z h2 rfl,
      fun z h1 h2 => hndP.2.2 z (Or.inl (Or.inr h1)) z h2 rfl⟩
  have hu₁_in_A : u₁ ∈ pA.support := Walk.end_mem_support pA
  have hv₁_in_G₁ : v₁ ∈ pG₁.support := Walk.start_mem_support pG₁
  have hg_in_G₁ : g ∈ pG₁.support := Walk.end_mem_support pG₁
  have hv₂_in_B : v₂ ∈ pB.support := Walk.start_mem_support pB
  -- Build `Q₁ := pA ++ (u₁ → v₂ → x → y → v₁) ++ pG₁ : P.fst ⇝ g`
  let mid₁ : G.Walk u₁ v₁ :=
    Walk.cons h_v₂u₁.symm (Walk.cons h_xv₂.symm (Walk.cons h_xy (Walk.cons h_yv₁ Walk.nil)))
  have hmid₁_path : mid₁.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hn := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    simp [mid₁, Walk.support_cons, hn.1.1, hn.1.2.1, hn.1.2.2.1, hn.1.2.2.2,
      hn.2.2.1.1, Ne.symm hn.2.1.1, Ne.symm hn.2.1.2.1, Ne.symm hn.2.1.2.2,
      Ne.symm hn.2.2.1.2, Ne.symm hn.2.2.2]
  have hmid₁_G₁_path : (mid₁.append pG₁).IsPath := by
    refine isPath_append_of_disjoint hmid₁_path hpG₁_path ?_
    intro z hzM hzG
    have hz_in : z ∈ pG₁.support := List.mem_of_mem_tail hzG
    have hz_ne_v₁ : z ≠ v₁ := by
      have hnd := hpG₁_path.support_nodup
      rw [← Walk.cons_tail_support pG₁, List.nodup_cons] at hnd
      exact fun h => hnd.1 (h ▸ hzG)
    simp only [mid₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzM
    rcases hzM with rfl | rfl | rfl | rfl | rfl
    · exact hdisj_all.2.2.2.2.2.2.1 hu₁_in_A hz_in
    · exact hdisj_all.2.2.2.2.2.2.2.2 hz_in hv₂_in_B
    · exact hdisj_all.2.2.2.2.1 hz_in
    · exact hdisj_all.2.1 hz_in
    · exact hz_ne_v₁ rfl
  have hQ₁_path : (pA.append (mid₁.append pG₁)).IsPath := by
    refine isPath_append_of_disjoint hpA_path hmid₁_G₁_path ?_
    intro z hzA hzR
    dsimp only [mid₁] at hzR
    rw [Walk.support_append, Walk.support_cons, List.cons_append, List.tail_cons, List.mem_append] at hzR
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzR
    rcases hzR with (rfl | rfl | rfl | rfl) | hzG
    · exact hdisj_all.2.2.2.2.2.2.2.1 hzA hv₂_in_B
    · exact hdisj_all.2.2.2.1 hzA
    · exact hdisj_all.1 hzA
    · exact hdisj_all.2.2.2.2.2.2.1 hzA hv₁_in_G₁
    · exact hdisj_all.2.2.2.2.2.2.1 hzA (List.mem_of_mem_tail hzG)
  have hne₁ : P.fst ≠ g := fun h => hdisj_all.2.2.2.2.2.2.1 (h ▸ Walk.start_mem_support pA) hg_in_G₁
  let Q₁ : PathPiece G := ⟨P.fst, g, pA.append (mid₁.append pG₁), hQ₁_path, hne₁⟩
  -- Build `Q₂ := (g → x → v₁ → u₁ → y → v₂) ++ pB : g ⇝ P.snd`
  let head₂ : G.Walk g v₂ :=
    Walk.cons h_gx (Walk.cons h_v₁x.symm (Walk.cons h_u₁v₁.symm (Walk.cons h_u₁y (Walk.cons h_yv₂ Walk.nil))))
  have hhead₂_path : head₂.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hn := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    have hg_ne_x : g ≠ x := fun h => hdisj_all.2.2.2.2.1 (h ▸ hg_in_G₁)
    have hg_ne_v₁ : g ≠ v₁ := fun h => by
      have : s(v₁, x) ∈ P.walk.toSubgraph.edgeSet := by
        rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_cons, Walk.edges_cons,
          Walk.edges_append, Walk.edges_cons]
        simp [h]
      exact Set.disjoint_left.mp hdisj this (by rw [hc_edges]; simp)
    have hg_ne_u₁ : g ≠ u₁ := fun h => hdisj_all.2.2.2.2.2.2.1 hu₁_in_A (h ▸ hg_in_G₁)
    have hg_ne_y : g ≠ y := fun h => hdisj_all.2.1 (h ▸ hg_in_G₁)
    have hg_ne_v₂ : g ≠ v₂ := fun h => hdisj_all.2.2.2.2.2.2.2.2 hg_in_G₁ (h ▸ hv₂_in_B)
    simp [head₂, Walk.support_cons, hg_ne_x, hg_ne_v₁, hg_ne_u₁, hg_ne_y, hg_ne_v₂,
      hn.1.2.2.1, hn.1.2.2.2, hn.2.1.2.1, hn.2.1.2.2,
      hn.2.2.1.1, hn.2.2.1.2, hn.2.2.2,
      Ne.symm hn.1.1, Ne.symm hn.1.2.1, Ne.symm hn.2.1.1]
  have hQ₂_path : (head₂.append pB).IsPath := by
    refine isPath_append_of_disjoint hhead₂_path hpB_path ?_
    intro z hzH hzB
    have hz_in : z ∈ pB.support := List.mem_of_mem_tail hzB
    have hz_ne_v₂ : z ≠ v₂ := by
      have hnd := hpB_path.support_nodup
      rw [← Walk.cons_tail_support pB, List.nodup_cons] at hnd
      exact fun h => hnd.1 (h ▸ hzB)
    simp only [head₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzH
    rcases hzH with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdisj_all.2.2.2.2.2.2.2.2 hg_in_G₁ hz_in
    · exact hdisj_all.2.2.2.2.2.1 hz_in
    · exact hdisj_all.2.2.2.2.2.2.2.2 hv₁_in_G₁ hz_in
    · exact hdisj_all.2.2.2.2.2.2.2.1 hu₁_in_A hz_in
    · exact hdisj_all.2.2.1 hz_in
    · exact hz_ne_v₂ rfl
  have hne₂ : g ≠ P.snd := fun h => hdisj_all.2.2.2.2.2.2.2.2 hg_in_G₁ (h ▸ Walk.end_mem_support pB)
  let Q₂ : PathPiece G := ⟨g, P.snd, head₂.append pB, hQ₂_path, hne₂⟩
  -- Edge decompositions
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ pG₁.toSubgraph.edgeSet ∪ pB.toSubgraph.edgeSet ∪
        {s(u₁, y), s(y, v₁), s(g, x), s(x, v₂)} := by
    rw [hP_eq, edgeSet_append_eq, edgeSet_cons_eq, edgeSet_cons_eq, edgeSet_append_eq,
      edgeSet_cons_eq, edgeSet_cons_eq]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hA | rfl | rfl | hG | rfl | rfl | hB)
      · exact Or.inl (Or.inl (Or.inl hA))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr hG))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr hB)
    · rintro ((((hA | hG) | hB) | (rfl | rfl | rfl | rfl)))
      · exact Or.inl hA
      · exact Or.inr (Or.inr (Or.inr (Or.inl hG)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB)))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hQ₁_edge : Q₁.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ pG₁.toSubgraph.edgeSet ∪
        {s(v₂, u₁), s(x, v₂), s(x, y), s(y, v₁)} := by
    ext e
    simp only [Q₁, mid₁, edgeSet_append_eq, edgeSet_cons_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, edgeSet_nil_eq, Set.mem_empty_iff_false,
      or_false]
    constructor
    · rintro (hA | (rfl | rfl | rfl | rfl) | hG)
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr hG)
    · rintro ((hA | hG) | (rfl | rfl | rfl | rfl))
      · exact Or.inl hA
      · exact Or.inr (Or.inr hG)
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have hQ₂_edge : Q₂.walk.toSubgraph.edgeSet =
      pB.toSubgraph.edgeSet ∪ {s(g, x), s(v₁, x), s(u₁, v₁), s(u₁, y), s(y, v₂)} := by
    ext e
    simp only [Q₂, head₂, edgeSet_append_eq, edgeSet_cons_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, edgeSet_nil_eq, Set.mem_empty_iff_false,
      or_false]
    constructor
    · rintro ((rfl | rfl | rfl | rfl | rfl) | hB)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl hB
    · rintro (hB | (rfl | rfl | rfl | rfl | rfl))
      · exact Or.inr hB
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hP_nd := hP_path.isTrail.edges_nodup
  rw [Walk.edges_append, Walk.edges_cons, Walk.edges_cons, Walk.edges_append, Walk.edges_cons,
    Walk.edges_cons] at hP_nd
  have hP_subA : pA.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inl (Or.inl h))
  have hP_subG : pG₁.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inl (Or.inr h))
  have hP_subB : pB.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inr h)
  have hu₁y_inP : s(u₁, y) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hyv₁_inP : s(y, v₁) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hgx_inP : s(g, x) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hxv₂_inP : s(x, v₂) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hu₁v₁_inC : s(u₁, v₁) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hv₁x_inC : s(v₁, x) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hxy_inC : s(x, y) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hyv₂_inC : s(y, v₂) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hv₂u₁_inC : s(v₂, u₁) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hA_not : ∀ e ∈ pA.toSubgraph.edgeSet,
      e ∉ pB.toSubgraph.edgeSet ∧ e ≠ s(g, x) ∧ e ≠ s(u₁, y) := by
    intro e heA
    have hmA := (Walk.mem_edges_toSubgraph pA).mp heA
    have hdis := (List.nodup_append.mp hP_nd).2.2 e hmA e
    refine ⟨fun h => hdis (by simp [(Walk.mem_edges_toSubgraph pB).mp h]) rfl,
      fun h => hdis (by simp [h]) rfl,
      fun h => hdis (by simp [h]) rfl⟩
  have hG_not : ∀ e ∈ pG₁.toSubgraph.edgeSet,
      e ∉ pB.toSubgraph.edgeSet ∧ e ≠ s(g, x) ∧ e ≠ s(u₁, y) := by
    intro e heG
    have hmG := (Walk.mem_edges_toSubgraph pG₁).mp heG
    have h1 := (List.nodup_append.mp hP_nd).2.1
    rw [List.nodup_cons, List.nodup_cons] at h1
    have h2 := (List.nodup_append.mp h1.2.2).2.2 e hmG e
    refine ⟨fun h => h2 (by simp [(Walk.mem_edges_toSubgraph pB).mp h]) rfl,
      fun h => h2 (by simp [h]) rfl,
      fun h => h1.1 (by simp [h ▸ hmG])⟩
  have hxv₂_not : s(x, v₂) ∉ pB.toSubgraph.edgeSet ∧ s(x, v₂) ≠ s(g, x) ∧ s(x, v₂) ≠ s(u₁, y) := by
    have h1 := (List.nodup_append.mp hP_nd).2.1
    rw [List.nodup_cons, List.nodup_cons] at h1
    have h2 := (List.nodup_append.mp h1.2.2).2.1
    rw [List.nodup_cons, List.nodup_cons] at h2
    refine ⟨fun h => h2.2.1 ((Walk.mem_edges_toSubgraph pB).mp h),
      fun h => h2.1 (by simp [h]),
      fun h => h1.1 (by simp [h.symm])⟩
  have hyv₁_not : s(y, v₁) ∉ pB.toSubgraph.edgeSet ∧ s(y, v₁) ≠ s(g, x) ∧ s(y, v₁) ≠ s(u₁, y) := by
    have h1 := (List.nodup_append.mp hP_nd).2.1
    rw [List.nodup_cons, List.nodup_cons] at h1
    refine ⟨fun h => h1.2.1 (by simp [(Walk.mem_edges_toSubgraph pB).mp h]),
      fun h => h1.2.1 (by simp [h]),
      fun h => h1.1 (by simp [h.symm])⟩
  refine ⟨Q₁, Q₂, ?_, ?_, ?_⟩
  · rw [hQ₁_edge, hQ₂_edge, Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with (hA | hG) | (rfl | rfl | rfl | rfl)
    · rcases he2 with hB | h | h | h | h | h
      · exact (hA_not e hA).1 hB
      · exact (hA_not e hA).2.1 h
      · exact Set.disjoint_left.mp hdisj (hP_subA hA) (h ▸ hv₁x_inC)
      · exact Set.disjoint_left.mp hdisj (hP_subA hA) (h ▸ hu₁v₁_inC)
      · exact (hA_not e hA).2.2 h
      · exact Set.disjoint_left.mp hdisj (hP_subA hA) (h ▸ hyv₂_inC)
    · rcases he2 with hB | h | h | h | h | h
      · exact (hG_not e hG).1 hB
      · exact (hG_not e hG).2.1 h
      · exact Set.disjoint_left.mp hdisj (hP_subG hG) (h ▸ hv₁x_inC)
      · exact Set.disjoint_left.mp hdisj (hP_subG hG) (h ▸ hu₁v₁_inC)
      · exact (hG_not e hG).2.2 h
      · exact Set.disjoint_left.mp hdisj (hP_subG hG) (h ▸ hyv₂_inC)
    · rcases he2 with hB | h | h | h | h | h
      · exact Set.disjoint_left.mp hdisj (hP_subB hB) hv₂u₁_inC
      · exact Set.disjoint_left.mp hdisj (h ▸ hgx_inP) hv₂u₁_inC
      · exact sym2_embed5_ne hnd5 (i := 4) (j := 0) (k := 1) (l := 2) (by decide) h
      · exact sym2_embed5_ne hnd5 (i := 4) (j := 0) (k := 0) (l := 1) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hu₁y_inP) hv₂u₁_inC
      · exact sym2_embed5_ne hnd5 (i := 4) (j := 0) (k := 3) (l := 4) (by decide) h
    · rcases he2 with hB | h | h | h | h | h
      · exact hxv₂_not.1 hB
      · exact hxv₂_not.2.1 h
      · exact Set.disjoint_left.mp hdisj hxv₂_inP (h ▸ hv₁x_inC)
      · exact Set.disjoint_left.mp hdisj hxv₂_inP (h ▸ hu₁v₁_inC)
      · exact hxv₂_not.2.2 h
      · exact Set.disjoint_left.mp hdisj hxv₂_inP (h ▸ hyv₂_inC)
    · rcases he2 with hB | h | h | h | h | h
      · exact Set.disjoint_left.mp hdisj (hP_subB hB) hxy_inC
      · exact Set.disjoint_left.mp hdisj (h ▸ hgx_inP) hxy_inC
      · exact sym2_embed5_ne hnd5 (i := 2) (j := 3) (k := 1) (l := 2) (by decide) h
      · exact sym2_embed5_ne hnd5 (i := 2) (j := 3) (k := 0) (l := 1) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hu₁y_inP) hxy_inC
      · exact sym2_embed5_ne hnd5 (i := 2) (j := 3) (k := 3) (l := 4) (by decide) h
    · rcases he2 with hB | h | h | h | h | h
      · exact hyv₁_not.1 hB
      · exact hyv₁_not.2.1 h
      · exact Set.disjoint_left.mp hdisj hyv₁_inP (h ▸ hv₁x_inC)
      · exact Set.disjoint_left.mp hdisj hyv₁_inP (h ▸ hu₁v₁_inC)
      · exact hyv₁_not.2.2 h
      · exact Set.disjoint_left.mp hdisj hyv₁_inP (h ▸ hyv₂_inC)
  · rw [hQ₁_edge, hQ₂_edge, hP_edges, hc_edges]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((hA | hG) | (rfl | rfl | rfl | rfl)) | (hB | rfl | rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hG)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr hB))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rintro ((((hA | hG) | hB) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inl (Or.inl hA))
      · exact Or.inl (Or.inl (Or.inr hG))
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inl (Or.inr (Or.inl rfl))
  · intro z
    simp only [endCount_cons, endCount_nil, add_zero, Q₁, Q₂]
    by_cases h1 : z = P.fst
    · subst h1; simp [P.ne_ends, hne₁]
    · by_cases h2 : z = P.snd
      · subst h2; simp [P.ne_ends.symm, hne₂.symm]
      · by_cases h3 : z = g
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

/-- **Gap Split `2`:**
For 5-cycle `c = (u₁ - v₁ - x - y - v₂ - u₁)` and edge-disjoint path
`P = pA(a ⇝ u₁) ++ pG₁(u₁ ⇝ g) ++ (g → y) ++ (y → v₁) ++ (v₁ → v₂) ++ pM₂(v₂ ⇝ x) ++ pB(x ⇝ b)`
with `g ≠ u₁`, replaces `{P, c}` by two edge-disjoint simple paths
`Q₁ = pA ++ (u₁→v₂→v₁→x→y→g) : a ⇝ g` and `Q₂ = pG₁.reverse ++ (u₁→v₁→y→v₂) ++ pM₂ ++ pB : g ⇝ b`! -/
theorem C5_gap_split_2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u₁ v₁ x y v₂ g : V} (P : PathPiece G) (c : G.Walk v₀ v₀)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hc_edges : c.toSubgraph.edgeSet = {s(u₁, v₁), s(v₁, x), s(x, y), s(y, v₂), s(v₂, u₁)})
    (h_u₁v₁ : G.Adj u₁ v₁) (h_v₁x : G.Adj v₁ x) (h_xy : G.Adj x y)
    (h_yv₂ : G.Adj y v₂) (h_v₂u₁ : G.Adj v₂ u₁)
    (hnd5 : ([u₁, v₁, x, y, v₂] : List V).Nodup)
    (pA : G.Walk P.fst u₁) (pG₁ : G.Walk u₁ g) (hg_ne_u₁ : g ≠ u₁)
    (h_gy : G.Adj g y) (h_yv₁ : G.Adj y v₁) (h_v₁v₂ : G.Adj v₁ v₂)
    (pM₂ : G.Walk v₂ x) (pB : G.Walk x P.snd)
    (hP_eq : P.walk = pA.append (pG₁.append (Walk.cons h_gy
      (Walk.cons h_yv₁ (Walk.cons h_v₁v₂ (pM₂.append pB)))))) :
    ∃ (Q₁ Q₂ : PathPiece G),
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      ∀ z : V, endCount [Q₁, Q₂] z = endCount [P] z + (if z = g then 2 else 0) := by
  have hP_path := hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hrest1 := hP_path.of_append_right
  have hpG₁_path : pG₁.IsPath := hrest1.of_append_left
  have hpM₂B_path : (pM₂.append pB).IsPath := hrest1.of_append_right.of_cons.of_cons.of_cons
  have hsupp_P : P.walk.support = pA.support ++ pG₁.support.tail ++ [y, v₁] ++ (pM₂.append pB).support := by
    have htail : (pG₁.append (Walk.cons h_gy (Walk.cons h_yv₁ (Walk.cons h_v₁v₂ (pM₂.append pB))))).support.tail =
        pG₁.support.tail ++ y :: v₁ :: (pM₂.append pB).support := by
      rw [Walk.support_append, Walk.support_cons, Walk.support_cons, Walk.support_cons, List.tail_cons]
      conv_lhs => rw [← Walk.cons_tail_support pG₁]
      rw [List.cons_append, List.tail_cons]
    rw [hP_eq, Walk.support_append, htail]
    simp [List.append_assoc]
  have hndP : (pA.support ++ pG₁.support.tail ++ [y, v₁] ++ (pM₂.append pB).support).Nodup :=
    hsupp_P ▸ P.isPath.support_nodup
  have hblocks :
      pA.support.Disjoint pG₁.support.tail ∧
      pA.support.Disjoint [y, v₁] ∧ pA.support.Disjoint (pM₂.append pB).support ∧
      pG₁.support.tail.Disjoint [y, v₁] ∧ pG₁.support.tail.Disjoint (pM₂.append pB).support ∧
      ([y, v₁] : List V).Disjoint (pM₂.append pB).support := by
    simp only [List.nodup_append, List.mem_append] at hndP
    refine ⟨fun z h1 h2 => hndP.1.1.2.2 z h1 z h2 rfl,
      fun z h1 h2 => hndP.1.2.2 z (Or.inl h1) z h2 rfl,
      fun z h1 h2 => hndP.2.2 z (Or.inl (Or.inl h1)) z h2 rfl,
      fun z h1 h2 => hndP.1.2.2 z (Or.inr h1) z h2 rfl,
      fun z h1 h2 => hndP.2.2 z (Or.inl (Or.inr h1)) z h2 rfl,
      fun z h1 h2 => hndP.2.2 z (Or.inr h1) z h2 rfl⟩
  have hu₁_in_A : u₁ ∈ pA.support := Walk.end_mem_support pA
  have hg_in_G₁_tail : g ∈ pG₁.support.tail := by
    have hm := Walk.end_mem_support pG₁
    rw [← Walk.cons_tail_support pG₁, List.mem_cons] at hm
    exact hm.resolve_left hg_ne_u₁
  have hv₂_in_M₂B : v₂ ∈ (pM₂.append pB).support := Walk.start_mem_support _
  have hx_in_M₂B : x ∈ (pM₂.append pB).support := by
    rw [Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support pM₂)
  -- Build `Q₁ := pA ++ (u₁ → v₂ → v₁ → x → y → g) : P.fst ⇝ g`
  let tail₁ : G.Walk u₁ g :=
    Walk.cons h_v₂u₁.symm (Walk.cons h_v₁v₂.symm (Walk.cons h_v₁x (Walk.cons h_xy (Walk.cons h_gy.symm Walk.nil))))
  have htail₁_path : tail₁.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hn := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    have hg_ne_v₂ : g ≠ v₂ := fun h => hblocks.2.2.2.2.1 hg_in_G₁_tail (h ▸ hv₂_in_M₂B)
    have hg_ne_v₁ : g ≠ v₁ := fun h => hblocks.2.2.2.1 hg_in_G₁_tail (h ▸ by simp)
    have hg_ne_x : g ≠ x := fun h => hblocks.2.2.2.2.1 hg_in_G₁_tail (h ▸ hx_in_M₂B)
    have hg_ne_y : g ≠ y := fun h => hblocks.2.2.2.1 hg_in_G₁_tail (h ▸ by simp)
    simp [tail₁, Walk.support_cons, hg_ne_u₁.symm, hg_ne_v₂.symm, hg_ne_v₁.symm, hg_ne_x.symm, hg_ne_y.symm,
      hn.1.1, hn.1.2.1, hn.1.2.2.1, hn.1.2.2.2, hn.2.1.1, hn.2.1.2.1,
      hn.2.2.1.1, Ne.symm hn.2.1.2.2, Ne.symm hn.2.2.1.2, Ne.symm hn.2.2.2]
  have hQ₁_path : (pA.append tail₁).IsPath := by
    refine isPath_append_of_disjoint hpA_path htail₁_path ?_
    intro z hzA hzT
    simp only [tail₁, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hzT
    rcases hzT with rfl | rfl | rfl | rfl | rfl
    · exact hblocks.2.2.1 hzA hv₂_in_M₂B
    · exact hblocks.2.1 hzA (by simp)
    · exact hblocks.2.2.1 hzA hx_in_M₂B
    · exact hblocks.2.1 hzA (by simp)
    · exact hblocks.1 hzA hg_in_G₁_tail
  have hne₁ : P.fst ≠ g := fun h => hblocks.1 (h ▸ Walk.start_mem_support pA) hg_in_G₁_tail
  let Q₁ : PathPiece G := ⟨P.fst, g, pA.append tail₁, hQ₁_path, hne₁⟩
  -- Build `Q₂ := pG₁.reverse ++ (u₁ → v₁ → y → v₂) ++ (pM₂ ++ pB) : g ⇝ P.snd`
  let mid₂ : G.Walk u₁ v₂ := Walk.cons h_u₁v₁ (Walk.cons h_yv₁.symm (Walk.cons h_yv₂ Walk.nil))
  have hmid₂_path : mid₂.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hn := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    simp [mid₂, Walk.support_cons, hn.1.1, hn.1.2.2.1, hn.1.2.2.2, hn.2.1.2.1, hn.2.1.2.2, hn.2.2.2]
  have hmid₂_M₂B_path : (mid₂.append (pM₂.append pB)).IsPath := by
    refine isPath_append_of_disjoint hmid₂_path hpM₂B_path ?_
    intro z hzM hzR
    have hz_in : z ∈ (pM₂.append pB).support := List.mem_of_mem_tail hzR
    have hz_ne_v₂ : z ≠ v₂ := by
      have hnd := hpM₂B_path.support_nodup
      rw [← Walk.cons_tail_support (pM₂.append pB), List.nodup_cons] at hnd
      exact fun h => hnd.1 (h ▸ hzR)
    simp only [mid₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzM
    rcases hzM with rfl | rfl | rfl | rfl
    · exact hblocks.2.2.1 hu₁_in_A hz_in
    · exact hblocks.2.2.2.2.2 (by simp) hz_in
    · exact hblocks.2.2.2.2.2 (by simp) hz_in
    · exact hz_ne_v₂ rfl
  have hQ₂_path : (pG₁.reverse.append (mid₂.append (pM₂.append pB))).IsPath := by
    refine isPath_append_of_disjoint hpG₁_path.reverse hmid₂_M₂B_path ?_
    intro z hzG hzR
    rw [Walk.support_reverse, List.mem_reverse] at hzG
    dsimp only [mid₂] at hzR
    rw [Walk.support_append, Walk.support_cons, List.cons_append, List.tail_cons, List.mem_append] at hzR
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzR
    have hzG' : z = u₁ ∨ z ∈ pG₁.support.tail := by
      rw [← Walk.cons_tail_support pG₁, List.mem_cons] at hzG; exact hzG
    rcases hzG' with rfl | hzGt
    · rcases hzR with (rfl | rfl | rfl) | hzB
      · exact hblocks.2.1 hu₁_in_A (by simp)
      · exact hblocks.2.1 hu₁_in_A (by simp)
      · exact hblocks.2.2.1 hu₁_in_A hv₂_in_M₂B
      · exact hblocks.2.2.1 hu₁_in_A (List.mem_of_mem_tail hzB)
    · rcases hzR with (rfl | rfl | rfl) | hzB
      · exact hblocks.2.2.2.1 hzGt (by simp)
      · exact hblocks.2.2.2.1 hzGt (by simp)
      · exact hblocks.2.2.2.2.1 hzGt hv₂_in_M₂B
      · exact hblocks.2.2.2.2.1 hzGt (List.mem_of_mem_tail hzB)
  have hne₂ : g ≠ P.snd := fun h =>
    hblocks.2.2.2.2.1 hg_in_G₁_tail (h ▸ Walk.end_mem_support (pM₂.append pB))
  let Q₂ : PathPiece G := ⟨g, P.snd, pG₁.reverse.append (mid₂.append (pM₂.append pB)), hQ₂_path, hne₂⟩
  -- Edge decompositions
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ pG₁.toSubgraph.edgeSet ∪ (pM₂.append pB).toSubgraph.edgeSet ∪
        {s(g, y), s(y, v₁), s(v₁, v₂)} := by
    rw [hP_eq, edgeSet_append_eq, edgeSet_append_eq, edgeSet_cons_eq, edgeSet_cons_eq,
      edgeSet_cons_eq]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hA | hG | rfl | rfl | rfl | hMB)
      · exact Or.inl (Or.inl (Or.inl hA))
      · exact Or.inl (Or.inl (Or.inr hG))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr hMB)
    · rintro ((((hA | hG) | hMB) | (rfl | rfl | rfl)))
      · exact Or.inl hA
      · exact Or.inr (Or.inl hG)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hMB))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hQ₁_edge : Q₁.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ {s(v₂, u₁), s(v₁, v₂), s(v₁, x), s(x, y), s(g, y)} := by
    ext e
    simp only [Q₁, tail₁, edgeSet_append_eq, edgeSet_cons_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, edgeSet_nil_eq, Set.mem_empty_iff_false,
      or_false]
    constructor
    · rintro (hA | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl hA
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
    · rintro (hA | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl hA
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
  have hQ₂_edge : Q₂.walk.toSubgraph.edgeSet =
      pG₁.toSubgraph.edgeSet ∪ (pM₂.append pB).toSubgraph.edgeSet ∪
        {s(u₁, v₁), s(y, v₁), s(y, v₂)} := by
    ext e
    simp only [Q₂, mid₂, edgeSet_append_eq, edgeSet_reverse_eq, edgeSet_cons_eq, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, edgeSet_nil_eq,
      Set.mem_empty_iff_false, or_false]
    constructor
    · rintro (hG | (rfl | rfl | rfl) | hMB)
      · exact Or.inl (Or.inl hG)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr hMB)
    · rintro ((hG | hMB) | (rfl | rfl | rfl))
      · exact Or.inl hG
      · exact Or.inr (Or.inr hMB)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
  have hP_nd := hP_path.isTrail.edges_nodup
  rw [Walk.edges_append, Walk.edges_append, Walk.edges_cons, Walk.edges_cons, Walk.edges_cons] at hP_nd
  have hP_subA : pA.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inl (Or.inl h))
  have hP_subG : pG₁.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inl (Or.inr h))
  have hP_subMB : (pM₂.append pB).toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e h; exact Or.inl (Or.inr h)
  have hgy_inP : s(g, y) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hyv₁_inP : s(y, v₁) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hv₁v₂_inP : s(v₁, v₂) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hu₁v₁_inC : s(u₁, v₁) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hv₁x_inC : s(v₁, x) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hxy_inC : s(x, y) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hyv₂_inC : s(y, v₂) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hv₂u₁_inC : s(v₂, u₁) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hA_not : ∀ e ∈ pA.toSubgraph.edgeSet,
      e ∉ pG₁.toSubgraph.edgeSet ∧ e ∉ (pM₂.append pB).toSubgraph.edgeSet ∧ e ≠ s(y, v₁) := by
    intro e heA
    have hmA := (Walk.mem_edges_toSubgraph pA).mp heA
    have hdis := (List.nodup_append.mp hP_nd).2.2 e hmA e
    refine ⟨fun h => hdis (by simp [(Walk.mem_edges_toSubgraph pG₁).mp h]) rfl,
      fun h => by
        have hm := (Walk.mem_edges_toSubgraph (pM₂.append pB)).mp h
        exact hdis (List.mem_append.mpr (Or.inr
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))) rfl,
      fun h => hdis (by simp [h]) rfl⟩
  have hv₁v₂_not : s(v₁, v₂) ∉ pG₁.toSubgraph.edgeSet ∧
      s(v₁, v₂) ∉ (pM₂.append pB).toSubgraph.edgeSet ∧ s(v₁, v₂) ≠ s(y, v₁) := by
    have h1 := (List.nodup_append.mp hP_nd).2.1
    have hdis := (List.nodup_append.mp h1).2.2
    have h2 := (List.nodup_append.mp h1).2.1
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at h2
    refine ⟨fun h => hdis s(v₁, v₂) ((Walk.mem_edges_toSubgraph pG₁).mp h) s(v₁, v₂) (by simp) rfl,
      fun h => h2.2.2.1 ((Walk.mem_edges_toSubgraph (pM₂.append pB)).mp h),
      fun h => h2.2.1 (by simp [h.symm])⟩
  have hgy_not : s(g, y) ∉ pG₁.toSubgraph.edgeSet ∧
      s(g, y) ∉ (pM₂.append pB).toSubgraph.edgeSet ∧ s(g, y) ≠ s(y, v₁) := by
    have h1 := (List.nodup_append.mp hP_nd).2.1
    have hdis := (List.nodup_append.mp h1).2.2
    have h2 := (List.nodup_append.mp h1).2.1
    rw [List.nodup_cons] at h2
    refine ⟨fun h => hdis s(g, y) ((Walk.mem_edges_toSubgraph pG₁).mp h) s(g, y) (by simp) rfl,
      fun h => by
        have hm := (Walk.mem_edges_toSubgraph (pM₂.append pB)).mp h
        exact h2.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)),
      fun h => h2.1 (by simp [h])⟩
  refine ⟨Q₁, Q₂, ?_, ?_, ?_⟩
  · rw [hQ₁_edge, hQ₂_edge, Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with hA | rfl | rfl | rfl | rfl | rfl
    · rcases he2 with (hG | hMB) | (h | h | h)
      · exact (hA_not e hA).1 hG
      · exact (hA_not e hA).2.1 hMB
      · exact Set.disjoint_left.mp hdisj (hP_subA hA) (h ▸ hu₁v₁_inC)
      · exact (hA_not e hA).2.2 h
      · exact Set.disjoint_left.mp hdisj (hP_subA hA) (h ▸ hyv₂_inC)
    · rcases he2 with (hG | hMB) | (h | h | h)
      · exact Set.disjoint_left.mp hdisj (hP_subG hG) hv₂u₁_inC
      · exact Set.disjoint_left.mp hdisj (hP_subMB hMB) hv₂u₁_inC
      · exact sym2_embed5_ne hnd5 (i := 4) (j := 0) (k := 0) (l := 1) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hyv₁_inP) hv₂u₁_inC
      · exact sym2_embed5_ne hnd5 (i := 4) (j := 0) (k := 3) (l := 4) (by decide) h
    · rcases he2 with (hG | hMB) | (h | h | h)
      · exact hv₁v₂_not.1 hG
      · exact hv₁v₂_not.2.1 hMB
      · exact Set.disjoint_left.mp hdisj hv₁v₂_inP (h ▸ hu₁v₁_inC)
      · exact hv₁v₂_not.2.2 h
      · exact Set.disjoint_left.mp hdisj hv₁v₂_inP (h ▸ hyv₂_inC)
    · rcases he2 with (hG | hMB) | (h | h | h)
      · exact Set.disjoint_left.mp hdisj (hP_subG hG) hv₁x_inC
      · exact Set.disjoint_left.mp hdisj (hP_subMB hMB) hv₁x_inC
      · exact sym2_embed5_ne hnd5 (i := 1) (j := 2) (k := 0) (l := 1) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hyv₁_inP) hv₁x_inC
      · exact sym2_embed5_ne hnd5 (i := 1) (j := 2) (k := 3) (l := 4) (by decide) h
    · rcases he2 with (hG | hMB) | (h | h | h)
      · exact Set.disjoint_left.mp hdisj (hP_subG hG) hxy_inC
      · exact Set.disjoint_left.mp hdisj (hP_subMB hMB) hxy_inC
      · exact sym2_embed5_ne hnd5 (i := 2) (j := 3) (k := 0) (l := 1) (by decide) h
      · exact Set.disjoint_left.mp hdisj (h ▸ hyv₁_inP) hxy_inC
      · exact sym2_embed5_ne hnd5 (i := 2) (j := 3) (k := 3) (l := 4) (by decide) h
    · rcases he2 with (hG | hMB) | (h | h | h)
      · exact hgy_not.1 hG
      · exact hgy_not.2.1 hMB
      · exact Set.disjoint_left.mp hdisj hgy_inP (h ▸ hu₁v₁_inC)
      · exact hgy_not.2.2 h
      · exact Set.disjoint_left.mp hdisj hgy_inP (h ▸ hyv₂_inC)
  · rw [hQ₁_edge, hQ₂_edge, hP_edges, hc_edges]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((hA | rfl | rfl | rfl | rfl | rfl) | ((hG | hMB) | (rfl | rfl | rfl)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hG)))
      · exact Or.inl (Or.inl (Or.inr hMB))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rintro ((((hA | hG) | hMB) | (rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inl (Or.inl hG))
      · exact Or.inr (Or.inl (Or.inr hMB))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
  · intro z
    simp only [endCount_cons, endCount_nil, add_zero, Q₁, Q₂]
    by_cases h1 : z = P.fst
    · subst h1; simp [P.ne_ends, hne₁]
    · by_cases h2 : z = P.snd
      · subst h2; simp [P.ne_ends.symm, hne₂.symm]
      · by_cases h3 : z = g
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

/-! ## 2. Complete `C₅` Contiguity Theorem (`C5_contiguous_of_notTwoPathSplittable`) -/

/-- Helper: given a simple path `p : a ⇝ b` with `s(a, b) ∉ p.edges` and `a ≠ b`, `p` splits
immediately before `b` as `p = pG₁(a ⇝ g) ++ (g → b)` with `g ≠ a`! -/
private lemma split_non_edge_isPath {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hab : a ≠ b) (hnot : s(a, b) ∉ p.edges) :
    ∃ (g : V) (pG₁ : G.Walk a g) (h_gb : G.Adj g b),
      g ≠ a ∧ p = pG₁.append (Walk.cons h_gb Walk.nil) := by
  obtain ⟨g, pG₁, h_gb, pR, hp_eq⟩ := split_walk_before_vertex p (Walk.end_mem_support p) hab.symm
  have hpR_nil : pR = Walk.nil := walk_nil_of_same_end (hp_eq ▸ hp).of_append_right.of_cons
  rw [hpR_nil] at hp_eq
  have hga : g ≠ a := by
    intro hga
    subst hga
    have hpG₁_nil : pG₁ = Walk.nil := walk_nil_of_same_end (hp_eq ▸ hp).of_append_left
    rw [hpG₁_nil, Walk.nil_append] at hp_eq
    exact hnot (by rw [hp_eq]; simp)
  exact ⟨g, pG₁, h_gb, hga, hp_eq⟩

/-- **Complete `C₅` Contiguity Theorem (ALL `Δ`!):**
If a simple path `P` touches an edge-disjoint 5-cycle `c` (`c.length = 5`) and
`NotTwoPathSplittable P c`, then `P` visits **ALL 5 vertices of `c` contiguously** as a 4-edge
chord-path (`pMid.length = 4`, `pMid.support ↔ c.support`, ZERO outside gaps)! -/
theorem C5_contiguous_of_notTwoPathSplittable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hlen : c.length = 5)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hns : NotTwoPathSplittable P c)
    (htouch : ¬P.walk.support.Disjoint c.support) :
    ∃ (u₁ u₂ : V) (pA : G.Walk P.fst u₁) (pMid : G.Walk u₁ u₂) (pB : G.Walk u₂ P.snd),
      P.walk = pA.append (pMid.append pB) ∧
      pMid.length = 4 ∧
      (∀ z : V, z ∈ pMid.support ↔ z ∈ c.support) := by
  -- Step 1: Every vertex of `c` lies on `P` (from `C5_subset_P_of_notTwoPathSplittable`)
  have hall_in_P : ∀ z ∈ c.support, z ∈ P.walk.support :=
    C5_subset_P_of_notTwoPathSplittable P c hc hlen hdisj hns htouch
  -- Step 2: First hit `u₁` of `P` on `c`
  have hex : ∃ z, z ∈ P.walk.support ∧ z ∈ c.support := by
    by_contra hnone; push Not at hnone; exact htouch hnone
  obtain ⟨u₁, hu₁P, hu₁C, hfirst⟩ := exists_first_hit P.walk (fun z => z ∈ c.support) hex
  let c₁ : G.Walk u₁ u₁ := c.rotate u₁ hu₁C
  have hc₁ : c₁.IsCycle := hc.rotate hu₁C
  have hc₁_len : c₁.length = 5 := by simpa [c₁, Walk.length_rotate] using hlen
  have hc₁_supp : ∀ z : V, z ∈ c₁.support ↔ z ∈ c.support :=
    fun z => Walk.mem_support_rotate_iff c u₁ hu₁C
  have hc₁_edge : ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ c.edges := fun e => by
    rw [← Walk.mem_edges_toSubgraph, Walk.toSubgraph_rotate c hu₁C, Walk.mem_edges_toSubgraph]
  -- Core oriented proof assuming `idx(v₁) < idx(v₂)` on `P.walk.dropUntil u₁ hu₁P`
  have oriented_contig : ∀ {v₁ x y v₂ : V}
      (h_u₁v₁ : G.Adj u₁ v₁) (h_v₁x : G.Adj v₁ x) (h_xy : G.Adj x y)
      (h_yv₂ : G.Adj y v₂) (h_v₂u₁ : G.Adj v₂ u₁),
      ([u₁, v₁, x, y, v₂] : List V).Nodup →
      (∀ z : V, z ∈ c.support ↔ z ∈ ([u₁, v₁, x, y, v₂] : List V)) →
      c.toSubgraph.edgeSet = {s(u₁, v₁), s(v₁, x), s(x, y), s(y, v₂), s(v₂, u₁)} →
      (P.walk.dropUntil u₁ hu₁P).support.idxOf v₁ <
        (P.walk.dropUntil u₁ hu₁P).support.idxOf v₂ →
      ∃ (u₂ : V) (pA : G.Walk P.fst u₁) (pMid : G.Walk u₁ u₂) (pB : G.Walk u₂ P.snd),
        P.walk = pA.append (pMid.append pB) ∧
        pMid.length = 4 ∧
        (∀ z : V, z ∈ pMid.support ↔ z ∈ c.support) := by
    intro v₁ x y v₂ h_u₁v₁ h_v₁x h_xy h_yv₂ h_v₂u₁ hnd5 hsupp5 hedge5 hv1_lt_v2
    have hn := hnd5
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    have he_u₁v₁ : s(u₁, v₁) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    have he_v₁x : s(v₁, x) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    have he_xy : s(x, y) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    have he_yv₂ : s(y, v₂) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    have he_v₂u₁ : s(v₂, u₁) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    -- Every `z ∈ c.support` lies in `q = P.walk.dropUntil u₁ hu₁P` (since `u₁` is the FIRST hit!)
    have in_drop : ∀ z ∈ c.support, z ∈ (P.walk.dropUntil u₁ hu₁P).support := by
      intro z hzC
      have hzP := hall_in_P z hzC
      have hspec := Walk.take_spec P.walk hu₁P
      rw [← hspec, Walk.mem_support_append_iff] at hzP
      rcases hzP with hzT | hzD
      · rw [hfirst z hzT hzC]; exact Walk.start_mem_support _
      · exact hzD
    have hv₁_drop : v₁ ∈ (P.walk.dropUntil u₁ hu₁P).support := in_drop v₁ ((hsupp5 v₁).mpr (by simp))
    have hv₂_drop : v₂ ∈ (P.walk.dropUntil u₁ hu₁P).support := in_drop v₂ ((hsupp5 v₂).mpr (by simp))
    have hx_drop : x ∈ (P.walk.dropUntil u₁ hu₁P).support := in_drop x ((hsupp5 x).mpr (by simp))
    -- Split `q = P.walk.dropUntil u₁ hu₁P` before `v₁`: predecessor MUST be `y`!
    obtain ⟨w₁, pM, h_w₁v₁, pR, hq_eq⟩ :=
      split_walk_before_vertex (P.walk.dropUntil u₁ hu₁P) hv₁_drop (Ne.symm hn.1.1)
    have hP_eq1 : P.walk = (P.walk.takeUntil u₁ hu₁P).append (pM.append (Walk.cons h_w₁v₁ pR)) := by
      rw [← hq_eq, Walk.take_spec]
    have hq_path : (pM.append (Walk.cons h_w₁v₁ pR)).IsPath := (hP_eq1 ▸ P.isPath).of_append_right
    have hw₁_in_c : w₁ ∈ c.support := by
      by_contra hnot
      obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
        cycle_path_first_hit_posa P c hc (P.walk.takeUntil u₁ hu₁P) pM h_w₁v₁ pR hP_eq1
          hdisj hfirst he_u₁v₁ hnot
      exact hns ⟨P₁, P₂, h12, hcov⟩
    have hw₁_not_c : s(w₁, v₁) ∉ c.edges := by
      intro hm
      have hinP : s(w₁, v₁) ∈ P.walk.toSubgraph.edgeSet := by
        rw [Walk.mem_edges_toSubgraph, hP_eq1, Walk.edges_append, Walk.edges_append, Walk.edges_cons]; simp
      exact Set.disjoint_left.mp hdisj hinP ((Walk.mem_edges_toSubgraph c).mpr hm)
    have hq_supp : (P.walk.dropUntil u₁ hu₁P).support = pM.support ++ pR.support := by
      rw [hq_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
    have hdisj_MR : pM.support.Disjoint pR.support := by
      have hnd := hq_path.support_nodup
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
      exact fun z h1 h2 => hnd.2.2 z h1 z h2 rfl
    have hidx_w₁ : (P.walk.dropUntil u₁ hu₁P).support.idxOf w₁ <
        (P.walk.dropUntil u₁ hu₁P).support.idxOf v₁ := by
      rw [hq_supp, List.idxOf_append_of_mem (Walk.end_mem_support pM),
        List.idxOf_append_of_notMem (fun hm => hdisj_MR hm (Walk.start_mem_support pR))]
      have := List.idxOf_lt_length_of_mem (Walk.end_mem_support pM)
      omega
    have hw₁_eq_y : w₁ = y := by
      have hm := (hsupp5 w₁).mp hw₁_in_c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact absurd he_u₁v₁ hw₁_not_c
      · exact absurd rfl h_w₁v₁.ne
      · exact absurd (Sym2.eq_swap ▸ he_v₁x) hw₁_not_c
      · rfl
      · omega
    subst w₁
    -- `v₂ ∈ pR.support` (since `idx(v₁) < idx(v₂)` and `v₁ ∉ pM.support`!)
    have hv₂_in_R : v₂ ∈ pR.support := by
      rw [hq_supp, List.mem_append] at hv₂_drop
      refine hv₂_drop.resolve_left (fun hv₂M => ?_)
      have hlt2 : (P.walk.dropUntil u₁ hu₁P).support.idxOf v₂ < pM.support.length := by
        rw [hq_supp, List.idxOf_append_of_mem hv₂M]; exact List.idxOf_lt_length_of_mem hv₂M
      have hge1 : pM.support.length ≤ (P.walk.dropUntil u₁ hu₁P).support.idxOf v₁ := by
        rw [hq_supp, List.idxOf_append_of_notMem (fun hm => hdisj_MR hm (Walk.start_mem_support pR))]
        omega
      omega
    -- Split `pR : v₁ ⇝ P.snd` before `v₂` into `pN(v₁ ⇝ w₂) ++ (w₂ → v₂) ++ pB(v₂ ⇝ P.snd)`!
    obtain ⟨w₂, pN, h_w₂v₂, pB, hpR_eq⟩ :=
      split_walk_before_vertex pR hv₂_in_R (Ne.symm hn.2.1.2.2)
    have hP_eq2 : P.walk = (P.walk.takeUntil u₁ hu₁P).append
        ((pM.append (Walk.cons h_w₁v₁ pN)).append (Walk.cons h_w₂v₂ pB)) :=
      hP_eq1.trans (by rw [hpR_eq, ← Walk.cons_append, ← Walk.append_assoc])
    have hw₂_in_c : w₂ ∈ c.support := by
      by_contra hnot
      obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
        cycle_path_first_hit_posa P c hc (P.walk.takeUntil u₁ hu₁P)
          (pM.append (Walk.cons h_w₁v₁ pN)) h_w₂v₂ pB hP_eq2
          hdisj hfirst (Sym2.eq_swap ▸ he_v₂u₁) hnot
      exact hns ⟨P₁, P₂, h12, hcov⟩
    have hw₂_not_c : s(w₂, v₂) ∉ c.edges := by
      intro hm
      have hinP : s(w₂, v₂) ∈ P.walk.toSubgraph.edgeSet := by
        rw [Walk.mem_edges_toSubgraph, hP_eq2, Walk.edges_append, Walk.edges_append, Walk.edges_cons]; simp
      exact Set.disjoint_left.mp hdisj hinP ((Walk.mem_edges_toSubgraph c).mpr hm)
    -- `w₂ ∈ {x, v₁}`!
    have hw₂_cases : w₂ = v₁ ∨ w₂ = x := by
      have hm := (hsupp5 w₂).mp hw₂_in_c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Sym2.eq_swap ▸ he_v₂u₁) hw₂_not_c
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd he_yv₂ hw₂_not_c
      · exact absurd rfl h_w₂v₂.ne
    -- Helper: First-Hit Blocking on `P.reverse` at the LAST hit `z_last` on `c`!
    -- Specifically, if `P = pL ++ (u_nbr → s_u) ++ pMid' ++ pTail` where `pTail.support ∩ c = {z_last}`
    -- and `s(z_last, u_nbr) ∈ c.edges`, then `s_u ∈ c.support` and `s(u_nbr, s_u) ∉ c.edges`!
    have rev_succ_in_c : ∀ {z_last u_nbr s_u : V}
        (pL : G.Walk P.fst u_nbr) (h_us : G.Adj u_nbr s_u) (pMid' : G.Walk s_u z_last)
        (pTail : G.Walk z_last P.snd),
        P.walk = pL.append (Walk.cons h_us (pMid'.append pTail)) →
        (∀ z ∈ pTail.support, z ∈ c.support → z = z_last) →
        s(z_last, u_nbr) ∈ c.edges →
        s_u ∈ c.support ∧ s(u_nbr, s_u) ∉ c.edges := by
      intro z_last u_nbr s_u pL h_us pMid' pTail hP_rev hlast he_zu
      have hdisj_rev : Disjoint (reversePiece P).walk.toSubgraph.edgeSet c.toSubgraph.edgeSet := by
        simpa [reversePiece, edgeSet_reverse_eq] using hdisj
      have hns_rev : NotTwoPathSplittable (reversePiece P) c := notTwoPathSplittable_reverse hns
      have hPrev_eq : (reversePiece P).walk =
          pTail.reverse.append (pMid'.reverse.append (Walk.cons h_us.symm pL.reverse)) := by
        change P.walk.reverse = _
        rw [hP_rev, Walk.reverse_append, Walk.reverse_cons, Walk.reverse_append]
        simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      have hTail_first : ∀ z ∈ pTail.reverse.support, z ∈ c.support → z = z_last := by
        intro z hzT hzC
        rw [Walk.support_reverse, List.mem_reverse] at hzT
        exact hlast z hzT hzC
      have hsu_in : s_u ∈ c.support := by
        by_contra hnot
        obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
          cycle_path_first_hit_posa (reversePiece P) c hc pTail.reverse pMid'.reverse h_us.symm
            pL.reverse hPrev_eq hdisj_rev hTail_first he_zu hnot
        exact hns_rev ⟨P₁, P₂, h12, hcov⟩
      have hsu_not : s(u_nbr, s_u) ∉ c.edges := by
        intro hm
        have hinP : s(u_nbr, s_u) ∈ P.walk.toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, hP_rev, Walk.edges_append, Walk.edges_cons]; simp
        exact Set.disjoint_left.mp hdisj hinP ((Walk.mem_edges_toSubgraph c).mpr hm)
      exact ⟨hsu_in, hsu_not⟩
    -- NOW CASE SPLIT ON WHERE `x` LIES IN `q = pM ++ (y → v₁) ++ pN ++ (w₂ → v₂) ++ pB`!
    rw [hq_supp, List.mem_append] at hx_drop
    rcases hx_drop with hx_in_M | hx_in_R
    · -- **PLACE A: `x ∈ pM.support` (`u₁ ⇝ x ⇝ y → v₁ ... v₂`) ⇒ `C5_gap_split_1a` kills it!**
      exfalso
      -- Since `x ∈ pM.support` and `pM` is disjoint from `pR`, `w₂ ∈ pR.support` cannot be `x`, so `w₂ = v₁`!
      have hw₂_eq_v₁ : w₂ = v₁ := by
        refine hw₂_cases.resolve_right (fun h => ?_)
        have hw₂_in_R : w₂ ∈ pR.support := by
          rw [hpR_eq, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support pN)
        exact hdisj_MR hx_in_M (h ▸ hw₂_in_R)
      subst w₂
      have hpN_nil : pN = Walk.nil := walk_nil_of_same_end (hpR_eq ▸ hq_path.of_append_right.of_cons).of_append_left
      rw [hpN_nil, Walk.nil_append] at hpR_eq
      rw [hpR_eq] at hP_eq1
      -- Here `v₂` is the LAST hit of `P` on `c` (`pB.support ∩ c = {v₂}`)!
      have hpB_last : ∀ z ∈ pB.support, z ∈ c.support → z = v₂ := by
        intro z hzB hzC
        have hm := (hsupp5 z).mp hzC
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have hB_in_R : z ∈ pR.support := by
          rw [hpR_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ hzB
        have hv₁_not_B : v₁ ∉ pB.support := by
          have hnd := (hpR_eq ▸ hq_path.of_append_right.of_cons).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact absurd hB_in_R (fun h => hdisj_MR (Walk.start_mem_support pM) h)
        · exact absurd hzB hv₁_not_B
        · exact absurd hB_in_R (fun h => hdisj_MR hx_in_M h)
        · exact absurd hB_in_R (fun h => hdisj_MR (Walk.end_mem_support pM) h)
        · rfl
      -- Unpack first edge of `pM : u₁ ⇝ y`: `pM = Walk.cons h_u₁s pM'`, so `s` MUST be `x`!
      cases hpM_eq : pM with
      | nil => exact hn.1.2.2.1 rfl
      | @cons _ s _ h_u₁s pM' =>
        have hP_s : P.walk = (P.walk.takeUntil u₁ hu₁P).append
            (Walk.cons h_u₁s ((pM'.append (Walk.cons h_w₁v₁ (Walk.cons h_w₂v₂ Walk.nil))).append pB)) :=
          hP_eq1.trans (by
            rw [hpM_eq]
            simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append])
        obtain ⟨hs_in_c, hs_not_c⟩ := rev_succ_in_c (P.walk.takeUntil u₁ hu₁P) h_u₁s
          (pM'.append (Walk.cons h_w₁v₁ (Walk.cons h_w₂v₂ Walk.nil))) pB hP_s hpB_last he_v₂u₁
        have hs_eq_x : s = x := by
          have hm := (hsupp5 s).mp hs_in_c
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl h_u₁s.ne
          · exact absurd he_u₁v₁ hs_not_c
          · rfl
          · -- If `s = y`, then `pM' : y ⇝ y` is nil, contradicting `x ∈ pM.support = [u₁, y]`!
            exfalso
            have hpM'_nil : pM' = Walk.nil := walk_nil_of_same_end (hpM_eq ▸ hq_path.of_append_left).of_cons
            rw [hpM_eq, hpM'_nil, Walk.support_cons, Walk.support_nil] at hx_in_M
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_in_M
            rcases hx_in_M with h | h
            · exact hn.1.2.1 h.symm
            · exact hn.2.2.1.1 h
          · exact absurd (Sym2.eq_swap ▸ he_v₂u₁) hs_not_c
        subst s
        -- `pM' : x ⇝ y` cannot be a single edge (`s(x, y) ∈ c.edges`), so `pM' = pG₁(x ⇝ g) ++ (g → y)`!
        have hpM'_not_xy : s(x, y) ∉ pM'.edges := fun hm => by
          have hinP : s(x, y) ∈ P.walk.toSubgraph.edgeSet := by
            rw [Walk.mem_edges_toSubgraph, hP_eq1, hpM_eq, Walk.edges_append, Walk.edges_append,
              Walk.edges_cons]; simp [hm]
          exact Set.disjoint_left.mp hdisj hinP ((Walk.mem_edges_toSubgraph c).mpr he_xy)
        obtain ⟨g, pG₁, h_gy, _, hpM'_eq⟩ :=
          split_non_edge_isPath (hpM_eq ▸ hq_path.of_append_left).of_cons hn.2.2.1.1 hpM'_not_xy
        have hP_1a : P.walk = (P.walk.takeUntil u₁ hu₁P).append (Walk.cons h_u₁s
            (pG₁.append (Walk.cons h_gy (Walk.cons h_w₁v₁ (Walk.cons h_w₂v₂ pB))))) :=
          hP_eq1.trans (by
            rw [hpM_eq, hpM'_eq]
            simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append])
        obtain ⟨Q₁, Q₂, h12, hcov, _⟩ :=
          C5_gap_split_1a P c hdisj hedge5 h_u₁v₁ h_v₁x h_xy h_yv₂ h_v₂u₁ hnd5
            (P.walk.takeUntil u₁ hu₁P) h_u₁s pG₁ h_gy h_w₁v₁ h_w₂v₂ pB hP_1a
        exact hns ⟨Q₁, Q₂, h12, hcov⟩
    · -- `x ∈ pR.support = pN.support ++ pB.support`: split into Place B (`x ∈ pN`) vs Place C (`x ∈ pB`)!
      have hpR_supp : pR.support = pN.support ++ pB.support := by
        rw [hpR_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
      have hdisj_NB : pN.support.Disjoint pB.support := by
        have hnd := (hpR_eq ▸ hq_path.of_append_right.of_cons).support_nodup
        rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
        exact fun z h1 h2 => hnd.2.2 z h1 z h2 rfl
      rw [hpR_supp, List.mem_append] at hx_in_R
      rcases hx_in_R with hx_in_N | hx_in_B
      · -- **PLACE B: `x ∈ pN.support` (`u₁ ⇝ y → v₁ ⇝ x ⇝ w₂ → v₂`) ⇒ `C5_gap_split_1b` kills it!**
        exfalso
        -- `w₂` cannot be `v₁` (else `pN = nil` so `pN.support = [v₁]`, contradicting `x ∈ pN.support`)!
        have hw₂_eq_x : w₂ = x := by
          refine hw₂_cases.resolve_left (fun h => ?_)
          subst h
          have hpN_nil : pN = Walk.nil := walk_nil_of_same_end
            (hpR_eq ▸ hq_path.of_append_right.of_cons).of_append_left
          rw [hpN_nil, Walk.support_nil, List.mem_singleton] at hx_in_N
          exact hn.2.1.1 hx_in_N.symm
        subst w₂
        rw [hpR_eq] at hP_eq1
        -- `v₂` is the LAST hit of `P` on `c` (`pB.support ∩ c = {v₂}`)!
        have hpB_last : ∀ z ∈ pB.support, z ∈ c.support → z = v₂ := by
          intro z hzB hzC
          have hm := (hsupp5 z).mp hzC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          have hB_in_R : z ∈ pR.support := by rw [hpR_supp, List.mem_append]; exact Or.inr hzB
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact absurd hB_in_R (fun h => hdisj_MR (Walk.start_mem_support pM) h)
          · exact absurd hzB (fun h => hdisj_NB (Walk.start_mem_support pN) h)
          · exact absurd hzB (fun h => hdisj_NB (Walk.end_mem_support pN) h)
          · exact absurd hB_in_R (fun h => hdisj_MR (Walk.end_mem_support pM) h)
          · rfl
        -- First edge of `pM : u₁ ⇝ y` MUST be `u₁ → y` (so `pM = cons h_u₁y nil`)!
        cases hpM_eq : pM with
        | nil => exact hn.1.2.2.1 rfl
        | @cons _ s _ h_u₁s pM' =>
          have hP_s : P.walk = (P.walk.takeUntil u₁ hu₁P).append
              (Walk.cons h_u₁s ((pM'.append (Walk.cons h_w₁v₁ (pN.append (Walk.cons h_w₂v₂ Walk.nil)))).append pB)) :=
            hP_eq1.trans (by
              rw [hpM_eq]
              simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append])
          obtain ⟨hs_in_c, hs_not_c⟩ := rev_succ_in_c (P.walk.takeUntil u₁ hu₁P) h_u₁s
            (pM'.append (Walk.cons h_w₁v₁ (pN.append (Walk.cons h_w₂v₂ Walk.nil)))) pB
            hP_s hpB_last he_v₂u₁
          have hs_eq_y : s = y := by
            have hm := (hsupp5 s).mp hs_in_c
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl h_u₁s.ne
            · exact absurd he_u₁v₁ hs_not_c
            · exfalso
              have hx_in_M : s ∈ pM.support := by
                rw [hpM_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support pM')
              have hx_in_R' : s ∈ pR.support := by rw [hpR_supp, List.mem_append]; exact Or.inl hx_in_N
              exact hdisj_MR hx_in_M hx_in_R'
            · rfl
            · exact absurd (Sym2.eq_swap ▸ he_v₂u₁) hs_not_c
          subst s
          have hpM'_nil : pM' = Walk.nil := walk_nil_of_same_end (hpM_eq ▸ hq_path.of_append_left).of_cons
          -- `pN : v₁ ⇝ x` cannot be a single edge (`s(v₁, x) ∈ c.edges`), so `pN = pG₁(v₁ ⇝ g) ++ (g → x)`!
          have hpN_not_v₁x : s(v₁, x) ∉ pN.edges := fun hm => by
            have hinP : s(v₁, x) ∈ P.walk.toSubgraph.edgeSet := by
              rw [Walk.mem_edges_toSubgraph, hP_eq1, Walk.edges_append, Walk.edges_append,
                Walk.edges_cons, Walk.edges_append]; simp [hm]
            exact Set.disjoint_left.mp hdisj hinP ((Walk.mem_edges_toSubgraph c).mpr he_v₁x)
          obtain ⟨g, pG₁, h_gx, _, hpN_eq⟩ :=
            split_non_edge_isPath (hpR_eq ▸ hq_path.of_append_right.of_cons).of_append_left
              hn.2.1.1 hpN_not_v₁x
          have hP_1b : P.walk = (P.walk.takeUntil u₁ hu₁P).append (Walk.cons h_u₁s (Walk.cons h_w₁v₁
              (pG₁.append (Walk.cons h_gx (Walk.cons h_w₂v₂ pB))))) :=
            hP_eq1.trans (by
              rw [hpM_eq, hpM'_nil, hpN_eq]
              simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append])
          obtain ⟨Q₁, Q₂, h12, hcov, _⟩ :=
            C5_gap_split_1b P c hdisj hedge5 h_u₁v₁ h_v₁x h_xy h_yv₂ h_v₂u₁ hnd5
              (P.walk.takeUntil u₁ hu₁P) h_u₁s h_w₁v₁ pG₁ h_gx h_w₂v₂ pB hP_1b
          exact hns ⟨Q₁, Q₂, h12, hcov⟩
      · -- **PLACE C: `x ∈ pB.support` (`u₁ ⇝ y → v₁ → v₂ ⇝ x`) ⇒ BOTH `pM` AND `pM₂` have length 1!**
        -- Since `x ∈ pB.support` is disjoint from `pN.support`, `w₂ ∈ pN.support` MUST be `v₁`!
        have hw₂_eq_v₁ : w₂ = v₁ := by
          refine hw₂_cases.resolve_right (fun h => ?_)
          exact hdisj_NB (h ▸ Walk.end_mem_support pN) hx_in_B
        subst w₂
        have hpN_nil : pN = Walk.nil := walk_nil_of_same_end
          (hpR_eq ▸ hq_path.of_append_right.of_cons).of_append_left
        rw [hpN_nil, Walk.nil_append] at hpR_eq
        rw [hpR_eq] at hP_eq1
        -- Split `pB : v₂ ⇝ P.snd` at `x`: `pB = pM₂(v₂ ⇝ x) ++ pB₂(x ⇝ P.snd)`!
        let pM₂ : G.Walk v₂ x := pB.takeUntil x hx_in_B
        let pB₂ : G.Walk x P.snd := pB.dropUntil x hx_in_B
        have hpB_split : pB = pM₂.append pB₂ := (Walk.take_spec pB hx_in_B).symm
        rw [hpB_split] at hP_eq1
        -- Show `pM.length = 1` (else `C5_gap_split_2` fires directly!)
        have hpM_len1 : pM.length = 1 := by
          cases hpM_eq : pM with
          | nil => exact absurd rfl hn.1.2.2.1
          | @cons _ g0 _ h_u₁g0 pM' =>
            cases hpM'_eq : pM' with
            | nil => rfl
            | @cons _ g1 _ h_g0g1 pM'' =>
              exfalso
              -- `pM` has length ≥ 2, so split before `y`: `pM = pG₁(u₁ ⇝ g) ++ (g → y)` with `g ≠ u₁`!
              have hpM_path : pM.IsPath := hq_path.of_append_left
              obtain ⟨g, pG₁, h_gy, pZ, hpM_sp⟩ :=
                split_walk_before_vertex pM (Walk.end_mem_support pM) (Ne.symm hn.1.2.2.1)
              have hpZ_nil : pZ = Walk.nil := walk_nil_of_same_end (hpM_sp ▸ hpM_path).of_append_right.of_cons
              rw [hpZ_nil] at hpM_sp
              have hg_ne_u₁ : g ≠ u₁ := by
                intro hgu; subst hgu
                have hpG₁_nil : pG₁ = Walk.nil := walk_nil_of_same_end (hpM_sp ▸ hpM_path).of_append_left
                rw [hpG₁_nil, Walk.nil_append] at hpM_sp
                have hlen1 : pM.length = 1 := by rw [hpM_sp]; rfl
                rw [hpM_eq, hpM'_eq] at hlen1; simp at hlen1
              have hP_2 : P.walk = (P.walk.takeUntil u₁ hu₁P).append (pG₁.append (Walk.cons h_gy
                  (Walk.cons h_w₁v₁ (Walk.cons h_w₂v₂ (pM₂.append pB₂))))) :=
                hP_eq1.trans (by
                  rw [hpM_sp]
                  simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append])
              obtain ⟨Q₁, Q₂, h12, hcov, _⟩ :=
                C5_gap_split_2 P c hdisj hedge5 h_u₁v₁ h_v₁x h_xy h_yv₂ h_v₂u₁ hnd5
                  (P.walk.takeUntil u₁ hu₁P) pG₁ hg_ne_u₁ h_gy h_w₁v₁ h_w₂v₂ pM₂ pB₂ hP_2
              exact hns ⟨Q₁, Q₂, h12, hcov⟩
        -- Show `pM₂.length = 1` (else `C5_gap_split_2` fires on `reversePiece P` with `c` rotated to `x`!)
        have hpM₂_len1 : pM₂.length = 1 := by
          cases hpM₂_eq : pM₂ with
          | nil => exact absurd rfl (Ne.symm hn.2.2.1.2)
          | @cons _ g0 _ h_v₂g0 pM₂' =>
            cases hpM₂'_eq : pM₂' with
            | nil => rfl
            | @cons _ g1 _ h_g0g1 pM₂'' =>
              exfalso
              -- On `reversePiece P`: `P.reverse = pB₂.reverse ++ pM₂.reverse ++ (v₂→v₁) ++ (v₁→y) ++ pM.reverse ++ pA.reverse`!
              -- Cycle `c` in order `(x - y - u₁? NO: x - v₁ - u₁ - v₂ - y - x)`!
              -- Check the 5-cycle renaming for `C5_gap_split_2` on `reversePiece P`:
              --   `u₁' = x`, `v₁' = y`, `x' = u₁`, `y' = v₂`, `v₂' = v₁`!
              --   Check cycle edges: `(x, y), (y, u₁)?` NO, `(y, v₂)`!
              --   Correct renaming matching `c = (x - y - v₂ - u₁ - v₁ - x)`:
              --   In `C5_gap_split_2`, cycle is `(U - V1 - X - Y - V2 - U)`, and path is `U ⇝ Y → V1 → V2 ⇝ X`!
              --   Here `P.reverse` visits `x ⇝ v₂ → v₁ → y ⇝ u₁`, so set:
              --     `U = x`, `Y = v₂`, `V1 = v₁`, `V2 = y`, `X = u₁`!
              --   CHECK CYCLE EDGES OF `(U - V1 - X - Y - V2 - U)` = `(x - v₁ - u₁ - v₂ - y - x)`:
              --     `s(x, v₁)` [in c!], `s(v₁, u₁)` [in c!], `s(u₁, v₂)` [in c!], `s(v₂, y)` [in c!], `s(y, x)` [in c!]!!
              --   EXACT MATCH!! ALL 5 EDGES OF `c`!!
              have hpM₂_path : pM₂.IsPath :=
                (hpB_split ▸ (hpR_eq ▸ hq_path.of_append_right.of_cons).of_cons).of_append_left
              obtain ⟨g, pG₁, h_gv₂, pZ, hpM₂_sp⟩ :=
                split_walk_before_vertex pM₂.reverse (Walk.end_mem_support pM₂.reverse) (Ne.symm hn.2.2.1.2)
              have hpZ_nil : pZ = Walk.nil :=
                walk_nil_of_same_end (hpM₂_sp ▸ hpM₂_path.reverse).of_append_right.of_cons
              rw [hpZ_nil] at hpM₂_sp
              have hg_ne_x : g ≠ x := by
                intro hgx; subst hgx
                have hpG₁_nil : pG₁ = Walk.nil :=
                  walk_nil_of_same_end (hpM₂_sp ▸ hpM₂_path.reverse).of_append_left
                rw [hpG₁_nil, Walk.nil_append] at hpM₂_sp
                have hlen1 : pM₂.reverse.length = 1 := by rw [hpM₂_sp]; rfl
                rw [Walk.length_reverse, hpM₂_eq, hpM₂'_eq] at hlen1; simp at hlen1
              have hdisj_rev : Disjoint (reversePiece P).walk.toSubgraph.edgeSet c.toSubgraph.edgeSet := by
                simpa [reversePiece, edgeSet_reverse_eq] using hdisj
              have hns_rev : NotTwoPathSplittable (reversePiece P) c := notTwoPathSplittable_reverse hns
              have hnd5_rev : ([x, v₁, u₁, v₂, y] : List V).Nodup := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  not_false_eq_true, List.nodup_nil, and_true]
                exact ⟨⟨Ne.symm hn.2.1.1, Ne.symm hn.1.2.1, hn.2.2.1.2, hn.2.2.1.1⟩,
                  ⟨Ne.symm hn.1.1, hn.2.1.2.2, hn.2.1.2.1⟩, ⟨hn.1.2.2.2, hn.1.2.2.1⟩, Ne.symm hn.2.2.2⟩
              have hedge5_rev : c.toSubgraph.edgeSet =
                  {s(x, v₁), s(v₁, u₁), s(u₁, v₂), s(v₂, y), s(y, x)} := by
                rw [hedge5]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro (rfl | rfl | rfl | rfl | rfl)
                  · exact Or.inr (Or.inl Sym2.eq_swap)
                  · exact Or.inl Sym2.eq_swap
                  · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                  · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                · rintro (rfl | rfl | rfl | rfl | rfl)
                  · exact Or.inr (Or.inl Sym2.eq_swap)
                  · exact Or.inl Sym2.eq_swap
                  · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                  · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
              have hPrev_2 : (reversePiece P).walk = pB₂.reverse.append (pG₁.append (Walk.cons h_gv₂
                  (Walk.cons h_w₂v₂.symm (Walk.cons h_w₁v₁.symm
                    (pM.reverse.append (P.walk.takeUntil u₁ hu₁P).reverse))))) :=
                (congrArg Walk.reverse hP_eq1).trans (by
                  rw [Walk.reverse_append, Walk.reverse_append, Walk.reverse_cons,
                    Walk.reverse_cons, Walk.reverse_append, hpM₂_sp]
                  simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append])
              obtain ⟨Q₁, Q₂, h12, hcov, _⟩ :=
                C5_gap_split_2 (reversePiece P) c hdisj_rev hedge5_rev
                  h_v₁x.symm h_u₁v₁.symm h_v₂u₁.symm h_yv₂.symm h_xy.symm hnd5_rev
                  pB₂.reverse pG₁ hg_ne_x h_gv₂ h_w₂v₂.symm h_w₁v₁.symm
                  pM.reverse (P.walk.takeUntil u₁ hu₁P).reverse hPrev_2
              exact hns_rev ⟨Q₁, Q₂, h12, hcov⟩
        -- Both `pM` and `pM₂` have length 1! Build `pMid := pM ++ (y→v₁) ++ (v₁→v₂) ++ pM₂`!
        let pMid : G.Walk u₁ x := pM.append (Walk.cons h_w₁v₁ (Walk.cons h_w₂v₂ pM₂))
        have hP_final : P.walk = (P.walk.takeUntil u₁ hu₁P).append (pMid.append pB₂) :=
          hP_eq1.trans (by
            dsimp only [pMid]
            simp only [← Walk.append_assoc, Walk.cons_append])
        have hMid_len : pMid.length = 4 := by
          simp [pMid, hpM_len1, hpM₂_len1]
        have hpM_supp : ∀ z ∈ pM.support, z = u₁ ∨ z = y := by
          cases hpM_eq : pM with
          | nil => simp [hpM_eq] at hpM_len1
          | @cons _ s _ h' r' =>
            cases hr' : r' with
            | cons _ _ => simp [hpM_eq, hr'] at hpM_len1
            | nil =>
              intro z hz; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz; exact hz
        have hpM₂_supp : ∀ z ∈ pM₂.support, z = v₂ ∨ z = x := by
          cases hpM₂_eq : pM₂ with
          | nil => simp [hpM₂_eq] at hpM₂_len1
          | @cons _ s _ h' r' =>
            cases hr' : r' with
            | cons _ _ => simp [hpM₂_eq, hr'] at hpM₂_len1
            | nil =>
              intro z hz; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz; exact hz
        have hMid_iff : ∀ z : V, z ∈ pMid.support ↔ z ∈ c.support := by
          intro z
          rw [hsupp5 z]
          simp only [pMid, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
            List.not_mem_nil, or_false]
          constructor
          · rintro (hzM | rfl | rfl | hzM₂)
            · rcases hpM_supp z hzM with rfl | rfl <;> simp
            · simp
            · simp
            · rcases hpM₂_supp z hzM₂ with rfl | rfl <;> simp
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl (Walk.start_mem_support pM)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Walk.end_mem_support pM₂)))
            · exact Or.inl (Walk.end_mem_support pM)
            · exact Or.inr (Or.inr (Or.inr (Walk.start_mem_support pM₂)))
        exact ⟨x, P.walk.takeUntil u₁ hu₁P, pMid, pB₂, hP_final, hMid_len, hMid_iff⟩
  -- Unpack `c₁` into its 5 edges and apply `oriented_contig` in whichever direction `idx(v₁) < idx(v₂)`!
  cases hc₁_eq : c₁ with
  | nil => simp [hc₁_eq] at hc₁_len
  | @cons _ v₁ _ h₁ r₁ =>
    cases hr₁ : r₁ with
    | nil => simp [hc₁_eq, hr₁] at hc₁_len
    | @cons _ x _ h₂ r₂ =>
      cases hr₂ : r₂ with
      | nil => simp [hc₁_eq, hr₁, hr₂] at hc₁_len
      | @cons _ y _ h₃ r₃ =>
        cases hr₃ : r₃ with
        | nil => simp [hc₁_eq, hr₁, hr₂, hr₃] at hc₁_len
        | @cons _ v₂ _ h₄ r₄ =>
          cases hr₄ : r₄ with
          | nil => simp [hc₁_eq, hr₁, hr₂, hr₃, hr₄] at hc₁_len
          | @cons _ v₅ _ h₅ r₅ =>
            cases hr₅ : r₅ with
            | cons _ _ => simp [hc₁_eq, hr₁, hr₂, hr₃, hr₄, hr₅] at hc₁_len
            | nil =>
              have hnd5 : ([u₁, v₁, x, y, v₂] : List V).Nodup := by
                have hnd := hc₁.support_nodup
                rw [hc₁_eq, hr₁, hr₂, hr₃, hr₄, hr₅] at hnd
                simp only [Walk.support_cons, Walk.support_nil, List.tail_cons] at hnd
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  not_false_eq_true, List.nodup_nil, and_true] at hnd ⊢
                exact ⟨⟨Ne.symm hnd.1.2.2.2, Ne.symm hnd.2.1.2.2, Ne.symm hnd.2.2.1.2, Ne.symm hnd.2.2.2⟩,
                  ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1⟩, ⟨hnd.2.1.1, hnd.2.1.2.1⟩, hnd.2.2.1.1⟩
              have hsupp5 : ∀ z : V, z ∈ c.support ↔ z ∈ ([u₁, v₁, x, y, v₂] : List V) := by
                intro z
                rw [← hc₁_supp z, hc₁_eq, hr₁, hr₂, hr₃, hr₄, hr₅]
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false]
                tauto
              have hedge5 : c.toSubgraph.edgeSet =
                  {s(u₁, v₁), s(v₁, x), s(x, y), s(y, v₂), s(v₂, u₁)} := by
                ext e
                rw [Walk.mem_edges_toSubgraph, ← hc₁_edge e, hc₁_eq, hr₁, hr₂, hr₃, hr₄, hr₅]
                simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
                  or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
              -- `v₁ ≠ v₂` and both are in `(P.walk.dropUntil u₁ hu₁P).support`, so their indices are distinct!
              have hv₁_drop : v₁ ∈ (P.walk.dropUntil u₁ hu₁P).support := by
                have h := hall_in_P v₁ ((hsupp5 v₁).mpr (by simp))
                rw [← Walk.take_spec P.walk hu₁P, Walk.mem_support_append_iff] at h
                rcases h with ht | hd
                · rw [hfirst v₁ ht ((hsupp5 v₁).mpr (by simp))]; exact Walk.start_mem_support _
                · exact hd
              have hv₂_drop : v₂ ∈ (P.walk.dropUntil u₁ hu₁P).support := by
                have h := hall_in_P v₂ ((hsupp5 v₂).mpr (by simp))
                rw [← Walk.take_spec P.walk hu₁P, Walk.mem_support_append_iff] at h
                rcases h with ht | hd
                · rw [hfirst v₂ ht ((hsupp5 v₂).mpr (by simp))]; exact Walk.start_mem_support _
                · exact hd
              have hv12_ne : v₁ ≠ v₂ := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  not_false_eq_true, List.nodup_nil, and_true] at hnd5
                exact hnd5.2.1.2.2
              have hidx_ne : (P.walk.dropUntil u₁ hu₁P).support.idxOf v₁ ≠
                  (P.walk.dropUntil u₁ hu₁P).support.idxOf v₂ := by
                intro heq
                have h1 := List.getElem_idxOf (xs := (P.walk.dropUntil u₁ hu₁P).support) (x := v₁)
                  (List.idxOf_lt_length_of_mem hv₁_drop)
                have h2 := List.getElem_idxOf (xs := (P.walk.dropUntil u₁ hu₁P).support) (x := v₂)
                  (List.idxOf_lt_length_of_mem hv₂_drop)
                apply hv12_ne
                rw [← h1, ← h2]
                congr 1
              rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
              · obtain ⟨u₂, pA, pMid, pB, h1', h2', h3'⟩ :=
                  oriented_contig h₁ h₂ h₃ h₄ h₅ hnd5 hsupp5 hedge5 hlt
                exact ⟨u₁, u₂, pA, pMid, pB, h1', h2', h3'⟩
              · have hnd5' : ([u₁, v₂, y, x, v₁] : List V).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    not_false_eq_true, List.nodup_nil, and_true] at hnd5 ⊢
                  exact ⟨⟨hnd5.1.2.2.2, hnd5.1.2.2.1, hnd5.1.2.1, hnd5.1.1⟩,
                    ⟨Ne.symm hnd5.2.2.2, Ne.symm hnd5.2.2.1.2, Ne.symm hnd5.2.1.2.2⟩,
                    ⟨Ne.symm hnd5.2.2.1.1, Ne.symm hnd5.2.1.2.1⟩, Ne.symm hnd5.2.1.1⟩
                have hsupp5' : ∀ w : V, w ∈ c.support ↔ w ∈ ([u₁, v₂, y, x, v₁] : List V) := by
                  intro w; rw [hsupp5 w]; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
                have hedge5' : c.toSubgraph.edgeSet =
                    {s(u₁, v₂), s(v₂, y), s(y, x), s(x, v₁), s(v₁, u₁)} := by
                  rw [hedge5]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                  constructor
                  · rintro (rfl | rfl | rfl | rfl | rfl)
                    · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                    · exact Or.inr (Or.inl Sym2.eq_swap)
                    · exact Or.inl Sym2.eq_swap
                  · rintro (rfl | rfl | rfl | rfl | rfl)
                    · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
                    · exact Or.inr (Or.inl Sym2.eq_swap)
                    · exact Or.inl Sym2.eq_swap
                obtain ⟨u₂, pA, pMid, pB, h1', h2', h3'⟩ :=
                  oriented_contig h₅.symm h₄.symm h₃.symm h₂.symm h₁.symm hnd5' hsupp5' hedge5' hgt
                exact ⟨u₁, u₂, pA, pMid, pB, h1', h2', h3'⟩

/-- **`IsMinCycleDecomp` Bridge (`minimal_C5_contiguous`):**
In ANY minimal-cycle decomposition (ALL `Δ`!), if a path `P` touches a 5-cycle `C`, then `P`
visits all 5 vertices of `C` contiguously as a 4-edge chord-path! -/
theorem minimal_C5_contiguous {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hlen : C.walk.length = 5) (htouch : ¬P.walk.support.Disjoint C.walk.support) :
    ∃ (u₁ u₂ : V) (pA : G.Walk P.fst u₁) (pMid : G.Walk u₁ u₂) (pB : G.Walk u₂ P.snd),
      P.walk = pA.append (pMid.append pB) ∧
      pMid.length = 4 ∧
      (∀ z : V, z ∈ pMid.support ↔ z ∈ C.walk.support) := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  exact C5_contiguous_of_notTwoPathSplittable P C.walk C.isCycle hlen hdisj
    (minimal_notTwoPathSplittable hmin hij hi hj) htouch

/-- **Full `Δ ≤ 4` `C₅` Sealed-Block Lock (`minimal_C5_at_most_two_external_edges_of_deg_le_four`):**
In ANY `Δ ≤ 4` graph, if a path `P` touches a 5-cycle `C` in a minimal-cycle decomposition, then
**at most 2 edges of `G` leave `C.walk.support`** (all 3 interior vertices are 100% saturated, and
at most 1 external edge leaves each of the 2 endpoints `u₁, u₂`)! -/
theorem minimal_C5_at_most_two_external_edges_of_deg_le_four {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 4) {B : ℕ} {D : List (Piece G)}
    (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hlen : C.walk.length = 5) (htouch : ¬P.walk.support.Disjoint C.walk.support) :
    ∃ (u₁ u₂ : V),
      u₁ ∈ C.walk.support ∧ u₂ ∈ C.walk.support ∧
      (∀ v ∈ C.walk.support, ∀ w ∉ C.walk.support, G.Adj v w → v = u₁ ∨ v = u₂) ∧
      ((Finset.univ : Finset (Sym2 V)).filter
        (fun e => e ∈ G.edgeSet ∧ (∃ v ∈ C.walk.support, v ∈ e) ∧
          (∃ w ∉ C.walk.support, w ∈ e))).card ≤ 2 := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨u₁, u₂, pA, pMid, pB, hP_eq, _, hmid_iff⟩ :=
    minimal_C5_contiguous hmin hij hi hj hlen htouch
  obtain ⟨h1, h2⟩ := deg_le_four_contiguous_cycle_at_most_two_external_edges
    hΔ P C.walk C.isCycle pA pMid pB hP_eq hdisj hmid_iff
  exact ⟨u₁, u₂, (hmid_iff u₁).mp (Walk.start_mem_support pMid),
    (hmid_iff u₂).mp (Walk.end_mem_support pMid), h1, h2⟩

/-! ## 3. `Δ ≤ 4` Two-Cycle Saturation & Cut-Vertex Closure -/

/-- In a `Δ ≤ 4` graph, ANY vertex `v` lying on two edge-disjoint simple cycles `c₁, c₂` has
**EVERY** incident edge of `G` inside `c₁ ∪ c₂` (zero edges to any other piece!). -/
theorem two_cycles_hit_edges_in_union_of_deg_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₁ v₂ v : V}
    (c₁ : G.Walk v₁ v₁) (hc₁ : c₁.IsCycle) (c₂ : G.Walk v₂ v₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hv1 : v ∈ c₁.support) (hv2 : v ∈ c₂.support) (hdeg : G.degree v ≤ 4) :
    ∀ u : V, G.Adj v u →
      s(v, u) ∈ c₁.toSubgraph.edgeSet ∨ s(v, u) ∈ c₂.toSubgraph.edgeSet := by
  classical
  have cyc_ge2 : ∀ {w : V} (c : G.Walk w w), c.IsCycle → v ∈ c.support →
      2 ≤ (incEdges c.toSubgraph v).card := by
    intro w c hc hv
    let cr := c.rotate v hv
    have hlen : 3 ≤ cr.length := by simpa [cr, Walk.length_rotate] using hc.three_le_length
    have hpos : 0 < (incEdges c.toSubgraph v).card := by
      cases hcr : cr with
      | nil => simp [hcr] at hlen
      | @cons _ y _ _ _ =>
        have heC : s(v, y) ∈ c.edges := by
          rw [← Walk.mem_edges_toSubgraph, ← Walk.toSubgraph_rotate c hv, Walk.mem_edges_toSubgraph]
          change s(v, y) ∈ cr.edges; simp [hcr]
        exact Finset.card_pos.mpr ⟨s(v, y), by simp [incEdges, heC]⟩
    obtain ⟨k, hk⟩ := even_incEdges_of_isCycle hc v
    omega
  have h1_ge2 := cyc_ge2 c₁ hc₁ hv1
  have h2_ge2 := cyc_ge2 c₂ hc₂ hv2
  have hsub1 : incEdges c₁.toSubgraph v ⊆ G.incidenceFinset v := by
    intro e he; simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]; exact ⟨c₁.toSubgraph.edgeSet_subset he.1, he.2⟩
  have hsub2 : incEdges c₂.toSubgraph v ⊆ G.incidenceFinset v := by
    intro e he; simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]; exact ⟨c₂.toSubgraph.edgeSet_subset he.1, he.2⟩
  have hdisj_fin : Disjoint (incEdges c₁.toSubgraph v) (incEdges c₂.toSubgraph v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.mp hdisj h1.1 h2.1
  have hcard : (incEdges c₁.toSubgraph v ∪ incEdges c₂.toSubgraph v).card ≥ (G.incidenceFinset v).card := by
    rw [Finset.card_union_of_disjoint hdisj_fin, G.card_incidenceFinset_eq_degree]; omega
  have heq : incEdges c₁.toSubgraph v ∪ incEdges c₂.toSubgraph v = G.incidenceFinset v :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hsub1 hsub2) hcard
  intro u hvu
  have hmem : s(v, u) ∈ incEdges c₁.toSubgraph v ∪ incEdges c₂.toSubgraph v := by
    rw [heq, SimpleGraph.mem_incidenceFinset]; exact ⟨hvu, by simp⟩
  rw [Finset.mem_union] at hmem
  rcases hmem with h1 | h2
  · exact Or.inl (by simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1; exact h1.1)
  · exact Or.inr (by simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h2; exact h2.1)

/-- **Two-Cycle Equal-Support Closure in Connected `Δ ≤ 4`:**
If two edge-disjoint cycles `c₁, c₂` in a connected `Δ ≤ 4` graph have the same vertex set
(`c₁.support ↔ c₂.support`), then `c₁` and `c₂` span ALL of `V` and cover ALL edges of `G`
(`G = c₁ ∪ c₂` — 2 edge-disjoint Hamiltonian cycles, already solved by `C5TelescopeCycles` & `C6K5`!). -/
theorem two_cycles_same_support_spanning_of_deg_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 4) {v₁ v₂ : V}
    (c₁ : G.Walk v₁ v₁) (hc₁ : c₁.IsCycle) (c₂ : G.Walk v₂ v₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hsame : ∀ z : V, z ∈ c₁.support ↔ z ∈ c₂.support) :
    (∀ z : V, z ∈ c₁.support) ∧
    c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet = G.edgeSet := by
  have hclosed : ∀ v ∈ c₁.support, ∀ u : V, G.Adj v u → u ∈ c₁.support := by
    intro v hv1 u hvu
    rcases two_cycles_hit_edges_in_union_of_deg_le_four c₁ hc₁ c₂ hc₂ hdisj hv1 ((hsame v).mp hv1)
        (hΔ v) u hvu with h1 | h2
    · exact Walk.snd_mem_support_of_mem_edges c₁ ((Walk.mem_edges_toSubgraph c₁).mp h1)
    · exact (hsame u).mpr (Walk.snd_mem_support_of_mem_edges c₂ ((Walk.mem_edges_toSubgraph c₂).mp h2))
  have hspan : ∀ z : V, z ∈ c₁.support := by
    intro z
    obtain ⟨w⟩ := hconn v₁ z
    have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ c₁.support → b ∈ c₁.support := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (hclosed _ ha _ h)
    exact hwalk w (Walk.start_mem_support c₁)
  refine ⟨hspan, ?_⟩
  ext e
  simp only [Set.mem_union]
  constructor
  · rintro (h1 | h2)
    · exact c₁.toSubgraph.edgeSet_subset h1
    · exact c₂.toSubgraph.edgeSet_subset h2
  · intro heG
    induction e using Sym2.ind with | _ u w =>
    simp only [SimpleGraph.mem_edgeSet] at heG
    exact two_cycles_hit_edges_in_union_of_deg_le_four c₁ hc₁ c₂ hc₂ hdisj
      (hspan u) ((hsame u).mp (hspan u)) (hΔ u) w heG

/-- **Two-Cycle Diff-One Cut-Vertex Theorem in `Δ ≤ 4`:**
If `c₁.support ⊆ c₂.support` in a `Δ ≤ 4` graph with a unique vertex `z ∈ c₂.support \ c₁.support`,
then **NO edge of `G` connects `c₁.support` to `V \ c₂.support`** — so every walk from
`c₁.support` to any `w ∉ c₂.support` MUST pass through `z` (`z` is a cut-vertex, impossible in any
2-connected graph unless `∀ w, w ∈ c₂.support`)! -/
theorem two_cycles_diff_one_cut_vertex_of_deg_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 4) {v₁ v₂ z : V}
    (c₁ : G.Walk v₁ v₁) (hc₁ : c₁.IsCycle) (c₂ : G.Walk v₂ v₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hsub : ∀ u ∈ c₁.support, u ∈ c₂.support)
    (hdiff1 : ∀ u ∈ c₂.support, u ∉ c₁.support → u = z) :
    ∀ {a b : V} (p : G.Walk a b), a ∈ c₁.support → b ∉ c₂.support → z ∈ p.support := by
  intro a b p ha hb
  induction p with
  | nil => exact absurd (hsub _ ha) hb
  | @cons u y w huy rest ih =>
    have hy2 : y ∈ c₂.support := by
      rcases two_cycles_hit_edges_in_union_of_deg_le_four c₁ hc₁ c₂ hc₂ hdisj ha (hsub u ha)
          (hΔ u) y huy with h1 | h2
      · exact hsub y (Walk.snd_mem_support_of_mem_edges c₁ ((Walk.mem_edges_toSubgraph c₁).mp h1))
      · exact Walk.snd_mem_support_of_mem_edges c₂ ((Walk.mem_edges_toSubgraph c₂).mp h2)
    by_cases hy1 : y ∈ c₁.support
    · rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (ih hy1 hb)
    · have hyz : y = z := hdiff1 y hy2 hy1
      rw [Walk.support_cons, ← hyz]
      exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)

end Erdos583.C3C5Rigidity
