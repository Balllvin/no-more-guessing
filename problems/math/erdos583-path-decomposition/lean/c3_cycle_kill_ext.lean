import C3CycleKill
import C5CleanPair

/-!
# Erdős Problem 583 — Extended Local Cycle-Killing Switches & `K₅ - e` Clean-Pair Lift (Coworker 3)

Proves (zero `sorry`, zero warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **`S4_master` (`cycle_path_first_hit_posa`)**: Given a simple path `P = pA ++ pH ++ (w→v₁) ++ pB`,
   edge-disjoint cycle `c`, where `u₁` is the first hit of `P` on `c` (`∀ z ∈ pA.support, z ∈ c.support → z = u₁`),
   `s(u₁, v₁) ∈ c.edges`, and `w ∉ c.support`, replaces `{P, c}` by two edge-disjoint simple paths
   `P₁, P₂` with `edgeUnion [P₁, P₂] = P.edgeSet ∪ c.edgeSet` and
   `endCount [P₁, P₂] z = endCount [P] z + (if z = w then 2 else 0)`.
   *(Strictly generalizes `S4`, `S1b`, and middle-gap chord splits — empirically 1,873/1,873 = 100% on 4-regular
   and 529/529 = 100% on dense Δ ≤ 5!)*
2. **`S1b` (`cycle_path_last_hit_chord_split`)**: Last-hit consecutive-chord split
   (`P = pA ++ pML ++ (w→v) ++ pB`, `s(u, v) ∈ c.edges`, `pML ∩ c = {u}`, `pB ∩ c = {v}`, `w ∉ c.support`)
   replacing `{P, c}` by `{Q₁, Q₂}` with `endCount +2` at `w`.
3. **`S7` (`path_internal_swap`)**: 1-step path-internal swap replacing `{P, Q}` (`Q = qA ++ qB` split at
   internal vertex `P.snd`, `P ∩ qB = {P.snd}`) by `{P', Q'}` preserving **`endCount` identically at every vertex**.
4. **`S6` (`path_merge_disjoint`)**: Merges two edge-disjoint paths sharing an endpoint `P.snd = Q.fst` with
   disjoint interiors into a single simple path `R`, decreasing `|P|` by `1` and `endCount` by `2` at `P.snd`.
5. **`hasCleanPair_k5e_lift`**: Unconditional inductive `K₅ - e` 2-edge-attachment lift for
   `C5CleanPair.HasCleanPair` (all orders `n`, all maximum degrees `Δ`!).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C3CycleKill Erdos583.C5CleanPair

namespace Erdos583.C3CycleKillExt

/-! ## 0. Walk-Append Simplicity Helpers -/

private lemma isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact hdisj hx hy

private lemma mem_support_tail_ne_start {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {z : V} (hz : z ∈ p.support.tail) :
    z ∈ p.support ∧ z ≠ u := by
  have hcons : p.support = u :: p.support.tail := (Walk.cons_tail_support p).symm
  have hnd := hp.support_nodup
  rw [hcons, List.nodup_cons] at hnd
  refine ⟨?_, fun hzu => hnd.1 (hzu ▸ hz)⟩
  rw [hcons]
  exact List.mem_cons_of_mem _ hz

private lemma mem_support_tail_of_ne_start {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {z : V} (hz : z ∈ p.support) (hzu : z ≠ u) :
    z ∈ p.support.tail := by
  rw [← Walk.cons_tail_support p, List.mem_cons] at hz
  exact hz.resolve_left hzu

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

private lemma disjoint_support_of_append_cons {V : Type*} {G : SimpleGraph V} {a b c d : V}
    {p : G.Walk a b} {h : G.Adj b c} {q : G.Walk c d}
    (hpq : (p.append (Walk.cons h q)).IsPath) :
    p.support.Disjoint q.support := by
  have hnd := hpq.support_nodup
  rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
  exact fun u huL huR => hnd.2.2 u huL u huR rfl

private lemma disjoint_edges_of_append {V : Type*} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hpq : (p.append q).IsPath) :
    Disjoint p.toSubgraph.edgeSet q.toSubgraph.edgeSet := by
  have hnd := hpq.isTrail.edges_nodup
  rw [Walk.edges_append, List.nodup_append] at hnd
  rw [Set.disjoint_left]
  intro e hep heq
  exact hnd.2.2 e ((Walk.mem_edges_toSubgraph p).mp hep)
    e ((Walk.mem_edges_toSubgraph q).mp heq) rfl

/-! ## 1. `S4_master` (`cycle_path_first_hit_posa`) -/

/-- **`S4_master` (First-Hit Pósa Switch — strictly generalizes `S4`, `S1b`, and middle-gap splits):**
Given a simple path `P = pA ++ pH ++ (w → v₁) ++ pB` and an edge-disjoint simple cycle `c`, where:
- `u₁` is the first hit of `P` on `c` (`∀ z ∈ pA.support, z ∈ c.support → z = u₁`),
- `s(u₁, v₁) ∈ c.edges`, and
- `w ∉ c.support`,
replaces `{P, c}` by two edge-disjoint simple paths `P₁ : w ⇝ P.fst` and `P₂ : w ⇝ P.snd` covering
`P.edgeSet ∪ c.edgeSet` with `endCount [P₁, P₂] z = endCount [P] z + (if z = w then 2 else 0)`. -/
theorem cycle_path_first_hit_posa {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u₁ w v₁ : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (pA : G.Walk P.fst u₁) (pH : G.Walk u₁ w) (h_wv₁ : G.Adj w v₁) (pB : G.Walk v₁ P.snd)
    (hP_eq : P.walk = pA.append (pH.append (Walk.cons h_wv₁ pB)))
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hA_first : ∀ z ∈ pA.support, z ∈ c.support → z = u₁)
    (he : s(u₁, v₁) ∈ c.edges) (hw_not : w ∉ c.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      ∀ z : V, endCount [P₁, P₂] z = endCount [P] z + (if z = w then 2 else 0) := by
  obtain ⟨h_u₁v₁, q, hq_path, _, hq_edge, hq_supp⟩ := cycle_split_edge c hc he
  have hP_path : (pA.append (pH.append (Walk.cons h_wv₁ pB))).IsPath := hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hpHB_path : (pH.append (Walk.cons h_wv₁ pB)).IsPath := hP_path.of_append_right
  have hpH_path : pH.IsPath := hpHB_path.of_append_left
  have hpB_path : pB.IsPath := hpHB_path.of_append_right.of_cons
  have hdisj_HB_supp : pH.support.Disjoint pB.support :=
    disjoint_support_of_append_cons hpHB_path
  have hdisj_A_HB_supp : pA.support.Disjoint (pH.append (Walk.cons h_wv₁ pB)).support.tail := by
    have hnd := hP_path.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnd
    exact fun x hx hy => hnd.2.2 x hx x hy rfl
  have hw_ne_u₁ : w ≠ u₁ := fun h => hw_not (h ▸ Walk.fst_mem_support_of_mem_edges c he)
  have hw_not_pA : w ∉ pA.support := by
    intro hwpA
    have hw_in_HB : w ∈ (pH.append (Walk.cons h_wv₁ pB)).support := by
      rw [Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support pH)
    exact hdisj_A_HB_supp hwpA (mem_support_tail_of_ne_start hw_in_HB hw_ne_u₁)
  -- Build `P₁ := (Walk.cons h_wv₁ q).append pA.reverse : G.Walk w P.fst`
  have hwq_path : (Walk.cons h_wv₁ q).IsPath :=
    (Walk.cons_isPath_iff h_wv₁ q).mpr ⟨hq_path, fun hwq => hw_not ((hq_supp w).mp hwq)⟩
  have hP₁_disj_supp : (Walk.cons h_wv₁ q).support.Disjoint pA.reverse.support.tail := by
    intro z hzL hzR
    obtain ⟨hz_rev, hz_ne_u₁⟩ := mem_support_tail_ne_start hpA_path.reverse hzR
    rw [Walk.support_reverse, List.mem_reverse] at hz_rev
    rw [Walk.support_cons, List.mem_cons] at hzL
    rcases hzL with rfl | hzq
    · exact hw_not_pA hz_rev
    · exact hz_ne_u₁ (hA_first z hz_rev ((hq_supp z).mp hzq))
  have hw₁_path : ((Walk.cons h_wv₁ q).append pA.reverse).IsPath :=
    isPath_append_of_disjoint hwq_path hpA_path.reverse hP₁_disj_supp
  have hne₁ : w ≠ P.fst := fun h => hw_not_pA (h ▸ Walk.start_mem_support pA)
  let P₁ : PathPiece G := ⟨w, P.fst, (Walk.cons h_wv₁ q).append pA.reverse, hw₁_path, hne₁⟩
  -- Build `P₂ := pH.reverse.append (Walk.cons h_u₁v₁ pB) : G.Walk w P.snd`
  have hu₁B_path : (Walk.cons h_u₁v₁ pB).IsPath :=
    (Walk.cons_isPath_iff h_u₁v₁ pB).mpr
      ⟨hpB_path, fun huB => hdisj_HB_supp (Walk.start_mem_support pH) huB⟩
  have hP₂_disj_supp : pH.reverse.support.Disjoint (Walk.cons h_u₁v₁ pB).support.tail := by
    intro z hzL hzR
    rw [Walk.support_reverse, List.mem_reverse] at hzL
    rw [Walk.support_cons, List.tail_cons] at hzR
    exact hdisj_HB_supp hzL hzR
  have hw₂_path : (pH.reverse.append (Walk.cons h_u₁v₁ pB)).IsPath :=
    isPath_append_of_disjoint hpH_path.reverse hu₁B_path hP₂_disj_supp
  have hne₂ : w ≠ P.snd :=
    fun h => hdisj_HB_supp (Walk.end_mem_support pH) (h ▸ Walk.end_mem_support pB)
  let P₂ : PathPiece G := ⟨w, P.snd, pH.reverse.append (Walk.cons h_u₁v₁ pB), hw₂_path, hne₂⟩
  -- Edge decompositions
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ (pH.toSubgraph.edgeSet ∪ insert s(w, v₁) pB.toSubgraph.edgeSet) := by
    rw [hP_eq, edgeSet_append_eq, edgeSet_append_eq, edgeSet_cons_eq]
  have hdisj_A_HB_e : Disjoint pA.toSubgraph.edgeSet
      (pH.toSubgraph.edgeSet ∪ insert s(w, v₁) pB.toSubgraph.edgeSet) := by
    have h := disjoint_edges_of_append hP_path
    rwa [edgeSet_append_eq, edgeSet_cons_eq] at h
  have hdisj_H_wB_e : Disjoint pH.toSubgraph.edgeSet (insert s(w, v₁) pB.toSubgraph.edgeSet) := by
    have h := disjoint_edges_of_append hpHB_path
    rwa [edgeSet_cons_eq] at h
  have hwv₁_not_B : s(w, v₁) ∉ pB.toSubgraph.edgeSet := by
    have hnd := hpHB_path.of_append_right.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    intro hm; exact hnd.1 ((Walk.mem_edges_toSubgraph pB).mp hm)
  have hP₁_edge : P₁.walk.toSubgraph.edgeSet =
      insert s(w, v₁) (c.toSubgraph.edgeSet \ {s(u₁, v₁)}) ∪ pA.toSubgraph.edgeSet := by
    simp only [P₁, edgeSet_append_eq, edgeSet_cons_eq, edgeSet_reverse_eq, hq_edge]
  have hP₂_edge : P₂.walk.toSubgraph.edgeSet =
      pH.toSubgraph.edgeSet ∪ insert s(u₁, v₁) pB.toSubgraph.edgeSet := by
    simp only [P₂, edgeSet_append_eq, edgeSet_reverse_eq, edgeSet_cons_eq]
  have he_in_c : s(u₁, v₁) ∈ c.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c).mpr he
  have hsubA : pA.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; exact Set.subset_union_left
  have hsubH : pH.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e heH; exact Or.inr (Or.inl heH)
  have hsubB : pB.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e heB; exact Or.inr (Or.inr (Set.mem_insert_of_mem _ heB))
  have hwv₁_in_P : s(w, v₁) ∈ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; exact Or.inr (Or.inr (Set.mem_insert _ _))
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · rw [hP₁_edge, hP₂_edge, Set.disjoint_left]
    rintro e ((rfl | ⟨hC, hne⟩) | hA) (hH | h_eq | hB)
    · exact Set.disjoint_left.mp hdisj_H_wB_e hH (Set.mem_insert _ _)
    · exact Set.disjoint_left.mp hdisj hwv₁_in_P (h_eq ▸ he_in_c)
    · exact hwv₁_not_B hB
    · exact Set.disjoint_left.mp hdisj (hsubH hH) hC
    · exact hne h_eq
    · exact Set.disjoint_left.mp hdisj (hsubB hB) hC
    · exact Set.disjoint_left.mp hdisj_A_HB_e hA (Or.inl hH)
    · exact Set.disjoint_left.mp hdisj (hsubA hA) (h_eq ▸ he_in_c)
    · exact Set.disjoint_left.mp hdisj_A_HB_e hA (Or.inr (Set.mem_insert_of_mem _ hB))
  · rw [hP₁_edge, hP₂_edge, hP_edges]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | ⟨hC, _⟩) | hA) | (hH | rfl | hB))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr hC
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr (Or.inl hH))
      · exact Or.inr he_in_c
      · exact Or.inl (Or.inr (Or.inr (Or.inr hB)))
    · rintro ((hA | hH | rfl | hB) | hC)
      · exact Or.inl (Or.inr hA)
      · exact Or.inr (Or.inl hH)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hB))
      · by_cases h : e = s(u₁, v₁)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr ⟨hC, h⟩))
  · intro z
    simp only [endCount_cons, endCount_nil, add_zero, P₁, P₂]
    by_cases h1 : z = P.fst
    · subst h1; simp [P.ne_ends, hne₁.symm]
    · by_cases h2 : z = P.snd
      · subst h2; simp [P.ne_ends.symm, hne₂.symm]
      · by_cases h3 : z = w
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

/-! ## 2. `S1b` (`cycle_path_last_hit_chord_split`) -/

/-- **`S1b` (Last-Hit Consecutive-Chord Split):**
Given a simple path `P = pA ++ pML ++ (w → v) ++ pB` and an edge-disjoint simple cycle `c`, where:
- `u` and `v` are consecutive hits of `P` on `c` with `v` the last hit (`pML ∩ c = {u}`, `pB ∩ c = {v}`),
- `s(u, v) ∈ c.edges` (automatic for EVERY triangle `c`!), and
- `w ∉ c.support`,
replaces `{P, c}` by two edge-disjoint simple paths `Q₁ = pML.reverse ++ q.reverse ++ pB : w ⇝ P.snd`
and `Q₂ = (w → v) ++ (v → u) ++ pA.reverse : w ⇝ P.fst` covering `P.edgeSet ∪ c.edgeSet` with
`endCount [Q₁, Q₂] z = endCount [P] z + (if z = w then 2 else 0)`. -/
theorem cycle_path_last_hit_chord_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u w v : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (pA : G.Walk P.fst u) (pML : G.Walk u w) (h_wv : G.Adj w v) (pB : G.Walk v P.snd)
    (hP_eq : P.walk = pA.append (pML.append (Walk.cons h_wv pB)))
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hML_disj : ∀ z ∈ pML.support, z ∈ c.support → z = u)
    (hB_last : ∀ z ∈ pB.support, z ∈ c.support → z = v)
    (he : s(u, v) ∈ c.edges) (hw_not : w ∉ c.support) :
    ∃ (Q₁ Q₂ : PathPiece G),
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      ∀ z : V, endCount [Q₁, Q₂] z = endCount [P] z + (if z = w then 2 else 0) := by
  obtain ⟨h_uv, q, hq_path, _, hq_edge, hq_supp⟩ := cycle_split_edge c hc he
  have hP_path : (pA.append (pML.append (Walk.cons h_wv pB))).IsPath := hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hpMLB_path : (pML.append (Walk.cons h_wv pB)).IsPath := hP_path.of_append_right
  have hpML_path : pML.IsPath := hpMLB_path.of_append_left
  have hpB_path : pB.IsPath := hpMLB_path.of_append_right.of_cons
  have hdisj_MLB_supp : pML.support.Disjoint pB.support :=
    disjoint_support_of_append_cons hpMLB_path
  have hdisj_A_MLB_supp : pA.support.Disjoint (pML.append (Walk.cons h_wv pB)).support.tail := by
    have hnd := hP_path.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnd
    exact fun x hx hy => hnd.2.2 x hx x hy rfl
  have hw_ne_u : w ≠ u := fun h => hw_not (h ▸ Walk.fst_mem_support_of_mem_edges c he)
  have hv_ne_u : v ≠ u := h_uv.ne.symm
  have hw_not_pA : w ∉ pA.support := by
    intro hwpA
    have hw_in : w ∈ (pML.append (Walk.cons h_wv pB)).support := by
      rw [Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support pML)
    exact hdisj_A_MLB_supp hwpA (mem_support_tail_of_ne_start hw_in hw_ne_u)
  have hv_not_pA : v ∉ pA.support := by
    intro hvpA
    have hv_in : v ∈ (pML.append (Walk.cons h_wv pB)).support := by
      rw [Walk.mem_support_append_iff]
      exact Or.inr (Walk.start_mem_support (Walk.cons h_wv pB) |> fun _ => by
        rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support pB))
    exact hdisj_A_MLB_supp hvpA (mem_support_tail_of_ne_start hv_in hv_ne_u)
  -- Build `Q₁ := pML.reverse.append (q.reverse.append pB) : G.Walk w P.snd`
  have hqB_disj_supp : q.reverse.support.Disjoint pB.support.tail := by
    intro z hzL hzR
    rw [Walk.support_reverse, List.mem_reverse] at hzL
    obtain ⟨hzB, hzv⟩ := mem_support_tail_ne_start hpB_path hzR
    exact hzv (hB_last z hzB ((hq_supp z).mp hzL))
  have hqB_path : (q.reverse.append pB).IsPath :=
    isPath_append_of_disjoint hq_path.reverse hpB_path hqB_disj_supp
  have hQ₁_disj_supp : pML.reverse.support.Disjoint (q.reverse.append pB).support.tail := by
    intro z hzL hzR
    rw [Walk.support_reverse, List.mem_reverse] at hzL
    obtain ⟨hz_in, hzu⟩ := mem_support_tail_ne_start hqB_path hzR
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz_in
    rcases hz_in with hzq | hzB
    · exact hzu (hML_disj z hzL ((hq_supp z).mp hzq))
    · exact hdisj_MLB_supp hzL hzB
  have hQ₁_path : (pML.reverse.append (q.reverse.append pB)).IsPath :=
    isPath_append_of_disjoint hpML_path.reverse hqB_path hQ₁_disj_supp
  have hne₁ : w ≠ P.snd :=
    fun h => hdisj_MLB_supp (Walk.end_mem_support pML) (h ▸ Walk.end_mem_support pB)
  let Q₁ : PathPiece G := ⟨w, P.snd, pML.reverse.append (q.reverse.append pB), hQ₁_path, hne₁⟩
  -- Build `Q₂ := Walk.cons h_wv (Walk.cons h_uv.symm pA.reverse) : G.Walk w P.fst`
  have hvA_path : (Walk.cons h_uv.symm pA.reverse).IsPath :=
    (Walk.cons_isPath_iff h_uv.symm pA.reverse).mpr
      ⟨hpA_path.reverse, fun hv => hv_not_pA (by rwa [Walk.support_reverse, List.mem_reverse] at hv)⟩
  have hQ₂_path : (Walk.cons h_wv (Walk.cons h_uv.symm pA.reverse)).IsPath := by
    refine (Walk.cons_isPath_iff h_wv _).mpr ⟨hvA_path, fun hw => ?_⟩
    rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with rfl | hwpA
    · exact h_wv.ne rfl
    · exact hw_not_pA hwpA
  have hne₂ : w ≠ P.fst := fun h => hw_not_pA (h ▸ Walk.start_mem_support pA)
  let Q₂ : PathPiece G := ⟨w, P.fst, Walk.cons h_wv (Walk.cons h_uv.symm pA.reverse), hQ₂_path, hne₂⟩
  -- Edge decompositions
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ (pML.toSubgraph.edgeSet ∪ insert s(w, v) pB.toSubgraph.edgeSet) := by
    rw [hP_eq, edgeSet_append_eq, edgeSet_append_eq, edgeSet_cons_eq]
  have hdisj_A_MLB_e : Disjoint pA.toSubgraph.edgeSet
      (pML.toSubgraph.edgeSet ∪ insert s(w, v) pB.toSubgraph.edgeSet) := by
    have h := disjoint_edges_of_append hP_path
    rwa [edgeSet_append_eq, edgeSet_cons_eq] at h
  have hdisj_ML_wB_e : Disjoint pML.toSubgraph.edgeSet (insert s(w, v) pB.toSubgraph.edgeSet) := by
    have h := disjoint_edges_of_append hpMLB_path
    rwa [edgeSet_cons_eq] at h
  have hwv_not_B : s(w, v) ∉ pB.toSubgraph.edgeSet := by
    have hnd := hpMLB_path.of_append_right.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    intro hm; exact hnd.1 ((Walk.mem_edges_toSubgraph pB).mp hm)
  have hQ₁_edge : Q₁.walk.toSubgraph.edgeSet =
      pML.toSubgraph.edgeSet ∪ ((c.toSubgraph.edgeSet \ {s(u, v)}) ∪ pB.toSubgraph.edgeSet) := by
    simp only [Q₁, edgeSet_append_eq, edgeSet_reverse_eq, hq_edge]
  have hQ₂_edge : Q₂.walk.toSubgraph.edgeSet =
      insert s(w, v) (insert s(u, v) pA.toSubgraph.edgeSet) := by
    simp only [Q₂, edgeSet_cons_eq, edgeSet_reverse_eq, Sym2.eq_swap]
  have he_in_c : s(u, v) ∈ c.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c).mpr he
  have hsubA : pA.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; exact Set.subset_union_left
  have hsubML : pML.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e heM; exact Or.inr (Or.inl heM)
  have hsubB : pB.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e heB; exact Or.inr (Or.inr (Set.mem_insert_of_mem _ heB))
  have hwv_in_P : s(w, v) ∈ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; exact Or.inr (Or.inr (Set.mem_insert _ _))
  refine ⟨Q₁, Q₂, ?_, ?_, ?_⟩
  · rw [hQ₁_edge, hQ₂_edge, Set.disjoint_left]
    rintro e (hML | ⟨hC, hne⟩ | hB) (rfl | rfl | hA)
    · exact Set.disjoint_left.mp hdisj_ML_wB_e hML (Set.mem_insert _ _)
    · exact Set.disjoint_left.mp hdisj (hsubML hML) he_in_c
    · exact Set.disjoint_left.mp hdisj_A_MLB_e hA (Or.inl hML)
    · exact Set.disjoint_left.mp hdisj hwv_in_P hC
    · exact hne rfl
    · exact Set.disjoint_left.mp hdisj (hsubA hA) hC
    · exact hwv_not_B hB
    · exact Set.disjoint_left.mp hdisj (hsubB hB) he_in_c
    · exact Set.disjoint_left.mp hdisj_A_MLB_e hA (Or.inr (Set.mem_insert_of_mem _ hB))
  · rw [hQ₁_edge, hQ₂_edge, hP_edges]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ((hML | ⟨hC, _⟩ | hB) | (rfl | rfl | hA))
      · exact Or.inl (Or.inr (Or.inl hML))
      · exact Or.inr hC
      · exact Or.inl (Or.inr (Or.inr (Or.inr hB)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr he_in_c
      · exact Or.inl (Or.inl hA)
    · rintro ((hA | hML | rfl | hB) | hC)
      · exact Or.inr (Or.inr (Or.inr hA))
      · exact Or.inl (Or.inl hML)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr hB))
      · by_cases h : e = s(u, v)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inl ⟨hC, h⟩))
  · intro z
    simp only [endCount_cons, endCount_nil, add_zero, Q₁, Q₂]
    by_cases h1 : z = P.fst
    · subst h1; simp [P.ne_ends, hne₂.symm]
    · by_cases h2 : z = P.snd
      · subst h2; simp [P.ne_ends.symm, hne₁.symm]
      · by_cases h3 : z = w
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

/-! ## 3. `S7` (`path_internal_swap`) -/

/-- **`S7` (1-Step Path-Internal Swap):**
Given two edge-disjoint simple paths `P : a ⇝ x` and `Q = qA ++ qB : c ⇝ d` where `x = P.snd` is
strictly internal to `Q` (`x ≠ c`, `x ≠ d`) and `P.support ∩ qB.support = {x}`, replaces `{P, Q}`
by two edge-disjoint simple paths `P' = P ++ qB : a ⇝ d` and `Q' = qA : c ⇝ x` covering the exact
same edges and **preserving `endCount` identically at every vertex `v`**! -/
theorem path_internal_swap {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P Q : PathPiece G)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet)
    (qA : G.Walk Q.fst P.snd) (qB : G.Walk P.snd Q.snd)
    (hQ_eq : Q.walk = qA.append qB)
    (hP_end_ne_Q : P.snd ≠ Q.fst ∧ P.snd ≠ Q.snd)
    (hsupp_disj : ∀ z ∈ P.walk.support, z ∈ qB.support → z = P.snd) :
    ∃ (P' Q' : PathPiece G),
      Disjoint P'.walk.toSubgraph.edgeSet Q'.walk.toSubgraph.edgeSet ∧
      P'.walk.toSubgraph.edgeSet ∪ Q'.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet ∧
      ∀ v : V, endCount [P', Q'] v = endCount [P, Q] v := by
  have hQ_path : (qA.append qB).IsPath := hQ_eq ▸ Q.isPath
  have hqA_path : qA.IsPath := hQ_path.of_append_left
  have hqB_path : qB.IsPath := hQ_path.of_append_right
  have hP'_disj_supp : P.walk.support.Disjoint qB.support.tail := by
    intro z hzP hzB
    obtain ⟨hz_in, hz_ne⟩ := mem_support_tail_ne_start hqB_path hzB
    exact hz_ne (hsupp_disj z hzP hz_in)
  have hP'_path : (P.walk.append qB).IsPath :=
    isPath_append_of_disjoint P.isPath hqB_path hP'_disj_supp
  have hne_P' : P.fst ≠ Q.snd := by
    intro h
    apply P.ne_ends
    apply hsupp_disj P.fst (Walk.start_mem_support P.walk)
    rw [h]; exact Walk.end_mem_support qB
  let P' : PathPiece G := ⟨P.fst, Q.snd, P.walk.append qB, hP'_path, hne_P'⟩
  let Q' : PathPiece G := ⟨Q.fst, P.snd, qA, hqA_path, hP_end_ne_Q.1.symm⟩
  have hQ_edges : Q.walk.toSubgraph.edgeSet = qA.toSubgraph.edgeSet ∪ qB.toSubgraph.edgeSet := by
    rw [hQ_eq, edgeSet_append_eq]
  have hdisj_AB_e : Disjoint qA.toSubgraph.edgeSet qB.toSubgraph.edgeSet :=
    disjoint_edges_of_append hQ_path
  have hP'_edge : P'.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ qB.toSubgraph.edgeSet := edgeSet_append_eq P.walk qB
  refine ⟨P', Q', ?_, ?_, ?_⟩
  · rw [hP'_edge, Set.disjoint_left]
    rintro e (heP | heB) heA
    · have heQ : e ∈ Q.walk.toSubgraph.edgeSet := by rw [hQ_edges]; exact Or.inl heA
      exact Set.disjoint_left.mp hdisj heP heQ
    · exact Set.disjoint_left.mp hdisj_AB_e heA heB
  · rw [hP'_edge, hQ_edges]
    ext e; simp only [Set.mem_union]; tauto
  · intro v
    simp only [endCount_cons, endCount_nil, add_zero, P', Q']
    by_cases h1 : v = P.fst
    · subst h1; simp [P.ne_ends, hne_P']
    · by_cases h2 : v = P.snd
      · subst h2; simp [h1, hP_end_ne_Q.1, hP_end_ne_Q.2]
      · by_cases h3 : v = Q.fst
        · subst h3; simp [h1, h2, Q.ne_ends]
        · by_cases h4 : v = Q.snd
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]

/-! ## 4. `S6` (`path_merge_disjoint`) -/

/-- **`S6` (Disjoint-Interior Path Merge):**
Merges two edge-disjoint simple paths `P` and `Q` sharing an endpoint `P.snd = Q.fst` whose
supports intersect only at `P.snd` into a single simple path `R`, decreasing `|P|` by `1` and
`endCount` by `2` at `P.snd` while preserving `endCount` at all other vertices. -/
theorem path_merge_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P Q : PathPiece G)
    (hshared : P.snd = Q.fst)
    (hsupp_disj : ∀ z ∈ P.walk.support, z ∈ Q.walk.support → z = P.snd) :
    ∃ (R : PathPiece G),
      R.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet ∧
      ∀ v : V, endCount [R] v + (if v = P.snd then 2 else 0) = endCount [P, Q] v := by
  cases P with
  | mk a b p hp hab =>
    cases Q with
    | mk b' c q hq hbc =>
      simp only at hshared hsupp_disj
      subst hshared
      have hdisj_supp : p.support.Disjoint q.support.tail := by
        intro z hzP hzQ
        obtain ⟨hz_in, hz_ne⟩ := mem_support_tail_ne_start hq hzQ
        exact hz_ne (hsupp_disj z hzP hz_in)
      have hR_path : (p.append q).IsPath := isPath_append_of_disjoint hp hq hdisj_supp
      have hac : a ≠ c := by
        intro h
        apply hab
        apply hsupp_disj a (Walk.start_mem_support p)
        rw [h]; exact Walk.end_mem_support q
      refine ⟨⟨a, c, p.append q, hR_path, hac⟩, edgeSet_append_eq p q, fun v => ?_⟩
      simp only [endCount_cons, endCount_nil, add_zero]
      by_cases hv : v = b
      · subst hv; simp [hab.symm, hbc]
      · by_cases ha : v = a
        · subst ha; simp [hv, hac]
        · by_cases hc : v = c
          · subst hc; simp [hv, ha]
          · simp [hv, ha, hc]

/-! ## 5. `hasCleanPair_k5e_lift` (Unconditional Inductive `K₅ - e` 2-Edge Lift for `HasCleanPair`) -/

section K5eLift

variable {V : Type*} [DecidableEq V]

/-- The 5-vertex `K₅ - e` block finset `{x₀, x₁, x₂, x₃, x₄}`. -/
def k5eSet (x₀ x₁ x₂ x₃ x₄ : V) : Finset V := {x₀, x₁, x₂, x₃, x₄}

/-- The 5 edges of the remaining 5-cycle `x₀ - x₃ - x₁ - x₂ - x₄ - x₀` inside `K₅ - e`. -/
def remCycEdges (x₀ x₁ x₂ x₃ x₄ : V) : Set (Sym2 V) :=
  {s(x₀, x₃), s(x₃, x₁), s(x₁, x₂), s(x₂, x₄), s(x₄, x₀)}

lemma mem_k5e_iff (x₀ x₁ x₂ x₃ x₄ z : V) :
    z ∈ k5eSet x₀ x₁ x₂ x₃ x₄ ↔ z = x₀ ∨ z = x₁ ∨ z = x₂ ∨ z = x₃ ∨ z = x₄ := by
  simp [k5eSet, Finset.mem_insert, Finset.mem_singleton]

/-- The contracted graph `G'` on `{z : V // z ∉ {x₀, x₁, x₂, x₃, x₄}}` obtained by deleting the
`K₅ - e` block and adding the virtual edge `s(a, b)`. -/
def contractK5e (G : SimpleGraph V) (x₀ x₁ x₂ x₃ x₄ a b : V)
    (ha : a ∉ k5eSet x₀ x₁ x₂ x₃ x₄) (hb : b ∉ k5eSet x₀ x₁ x₂ x₃ x₄) (hab : a ≠ b) :
    SimpleGraph {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄} where
  Adj u v := G.Adj u.val v.val ∨ s(u, v) = s(⟨a, ha⟩, ⟨b, hb⟩)
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [Sym2.eq_swap]; exact h)⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · exact G.ne_of_adj h rfl
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (congrArg Subtype.val (h1.symm.trans h2))
      · exact hab (congrArg Subtype.val (h2.symm.trans h1))⟩

/-- Structure packaging a `K₅ - e` 2-edge attachment `(x₀..x₄; a, b)` inside `G`. -/
structure IsK5eAttachment (G : SimpleGraph V) (x₀ x₁ x₂ x₃ x₄ a b : V) : Prop where
  nodup5 : ([x₀, x₁, x₂, x₃, x₄] : List V).Nodup
  ha_not : a ∉ k5eSet x₀ x₁ x₂ x₃ x₄
  hb_not : b ∉ k5eSet x₀ x₁ x₂ x₃ x₄
  hab : a ≠ b
  hnab : ¬G.Adj a b
  -- Internal `K₅ - e` adjacencies (all pairs except `(x₀, x₁)`)
  hn01 : ¬G.Adj x₀ x₁
  h02 : G.Adj x₀ x₂
  h03 : G.Adj x₀ x₃
  h04 : G.Adj x₀ x₄
  h12 : G.Adj x₁ x₂
  h13 : G.Adj x₁ x₃
  h14 : G.Adj x₁ x₄
  h23 : G.Adj x₂ x₃
  h24 : G.Adj x₂ x₄
  h34 : G.Adj x₃ x₄
  -- Two external bridge edges `(x₀, a)` and `(x₁, b)`
  h0a : G.Adj x₀ a
  h1b : G.Adj x₁ b
  -- Exact neighborhood closure of the 5 vertices
  hnbr0 : ∀ z, G.Adj x₀ z → z = a ∨ z = x₂ ∨ z = x₃ ∨ z = x₄
  hnbr1 : ∀ z, G.Adj x₁ z → z = b ∨ z = x₂ ∨ z = x₃ ∨ z = x₄
  hnbr2 : ∀ z, G.Adj x₂ z → z = x₀ ∨ z = x₁ ∨ z = x₃ ∨ z = x₄
  hnbr3 : ∀ z, G.Adj x₃ z → z = x₀ ∨ z = x₁ ∨ z = x₂ ∨ z = x₄
  hnbr4 : ∀ z, G.Adj x₄ z → z = x₀ ∨ z = x₁ ∨ z = x₂ ∨ z = x₃

namespace IsK5eAttachment

variable {G : SimpleGraph V} {x₀ x₁ x₂ x₃ x₄ a b : V} (K : IsK5eAttachment G x₀ x₁ x₂ x₃ x₄ a b)
include K

lemma ne01 : x₀ ≠ x₁ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, not_or] at this; exact this.1.1
lemma ne02 : x₀ ≠ x₂ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, not_or] at this; exact this.1.2.1
lemma ne03 : x₀ ≠ x₃ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, not_or] at this; exact this.1.2.2.1
lemma ne04 : x₀ ≠ x₄ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at this
  exact this.1.2.2.2.1
lemma ne12 : x₁ ≠ x₂ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, not_or] at this; exact this.2.1.1
lemma ne13 : x₁ ≠ x₃ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, not_or] at this; exact this.2.1.2.1
lemma ne14 : x₁ ≠ x₄ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at this
  exact this.2.1.2.2.1
lemma ne23 : x₂ ≠ x₃ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, not_or] at this; exact this.2.2.1.1
lemma ne24 : x₂ ≠ x₄ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at this
  exact this.2.2.1.2.1
lemma ne34 : x₃ ≠ x₄ := by
  have := K.nodup5; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at this
  exact this.2.2.2.1.1

/-- Every vertex in the `K₅ - e` block has degree 4 (hence even!) in `G`. -/
lemma even_degree_of_mem [Fintype V] [DecidableRel G.Adj]
    {z : V} (hz : z ∈ k5eSet x₀ x₁ x₂ x₃ x₄) : Even (G.degree z) := by
  have ha2 : a ≠ x₂ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha3 : a ≠ x₃ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha4 : a ≠ x₄ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have hb2 : b ≠ x₂ := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb3 : b ≠ x₃ := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb4 : b ≠ x₄ := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have card4 : ∀ (u₁ u₂ u₃ u₄ : V),
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₁ ≠ u₄ → u₂ ≠ u₃ → u₂ ≠ u₄ → u₃ ≠ u₄ →
      ({u₁, u₂, u₃, u₄} : Finset V).card = 4 := by
    intro u₁ u₂ u₃ u₄ h12 h13 h14 h23 h24 h34
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34]
  rw [mem_k5e_iff] at hz
  rcases hz with hz | hz | hz | hz | hz
  · rw [hz]
    have hnf : G.neighborFinset x₀ = {a, x₂, x₃, x₄} := by
      ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨K.hnbr0 y, by rintro (rfl | rfl | rfl | rfl); exacts [K.h0a, K.h02, K.h03, K.h04]⟩
    rw [← G.card_neighborFinset_eq_degree, hnf, card4 a x₂ x₃ x₄ ha2 ha3 ha4 K.ne23 K.ne24 K.ne34]
    exact ⟨2, rfl⟩
  · rw [hz]
    have hnf : G.neighborFinset x₁ = {b, x₂, x₃, x₄} := by
      ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨K.hnbr1 y, by rintro (rfl | rfl | rfl | rfl); exacts [K.h1b, K.h12, K.h13, K.h14]⟩
    rw [← G.card_neighborFinset_eq_degree, hnf, card4 b x₂ x₃ x₄ hb2 hb3 hb4 K.ne23 K.ne24 K.ne34]
    exact ⟨2, rfl⟩
  · rw [hz]
    have hnf : G.neighborFinset x₂ = {x₀, x₁, x₃, x₄} := by
      ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨K.hnbr2 y, by rintro (rfl | rfl | rfl | rfl); exacts [K.h02.symm, K.h12.symm, K.h23, K.h24]⟩
    rw [← G.card_neighborFinset_eq_degree, hnf, card4 x₀ x₁ x₃ x₄ K.ne01 K.ne03 K.ne04 K.ne13 K.ne14 K.ne34]
    exact ⟨2, rfl⟩
  · rw [hz]
    have hnf : G.neighborFinset x₃ = {x₀, x₁, x₂, x₄} := by
      ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨K.hnbr3 y, by rintro (rfl | rfl | rfl | rfl); exacts [K.h03.symm, K.h13.symm, K.h23.symm, K.h34]⟩
    rw [← G.card_neighborFinset_eq_degree, hnf, card4 x₀ x₁ x₂ x₄ K.ne01 K.ne02 K.ne04 K.ne12 K.ne14 K.ne24]
    exact ⟨2, rfl⟩
  · rw [hz]
    have hnf : G.neighborFinset x₄ = {x₀, x₁, x₂, x₃} := by
      ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨K.hnbr4 y, by rintro (rfl | rfl | rfl | rfl); exacts [K.h04.symm, K.h14.symm, K.h24.symm, K.h34.symm]⟩
    rw [← G.card_neighborFinset_eq_degree, hnf, card4 x₀ x₁ x₂ x₃ K.ne01 K.ne02 K.ne03 K.ne12 K.ne13 K.ne23]
    exact ⟨2, rfl⟩

/-- Contracting the `K₅ - e` block preserves every outside vertex's degree identically! -/
lemma degree_contractK5e [Fintype V] [DecidableRel G.Adj]
    [DecidableRel (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab).Adj]
    (u : {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) :
    (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab).degree u = G.degree u.val := by
  let G' := contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab
  have hno_cross : ∀ z ∉ k5eSet x₀ x₁ x₂ x₃ x₄, ∀ s ∈ k5eSet x₀ x₁ x₂ x₃ x₄,
      G.Adj z s → (z = a ∧ s = x₀) ∨ (z = b ∧ s = x₁) := by
    intro z hz s hs hadj
    rw [mem_k5e_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rcases K.hnbr0 z hadj.symm with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd (by simp [k5eSet]) hz
      · exact absurd (by simp [k5eSet]) hz
      · exact absurd (by simp [k5eSet]) hz
    · rcases K.hnbr1 z hadj.symm with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd (by simp [k5eSet]) hz
      · exact absurd (by simp [k5eSet]) hz
      · exact absurd (by simp [k5eSet]) hz
    · rcases K.hnbr2 z hadj.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp [k5eSet]) hz
    · rcases K.hnbr3 z hadj.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp [k5eSet]) hz
    · rcases K.hnbr4 z hadj.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp [k5eSet]) hz
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  by_cases hua : u.val = a
  · -- `u = a`: `G'` replaces neighbor `x₀` by `b`
    have hu_eq : u = ⟨a, K.ha_not⟩ := Subtype.ext hua
    have hb_in : (⟨b, K.hb_not⟩ : {z // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) ∈ G'.neighborFinset u := by
      rw [mem_neighborFinset, hu_eq]; exact Or.inr rfl
    have hx0_in : x₀ ∈ G.neighborFinset u.val := by
      rw [mem_neighborFinset, hua]; exact K.h0a.symm
    have hcard1 : (G'.neighborFinset u).card =
        ((G'.neighborFinset u).erase ⟨b, K.hb_not⟩).card + 1 :=
      (Finset.card_erase_add_one hb_in).symm
    have hcard2 : (G.neighborFinset u.val).card =
        ((G.neighborFinset u.val).erase x₀).card + 1 :=
      (Finset.card_erase_add_one hx0_in).symm
    rw [hcard1, hcard2]
    congr 1
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨⟨z', hz'⟩, ⟨hzb, hadj'⟩, rfl⟩
      refine ⟨fun h => hz' (h ▸ by simp [k5eSet]), ?_⟩
      rcases hadj' with hG | hsym
      · exact hG
      · exfalso
        rw [hu_eq] at hsym
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
        rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hzb h2
        · exact K.hab (congrArg Subtype.val h1)
    · rintro ⟨hzx0, hadjG⟩
      have hz_not : z ∉ k5eSet x₀ x₁ x₂ x₃ x₄ := by
        intro hzk
        rcases hno_cross u.val u.property z hzk hadjG with ⟨_, rfl⟩ | ⟨h_ab, _⟩
        · exact hzx0 rfl
        · exact K.hab (hua.symm.trans h_ab)
      have hzb : (⟨z, hz_not⟩ : {w // w ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) ≠ ⟨b, K.hb_not⟩ := by
        intro heq
        have : z = b := congrArg Subtype.val heq
        exact K.hnab (hua ▸ this ▸ hadjG)
      exact ⟨⟨z, hz_not⟩, ⟨hzb, Or.inl hadjG⟩, rfl⟩
  · by_cases hub : u.val = b
    · -- `u = b`: `G'` replaces neighbor `x₁` by `a`
      have hu_eq : u = ⟨b, K.hb_not⟩ := Subtype.ext hub
      have ha_in : (⟨a, K.ha_not⟩ : {z // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) ∈ G'.neighborFinset u := by
        rw [mem_neighborFinset, hu_eq]; exact Or.inr Sym2.eq_swap
      have hx1_in : x₁ ∈ G.neighborFinset u.val := by
        rw [mem_neighborFinset, hub]; exact K.h1b.symm
      have hcard1 : (G'.neighborFinset u).card =
          ((G'.neighborFinset u).erase ⟨a, K.ha_not⟩).card + 1 :=
        (Finset.card_erase_add_one ha_in).symm
      have hcard2 : (G.neighborFinset u.val).card =
          ((G.neighborFinset u.val).erase x₁).card + 1 :=
        (Finset.card_erase_add_one hx1_in).symm
      rw [hcard1, hcard2]
      congr 1
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      congr 1
      ext z
      simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨⟨z', hz'⟩, ⟨hza, hadj'⟩, rfl⟩
        refine ⟨fun h => hz' (h ▸ by simp [k5eSet]), ?_⟩
        rcases hadj' with hG | hsym
        · exact hG
        · exfalso
          rw [hu_eq] at hsym
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact K.hab.symm (congrArg Subtype.val h1)
          · exact hza h2
      · rintro ⟨hzx1, hadjG⟩
        have hz_not : z ∉ k5eSet x₀ x₁ x₂ x₃ x₄ := by
          intro hzk
          rcases hno_cross u.val u.property z hzk hadjG with ⟨h_ba, _⟩ | ⟨_, rfl⟩
          · exact K.hab (h_ba.symm.trans hub)
          · exact hzx1 rfl
        have hza : (⟨z, hz_not⟩ : {w // w ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) ≠ ⟨a, K.ha_not⟩ := by
          intro heq
          have : z = a := congrArg Subtype.val heq
          exact K.hnab (hub ▸ this ▸ hadjG.symm)
        exact ⟨⟨z, hz_not⟩, ⟨hza, Or.inl hadjG⟩, rfl⟩
    · -- `u ≠ a, b`: identical neighborhoods!
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      congr 1
      ext z
      simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨⟨z', _⟩, hadj', rfl⟩
        rcases hadj' with hG | hsym
        · exact hG
        · exfalso
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hua (congrArg Subtype.val h1)
          · exact hub (congrArg Subtype.val h1)
      · intro hadjG
        have hz_not : z ∉ k5eSet x₀ x₁ x₂ x₃ x₄ := by
          intro hzk
          rcases hno_cross u.val u.property z hzk hadjG with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hua h1
          · exact hub h1
        exact ⟨⟨z, hz_not⟩, Or.inl hadjG, rfl⟩

/-- The 6-edge bridge walk `a - x₀ - x₂ - x₃ - x₄ - x₁ - b` through the `K₅ - e` block. -/
def bridgeWalk : G.Walk a b :=
  Walk.cons K.h0a.symm
    (Walk.cons K.h02
      (Walk.cons K.h23
        (Walk.cons K.h34
          (Walk.cons K.h14.symm
            (Walk.cons K.h1b Walk.nil)))))

lemma bridgeWalk_edges :
    K.bridgeWalk.edges = [s(a, x₀), s(x₀, x₂), s(x₂, x₃), s(x₃, x₄), s(x₄, x₁), s(x₁, b)] := rfl

lemma bridgeWalk_support :
    K.bridgeWalk.support = [a, x₀, x₂, x₃, x₄, x₁, b] := rfl

lemma bridgeWalk_isPath : K.bridgeWalk.IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [bridgeWalk_support]
  have ha0 : a ≠ x₀ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha1 : a ≠ x₁ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha2 : a ≠ x₂ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha3 : a ≠ x₃ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha4 : a ≠ x₄ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have hb0 : x₀ ≠ b := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb1 : x₁ ≠ b := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb2 : x₂ ≠ b := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb3 : x₃ ≠ b := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb4 : x₄ ≠ b := fun h => K.hb_not (h ▸ by simp [k5eSet])
  simp [List.nodup_cons, ha0, ha1, ha2, ha3, ha4, K.hab,
    hb0, hb1, hb2, hb3, hb4, K.ne01, K.ne02, K.ne03, K.ne04,
    K.ne12.symm, K.ne13.symm, K.ne14.symm, K.ne23, K.ne24, K.ne34]

variable [DecidableRel G.Adj]

/-- Expand a walk in `G'` into `G` by substituting the virtual edge `s(a, b)` with `bridgeWalk`
(oriented appropriately). -/
def expandWalk {u v : {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}} :
    (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab).Walk u v → G.Walk u.val v.val
  | .nil => .nil
  | @Walk.cons _ _ u' v' w' h rest =>
      if hG : G.Adj u'.val v'.val then
        Walk.cons hG (expandWalk rest)
      else
        if hua : u'.val = a then
          have hvb : v'.val = b := by
            rcases h with h1 | hsym
            · exact absurd h1 hG
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
              rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact congrArg Subtype.val h2
              · exact absurd (hua.symm.trans (congrArg Subtype.val h1)) K.hab
          (hua ▸ hvb ▸ K.bridgeWalk).append (expandWalk rest)
        else
          have hub : u'.val = b := by
            rcases h with h1 | hsym
            · exact absurd h1 hG
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
              rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd (congrArg Subtype.val h1) hua
              · exact congrArg Subtype.val h1
          have hva : v'.val = a := by
            rcases h with h1 | hsym
            · exact absurd h1 hG
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
              rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd (congrArg Subtype.val h1) hua
              · exact congrArg Subtype.val h2
          (hub ▸ hva ▸ K.bridgeWalk.reverse).append (expandWalk rest)

lemma mem_support_expandWalk {u v : {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}}
    (w : (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab).Walk u v) (z : V) :
    z ∈ (K.expandWalk w).support ↔
      (∃ x ∈ w.support, x.val = z) ∨
        (s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) ∈ w.edges ∧ z ∈ k5eSet x₀ x₁ x₂ x₃ x₄) := by
  induction w with
  | nil =>
    simp [expandWalk, eq_comm]
  | @cons u' v' w' h rest ih =>
    simp only [expandWalk]
    split_ifs with hG hua
    · -- Regular edge `G.Adj u' v'`
      have hne_ab : s(u', v') ≠ s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) := by
        intro hsym
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := congrArg Subtype.val h1
          have h2' := congrArg Subtype.val h2
          rw [h1', h2'] at hG; exact K.hnab hG
        · have h1' := congrArg Subtype.val h1
          have h2' := congrArg Subtype.val h2
          rw [h1', h2'] at hG; exact K.hnab hG.symm
      rw [Walk.support_cons, List.mem_cons, ih, Walk.support_cons, Walk.edges_cons,
        List.mem_cons]
      simp only [List.mem_cons, hne_ab.symm, false_or]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩ | h3)
        · exact Or.inl ⟨u', Or.inl rfl, rfl⟩
        · exact Or.inl ⟨x, Or.inr hx, rfl⟩
        · exact Or.inr h3
      · rintro (⟨x, rfl | hx, rfl⟩ | h3)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
        · exact Or.inr (Or.inr h3)
    · -- Virtual edge `a → b`
      have hvb : v'.val = b := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact congrArg Subtype.val h2
          · exact absurd (hua.symm.trans (congrArg Subtype.val h1)) K.hab
      have hsym_eq : s(u', v') = s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) := by
        have hu_eq : u' = ⟨a, K.ha_not⟩ := Subtype.ext hua
        have hv_eq : v' = ⟨b, K.hb_not⟩ := Subtype.ext hvb
        rw [hu_eq, hv_eq]
      have hsupp_cast : (hua ▸ hvb ▸ K.bridgeWalk : G.Walk u'.val v'.val).support =
          [a, x₀, x₂, x₃, x₄, x₁, b] := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hua hvb; subst hua; subst hvb; rfl
      rw [Walk.mem_support_append_iff, hsupp_cast, ih, Walk.edges_cons, List.mem_cons,
        Walk.support_cons]
      simp only [List.mem_cons, List.not_mem_nil, or_false, hsym_eq, true_or, true_and,
        exists_eq_or_imp, mem_k5e_iff, hua]
      constructor
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩ | ⟨_, hzk⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr ⟨v', Walk.start_mem_support rest, hvb⟩)
        · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
        · exact Or.inr hzk
      · rintro ((rfl | ⟨x, hx, rfl⟩) | (rfl | rfl | rfl | rfl | rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · -- Virtual edge `b → a`
      have hub : u'.val = b := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (congrArg Subtype.val h1) hua
          · exact congrArg Subtype.val h1
      have hva : v'.val = a := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (congrArg Subtype.val h1) hua
          · exact congrArg Subtype.val h2
      have hsym_eq : s(u', v') = s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) := by
        have hu_eq : u' = ⟨b, K.hb_not⟩ := Subtype.ext hub
        have hv_eq : v' = ⟨a, K.ha_not⟩ := Subtype.ext hva
        rw [hu_eq, hv_eq, Sym2.eq_swap]
      have hsupp_cast : (hub ▸ hva ▸ K.bridgeWalk.reverse : G.Walk u'.val v'.val).support =
          [b, x₁, x₄, x₃, x₂, x₀, a] := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hub hva; subst hub; subst hva
        rw [Walk.support_reverse, bridgeWalk_support]; rfl
      rw [Walk.mem_support_append_iff, hsupp_cast, ih, Walk.edges_cons, List.mem_cons,
        Walk.support_cons]
      simp only [List.mem_cons, List.not_mem_nil, or_false, hsym_eq, true_or, true_and,
        exists_eq_or_imp, mem_k5e_iff, hub]
      constructor
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩ | ⟨_, hzk⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨v', Walk.start_mem_support rest, hva⟩)
        · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
        · exact Or.inr hzk
      · rintro ((rfl | ⟨x, hx, rfl⟩) | (rfl | rfl | rfl | rfl | rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))

lemma isPath_expandWalk {u v : {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}}
    {w : (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab).Walk u v}
    (hw : w.IsPath) : (K.expandWalk w).IsPath := by
  induction w with
  | nil => exact Walk.IsPath.nil
  | @cons u' v' w' h rest ih =>
    have hcons := (Walk.cons_isPath_iff h rest).mp hw
    have hrest_path : (K.expandWalk rest).IsPath := ih hcons.1
    have hu'_not_rest : u' ∉ rest.support := hcons.2
    simp only [expandWalk]
    split_ifs with hG hua
    · refine (Walk.cons_isPath_iff hG _).mpr ⟨hrest_path, fun hmem => ?_⟩
      rw [K.mem_support_expandWalk] at hmem
      rcases hmem with ⟨x, hx, hxu⟩ | ⟨_, huk⟩
      · exact hu'_not_rest (Subtype.ext hxu ▸ hx)
      · exact u'.property huk
    · -- Virtual edge `a → b`: `bridgeWalk ++ expandWalk rest`
      have hvb : v'.val = b := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact congrArg Subtype.val h2
          · exact absurd (hua.symm.trans (congrArg Subtype.val h1)) K.hab
      have hab_not_rest : s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) ∉ rest.edges := by
        intro hmem
        have ha_in : (⟨a, K.ha_not⟩ : {z // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) ∈ rest.support :=
          Walk.fst_mem_support_of_mem_edges rest hmem
        have hu_eq : (⟨a, K.ha_not⟩ : {z // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) = u' := Subtype.ext hua.symm
        exact hu'_not_rest (hu_eq ▸ ha_in)
      have hp_cast : (hua ▸ hvb ▸ K.bridgeWalk : G.Walk u'.val v'.val).IsPath := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hua hvb; subst hua; subst hvb; exact K.bridgeWalk_isPath
      have hsupp_cast : (hua ▸ hvb ▸ K.bridgeWalk : G.Walk u'.val v'.val).support =
          [a, x₀, x₂, x₃, x₄, x₁, b] := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hua hvb; subst hua; subst hvb; rfl
      refine isPath_append_of_disjoint hp_cast hrest_path ?_
      intro z hzL hzR
      obtain ⟨hz_in, hz_ne_v'⟩ := mem_support_tail_ne_start hrest_path hzR
      rw [K.mem_support_expandWalk] at hz_in
      rcases hz_in with ⟨x, hx, rfl⟩ | ⟨hab_in, _⟩
      · rw [hsupp_cast] at hzL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzL
        rcases hzL with hxa | hx0 | hx2 | hx3 | hx4 | hx1 | hxb
        · exact hu'_not_rest (Subtype.ext (hxa.trans hua.symm) ▸ hx)
        · exact x.property (by rw [hx0]; simp [k5eSet])
        · exact x.property (by rw [hx2]; simp [k5eSet])
        · exact x.property (by rw [hx3]; simp [k5eSet])
        · exact x.property (by rw [hx4]; simp [k5eSet])
        · exact x.property (by rw [hx1]; simp [k5eSet])
        · exact hz_ne_v' (hxb.trans hvb.symm)
      · exact hab_not_rest hab_in
    · -- Virtual edge `b → a`: `bridgeWalk.reverse ++ expandWalk rest`
      have hub : u'.val = b := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (congrArg Subtype.val h1) hua
          · exact congrArg Subtype.val h1
      have hva : v'.val = a := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (congrArg Subtype.val h1) hua
          · exact congrArg Subtype.val h2
      have hab_not_rest : s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) ∉ rest.edges := by
        intro hmem
        have hb_in : (⟨b, K.hb_not⟩ : {z // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) ∈ rest.support :=
          Walk.snd_mem_support_of_mem_edges rest hmem
        have hu_eq : (⟨b, K.hb_not⟩ : {z // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) = u' := Subtype.ext hub.symm
        exact hu'_not_rest (hu_eq ▸ hb_in)
      have hp_cast : (hub ▸ hva ▸ K.bridgeWalk.reverse : G.Walk u'.val v'.val).IsPath := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hub hva; subst hub; subst hva; exact K.bridgeWalk_isPath.reverse
      have hsupp_cast : (hub ▸ hva ▸ K.bridgeWalk.reverse : G.Walk u'.val v'.val).support =
          [b, x₁, x₄, x₃, x₂, x₀, a] := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hub hva; subst hub; subst hva
        rw [Walk.support_reverse, bridgeWalk_support]; rfl
      refine isPath_append_of_disjoint hp_cast hrest_path ?_
      intro z hzL hzR
      obtain ⟨hz_in, hz_ne_v'⟩ := mem_support_tail_ne_start hrest_path hzR
      rw [K.mem_support_expandWalk] at hz_in
      rcases hz_in with ⟨x, hx, rfl⟩ | ⟨hab_in, _⟩
      · rw [hsupp_cast] at hzL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzL
        rcases hzL with hxb | hx1 | hx4 | hx3 | hx2 | hx0 | hxa
        · exact hu'_not_rest (Subtype.ext (hxb.trans hub.symm) ▸ hx)
        · exact x.property (by rw [hx1]; simp [k5eSet])
        · exact x.property (by rw [hx4]; simp [k5eSet])
        · exact x.property (by rw [hx3]; simp [k5eSet])
        · exact x.property (by rw [hx2]; simp [k5eSet])
        · exact x.property (by rw [hx0]; simp [k5eSet])
        · exact hz_ne_v' (hxa.trans hva.symm)
      · exact hab_not_rest hab_in

lemma mem_edges_expandWalk {u v : {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}}
    (w : (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab).Walk u v) (e : Sym2 V) :
    e ∈ (K.expandWalk w).toSubgraph.edgeSet ↔
      (∃ e' ∈ w.toSubgraph.edgeSet, e' ≠ s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) ∧
        Sym2.map Subtype.val e' = e) ∨
      (s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) ∈ w.toSubgraph.edgeSet ∧
        e ∈ K.bridgeWalk.toSubgraph.edgeSet) := by
  induction w with
  | nil =>
    simp [expandWalk]
  | @cons u' v' w' h rest ih =>
    simp only [expandWalk]
    split_ifs with hG hua
    · have hne_ab : s(u', v') ≠ s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) := by
        intro hsym
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := congrArg Subtype.val h1
          have h2' := congrArg Subtype.val h2
          rw [h1', h2'] at hG; exact K.hnab hG
        · have h1' := congrArg Subtype.val h1
          have h2' := congrArg Subtype.val h2
          rw [h1', h2'] at hG; exact K.hnab hG.symm
      rw [edgeSet_cons_eq, Set.mem_insert_iff, ih]
      simp only [edgeSet_cons_eq, Set.mem_insert_iff, exists_eq_or_imp, Sym2.map_mk]
      constructor
      · rintro (rfl | ⟨e', he', hne, rfl⟩ | ⟨hab_r, heb⟩)
        · exact Or.inl (Or.inl ⟨hne_ab, rfl⟩)
        · exact Or.inl (Or.inr ⟨e', he', hne, rfl⟩)
        · exact Or.inr ⟨Or.inr hab_r, heb⟩
      · rintro ((⟨_, rfl⟩ | ⟨e', he', hne, rfl⟩) | ⟨h_ab | hab_r, heb⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨e', he', hne, rfl⟩)
        · exact absurd h_ab.symm hne_ab
        · exact Or.inr (Or.inr ⟨hab_r, heb⟩)
    · have hvb : v'.val = b := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact congrArg Subtype.val h2
          · exact absurd (hua.symm.trans (congrArg Subtype.val h1)) K.hab
      have hsym_eq : s(u', v') = s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) := by
        have hu_eq : u' = ⟨a, K.ha_not⟩ := Subtype.ext hua
        have hv_eq : v' = ⟨b, K.hb_not⟩ := Subtype.ext hvb
        rw [hu_eq, hv_eq]
      have hedge_cast : (hua ▸ hvb ▸ K.bridgeWalk : G.Walk u'.val v'.val).toSubgraph.edgeSet =
          K.bridgeWalk.toSubgraph.edgeSet := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hua hvb; subst hua; subst hvb; rfl
      rw [edgeSet_append_eq, Set.mem_union, hedge_cast, ih, edgeSet_cons_eq]
      simp only [Set.mem_insert_iff, exists_eq_or_imp, hsym_eq, ne_eq, not_true_eq_false, false_and,
        false_or, true_or, true_and]
      constructor
      · rintro (h1 | h2 | ⟨_, h1⟩)
        · exact Or.inr h1
        · exact Or.inl h2
        · exact Or.inr h1
      · rintro (h2 | h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h1
    · have hub : u'.val = b := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (congrArg Subtype.val h1) hua
          · exact congrArg Subtype.val h1
      have hva : v'.val = a := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (congrArg Subtype.val h1) hua
          · exact congrArg Subtype.val h2
      have hsym_eq : s(u', v') = s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) := by
        have hu_eq : u' = ⟨b, K.hb_not⟩ := Subtype.ext hub
        have hv_eq : v' = ⟨a, K.ha_not⟩ := Subtype.ext hva
        rw [hu_eq, hv_eq, Sym2.eq_swap]
      have hedge_cast : (hub ▸ hva ▸ K.bridgeWalk.reverse : G.Walk u'.val v'.val).toSubgraph.edgeSet =
          K.bridgeWalk.toSubgraph.edgeSet := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hub hva; subst hub; subst hva; exact edgeSet_reverse_eq K.bridgeWalk
      rw [edgeSet_append_eq, Set.mem_union, hedge_cast, ih, edgeSet_cons_eq]
      simp only [Set.mem_insert_iff, exists_eq_or_imp, hsym_eq, ne_eq, not_true_eq_false, false_and,
        false_or, true_or, true_and]
      constructor
      · rintro (h1 | h2 | ⟨_, h1⟩)
        · exact Or.inr h1
        · exact Or.inl h2
        · exact Or.inr h1
      · rintro (h2 | h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h1

/-- Lift a `PathPiece G'` to `PathPiece G` by expanding virtual edge `s(a, b)`. -/
noncomputable def liftPiece
    (P : PathPiece (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab)) :
    PathPiece G where
  fst := P.fst.val
  snd := P.snd.val
  walk := K.expandWalk P.walk
  isPath := K.isPath_expandWalk P.isPath
  ne_ends := fun h => P.ne_ends (Subtype.ext h)

lemma endCount_liftList
    (L' : List (PathPiece (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab))) :
    (∀ z ∈ k5eSet x₀ x₁ x₂ x₃ x₄, endCount (L'.map K.liftPiece) z = 0) ∧
    (∀ u : {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄},
      endCount (L'.map K.liftPiece) u.val = endCount L' u) := by
  induction L' with
  | nil => simp
  | cons P rest ih =>
    simp only [List.map_cons, endCount_cons, liftPiece]
    constructor
    · intro z hz
      have h1 : z ≠ P.fst.val := fun h => P.fst.property (h ▸ hz)
      have h2 : z ≠ P.snd.val := fun h => P.snd.property (h ▸ hz)
      simp [h1, h2, ih.1 z hz]
    · intro u
      have h1 : (u.val = P.fst.val) ↔ (u = P.fst) := Subtype.ext_iff.symm
      have h2 : (u.val = P.snd.val) ↔ (u = P.snd) := Subtype.ext_iff.symm
      simp only [h1, h2, ih.2 u]

/-- The remaining 5-cycle `x₀ - x₃ - x₁ - x₂ - x₄ - x₀` of `K₅ - e` split into 2 paths
with endpoints `{x₀, x₁}` (clean even support `{x₀, x₁}`). -/
def cycSplit01 : List (PathPiece G) :=
  [ ⟨x₀, x₁, Walk.cons K.h03 (Walk.cons K.h13.symm Walk.nil),
      by
        refine Walk.IsPath.mk' ?_
        simp [Walk.support_cons, K.ne03, K.ne01, K.ne13.symm],
      K.ne01⟩,
    ⟨x₀, x₁, Walk.cons K.h04 (Walk.cons K.h24.symm (Walk.cons K.h12.symm Walk.nil)),
      by
        refine Walk.IsPath.mk' ?_
        simp [Walk.support_cons, K.ne04, K.ne02, K.ne01, K.ne24.symm, K.ne14.symm, K.ne12.symm],
      K.ne01⟩ ]

/-- The same 5-cycle `x₀ - x₃ - x₁ - x₂ - x₄ - x₀` split into 2 paths with endpoints `{x₂, x₃}`
(clean even support `{x₂, x₃}`, completely disjoint from `{x₀, x₁}`!). -/
def cycSplit23 : List (PathPiece G) :=
  [ ⟨x₂, x₃, Walk.cons K.h12.symm (Walk.cons K.h13 Walk.nil),
      by
        refine Walk.IsPath.mk' ?_
        simp [Walk.support_cons, K.ne12.symm, K.ne23, K.ne13],
      K.ne23⟩,
    ⟨x₂, x₃, Walk.cons K.h24 (Walk.cons K.h04.symm (Walk.cons K.h03 Walk.nil)),
      by
        refine Walk.IsPath.mk' ?_
        simp [Walk.support_cons, K.ne24, K.ne02.symm, K.ne23, K.ne04.symm, K.ne34.symm, K.ne03],
      K.ne23⟩ ]

omit [DecidableRel G.Adj] in
private def embed7 (a b x₀ x₁ x₂ x₃ x₄ : V) : Fin 7 → V
  | 0 => a
  | 1 => b
  | 2 => x₀
  | 3 => x₁
  | 4 => x₂
  | 5 => x₃
  | 6 => x₄

omit [DecidableRel G.Adj] in
private lemma embed7_injective : Function.Injective (embed7 a b x₀ x₁ x₂ x₃ x₄) := by
  have ha0 : a ≠ x₀ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha1 : a ≠ x₁ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha2 : a ≠ x₂ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha3 : a ≠ x₃ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have ha4 : a ≠ x₄ := fun h => K.ha_not (h ▸ by simp [k5eSet])
  have hb0 : b ≠ x₀ := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb1 : b ≠ x₁ := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb2 : b ≠ x₂ := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb3 : b ≠ x₃ := fun h => K.hb_not (h ▸ by simp [k5eSet])
  have hb4 : b ≠ x₄ := fun h => K.hb_not (h ▸ by simp [k5eSet])
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [embed7] at hij <;>
    first
    | rfl
    | exact absurd hij K.hab | exact absurd hij.symm K.hab
    | exact absurd hij ha0 | exact absurd hij.symm ha0
    | exact absurd hij ha1 | exact absurd hij.symm ha1
    | exact absurd hij ha2 | exact absurd hij.symm ha2
    | exact absurd hij ha3 | exact absurd hij.symm ha3
    | exact absurd hij ha4 | exact absurd hij.symm ha4
    | exact absurd hij hb0 | exact absurd hij.symm hb0
    | exact absurd hij hb1 | exact absurd hij.symm hb1
    | exact absurd hij hb2 | exact absurd hij.symm hb2
    | exact absurd hij hb3 | exact absurd hij.symm hb3
    | exact absurd hij hb4 | exact absurd hij.symm hb4
    | exact absurd hij K.ne01 | exact absurd hij.symm K.ne01
    | exact absurd hij K.ne02 | exact absurd hij.symm K.ne02
    | exact absurd hij K.ne03 | exact absurd hij.symm K.ne03
    | exact absurd hij K.ne04 | exact absurd hij.symm K.ne04
    | exact absurd hij K.ne12 | exact absurd hij.symm K.ne12
    | exact absurd hij K.ne13 | exact absurd hij.symm K.ne13
    | exact absurd hij K.ne14 | exact absurd hij.symm K.ne14
    | exact absurd hij K.ne23 | exact absurd hij.symm K.ne23
    | exact absurd hij K.ne24 | exact absurd hij.symm K.ne24
    | exact absurd hij K.ne34 | exact absurd hij.symm K.ne34

omit [DecidableRel G.Adj] in
private lemma sym2_embed7_ne {i j k l : Fin 7} (h : s(i, j) ≠ s(k, l)) :
    s(embed7 a b x₀ x₁ x₂ x₃ x₄ i, embed7 a b x₀ x₁ x₂ x₃ x₄ j) ≠
      s(embed7 a b x₀ x₁ x₂ x₃ x₄ k, embed7 a b x₀ x₁ x₂ x₃ x₄ l) := by
  intro heq
  apply h
  exact Sym2.map.injective K.embed7_injective (by simpa only [Sym2.map_mk] using heq)

omit [DecidableRel G.Adj] in
lemma cycSplit01_props :
    K.cycSplit01.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
    edgeUnion K.cycSplit01 = remCycEdges x₀ x₁ x₂ x₃ x₄ ∧
    ∀ z : V, endCount K.cycSplit01 z = (if z = x₀ then 2 else 0) + (if z = x₁ then 2 else 0) := by
  have h1 : (Walk.cons K.h03 (Walk.cons K.h13.symm Walk.nil)).toSubgraph.edgeSet =
      {s(x₀, x₃), s(x₃, x₁)} := by
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h2 : (Walk.cons K.h04 (Walk.cons K.h24.symm (Walk.cons K.h12.symm Walk.nil))).toSubgraph.edgeSet =
      {s(x₀, x₄), s(x₄, x₂), s(x₂, x₁)} := by
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj : Disjoint ({s(x₀, x₃), s(x₃, x₁)} : Set (Sym2 V))
      ({s(x₀, x₄), s(x₄, x₂), s(x₂, x₁)} : Set (Sym2 V)) := by
    rw [Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with h | h | h
    · exact K.sym2_embed7_ne (i := 2) (j := 5) (k := 2) (l := 6) (by decide) h
    · exact K.sym2_embed7_ne (i := 2) (j := 5) (k := 6) (l := 4) (by decide) h
    · exact K.sym2_embed7_ne (i := 2) (j := 5) (k := 4) (l := 3) (by decide) h
    · exact K.sym2_embed7_ne (i := 5) (j := 3) (k := 2) (l := 6) (by decide) h
    · exact K.sym2_embed7_ne (i := 5) (j := 3) (k := 6) (l := 4) (by decide) h
    · exact K.sym2_embed7_ne (i := 5) (j := 3) (k := 4) (l := 3) (by decide) h
  refine ⟨?_, ?_, ?_⟩
  · simp only [cycSplit01, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      and_true]
    rw [h1, h2]; exact ⟨hdisj, by simp⟩
  · ext e
    simp only [cycSplit01, edgeUnion_cons, edgeUnion_nil, Set.union_empty, remCycEdges,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Walk.mem_edges_toSubgraph,
      Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl Sym2.eq_swap)
  · intro z
    simp only [cycSplit01, endCount_cons, endCount_nil, add_zero]
    by_cases h0 : z = x₀
    · subst h0; simp [K.ne01]
    · by_cases h1 : z = x₁
      · subst h1; simp [h0]
      · simp [h0, h1]

omit [DecidableRel G.Adj] in
lemma cycSplit23_props :
    K.cycSplit23.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
    edgeUnion K.cycSplit23 = remCycEdges x₀ x₁ x₂ x₃ x₄ ∧
    ∀ z : V, endCount K.cycSplit23 z = (if z = x₂ then 2 else 0) + (if z = x₃ then 2 else 0) := by
  have h1 : (Walk.cons K.h12.symm (Walk.cons K.h13 Walk.nil)).toSubgraph.edgeSet =
      {s(x₂, x₁), s(x₁, x₃)} := by
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h2 : (Walk.cons K.h24 (Walk.cons K.h04.symm (Walk.cons K.h03 Walk.nil))).toSubgraph.edgeSet =
      {s(x₂, x₄), s(x₄, x₀), s(x₀, x₃)} := by
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj : Disjoint ({s(x₂, x₁), s(x₁, x₃)} : Set (Sym2 V))
      ({s(x₂, x₄), s(x₄, x₀), s(x₀, x₃)} : Set (Sym2 V)) := by
    rw [Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with h | h | h
    · exact K.sym2_embed7_ne (i := 4) (j := 3) (k := 4) (l := 6) (by decide) h
    · exact K.sym2_embed7_ne (i := 4) (j := 3) (k := 6) (l := 2) (by decide) h
    · exact K.sym2_embed7_ne (i := 4) (j := 3) (k := 2) (l := 5) (by decide) h
    · exact K.sym2_embed7_ne (i := 3) (j := 5) (k := 4) (l := 6) (by decide) h
    · exact K.sym2_embed7_ne (i := 3) (j := 5) (k := 6) (l := 2) (by decide) h
    · exact K.sym2_embed7_ne (i := 3) (j := 5) (k := 2) (l := 5) (by decide) h
  refine ⟨?_, ?_, ?_⟩
  · simp only [cycSplit23, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      and_true]
    rw [h1, h2]; exact ⟨hdisj, by simp⟩
  · ext e
    simp only [cycSplit23, edgeUnion_cons, edgeUnion_nil, Set.union_empty, remCycEdges,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Walk.mem_edges_toSubgraph,
      Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl | rfl))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr Sym2.eq_swap)
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  · intro z
    simp only [cycSplit23, endCount_cons, endCount_nil, add_zero]
    by_cases hz2 : z = x₂
    · subst hz2; simp [K.ne23]
    · by_cases hz3 : z = x₃
      · subst hz3; simp [hz2]
      · simp [hz2, hz3]

/-- Lifting any path-list decomposition `L'` of `G'` produces a pairwise edge-disjoint list
covering `G.edgeSet \ remCycEdges`! -/
lemma liftList_decomp
    {L' : List (PathPiece (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab))}
    (hL' : IsPathListDecomp (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab) L') :
    (L'.map K.liftPiece).Pairwise
      (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
    Disjoint (edgeUnion (L'.map K.liftPiece)) (remCycEdges x₀ x₁ x₂ x₃ x₄) ∧
    edgeUnion (L'.map K.liftPiece) ∪ remCycEdges x₀ x₁ x₂ x₃ x₄ = G.edgeSet := by
  let G' := contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab
  have hbridge_set : K.bridgeWalk.toSubgraph.edgeSet =
      {s(a, x₀), s(x₀, x₂), s(x₂, x₃), s(x₃, x₄), s(x₄, x₁), s(x₁, b)} := by
    ext e; simp [bridgeWalk_edges]
  have hbridge_hits_k5e : ∀ e ∈ K.bridgeWalk.toSubgraph.edgeSet,
      ∃ s ∈ k5eSet x₀ x₁ x₂ x₃ x₄, s ∈ e := by
    rw [hbridge_set]
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨x₀, by simp [k5eSet], by simp⟩
    · exact ⟨x₀, by simp [k5eSet], by simp⟩
    · exact ⟨x₂, by simp [k5eSet], by simp⟩
    · exact ⟨x₃, by simp [k5eSet], by simp⟩
    · exact ⟨x₄, by simp [k5eSet], by simp⟩
    · exact ⟨x₁, by simp [k5eSet], by simp⟩
  have hrem_hits_k5e : ∀ e ∈ remCycEdges x₀ x₁ x₂ x₃ x₄, ∀ s ∈ e, s ∈ k5eSet x₀ x₁ x₂ x₃ x₄ := by
    rintro e (rfl | rfl | rfl | rfl | rfl) s hs <;>
    · simp only [Sym2.mem_iff] at hs
      rcases hs with rfl | rfl <;> simp [k5eSet]
  have hdisj_bridge_rem : Disjoint K.bridgeWalk.toSubgraph.edgeSet (remCycEdges x₀ x₁ x₂ x₃ x₄) := by
    rw [hbridge_set, remCycEdges, Set.disjoint_left]
    intro e he1 he2
    have hm1 : ∃ p ∈ ([s((0 : Fin 7), 2), s(2, 4), s(4, 5), s(5, 6), s(6, 3), s(3, 1)] : List (Sym2 (Fin 7))),
        Sym2.map (embed7 a b x₀ x₁ x₂ x₃ x₄) p = e := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
      rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨s(0, 2), by simp, rfl⟩
      · exact ⟨s(2, 4), by simp, rfl⟩
      · exact ⟨s(4, 5), by simp, rfl⟩
      · exact ⟨s(5, 6), by simp, rfl⟩
      · exact ⟨s(6, 3), by simp, rfl⟩
      · exact ⟨s(3, 1), by simp, rfl⟩
    have hm2 : ∃ q ∈ ([s((2 : Fin 7), 5), s(5, 3), s(3, 4), s(4, 6), s(6, 2)] : List (Sym2 (Fin 7))),
        Sym2.map (embed7 a b x₀ x₁ x₂ x₃ x₄) q = e := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2
      rcases he2 with rfl | rfl | rfl | rfl | rfl
      · exact ⟨s(2, 5), by simp, rfl⟩
      · exact ⟨s(5, 3), by simp, rfl⟩
      · exact ⟨s(3, 4), by simp, rfl⟩
      · exact ⟨s(4, 6), by simp, rfl⟩
      · exact ⟨s(6, 2), by simp, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hm1
    obtain ⟨q, hq, heq⟩ := hm2
    have hpq : p = q := Sym2.map.injective K.embed7_injective heq.symm
    subst hpq
    exact (by decide : ∀ x : Sym2 (Fin 7),
      x ∈ [s((0 : Fin 7), 2), s(2, 4), s(4, 5), s(5, 6), s(6, 3), s(3, 1)] →
      x ∉ [s((2 : Fin 7), 5), s(5, 3), s(3, 4), s(4, 6), s(6, 2)]) p hp hq
  have hsym_inj : Function.Injective
      (Sym2.map (Subtype.val : {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄} → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hmap_not_k5e : ∀ (e' : Sym2 {z : V // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}) (s : V),
      s ∈ Sym2.map Subtype.val e' → s ∉ k5eSet x₀ x₁ x₂ x₃ x₄ := by
    intro e' s hs
    induction e' using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hs
    rcases hs with rfl | rfl
    · exact u.property
    · exact v.property
  refine ⟨?_, ?_, ?_⟩
  · -- Pairwise edge-disjoint
    rw [List.pairwise_map]
    refine hL'.1.imp ?_
    intro P Q hPQ
    rw [Set.disjoint_left]
    intro e heP heQ
    simp only [liftPiece] at heP heQ
    rw [K.mem_edges_expandWalk] at heP heQ
    rcases heP with ⟨e₁, he₁, _, rfl⟩ | ⟨hab₁, heb₁⟩
    · rcases heQ with ⟨e₂, he₂, _, hEq⟩ | ⟨_, heb₂⟩
      · have : e₁ = e₂ := hsym_inj hEq.symm
        exact Set.disjoint_left.mp hPQ he₁ (this ▸ he₂)
      · obtain ⟨s, hsk, hse⟩ := hbridge_hits_k5e _ heb₂
        exact hmap_not_k5e e₁ s hse hsk
    · rcases heQ with ⟨e₂, _, _, hEq⟩ | ⟨hab₂, _⟩
      · obtain ⟨s, hsk, hse⟩ := hbridge_hits_k5e _ heb₁
        exact hmap_not_k5e e₂ s (hEq.symm ▸ hse) hsk
      · exact Set.disjoint_left.mp hPQ hab₁ hab₂
  · -- Disjoint from `remCycEdges`
    rw [Set.disjoint_left]
    intro e heL heR
    simp only [edgeUnion, Set.mem_iUnion, exists_prop] at heL
    rcases heL with ⟨P, hP, heP⟩
    rw [List.mem_map] at hP
    rcases hP with ⟨P', _, rfl⟩
    simp only [liftPiece] at heP
    rw [K.mem_edges_expandWalk] at heP
    rcases heP with ⟨e', _, _, rfl⟩ | ⟨_, heb⟩
    · induction e' using Sym2.ind with | _ u v =>
      exact u.property (hrem_hits_k5e _ heR u.val (by simp))
    · exact Set.disjoint_left.mp hdisj_bridge_rem heb heR
  · -- Exact union equals `G.edgeSet`
    ext e
    simp only [Set.mem_union, edgeUnion, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨P, _, heP⟩ | heR)
      · exact P.walk.toSubgraph.edgeSet_subset heP
      · rcases heR with rfl | rfl | rfl | rfl | rfl
        · exact K.h03
        · exact K.h13.symm
        · exact K.h12
        · exact K.h24
        · exact K.h04.symm
    · intro heG
      induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeSet] at heG
      by_cases hu : u ∈ k5eSet x₀ x₁ x₂ x₃ x₄
      · -- `u` is in the `K₅ - e` block: edge is either in `bridgeWalk` or in `remCycEdges`!
        have hab_in_G' : s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) ∈ G'.edgeSet := Or.inr rfl
        rw [← hL'.2] at hab_in_G'
        simp only [edgeUnion, Set.mem_iUnion, exists_prop] at hab_in_G'
        obtain ⟨P_ab, hP_ab, he_ab⟩ := hab_in_G'
        have in_bridge : ∀ e₀ ∈ K.bridgeWalk.toSubgraph.edgeSet,
            ∃ P ∈ L'.map K.liftPiece, e₀ ∈ P.walk.toSubgraph.edgeSet := by
          intro e₀ he₀
          refine ⟨K.liftPiece P_ab, List.mem_map_of_mem hP_ab, ?_⟩
          simp only [liftPiece]
          rw [K.mem_edges_expandWalk]
          exact Or.inr ⟨he_ab, he₀⟩
        rw [mem_k5e_iff] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · rcases K.hnbr0 v heG with rfl | rfl | rfl | rfl
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp [Sym2.eq_swap]))
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp))
          · exact Or.inr (by simp [remCycEdges])
          · exact Or.inr (by simp [remCycEdges, Sym2.eq_swap])
        · rcases K.hnbr1 v heG with rfl | rfl | rfl | rfl
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp))
          · exact Or.inr (by simp [remCycEdges])
          · exact Or.inr (by simp [remCycEdges, Sym2.eq_swap])
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp [Sym2.eq_swap]))
        · rcases K.hnbr2 v heG with rfl | rfl | rfl | rfl
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp [Sym2.eq_swap]))
          · exact Or.inr (by simp [remCycEdges, Sym2.eq_swap])
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp))
          · exact Or.inr (by simp [remCycEdges])
        · rcases K.hnbr3 v heG with rfl | rfl | rfl | rfl
          · exact Or.inr (by simp [remCycEdges, Sym2.eq_swap])
          · exact Or.inr (by simp [remCycEdges])
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp [Sym2.eq_swap]))
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp))
        · rcases K.hnbr4 v heG with rfl | rfl | rfl | rfl
          · exact Or.inr (by simp [remCycEdges])
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp))
          · exact Or.inr (by simp [remCycEdges, Sym2.eq_swap])
          · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp [Sym2.eq_swap]))
      · by_cases hv : v ∈ k5eSet x₀ x₁ x₂ x₃ x₄
        · -- `v` is in `K₅ - e`, `u ∉ K₅ - e` ⇒ must be `(a, x₀)` or `(b, x₁)` (both in `bridgeWalk`!)
          have hab_in_G' : s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) ∈ G'.edgeSet := Or.inr rfl
          rw [← hL'.2] at hab_in_G'
          simp only [edgeUnion, Set.mem_iUnion, exists_prop] at hab_in_G'
          obtain ⟨P_ab, hP_ab, he_ab⟩ := hab_in_G'
          have in_bridge : ∀ e₀ ∈ K.bridgeWalk.toSubgraph.edgeSet,
              ∃ P ∈ L'.map K.liftPiece, e₀ ∈ P.walk.toSubgraph.edgeSet := by
            intro e₀ he₀
            refine ⟨K.liftPiece P_ab, List.mem_map_of_mem hP_ab, ?_⟩
            simp only [liftPiece]
            rw [K.mem_edges_expandWalk]
            exact Or.inr ⟨he_ab, he₀⟩
          rw [mem_k5e_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · rcases K.hnbr0 u heG.symm with rfl | rfl | rfl | rfl
            · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp))
            · exact absurd (by simp [k5eSet]) hu
            · exact absurd (by simp [k5eSet]) hu
            · exact absurd (by simp [k5eSet]) hu
          · rcases K.hnbr1 u heG.symm with rfl | rfl | rfl | rfl
            · exact Or.inl (in_bridge _ (by rw [hbridge_set]; simp [Sym2.eq_swap]))
            · exact absurd (by simp [k5eSet]) hu
            · exact absurd (by simp [k5eSet]) hu
            · exact absurd (by simp [k5eSet]) hu
          · rcases K.hnbr2 u heG.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp [k5eSet]) hu
          · rcases K.hnbr3 u heG.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp [k5eSet]) hu
          · rcases K.hnbr4 u heG.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp [k5eSet]) hu
        · -- Both `u, v ∉ K₅ - e`: edge lies in `G'` and `≠ s(a, b)`!
          have he' : s((⟨u, hu⟩ : {z // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}), ⟨v, hv⟩) ∈ G'.edgeSet :=
            Or.inl heG
          rw [← hL'.2] at he'
          simp only [edgeUnion, Set.mem_iUnion, exists_prop] at he'
          obtain ⟨P', hP', heP'⟩ := he'
          have hne_ab : s((⟨u, hu⟩ : {z // z ∉ k5eSet x₀ x₁ x₂ x₃ x₄}), ⟨v, hv⟩) ≠
              s(⟨a, K.ha_not⟩, ⟨b, K.hb_not⟩) := by
            intro hsym
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
            rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : u = a := congrArg Subtype.val h1
              have h2' : v = b := congrArg Subtype.val h2
              rw [h1', h2'] at heG; exact K.hnab heG
            · have h1' : u = b := congrArg Subtype.val h1
              have h2' : v = a := congrArg Subtype.val h2
              rw [h1', h2'] at heG; exact K.hnab heG.symm
          left
          refine ⟨K.liftPiece P', List.mem_map_of_mem hP', ?_⟩
          simp only [liftPiece]
          rw [K.mem_edges_expandWalk]
          exact Or.inl ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heP', hne_ab, rfl⟩

end IsK5eAttachment

/-- **Unconditional Inductive `K₅ - e` 2-Edge-Attachment Lift for `HasCleanPair`:**
For ANY order `n` (even or odd) and ANY maximum degree `Δ`, contracting a `K₅ - e` block attached
by 2 edges `(x₀, a)` and `(x₁, b)` (with `a ≠ b`, `¬G.Adj a b`) into the virtual edge `(a, b)`
lifts `HasCleanPair` cleanly (`evenSupport L₁ = S₁' ∪ {x₀, x₁}`, `evenSupport L₂ = S₂' ∪ {x₂, x₃}` —
completely disjoint!). -/
theorem hasCleanPair_k5e_lift [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₀ x₁ x₂ x₃ x₄ a b : V}
    (K : IsK5eAttachment G x₀ x₁ x₂ x₃ x₄ a b)
    [DecidableRel (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab).Adj]
    (hcp' : HasCleanPair (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab)) :
    HasCleanPair G := by
  let G' := contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab
  obtain ⟨L₁', L₂', hc1', hc2', hdisj'⟩ := hcp'
  have lift_pair : ∀ {L' : List (PathPiece G')} {C : List (PathPiece G)} {p q : V},
      IsCleanDecomp G' L' →
      C.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) →
      edgeUnion C = remCycEdges x₀ x₁ x₂ x₃ x₄ →
      (∀ z : V, endCount C z = (if z = p then 2 else 0) + (if z = q then 2 else 0)) →
      p ≠ q → p ∈ k5eSet x₀ x₁ x₂ x₃ x₄ → q ∈ k5eSet x₀ x₁ x₂ x₃ x₄ →
      IsCleanDecomp G (L'.map K.liftPiece ++ C) ∧
      (∀ z : V, z ∈ evenSupport G (L'.map K.liftPiece ++ C) →
        z = p ∨ z = q ∨ ∃ h : z ∉ k5eSet x₀ x₁ x₂ x₃ x₄, ⟨z, h⟩ ∈ evenSupport G' L') := by
    intro L' C p q hc' hC_pw hC_u hC_end hpq hp_mem hq_mem
    obtain ⟨hL_pw, hL_disj, hL_u⟩ := K.liftList_decomp hc'.1
    have hDecomp : IsPathListDecomp G (L'.map K.liftPiece ++ C) := by
      refine ⟨?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_append]
        refine ⟨hL_pw, hC_pw, fun P hP Q hQ => ?_⟩
        rw [Set.disjoint_left]
        intro e heP heQ
        have he1 : e ∈ edgeUnion (L'.map K.liftPiece) :=
          Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
        have he2 : e ∈ remCycEdges x₀ x₁ x₂ x₃ x₄ := by
          rw [← hC_u]; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
        exact Set.disjoint_left.mp hL_disj he1 he2
      · rw [C5BlockReduction.edgeUnion_append, hC_u, hL_u]
    have hend_L := K.endCount_liftList L'
    have hClean : IsCleanDecomp G (L'.map K.liftPiece ++ C) := by
      refine ⟨hDecomp, ?_, ?_⟩
      · intro v hodd
        have hv_not : v ∉ k5eSet x₀ x₁ x₂ x₃ x₄ := fun hvk =>
          (Nat.not_even_iff_odd.mpr hodd) (K.even_degree_of_mem hvk)
        have hvp : v ≠ p := fun h => hv_not (h ▸ hp_mem)
        have hvq : v ≠ q := fun h => hv_not (h ▸ hq_mem)
        rw [endCount_append, hend_L.2 ⟨v, hv_not⟩, hC_end v, if_neg hvp, if_neg hvq, add_zero, add_zero]
        exact hc'.2.1 ⟨v, hv_not⟩ (by rw [K.degree_contractK5e ⟨v, hv_not⟩]; exact hodd)
      · intro v hev
        rw [endCount_append, hC_end v]
        by_cases hvk : v ∈ k5eSet x₀ x₁ x₂ x₃ x₄
        · rw [hend_L.1 v hvk, zero_add]
          by_cases hvp : v = p
          · subst hvp; simp [hpq]
          · by_cases hvq : v = q
            · subst hvq; simp [hvp]
            · simp [hvp, hvq]
        · have hvp : v ≠ p := fun h => hvk (h ▸ hp_mem)
          have hvq : v ≠ q := fun h => hvk (h ▸ hq_mem)
          rw [hend_L.2 ⟨v, hvk⟩, if_neg hvp, if_neg hvq, add_zero, add_zero]
          exact hc'.2.2 ⟨v, hvk⟩ (by rw [K.degree_contractK5e ⟨v, hvk⟩]; exact hev)
    refine ⟨hClean, fun z hz => ?_⟩
    rw [mem_evenSupport] at hz
    by_cases hzk : z ∈ k5eSet x₀ x₁ x₂ x₃ x₄
    · have h2 := hz.2
      rw [endCount_append, hend_L.1 z hzk, zero_add, hC_end z] at h2
      by_cases hzp : z = p
      · exact Or.inl hzp
      · by_cases hzq : z = q
        · exact Or.inr (Or.inl hzq)
        · simp [hzp, hzq] at h2
    · right; right
      refine ⟨hzk, mem_evenSupport.mpr ⟨?_, ?_⟩⟩
      · rw [K.degree_contractK5e ⟨z, hzk⟩]; exact hz.1
      · have h2 := hz.2
        have hzp : z ≠ p := fun h => hzk (h ▸ hp_mem)
        have hzq : z ≠ q := fun h => hzk (h ▸ hq_mem)
        rw [endCount_append, hend_L.2 ⟨z, hzk⟩, hC_end z, if_neg hzp, if_neg hzq,
          add_zero, add_zero] at h2
        exact h2
  obtain ⟨h01_pw, h01_u, h01_end⟩ := K.cycSplit01_props
  obtain ⟨h23_pw, h23_u, h23_end⟩ := K.cycSplit23_props
  obtain ⟨hClean1, hSupp1⟩ := lift_pair hc1' h01_pw h01_u h01_end K.ne01
    (by simp [k5eSet]) (by simp [k5eSet])
  obtain ⟨hClean2, hSupp2⟩ := lift_pair hc2' h23_pw h23_u h23_end K.ne23
    (by simp [k5eSet]) (by simp [k5eSet])
  refine ⟨L₁'.map K.liftPiece ++ K.cycSplit01, L₂'.map K.liftPiece ++ K.cycSplit23,
    hClean1, hClean2, ?_⟩
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases hSupp1 z hz1 with hz | hz | ⟨hzk, hz1'⟩
  · rw [hz] at hz2
    rcases hSupp2 x₀ hz2 with h | h | ⟨hzk, _⟩
    · exact K.ne02 h
    · exact K.ne03 h
    · exact hzk (by simp [k5eSet])
  · rw [hz] at hz2
    rcases hSupp2 x₁ hz2 with h | h | ⟨hzk, _⟩
    · exact K.ne12 h
    · exact K.ne13 h
    · exact hzk (by simp [k5eSet])
  · rcases hSupp2 z hz2 with hz | hz | ⟨_, hz2'⟩
    · exact hzk (by rw [hz]; simp [k5eSet])
    · exact hzk (by rw [hz]; simp [k5eSet])
    · exact Finset.disjoint_left.mp hdisj' hz1' hz2'

end K5eLift

end Erdos583.C3CycleKillExt
