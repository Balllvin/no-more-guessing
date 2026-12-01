import C3MinCycleStruct

/-!
# Erdős Problem 583 — General `C_k` (`k ≥ 4`) Sealed-Block Contraction, `Δ ≤ 4` Boundary Saturation & `C₅` Containment (`C3Delta4Close`) (Coworker 3)

Proves (zero `sorry`, zero warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **`hasCleanPair_ck_block_lift` & `erdos_583_ck_block_lift` (ALL `k ≥ 4`, ALL `Δ`!):**
   Generalizes `C3CycleKillExt.hasCleanPair_k5e_lift` to ANY sealed 2-edge-attached block `S`
   whose internal edges are covered by a simple path `pIn : x₀ ⇝ x₁` plus an edge-disjoint simple
   cycle `cIn` of length `≥ 4` (`pIn.support ⊆ S`, `cIn.support ⊆ S`, `S.card ≥ 4`).
   Lifts BOTH `C5CleanPair.HasCleanPair` (disjoint even supports `{v₀, v₁}` vs `{v₂, v₃}`) AND
   direct `Erdos583` (`(n - |S| + 1)/2 + 2 ≤ (n + 1)/2`)!
2. **`erdos_583_of_path_union_cycle_ge_five`:**
   Any graph `G` on `n ≥ 5` vertices covered by 1 path + 1 edge-disjoint cycle admits a 3-path
   decomposition (`3 ≤ (n + 1) / 2`), immediately satisfying `HasPathDecomp G ((n + 1) / 2)`.
3. **`deg_le_four_contiguous_cycle_at_most_two_external_edges`:**
   In any `Δ ≤ 4` graph, if `P = pA ++ pMid ++ pB` visits all of `c.support` contiguously
   (`pMid.support ↔ c.support`), then every external edge leaving `c.support` is incident to
   `u₁` or `u₂`, and **at most 2 edges of `G` leave `c.support`**!
4. **`C5_unvisited_vertex_split` (`S1c`) & `C5_subset_P_of_notTwoPathSplittable` & `minimal_C5_subset_P`:**
   For ANY graph `G` (ALL `Δ`!), if a simple path `P` touches an edge-disjoint 5-cycle `c` and
   `NotTwoPathSplittable P c`, then **`∀ z ∈ c.support, z ∈ P.walk.support`** (`V(c) ⊆ V(P)`)!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C5CleanPair Erdos583.C6LovaszFull Erdos583.C6LovaszExtremal
  Erdos583.C3CycleKill Erdos583.C3CycleKillExt Erdos583.C3MinCycleStruct

namespace Erdos583.C3Delta4Close

/-! ## 0. Small Walk Helpers -/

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

private lemma split_walk_at_vertex {V : Type*} {G : SimpleGraph V} {a b v : V}
    (q : G.Walk a b) (hv : v ∈ q.support) :
    ∃ (pL : G.Walk a v) (pR : G.Walk v b), q = pL.append pR := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨Walk.nil, Walk.nil, rfl⟩
  | @cons u y b' h_uy rest ih =>
    by_cases hvu : v = u
    · subst hvu
      exact ⟨Walk.nil, Walk.cons h_uy rest, rfl⟩
    · rw [Walk.support_cons, List.mem_cons] at hv
      obtain ⟨pL, pR, hrest⟩ := ih (hv.resolve_left hvu)
      exact ⟨Walk.cons h_uy pL, pR, by rw [Walk.cons_append, ← hrest]⟩

/-! ## 1. General `C_k` (`k ≥ 4`) Sealed 2-Edge Block Contraction (`hasCleanPair_ck_block_lift` & `erdos_583_ck_block_lift`) -/

section SealedCycleBlock

variable {V : Type*} [DecidableEq V]

/-- Contract a sealed block `S : Finset V` attached at `(a, b)` into the single virtual edge
`s(a, b)` on `{z : V // z ∉ S}`. -/
def contractBlock (G : SimpleGraph V) (S : Finset V) (a b : V)
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    SimpleGraph {z : V // z ∉ S} where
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

/-- A sealed 2-edge-attached block `S` (`a - x₀ ⇝ x₁ - b` + cycle `cIn` of length `≥ 4` inside `S`). -/
structure IsSealedCycleBlock (G : SimpleGraph V) (S : Finset V) (a b x₀ x₁ : V) where
  hx₀ : x₀ ∈ S
  hx₁ : x₁ ∈ S
  hx₀₁ : x₀ ≠ x₁
  ha_not : a ∉ S
  hb_not : b ∉ S
  hab : a ≠ b
  hnab : ¬G.Adj a b
  h0a : G.Adj x₀ a
  h1b : G.Adj x₁ b
  hsealed : ∀ s ∈ S, ∀ z ∉ S, G.Adj s z → (s = x₀ ∧ z = a) ∨ (s = x₁ ∧ z = b)
  pIn : G.Walk x₀ x₁
  hpIn_path : pIn.IsPath
  hpIn_sub : ∀ z ∈ pIn.support, z ∈ S
  v₀ : V
  cIn : G.Walk v₀ v₀
  hcIn : cIn.IsCycle
  hcIn_len : 4 ≤ cIn.length
  hcIn_sub : ∀ z ∈ cIn.support, z ∈ S
  hdisj_in : Disjoint pIn.toSubgraph.edgeSet cIn.toSubgraph.edgeSet
  hcov_in : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
    s(u, v) ∈ pIn.toSubgraph.edgeSet ∨ s(u, v) ∈ cIn.toSubgraph.edgeSet

namespace IsSealedCycleBlock

variable {G : SimpleGraph V} {S : Finset V} {a b x₀ x₁ : V}
  (B : IsSealedCycleBlock G S a b x₀ x₁)
include B

lemma four_le_card_S : 4 ≤ S.card := by
  have hsub : B.cIn.support.tail.toFinset ⊆ S := by
    intro z hz
    rw [List.mem_toFinset] at hz
    exact B.hcIn_sub z (List.mem_of_mem_tail hz)
  have hlen : B.cIn.support.tail.length = B.cIn.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hcard : B.cIn.support.tail.toFinset.card = B.cIn.length := by
    rw [List.toFinset_card_of_nodup B.hcIn.support_nodup, hlen]
  have hle := Finset.card_le_card hsub
  have hc4 := B.hcIn_len
  omega

/-- The bridge path `a - x₀ ⇝ [pIn] ⇝ x₁ - b` through the sealed block `S`. -/
def bridgeWalk : G.Walk a b :=
  Walk.cons B.h0a.symm (B.pIn.concat B.h1b)

omit [DecidableEq V] in
lemma bridgeWalk_isPath : B.bridgeWalk.IsPath := by
  have hcat : (B.pIn.concat B.h1b).IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_concat, List.nodup_append]
    refine ⟨B.hpIn_path.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact B.hb_not (B.hpIn_sub x hx)
  refine (Walk.cons_isPath_iff B.h0a.symm _).mpr ⟨hcat, fun ha => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha_in | hab
  · exact B.ha_not (B.hpIn_sub a ha_in)
  · exact B.hab hab

omit [DecidableEq V] in
lemma mem_support_bridgeWalk (z : V) :
    z ∈ B.bridgeWalk.support ↔ z = a ∨ z = b ∨ z ∈ B.pIn.support := by
  simp only [bridgeWalk, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
  tauto

omit [DecidableEq V] in
lemma bridgeWalk_edgeSet :
    B.bridgeWalk.toSubgraph.edgeSet =
      insert s(a, x₀) (insert s(x₁, b) B.pIn.toSubgraph.edgeSet) := by
  ext e
  simp only [bridgeWalk, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_concat,
    List.concat_eq_append, List.mem_cons, List.mem_append, Set.mem_insert_iff]
  tauto

omit [DecidableEq V] in
/-- Every edge of `bridgeWalk` has at least one endpoint in `S`. -/
lemma bridgeWalk_hits_S {e : Sym2 V} (he : e ∈ B.bridgeWalk.toSubgraph.edgeSet) :
    ∃ s ∈ S, s ∈ e := by
  rw [B.bridgeWalk_edgeSet] at he
  rcases he with rfl | rfl | heP
  · exact ⟨x₀, B.hx₀, by simp⟩
  · exact ⟨x₁, B.hx₁, by simp⟩
  · induction e using Sym2.ind with | _ u v =>
    have hu := Walk.fst_mem_support_of_mem_edges B.pIn ((Walk.mem_edges_toSubgraph B.pIn).mp heP)
    exact ⟨u, B.hpIn_sub u hu, by simp⟩

omit [DecidableEq V] in
/-- Every edge of `cIn` has both endpoints in `S`. -/
lemma cIn_edges_in_S {e : Sym2 V} (he : e ∈ B.cIn.toSubgraph.edgeSet) :
    ∀ s ∈ e, s ∈ S := by
  induction e using Sym2.ind with | _ u v =>
  intro s hs
  have he' : s(u, v) ∈ B.cIn.edges := (Walk.mem_edges_toSubgraph B.cIn).mp he
  simp only [Sym2.mem_iff] at hs
  rcases hs with hs | hs
  · rw [hs]; exact B.hcIn_sub u (Walk.fst_mem_support_of_mem_edges B.cIn he')
  · rw [hs]; exact B.hcIn_sub v (Walk.snd_mem_support_of_mem_edges B.cIn he')

omit [DecidableEq V] in
/-- `bridgeWalk` and `cIn` are completely edge-disjoint. -/
lemma disjoint_bridgeWalk_cIn :
    Disjoint B.bridgeWalk.toSubgraph.edgeSet B.cIn.toSubgraph.edgeSet := by
  rw [B.bridgeWalk_edgeSet, Set.disjoint_left]
  rintro e (rfl | rfl | heP) heC
  · exact B.ha_not (B.cIn_edges_in_S heC a (by simp))
  · exact B.hb_not (B.cIn_edges_in_S heC b (by simp))
  · exact Set.disjoint_left.mp B.hdisj_in heP heC

/-- Every vertex inside `S` has EVEN degree in `G`! -/
lemma even_degree_of_mem [Fintype V] [DecidableRel G.Adj] {z : V} (hz : z ∈ S) :
    Even (G.degree z) := by
  classical
  -- Partition `G.incidenceFinset z` into `incEdges B.bridgeWalk.toSubgraph z` ⊔ `incEdges B.cIn.toSubgraph z`!
  have hsubB : incEdges B.bridgeWalk.toSubgraph z ⊆ G.incidenceFinset z := by
    intro e he
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨B.bridgeWalk.toSubgraph.edgeSet_subset he.1, he.2⟩
  have hsubC : incEdges B.cIn.toSubgraph z ⊆ G.incidenceFinset z := by
    intro e he
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨B.cIn.toSubgraph.edgeSet_subset he.1, he.2⟩
  have hdisj_fin : Disjoint (incEdges B.bridgeWalk.toSubgraph z) (incEdges B.cIn.toSubgraph z) := by
    rw [Finset.disjoint_left]
    intro e heB heC
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heB heC
    exact Set.disjoint_left.mp B.disjoint_bridgeWalk_cIn heB.1 heC.1
  have heq : G.incidenceFinset z =
      incEdges B.bridgeWalk.toSubgraph z ∪ incEdges B.cIn.toSubgraph z := by
    refine Finset.Subset.antisymm ?_ (Finset.union_subset hsubB hsubC)
    intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨heG, hze⟩ := he
    simp only [SimpleGraph.mem_edgeSet] at heG
    simp only [Sym2.mem_iff] at hze
    have hcover : s(u, v) ∈ B.bridgeWalk.toSubgraph.edgeSet ∨ s(u, v) ∈ B.cIn.toSubgraph.edgeSet := by
      rcases hze with rfl | rfl
      · by_cases hv : v ∈ S
        · rcases B.hcov_in z hz v hv heG with hP | hC
          · exact Or.inl (by rw [B.bridgeWalk_edgeSet]; exact Or.inr (Or.inr hP))
          · exact Or.inr hC
        · rcases B.hsealed z hz v hv heG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by rw [B.bridgeWalk_edgeSet]; simp [Sym2.eq_swap])
          · exact Or.inl (by rw [B.bridgeWalk_edgeSet]; simp)
      · by_cases hu : u ∈ S
        · rcases B.hcov_in u hu z hz heG with hP | hC
          · exact Or.inl (by rw [B.bridgeWalk_edgeSet]; exact Or.inr (Or.inr hP))
          · exact Or.inr hC
        · rcases B.hsealed z hz u hu heG.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by rw [B.bridgeWalk_edgeSet]; simp)
          · exact Or.inl (by rw [B.bridgeWalk_edgeSet]; simp [Sym2.eq_swap])
    rw [Finset.mem_union]
    rcases hcover with hB | hC
    · exact Or.inl (by simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hB, Sym2.mem_iff.mpr hze⟩)
    · exact Or.inr (by simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hC, Sym2.mem_iff.mpr hze⟩)
  rw [← G.card_incidenceFinset_eq_degree, heq, Finset.card_union_of_disjoint hdisj_fin]
  have hz_ne_a : z ≠ a := fun h => B.ha_not (h ▸ hz)
  have hz_ne_b : z ≠ b := fun h => B.hb_not (h ▸ hz)
  exact (even_incEdges_of_isPath_of_ne_endpoints B.bridgeWalk_isPath hz_ne_a hz_ne_b).add
    (even_incEdges_of_isCycle B.hcIn z)

/-- Contracting `S` into virtual edge `s(a, b)` preserves every outside vertex's degree! -/
lemma degree_contractBlock [Fintype V] [DecidableRel G.Adj]
    [DecidableRel (contractBlock G S a b B.ha_not B.hb_not B.hab).Adj]
    (u : {z : V // z ∉ S}) :
    (contractBlock G S a b B.ha_not B.hb_not B.hab).degree u = G.degree u.val := by
  let G' := contractBlock G S a b B.ha_not B.hb_not B.hab
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  by_cases hua : u.val = a
  · have hu_eq : u = ⟨a, B.ha_not⟩ := Subtype.ext hua
    have hb_in : (⟨b, B.hb_not⟩ : {z // z ∉ S}) ∈ G'.neighborFinset u := by
      rw [mem_neighborFinset, hu_eq]; exact Or.inr rfl
    have hx0_in : x₀ ∈ G.neighborFinset u.val := by
      rw [mem_neighborFinset, hua]; exact B.h0a.symm
    rw [← Finset.card_erase_add_one hb_in, ← Finset.card_erase_add_one hx0_in]
    congr 1
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨⟨z', hz'⟩, ⟨hzb, hadj'⟩, rfl⟩
      refine ⟨fun h => hz' (by have h' : z' = x₀ := h; rw [h']; exact B.hx₀), ?_⟩
      rcases hadj' with hG | hsym
      · exact hG
      · exfalso
        rw [hu_eq] at hsym
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
        rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hzb h2
        · exact B.hab (congrArg Subtype.val h1)
    · rintro ⟨hzx0, hadjG⟩
      have hz_not : z ∉ S := by
        intro hzs
        rcases B.hsealed z hzs u.val u.property hadjG.symm with ⟨rfl, _⟩ | ⟨_, h_ab⟩
        · exact hzx0 rfl
        · exact B.hab (hua.symm.trans h_ab)
      have hzb : (⟨z, hz_not⟩ : {w // w ∉ S}) ≠ ⟨b, B.hb_not⟩ := by
        intro heq
        have : z = b := congrArg Subtype.val heq
        exact B.hnab (hua ▸ this ▸ hadjG)
      exact ⟨⟨z, hz_not⟩, ⟨hzb, Or.inl hadjG⟩, rfl⟩
  · by_cases hub : u.val = b
    · have hu_eq : u = ⟨b, B.hb_not⟩ := Subtype.ext hub
      have ha_in : (⟨a, B.ha_not⟩ : {z // z ∉ S}) ∈ G'.neighborFinset u := by
        rw [mem_neighborFinset, hu_eq]; exact Or.inr Sym2.eq_swap
      have hx1_in : x₁ ∈ G.neighborFinset u.val := by
        rw [mem_neighborFinset, hub]; exact B.h1b.symm
      rw [← Finset.card_erase_add_one ha_in, ← Finset.card_erase_add_one hx1_in]
      congr 1
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      congr 1
      ext z
      simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨⟨z', hz'⟩, ⟨hza, hadj'⟩, rfl⟩
        refine ⟨fun h => hz' (by have h' : z' = x₁ := h; rw [h']; exact B.hx₁), ?_⟩
        rcases hadj' with hG | hsym
        · exact hG
        · exfalso
          rw [hu_eq] at hsym
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact B.hab.symm (congrArg Subtype.val h1)
          · exact hza h2
      · rintro ⟨hzx1, hadjG⟩
        have hz_not : z ∉ S := by
          intro hzs
          rcases B.hsealed z hzs u.val u.property hadjG.symm with ⟨_, h_ba⟩ | ⟨rfl, _⟩
          · exact B.hab (h_ba.symm.trans hub)
          · exact hzx1 rfl
        have hza : (⟨z, hz_not⟩ : {w // w ∉ S}) ≠ ⟨a, B.ha_not⟩ := by
          intro heq
          have : z = a := congrArg Subtype.val heq
          exact B.hnab (hub ▸ this ▸ hadjG.symm)
        exact ⟨⟨z, hz_not⟩, ⟨hza, Or.inl hadjG⟩, rfl⟩
    · rw [← Finset.card_image_of_injective _ Subtype.val_injective]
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
        have hz_not : z ∉ S := by
          intro hzs
          rcases B.hsealed z hzs u.val u.property hadjG.symm with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact hua h1
          · exact hub h1
        exact ⟨⟨z, hz_not⟩, Or.inl hadjG, rfl⟩

/-- Two completely disjoint 2-path splits of `cIn` (since `4 ≤ cIn.length`!). -/
lemma exists_two_disjoint_cycle_splits :
    ∃ (p₁ q₁ p₂ q₂ : V) (C₁ C₂ : List (PathPiece G)),
      p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧
      p₁ ∈ S ∧ q₁ ∈ S ∧ p₂ ∈ S ∧ q₂ ∈ S ∧
      p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧
      C₁.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
      edgeUnion C₁ = B.cIn.toSubgraph.edgeSet ∧
      (∀ z : V, endCount C₁ z = (if z = p₁ then 2 else 0) + (if z = q₁ then 2 else 0)) ∧
      C₂.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
      edgeUnion C₂ = B.cIn.toSubgraph.edgeSet ∧
      (∀ z : V, endCount C₂ z = (if z = p₂ then 2 else 0) + (if z = q₂ then 2 else 0)) ∧
      C₁.length = 2 ∧ C₂.length = 2 := by
  have hlen := B.hcIn_len
  -- Helper: split `cIn` at any edge `s(u, v) ∈ cIn.edges` into 2 paths with endpoints `{u, v}`
  have mk_split : ∀ {u v : V}, s(u, v) ∈ B.cIn.edges →
      ∃ C : List (PathPiece G),
        C.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
        edgeUnion C = B.cIn.toSubgraph.edgeSet ∧
        (∀ z : V, endCount C z = (if z = u then 2 else 0) + (if z = v then 2 else 0)) ∧
        C.length = 2 := by
    intro u v he
    obtain ⟨h_uv, q, hq_path, h_not_q, hq_edge, _⟩ := cycle_split_edge B.cIn B.hcIn he
    let P₁ : PathPiece G :=
      ⟨u, v, Walk.cons h_uv Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [h_uv.ne]), h_uv.ne⟩
    let P₂ : PathPiece G := ⟨v, u, q, hq_path, h_uv.ne.symm⟩
    have hP₁_e : P₁.walk.toSubgraph.edgeSet = {s(u, v)} := by ext e; simp [P₁]
    have hdisj12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
      rw [hP₁_e, Set.disjoint_singleton_left]
      exact fun hm => h_not_q ((Walk.mem_edges_toSubgraph q).mp hm)
    have he_in : s(u, v) ∈ B.cIn.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph B.cIn).mpr he
    refine ⟨[P₁, P₂], ?_, ?_, ?_, rfl⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨hdisj12, by simp⟩
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, hP₁_e]
      change {s(u, v)} ∪ q.toSubgraph.edgeSet = B.cIn.toSubgraph.edgeSet
      rw [hq_edge, Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he_in]
    · intro z
      simp only [endCount_cons, endCount_nil, add_zero, P₁, P₂]
      by_cases h1 : z = u
      · subst h1; simp [h_uv.ne]
      · by_cases h2 : z = v
        · subst h2; simp [h1]
        · simp [h1, h2]
  -- Unpack first 3 edges of `B.cIn` to get 4 pairwise distinct vertices `v₀, v₁, v₂, v₃`!
  cases hc : B.cIn with
  | nil => simp [hc] at hlen
  | @cons _ v₁ _ h₁ r₁ =>
    cases hr₁ : r₁ with
    | nil => simp [hc, hr₁] at hlen
    | @cons _ v₂ _ h₂ r₂ =>
      cases hr₂ : r₂ with
      | nil => simp [hc, hr₁, hr₂] at hlen
      | @cons _ v₃ _ h₃ r₃ =>
        have hnd := B.hcIn.support_nodup
        rw [hc, hr₁, hr₂] at hnd
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        have hv₀_in_r₃ : B.v₀ ∈ r₃.support := Walk.end_mem_support r₃
        have hv₃_in_r₃ : v₃ ∈ r₃.support := Walk.start_mem_support r₃
        have hv₃_ne_v₀ : v₃ ≠ B.v₀ := by
          intro heq
          have hr₃_nil : r₃.length = 0 := by
            cases r₃ with
            | nil => rfl
            | cons h' r' =>
              exfalso
              have hnd3 : (v₃ :: r'.support).Nodup := by
                simpa [Walk.support_cons] using hnd.2.2
              rw [List.nodup_cons] at hnd3
              exact hnd3.1 (heq.symm ▸ Walk.end_mem_support r')
          rw [hc, hr₁, hr₂] at hlen
          simp only [Walk.length_cons] at hlen
          omega
        have hv₁_ne_v₂ : v₁ ≠ v₂ := hnd.1.1
        have hv₁_ne_v₃ : v₁ ≠ v₃ := fun h => hnd.1.2 (h ▸ hv₃_in_r₃)
        have hv₁_ne_v₀ : v₁ ≠ B.v₀ := fun h => hnd.1.2 (h ▸ hv₀_in_r₃)
        have hv₂_ne_v₃ : v₂ ≠ v₃ := fun h => hnd.2.1 (h ▸ hv₃_in_r₃)
        have hv₂_ne_v₀ : v₂ ≠ B.v₀ := fun h => hnd.2.1 (h ▸ hv₀_in_r₃)
        have he01 : s(B.v₀, v₁) ∈ B.cIn.edges := by simp [hc]
        have he23 : s(v₂, v₃) ∈ B.cIn.edges := by simp [hc, hr₁, hr₂]
        obtain ⟨C₁, hC1_pw, hC1_u, hC1_end, hC1_len⟩ := mk_split he01
        obtain ⟨C₂, hC2_pw, hC2_u, hC2_end, hC2_len⟩ := mk_split he23
        rw [hc, hr₁, hr₂] at hC1_u hC2_u
        refine ⟨B.v₀, v₁, v₂, v₃, C₁, C₂,
          hv₁_ne_v₀.symm, hv₂_ne_v₃,
          B.hcIn_sub B.v₀ (by simp [hc]),
          B.hcIn_sub v₁ (by simp [hc, hr₁]),
          B.hcIn_sub v₂ (by simp [hc, hr₁, hr₂]),
          B.hcIn_sub v₃ (by simp [hc, hr₁, hr₂, hv₃_in_r₃]),
          hv₂_ne_v₀.symm, hv₃_ne_v₀.symm, hv₁_ne_v₂, hv₁_ne_v₃,
          hC1_pw, hC1_u, hC1_end, hC2_pw, hC2_u, hC2_end, hC1_len, hC2_len⟩

variable [DecidableRel G.Adj]

/-- Expand a walk in `contractBlock G S a b` into `G` by replacing virtual edge `s(a, b)` with
`B.bridgeWalk` (or its reverse). -/
def expandWalk {u v : {z : V // z ∉ S}} :
    (contractBlock G S a b B.ha_not B.hb_not B.hab).Walk u v → G.Walk u.val v.val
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
              · exact absurd (hua.symm.trans (congrArg Subtype.val h1)) B.hab
          (hua ▸ hvb ▸ B.bridgeWalk).append (expandWalk rest)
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
          (hub ▸ hva ▸ B.bridgeWalk.reverse).append (expandWalk rest)

lemma mem_support_expandWalk {u v : {z : V // z ∉ S}}
    (w : (contractBlock G S a b B.ha_not B.hb_not B.hab).Walk u v) (z : V) :
    z ∈ (B.expandWalk w).support ↔
      (∃ x ∈ w.support, x.val = z) ∨
        (s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) ∈ w.edges ∧ z ∈ B.pIn.support) := by
  induction w with
  | nil => simp [expandWalk, eq_comm]
  | @cons u' v' w' h rest ih =>
    simp only [expandWalk]
    split_ifs with hG hua
    · have hne_ab : s(u', v') ≠ s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) := by
        intro hsym
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := congrArg Subtype.val h1; have h2' := congrArg Subtype.val h2
          rw [h1', h2'] at hG; exact B.hnab hG
        · have h1' := congrArg Subtype.val h1; have h2' := congrArg Subtype.val h2
          rw [h1', h2'] at hG; exact B.hnab hG.symm
      rw [Walk.support_cons, List.mem_cons, ih, Walk.support_cons, Walk.edges_cons, List.mem_cons]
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
    · have hvb : v'.val = b := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact congrArg Subtype.val h2
          · exact absurd (hua.symm.trans (congrArg Subtype.val h1)) B.hab
      have hsym_eq : s(u', v') = s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) := by
        have hu_eq : u' = ⟨a, B.ha_not⟩ := Subtype.ext hua
        have hv_eq : v' = ⟨b, B.hb_not⟩ := Subtype.ext hvb
        rw [hu_eq, hv_eq]
      have hsupp_cast : z ∈ (hua ▸ hvb ▸ B.bridgeWalk : G.Walk u'.val v'.val).support ↔
          z = a ∨ z = b ∨ z ∈ B.pIn.support := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hua hvb; subst hua; subst hvb; exact B.mem_support_bridgeWalk z
      rw [Walk.mem_support_append_iff, hsupp_cast, ih, Walk.edges_cons, List.mem_cons,
        Walk.support_cons]
      simp only [List.mem_cons, hsym_eq, true_or, true_and, exists_eq_or_imp, hua]
      constructor
      · rintro ((rfl | rfl | hzP) | ⟨x, hx, rfl⟩ | ⟨_, hzP⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨v', Walk.start_mem_support rest, hvb⟩)
        · exact Or.inr hzP
        · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
        · exact Or.inr hzP
      · rintro ((rfl | ⟨x, hx, rfl⟩) | hzP)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr hzP))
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
      have hsym_eq : s(u', v') = s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) := by
        have hu_eq : u' = ⟨b, B.hb_not⟩ := Subtype.ext hub
        have hv_eq : v' = ⟨a, B.ha_not⟩ := Subtype.ext hva
        rw [hu_eq, hv_eq, Sym2.eq_swap]
      have hsupp_cast : z ∈ (hub ▸ hva ▸ B.bridgeWalk.reverse : G.Walk u'.val v'.val).support ↔
          z = a ∨ z = b ∨ z ∈ B.pIn.support := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hub hva; subst hub; subst hva
        rw [Walk.support_reverse, List.mem_reverse]; exact B.mem_support_bridgeWalk z
      rw [Walk.mem_support_append_iff, hsupp_cast, ih, Walk.edges_cons, List.mem_cons,
        Walk.support_cons]
      simp only [List.mem_cons, hsym_eq, true_or, true_and, exists_eq_or_imp, hub]
      constructor
      · rintro ((rfl | rfl | hzP) | ⟨x, hx, rfl⟩ | ⟨_, hzP⟩)
        · exact Or.inl (Or.inr ⟨v', Walk.start_mem_support rest, hva⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hzP
        · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
        · exact Or.inr hzP
      · rintro ((rfl | ⟨x, hx, rfl⟩) | hzP)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr hzP))

lemma isPath_expandWalk {u v : {z : V // z ∉ S}}
    {w : (contractBlock G S a b B.ha_not B.hb_not B.hab).Walk u v}
    (hw : w.IsPath) : (B.expandWalk w).IsPath := by
  induction w with
  | nil => exact Walk.IsPath.nil
  | @cons u' v' w' h rest ih =>
    have hcons := (Walk.cons_isPath_iff h rest).mp hw
    have hrest_path : (B.expandWalk rest).IsPath := ih hcons.1
    have hu'_not_rest : u' ∉ rest.support := hcons.2
    simp only [expandWalk]
    split_ifs with hG hua
    · refine (Walk.cons_isPath_iff hG _).mpr ⟨hrest_path, fun hmem => ?_⟩
      rw [B.mem_support_expandWalk] at hmem
      rcases hmem with ⟨x, hx, hxu⟩ | ⟨_, huP⟩
      · exact hu'_not_rest (Subtype.ext hxu ▸ hx)
      · exact u'.property (B.hpIn_sub u'.val huP)
    · have hvb : v'.val = b := by
        rcases h with h1 | hsym
        · exact absurd h1 hG
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact congrArg Subtype.val h2
          · exact absurd (hua.symm.trans (congrArg Subtype.val h1)) B.hab
      have hab_not_rest : s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) ∉ rest.edges := by
        intro hmem
        have ha_in : (⟨a, B.ha_not⟩ : {z // z ∉ S}) ∈ rest.support :=
          Walk.fst_mem_support_of_mem_edges rest hmem
        have hu_eq : (⟨a, B.ha_not⟩ : {z // z ∉ S}) = u' := Subtype.ext hua.symm
        exact hu'_not_rest (hu_eq ▸ ha_in)
      have hp_cast : (hua ▸ hvb ▸ B.bridgeWalk : G.Walk u'.val v'.val).IsPath := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hua hvb; subst hua; subst hvb; exact B.bridgeWalk_isPath
      have hsupp_cast : ∀ z, z ∈ (hua ▸ hvb ▸ B.bridgeWalk : G.Walk u'.val v'.val).support ↔
          z = a ∨ z = b ∨ z ∈ B.pIn.support := by
        intro z; cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hua hvb; subst hua; subst hvb; exact B.mem_support_bridgeWalk z
      refine isPath_append_of_disjoint hp_cast hrest_path ?_
      intro z hzL hzR
      obtain ⟨hz_in, hz_ne_v'⟩ := mem_support_tail_ne_start hrest_path hzR
      rw [B.mem_support_expandWalk] at hz_in
      rcases hz_in with ⟨x, hx, rfl⟩ | ⟨hab_in, _⟩
      · rw [hsupp_cast] at hzL
        rcases hzL with hxa | hxb | hxP
        · exact hu'_not_rest (Subtype.ext (hxa.trans hua.symm) ▸ hx)
        · exact hz_ne_v' (hxb.trans hvb.symm)
        · exact x.property (B.hpIn_sub x.val hxP)
      · exact hab_not_rest hab_in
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
      have hab_not_rest : s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) ∉ rest.edges := by
        intro hmem
        have hb_in : (⟨b, B.hb_not⟩ : {z // z ∉ S}) ∈ rest.support :=
          Walk.snd_mem_support_of_mem_edges rest hmem
        have hu_eq : (⟨b, B.hb_not⟩ : {z // z ∉ S}) = u' := Subtype.ext hub.symm
        exact hu'_not_rest (hu_eq ▸ hb_in)
      have hp_cast : (hub ▸ hva ▸ B.bridgeWalk.reverse : G.Walk u'.val v'.val).IsPath := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hub hva; subst hub; subst hva; exact B.bridgeWalk_isPath.reverse
      have hsupp_cast : ∀ z, z ∈ (hub ▸ hva ▸ B.bridgeWalk.reverse : G.Walk u'.val v'.val).support ↔
          z = a ∨ z = b ∨ z ∈ B.pIn.support := by
        intro z; cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hub hva; subst hub; subst hva
        rw [Walk.support_reverse, List.mem_reverse]; exact B.mem_support_bridgeWalk z
      refine isPath_append_of_disjoint hp_cast hrest_path ?_
      intro z hzL hzR
      obtain ⟨hz_in, hz_ne_v'⟩ := mem_support_tail_ne_start hrest_path hzR
      rw [B.mem_support_expandWalk] at hz_in
      rcases hz_in with ⟨x, hx, rfl⟩ | ⟨hab_in, _⟩
      · rw [hsupp_cast] at hzL
        rcases hzL with hxa | hxb | hxP
        · exact hz_ne_v' (hxa.trans hva.symm)
        · exact hu'_not_rest (Subtype.ext (hxb.trans hub.symm) ▸ hx)
        · exact x.property (B.hpIn_sub x.val hxP)
      · exact hab_not_rest hab_in

lemma mem_edges_expandWalk {u v : {z : V // z ∉ S}}
    (w : (contractBlock G S a b B.ha_not B.hb_not B.hab).Walk u v) (e : Sym2 V) :
    e ∈ (B.expandWalk w).toSubgraph.edgeSet ↔
      (∃ e' ∈ w.toSubgraph.edgeSet, e' ≠ s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) ∧
        Sym2.map Subtype.val e' = e) ∨
      (s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) ∈ w.toSubgraph.edgeSet ∧
        e ∈ B.bridgeWalk.toSubgraph.edgeSet) := by
  induction w with
  | nil => simp [expandWalk]
  | @cons u' v' w' h rest ih =>
    simp only [expandWalk]
    split_ifs with hG hua
    · have hne_ab : s(u', v') ≠ s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) := by
        intro hsym
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := congrArg Subtype.val h1; have h2' := congrArg Subtype.val h2
          rw [h1', h2'] at hG; exact B.hnab hG
        · have h1' := congrArg Subtype.val h1; have h2' := congrArg Subtype.val h2
          rw [h1', h2'] at hG; exact B.hnab hG.symm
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
          · exact absurd (hua.symm.trans (congrArg Subtype.val h1)) B.hab
      have hsym_eq : s(u', v') = s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) := by
        have hu_eq : u' = ⟨a, B.ha_not⟩ := Subtype.ext hua
        have hv_eq : v' = ⟨b, B.hb_not⟩ := Subtype.ext hvb
        rw [hu_eq, hv_eq]
      have hedge_cast : (hua ▸ hvb ▸ B.bridgeWalk : G.Walk u'.val v'.val).toSubgraph.edgeSet =
          B.bridgeWalk.toSubgraph.edgeSet := by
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
      have hsym_eq : s(u', v') = s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) := by
        have hu_eq : u' = ⟨b, B.hb_not⟩ := Subtype.ext hub
        have hv_eq : v' = ⟨a, B.ha_not⟩ := Subtype.ext hva
        rw [hu_eq, hv_eq, Sym2.eq_swap]
      have hedge_cast : (hub ▸ hva ▸ B.bridgeWalk.reverse : G.Walk u'.val v'.val).toSubgraph.edgeSet =
          B.bridgeWalk.toSubgraph.edgeSet := by
        cases u' with | mk uv hu => cases v' with | mk vv hv =>
        simp only at hub hva; subst hub; subst hva; exact edgeSet_reverse_eq B.bridgeWalk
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

def liftPiece (P : PathPiece (contractBlock G S a b B.ha_not B.hb_not B.hab)) : PathPiece G where
  fst := P.fst.val
  snd := P.snd.val
  walk := B.expandWalk P.walk
  isPath := B.isPath_expandWalk P.isPath
  ne_ends := fun h => P.ne_ends (Subtype.ext h)

lemma endCount_liftList (L' : List (PathPiece (contractBlock G S a b B.ha_not B.hb_not B.hab))) :
    (∀ z ∈ S, endCount (L'.map B.liftPiece) z = 0) ∧
    (∀ u : {z : V // z ∉ S}, endCount (L'.map B.liftPiece) u.val = endCount L' u) := by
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

lemma liftList_decomp
    {L' : List (PathPiece (contractBlock G S a b B.ha_not B.hb_not B.hab))}
    (hL' : IsPathListDecomp (contractBlock G S a b B.ha_not B.hb_not B.hab) L') :
    (L'.map B.liftPiece).Pairwise
      (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
    Disjoint (edgeUnion (L'.map B.liftPiece)) B.cIn.toSubgraph.edgeSet ∧
    edgeUnion (L'.map B.liftPiece) ∪ B.cIn.toSubgraph.edgeSet = G.edgeSet := by
  let G' := contractBlock G S a b B.ha_not B.hb_not B.hab
  have hsym_inj : Function.Injective (Sym2.map (Subtype.val : {z : V // z ∉ S} → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hmap_not_S : ∀ (e' : Sym2 {z : V // z ∉ S}) (s : V),
      s ∈ Sym2.map Subtype.val e' → s ∉ S := by
    intro e' s hs
    induction e' using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hs
    rcases hs with rfl | rfl
    · exact u.property
    · exact v.property
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hL'.1.imp ?_
    intro P Q hPQ
    rw [Set.disjoint_left]
    intro e heP heQ
    simp only [liftPiece] at heP heQ
    rw [B.mem_edges_expandWalk] at heP heQ
    rcases heP with ⟨e₁, he₁, _, rfl⟩ | ⟨hab₁, heb₁⟩
    · rcases heQ with ⟨e₂, he₂, _, hEq⟩ | ⟨_, heb₂⟩
      · have : e₁ = e₂ := hsym_inj hEq.symm
        exact Set.disjoint_left.mp hPQ he₁ (this ▸ he₂)
      · obtain ⟨s, hsS, hse⟩ := B.bridgeWalk_hits_S heb₂
        exact hmap_not_S e₁ s hse hsS
    · rcases heQ with ⟨e₂, _, _, hEq⟩ | ⟨hab₂, _⟩
      · obtain ⟨s, hsS, hse⟩ := B.bridgeWalk_hits_S heb₁
        exact hmap_not_S e₂ s (hEq.symm ▸ hse) hsS
      · exact Set.disjoint_left.mp hPQ hab₁ hab₂
  · rw [Set.disjoint_left]
    intro e heL heC
    simp only [edgeUnion, Set.mem_iUnion, exists_prop] at heL
    rcases heL with ⟨P, hP, heP⟩
    rw [List.mem_map] at hP
    rcases hP with ⟨P', _, rfl⟩
    simp only [liftPiece] at heP
    rw [B.mem_edges_expandWalk] at heP
    rcases heP with ⟨e', _, _, rfl⟩ | ⟨_, heb⟩
    · induction e' using Sym2.ind with | _ u v =>
      exact u.property (B.cIn_edges_in_S heC u.val (by simp))
    · exact Set.disjoint_left.mp B.disjoint_bridgeWalk_cIn heb heC
  · ext e
    simp only [Set.mem_union, edgeUnion, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨P, _, heP⟩ | heC)
      · exact P.walk.toSubgraph.edgeSet_subset heP
      · exact B.cIn.toSubgraph.edgeSet_subset heC
    · intro heG
      induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeSet] at heG
      have hab_in_G' : s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) ∈ G'.edgeSet := Or.inr rfl
      rw [← hL'.2] at hab_in_G'
      simp only [edgeUnion, Set.mem_iUnion, exists_prop] at hab_in_G'
      obtain ⟨P_ab, hP_ab, he_ab⟩ := hab_in_G'
      have in_bridge : ∀ e₀ ∈ B.bridgeWalk.toSubgraph.edgeSet,
          ∃ P ∈ L'.map B.liftPiece, e₀ ∈ P.walk.toSubgraph.edgeSet := by
        intro e₀ he₀
        refine ⟨B.liftPiece P_ab, List.mem_map_of_mem hP_ab, ?_⟩
        simp only [liftPiece]
        rw [B.mem_edges_expandWalk]
        exact Or.inr ⟨he_ab, he₀⟩
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · rcases B.hcov_in u hu v hv heG with hP | hC
          · exact Or.inl (in_bridge _ (by rw [B.bridgeWalk_edgeSet]; exact Or.inr (Or.inr hP)))
          · exact Or.inr hC
        · rcases B.hsealed u hu v hv heG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (in_bridge _ (by rw [B.bridgeWalk_edgeSet]; simp [Sym2.eq_swap]))
          · exact Or.inl (in_bridge _ (by rw [B.bridgeWalk_edgeSet]; simp))
      · by_cases hv : v ∈ S
        · rcases B.hsealed v hv u hu heG.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (in_bridge _ (by rw [B.bridgeWalk_edgeSet]; simp))
          · exact Or.inl (in_bridge _ (by rw [B.bridgeWalk_edgeSet]; simp [Sym2.eq_swap]))
        · have he' : s((⟨u, hu⟩ : {z // z ∉ S}), ⟨v, hv⟩) ∈ G'.edgeSet := Or.inl heG
          rw [← hL'.2] at he'
          simp only [edgeUnion, Set.mem_iUnion, exists_prop] at he'
          obtain ⟨P', hP', heP'⟩ := he'
          have hne_ab : s((⟨u, hu⟩ : {z // z ∉ S}), ⟨v, hv⟩) ≠
              s(⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩) := by
            intro hsym
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
            rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : u = a := congrArg Subtype.val h1
              have h2' : v = b := congrArg Subtype.val h2
              rw [h1', h2'] at heG; exact B.hnab heG
            · have h1' : u = b := congrArg Subtype.val h1
              have h2' : v = a := congrArg Subtype.val h2
              rw [h1', h2'] at heG; exact B.hnab heG.symm
          left
          refine ⟨B.liftPiece P', List.mem_map_of_mem hP', ?_⟩
          simp only [liftPiece]
          rw [B.mem_edges_expandWalk]
          exact Or.inl ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heP', hne_ab, rfl⟩

end IsSealedCycleBlock

/-- **General `C_k` (`k ≥ 4`) Sealed-Block Lift for `HasCleanPair` (ALL `Δ`, ALL orders `n`!):**
Contracting ANY sealed 2-edge-attached block `S` covered by `pIn : x₀ ⇝ x₁` + edge-disjoint
cycle `cIn` of length `≥ 4` lifts `HasCleanPair` cleanly (`evenSupport L₁ ∩ evenSupport L₂ = ∅`)! -/
theorem hasCleanPair_ck_block_lift [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b x₀ x₁ : V}
    (B : IsSealedCycleBlock G S a b x₀ x₁)
    [DecidableRel (contractBlock G S a b B.ha_not B.hb_not B.hab).Adj]
    (hcp' : HasCleanPair (contractBlock G S a b B.ha_not B.hb_not B.hab)) :
    HasCleanPair G := by
  let G' := contractBlock G S a b B.ha_not B.hb_not B.hab
  obtain ⟨L₁', L₂', hc1', hc2', hdisj'⟩ := hcp'
  obtain ⟨p₁, q₁, p₂, q₂, C₁, C₂, hpq1, hpq2, hp1S, hq1S, hp2S, hq2S,
    h13, h14, h23, h24, hC1_pw, hC1_u, hC1_end, hC2_pw, hC2_u, hC2_end, _, _⟩ :=
    B.exists_two_disjoint_cycle_splits
  have lift_one : ∀ {L' : List (PathPiece G')} {C : List (PathPiece G)} {p q : V},
      IsCleanDecomp G' L' →
      C.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) →
      edgeUnion C = B.cIn.toSubgraph.edgeSet →
      (∀ z : V, endCount C z = (if z = p then 2 else 0) + (if z = q then 2 else 0)) →
      p ≠ q → p ∈ S → q ∈ S →
      IsCleanDecomp G (L'.map B.liftPiece ++ C) ∧
      (∀ z : V, z ∈ evenSupport G (L'.map B.liftPiece ++ C) →
        z = p ∨ z = q ∨ ∃ h : z ∉ S, ⟨z, h⟩ ∈ evenSupport G' L') := by
    intro L' C p q hc' hC_pw hC_u hC_end hpq hpS hqS
    obtain ⟨hL_pw, hL_disj, hL_u⟩ := B.liftList_decomp hc'.1
    have hDecomp : IsPathListDecomp G (L'.map B.liftPiece ++ C) := by
      refine ⟨?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_append]
        refine ⟨hL_pw, hC_pw, fun P hP Q hQ => ?_⟩
        rw [Set.disjoint_left]
        intro e heP heQ
        have he1 : e ∈ edgeUnion (L'.map B.liftPiece) := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
        have he2 : e ∈ B.cIn.toSubgraph.edgeSet := by
          rw [← hC_u]; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
        exact Set.disjoint_left.mp hL_disj he1 he2
      · rw [C5BlockReduction.edgeUnion_append, hC_u, hL_u]
    have hend_L := B.endCount_liftList L'
    have hClean : IsCleanDecomp G (L'.map B.liftPiece ++ C) := by
      refine ⟨hDecomp, ?_, ?_⟩
      · intro v hodd
        have hv_not : v ∉ S := fun hvS =>
          (Nat.not_even_iff_odd.mpr hodd) (B.even_degree_of_mem hvS)
        have hvp : v ≠ p := fun h => hv_not (h ▸ hpS)
        have hvq : v ≠ q := fun h => hv_not (h ▸ hqS)
        rw [endCount_append, hend_L.2 ⟨v, hv_not⟩, hC_end v, if_neg hvp, if_neg hvq,
          add_zero, add_zero]
        exact hc'.2.1 ⟨v, hv_not⟩ (by rw [B.degree_contractBlock ⟨v, hv_not⟩]; exact hodd)
      · intro v hev
        rw [endCount_append, hC_end v]
        by_cases hvS : v ∈ S
        · rw [hend_L.1 v hvS, zero_add]
          by_cases hvp : v = p
          · subst hvp; simp [hpq]
          · by_cases hvq : v = q
            · subst hvq; simp [hvp]
            · simp [hvp, hvq]
        · have hvp : v ≠ p := fun h => hvS (h ▸ hpS)
          have hvq : v ≠ q := fun h => hvS (h ▸ hqS)
          rw [hend_L.2 ⟨v, hvS⟩, if_neg hvp, if_neg hvq, add_zero, add_zero]
          exact hc'.2.2 ⟨v, hvS⟩ (by rw [B.degree_contractBlock ⟨v, hvS⟩]; exact hev)
    refine ⟨hClean, fun z hz => ?_⟩
    rw [mem_evenSupport] at hz
    by_cases hzS : z ∈ S
    · have h2 := hz.2
      rw [endCount_append, hend_L.1 z hzS, zero_add, hC_end z] at h2
      by_cases hzp : z = p
      · exact Or.inl hzp
      · by_cases hzq : z = q
        · exact Or.inr (Or.inl hzq)
        · simp [hzp, hzq] at h2
    · right; right
      refine ⟨hzS, mem_evenSupport.mpr ⟨?_, ?_⟩⟩
      · rw [B.degree_contractBlock ⟨z, hzS⟩]; exact hz.1
      · have h2 := hz.2
        have hzp : z ≠ p := fun h => hzS (h ▸ hpS)
        have hzq : z ≠ q := fun h => hzS (h ▸ hqS)
        rw [endCount_append, hend_L.2 ⟨z, hzS⟩, hC_end z, if_neg hzp, if_neg hzq,
          add_zero, add_zero] at h2
        exact h2
  obtain ⟨hClean1, hSupp1⟩ := lift_one hc1' hC1_pw hC1_u hC1_end hpq1 hp1S hq1S
  obtain ⟨hClean2, hSupp2⟩ := lift_one hc2' hC2_pw hC2_u hC2_end hpq2 hp2S hq2S
  refine ⟨L₁'.map B.liftPiece ++ C₁, L₂'.map B.liftPiece ++ C₂, hClean1, hClean2, ?_⟩
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases hSupp1 z hz1 with hz | hz | ⟨hzS, hz1'⟩
  · rw [hz] at hz2
    rcases hSupp2 p₁ hz2 with h | h | ⟨hzS, _⟩
    · exact h13 h
    · exact h14 h
    · exact hzS hp1S
  · rw [hz] at hz2
    rcases hSupp2 q₁ hz2 with h | h | ⟨hzS, _⟩
    · exact h23 h
    · exact h24 h
    · exact hzS hq1S
  · rcases hSupp2 z hz2 with hz | hz | ⟨_, hz2'⟩
    · exact hzS (by rw [hz]; exact hp2S)
    · exact hzS (by rw [hz]; exact hq2S)
    · exact Finset.disjoint_left.mp hdisj' hz1' hz2'

/-- **General `C_k` (`k ≥ 4`) Sealed-Block Lift for Direct `Erdos583` (`⌈(n - |S|)/2⌉ + 2 ≤ ⌈n/2⌉`):**
Any Gallai-budget path-list decomposition of `contractBlock G S a b` lifts to a Gallai-budget
path-list decomposition of `G`! -/
theorem erdos_583_ck_block_lift [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b x₀ x₁ : V}
    (B : IsSealedCycleBlock G S a b x₀ x₁)
    {L' : List (PathPiece (contractBlock G S a b B.ha_not B.hb_not B.hab))}
    (hL' : IsPathListDecomp (contractBlock G S a b B.ha_not B.hb_not B.hab) L')
    (hlen' : L'.length ≤ (Fintype.card {z : V // z ∉ S} + 1) / 2) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  obtain ⟨_, _, _, _, C₁, _, _, _, _, _, _, _, _, _, _, _, hC1_pw, hC1_u, _, _, _, _, hC1_len, _⟩ :=
    B.exists_two_disjoint_cycle_splits
  obtain ⟨hL_pw, hL_disj, hL_u⟩ := B.liftList_decomp hL'
  have hDecomp : IsPathListDecomp G (L'.map B.liftPiece ++ C₁) := by
    refine ⟨?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_append]
      refine ⟨hL_pw, hC1_pw, fun P hP Q hQ => ?_⟩
      rw [Set.disjoint_left]
      intro e heP heQ
      have he1 : e ∈ edgeUnion (L'.map B.liftPiece) := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
      have he2 : e ∈ B.cIn.toSubgraph.edgeSet := by
        rw [← hC1_u]; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      exact Set.disjoint_left.mp hL_disj he1 he2
    · rw [C5BlockReduction.edgeUnion_append, hC1_u, hL_u]
  have hcard_sub : Fintype.card {z : V // z ∉ S} + S.card = Fintype.card V := by
    classical
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    omega
  have hS4 : 4 ≤ S.card := B.four_le_card_S
  refine ⟨L'.map B.liftPiece ++ C₁, hDecomp, ?_⟩
  rw [List.length_append, List.length_map, hC1_len]
  omega

end SealedCycleBlock

/-! ## 2. `erdos_583_of_path_union_cycle_ge_five` -/

/-- Any graph `G` on `n ≥ 5` vertices covered by 1 simple path and 1 edge-disjoint simple cycle
admits a 3-path decomposition (`3 ≤ (n + 1) / 2`). -/
theorem erdos_583_of_path_union_cycle_ge_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 5 ≤ Fintype.card V)
    (P : PathPiece G) (C : CyclePiece G)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet)
    (hcov : P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet = G.edgeSet) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  obtain ⟨P₁, P₂, h12, hC_cov⟩ := split_cycle_into_two_paths C
  have hP_P1 : Disjoint P.walk.toSubgraph.edgeSet P₁.walk.toSubgraph.edgeSet :=
    Disjoint.mono_right (hC_cov ▸ Set.subset_union_left) hdisj
  have hP_P2 : Disjoint P.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet :=
    Disjoint.mono_right (hC_cov ▸ Set.subset_union_right) hdisj
  refine ⟨[P, P₁, P₂], ⟨?_, ?_⟩, ?_⟩
  · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨hP_P1, hP_P2⟩, ⟨h12, by simp⟩⟩
  · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty,
      hC_cov, hcov]
  · simp only [List.length_cons, List.length_nil]
    omega

/-! ## 3. `deg_le_four_contiguous_cycle_at_most_two_external_edges` -/

/-- **Sealed Boundary Theorem for `Δ ≤ 4`:**
In ANY graph `G` with `∀ v, G.degree v ≤ 4`, suppose `P = pA ++ pMid ++ pB` visits ALL vertices
of an edge-disjoint simple cycle `c` contiguously (`∀ z, z ∈ pMid.support ↔ z ∈ c.support`).
Then:
1. Every edge `s(v, w)` leaving `c.support` (`v ∈ c.support`, `w ∉ c.support`) has `v = u₁ ∨ v = u₂`,
2. At most ONE edge leaves `c.support` from `u₁` and at most ONE leaves from `u₂`, and
3. The finset of ALL edges of `G` with one endpoint in `c.support` and one outside `c.support`
   has cardinality **`≤ 2`**! -/
theorem deg_le_four_contiguous_cycle_at_most_two_external_edges {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 4)
    {v₀ u₁ u₂ : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (pA : G.Walk P.fst u₁) (pMid : G.Walk u₁ u₂) (pB : G.Walk u₂ P.snd)
    (hP_eq : P.walk = pA.append (pMid.append pB))
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hmid_iff : ∀ z : V, z ∈ pMid.support ↔ z ∈ c.support) :
    (∀ v ∈ c.support, ∀ w ∉ c.support, G.Adj v w → v = u₁ ∨ v = u₂) ∧
    ((Finset.univ : Finset (Sym2 V)).filter
      (fun e => e ∈ G.edgeSet ∧ (∃ v ∈ c.support, v ∈ e) ∧ (∃ w ∉ c.support, w ∈ e))).card ≤ 2 := by
  classical
  have hP_path : (pA.append (pMid.append pB)).IsPath := hP_eq ▸ P.isPath
  have hpMidB_path : (pMid.append pB).IsPath := hP_path.of_append_right
  have hpMid_path : pMid.IsPath := hpMidB_path.of_append_left
  have hu₁₂ : u₁ ≠ u₂ := by
    intro heq
    subst heq
    have hnil : pMid = Walk.nil := by
      cases pMid with
      | nil => rfl
      | cons h' r' =>
        exfalso
        have hnd := hpMid_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (Walk.end_mem_support r')
    -- Then `c.support` has only 1 distinct vertex `u₁`, contradicting `3 ≤ c.length`!
    have hcard_le1 : c.support.tail.toFinset.card ≤ 1 := by
      have hsub : c.support.tail.toFinset ⊆ ({u₁} : Finset V) := by
        intro z hz
        rw [List.mem_toFinset] at hz
        have hz_mid : z ∈ pMid.support := (hmid_iff z).mpr (List.mem_of_mem_tail hz)
        rw [hnil, Walk.support_nil, List.mem_singleton] at hz_mid
        simp [hz_mid]
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hlen_c : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    rw [List.toFinset_card_of_nodup hc.support_nodup, hlen_c] at hcard_le1
    have := hc.three_le_length
    omega
  -- `pA.support` meets `pMid.support` ONLY at `u₁`, and `pB.support` meets `pMid.support` ONLY at `u₂`
  have hA_mid : ∀ z ∈ pA.support, z ∈ pMid.support → z = u₁ := by
    intro z hzA hzM
    by_contra hne
    have hnd := hP_path.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnd
    have hz_in : z ∈ (pMid.append pB).support := by
      rw [Walk.mem_support_append_iff]; exact Or.inl hzM
    rw [← Walk.cons_tail_support (pMid.append pB), List.mem_cons] at hz_in
    exact hnd.2.2 z hzA z (hz_in.resolve_left hne) rfl
  have hB_mid : ∀ z ∈ pB.support, z ∈ pMid.support → z = u₂ := by
    intro z hzB hzM
    by_contra hne
    have hnd := hpMidB_path.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnd
    rw [← Walk.cons_tail_support pB, List.mem_cons] at hzB
    exact hnd.2.2 z hzM z (hzB.resolve_left hne) rfl
  -- Part 1: Every external edge from `v ∈ c.support` MUST have `v = u₁ ∨ v = u₂`!
  have hpart1 : ∀ v ∈ c.support, ∀ w ∉ c.support, G.Adj v w → v = u₁ ∨ v = u₂ := by
    intro v hvC w hwC hvw
    by_contra hne
    push Not at hne
    have hvM : v ∈ pMid.support := (hmid_iff v).mpr hvC
    have hvP : v ∈ P.walk.support := by
      rw [hP_eq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      exact Or.inr (Or.inl hvM)
    have hv_ne1 : v ≠ P.fst := fun h => hne.1 (hA_mid v (h ▸ Walk.start_mem_support pA) hvM)
    have hv_ne2 : v ≠ P.snd := fun h => hne.2 (hB_mid v (h ▸ Walk.end_mem_support pB) hvM)
    have hor := internal_hit_edges_in_union_of_deg_le_four P c hc hdisj hvP hv_ne1 hv_ne2 hvC (hΔ v) w hvw
    rcases hor with heP | heC
    · rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_append,
        List.mem_append, List.mem_append] at heP
      rcases heP with heA | heM | heB
      · exact hne.1 (hA_mid v (Walk.fst_mem_support_of_mem_edges pA heA) hvM)
      · exact hwC ((hmid_iff w).mp (Walk.snd_mem_support_of_mem_edges pMid heM))
      · exact hne.2 (hB_mid v (Walk.fst_mem_support_of_mem_edges pB heB) hvM)
    · exact hwC (Walk.snd_mem_support_of_mem_edges c ((Walk.mem_edges_toSubgraph c).mp heC))
  -- Helper: at `u ∈ {u₁, u₂}`, at least 3 edges of `G` incident to `u` stay inside `c.support`!
  have at_most_one_ext : ∀ u : V, (u = u₁ ∨ u = u₂) →
      ((G.incidenceFinset u).filter (fun e => ∃ w ∉ c.support, w ∈ e)).card ≤ 1 := by
    intro u hu
    have huC : u ∈ c.support := (hmid_iff u).mp (hu.elim (fun h => h ▸ Walk.start_mem_support pMid)
      (fun h => h ▸ Walk.end_mem_support pMid))
    -- 2 edges from `c` stay inside `c.support`
    have hC_ge2 : 2 ≤ (incEdges c.toSubgraph u).card := by
      let c₁ := c.rotate u huC
      have hc₁_len : 3 ≤ c₁.length := by simpa [c₁, Walk.length_rotate] using hc.three_le_length
      have hpos : 0 < (incEdges c.toSubgraph u).card := by
        cases hc₁_eq : c₁ with
        | nil => simp [hc₁_eq] at hc₁_len
        | @cons _ y _ h_uy rest =>
          have heC : s(u, y) ∈ c.edges := by
            rw [← Walk.mem_edges_toSubgraph, ← Walk.toSubgraph_rotate c huC, Walk.mem_edges_toSubgraph]
            change s(u, y) ∈ c₁.edges; simp [hc₁_eq]
          exact Finset.card_pos.mpr ⟨s(u, y), by simp [incEdges, heC]⟩
      obtain ⟨k, hk⟩ := even_incEdges_of_isCycle hc u
      omega
    -- 1 edge from `pMid` stays inside `c.support`
    have hM_ge1 : 1 ≤ (incEdges pMid.toSubgraph u).card := by
      rcases hu with hu | hu
      · rw [hu]
        cases hpm : pMid with
        | nil => exact absurd rfl hu₁₂
        | @cons _ y _ h' r' =>
          exact Finset.card_pos.mpr ⟨s(u₁, y), by simp [incEdges]⟩
      · rw [hu]
        obtain ⟨w, pH, h_wu₂, pR, hpm⟩ :=
          split_walk_before_vertex pMid (Walk.end_mem_support pMid) hu₁₂.symm
        have heM : s(w, u₂) ∈ pMid.edges := by
          rw [hpm, Walk.edges_append, Walk.edges_cons]; simp
        exact Finset.card_pos.mpr ⟨s(w, u₂), by simp [incEdges, heM]⟩
    -- Internal edges `incEdges c u ∪ incEdges pMid u` are disjoint from external edges!
    have hsubC : incEdges c.toSubgraph u ⊆ G.incidenceFinset u := by
      intro e he; simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [SimpleGraph.mem_incidenceFinset]; exact ⟨c.toSubgraph.edgeSet_subset he.1, he.2⟩
    have hsubM : incEdges pMid.toSubgraph u ⊆ G.incidenceFinset u := by
      intro e he; simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [SimpleGraph.mem_incidenceFinset]; exact ⟨pMid.toSubgraph.edgeSet_subset he.1, he.2⟩
    have hdisj_MC : Disjoint (incEdges pMid.toSubgraph u) (incEdges c.toSubgraph u) := by
      rw [Finset.disjoint_left]
      intro e heM heC
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heM heC
      have heP : e ∈ P.walk.toSubgraph.edgeSet := by
        rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_append]
        simp [(Walk.mem_edges_toSubgraph pMid).mp heM.1]
      exact Set.disjoint_left.mp hdisj heP heC.1
    have hdisj_ext : Disjoint (incEdges pMid.toSubgraph u ∪ incEdges c.toSubgraph u)
        ((G.incidenceFinset u).filter (fun e => ∃ w ∉ c.support, w ∈ e)) := by
      rw [Finset.disjoint_left]
      intro e heIn heExt
      simp only [Finset.mem_filter] at heExt
      obtain ⟨w, hwC, hwe⟩ := heExt.2
      rw [Finset.mem_union] at heIn
      rcases heIn with heM | heC
      · simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heM
        induction e using Sym2.ind with | _ x y =>
        have hxy : s(x, y) ∈ pMid.edges := (Walk.mem_edges_toSubgraph pMid).mp heM.1
        simp only [Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hwC ((hmid_iff w).mp (Walk.fst_mem_support_of_mem_edges pMid hxy))
        · exact hwC ((hmid_iff w).mp (Walk.snd_mem_support_of_mem_edges pMid hxy))
      · simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heC
        induction e using Sym2.ind with | _ x y =>
        have hxy : s(x, y) ∈ c.edges := (Walk.mem_edges_toSubgraph c).mp heC.1
        simp only [Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hwC (Walk.fst_mem_support_of_mem_edges c hxy)
        · exact hwC (Walk.snd_mem_support_of_mem_edges c hxy)
    have hcard_le : (incEdges pMid.toSubgraph u ∪ incEdges c.toSubgraph u).card +
        ((G.incidenceFinset u).filter (fun e => ∃ w ∉ c.support, w ∈ e)).card ≤
        (G.incidenceFinset u).card := by
      rw [← Finset.card_union_of_disjoint hdisj_ext]
      exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hsubM hsubC)
        (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdisj_MC, G.card_incidenceFinset_eq_degree] at hcard_le
    have := hΔ u
    omega
  -- Part 2: Every external edge lies in `(ext at u₁) ∪ (ext at u₂)`, so total card ≤ 1 + 1 = 2!
  refine ⟨hpart1, ?_⟩
  let E₁ := (G.incidenceFinset u₁).filter (fun e => ∃ w ∉ c.support, w ∈ e)
  let E₂ := (G.incidenceFinset u₂).filter (fun e => ∃ w ∉ c.support, w ∈ e)
  have hsub_all : (Finset.univ : Finset (Sym2 V)).filter
      (fun e => e ∈ G.edgeSet ∧ (∃ v ∈ c.support, v ∈ e) ∧ (∃ w ∉ c.support, w ∈ e)) ⊆ E₁ ∪ E₂ := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨heG, ⟨v, hvC, hve⟩, ⟨w, hwC, hwe⟩⟩ := he
    induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeSet] at heG
    simp only [Sym2.mem_iff] at hve hwe
    have hv_eq : v = u₁ ∨ v = u₂ := by
      rcases hve with rfl | rfl <;> rcases hwe with rfl | rfl
      · exact absurd hvC hwC
      · exact hpart1 v hvC w hwC heG
      · exact hpart1 v hvC w hwC heG.symm
      · exact absurd hvC hwC
    rw [Finset.mem_union]
    rcases hv_eq with rfl | rfl
    · left
      simp only [E₁, Finset.mem_filter, SimpleGraph.mem_incidenceFinset]
      exact ⟨⟨heG, by simpa using hve⟩, ⟨w, hwC, by simpa using hwe⟩⟩
    · right
      simp only [E₂, Finset.mem_filter, SimpleGraph.mem_incidenceFinset]
      exact ⟨⟨heG, by simpa using hve⟩, ⟨w, hwC, by simpa using hwe⟩⟩
  have hle1 : E₁.card ≤ 1 := at_most_one_ext u₁ (Or.inl rfl)
  have hle2 : E₂.card ≤ 1 := at_most_one_ext u₂ (Or.inr rfl)
  calc
    ((Finset.univ : Finset (Sym2 V)).filter
      (fun e => e ∈ G.edgeSet ∧ (∃ v ∈ c.support, v ∈ e) ∧ (∃ w ∉ c.support, w ∈ e))).card
      ≤ (E₁ ∪ E₂).card := Finset.card_le_card hsub_all
    _ ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
    _ ≤ 2 := by omega

/-! ## 4. `C₅` Unvisited-Vertex Split (`S1c`) & `C₅ ⊆ V(P)` Containment (ALL `Δ`!) -/

/-- **`S1c` (`C5_unvisited_vertex_split`):**
Given a 5-cycle `c` (`u₁ - v₁ - x - y - v₂ - u₁`) and an edge-disjoint path
`P = pA(a ⇝ u₁) ++ pM(u₁ ⇝ y) ++ (y → v₁) ++ (v₁ → v₂) ++ pB(v₂ ⇝ b)` where `x ∉ P.walk.support`
and `pA \ {u₁}` is disjoint from `c`, replaces `{P, c}` by two edge-disjoint simple paths
`Q₁ : a ⇝ x` and `Q₂ : x ⇝ b` covering `P.edgeSet ∪ c.edgeSet` with `endCount +2` ONLY at `x`! -/
theorem C5_unvisited_vertex_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u₁ v₁ x y v₂ : V} (P : PathPiece G) (c : G.Walk v₀ v₀)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hc_edges : c.toSubgraph.edgeSet = {s(u₁, v₁), s(v₁, x), s(x, y), s(y, v₂), s(v₂, u₁)})
    (h_u₁v₁ : G.Adj u₁ v₁) (h_v₁x : G.Adj v₁ x) (h_xy : G.Adj x y)
    (h_yv₂ : G.Adj y v₂) (h_v₂u₁ : G.Adj v₂ u₁)
    (hnd5 : ([u₁, v₁, x, y, v₂] : List V).Nodup)
    (pA : G.Walk P.fst u₁) (pM : G.Walk u₁ y) (h_yv₁ : G.Adj y v₁) (h_v₁v₂ : G.Adj v₁ v₂)
    (pB : G.Walk v₂ P.snd)
    (hP_eq : P.walk = pA.append (pM.append (Walk.cons h_yv₁ (Walk.cons h_v₁v₂ pB))))
    (hA_disj : ∀ z ∈ pA.support, z ∈ ([u₁, v₁, x, y, v₂] : List V) → z = u₁)
    (hx_not_P : x ∉ P.walk.support) :
    ∃ (Q₁ Q₂ : PathPiece G),
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      ∀ z : V, endCount [Q₁, Q₂] z = endCount [P] z + (if z = x then 2 else 0) := by
  have hP_path : (pA.append (pM.append (Walk.cons h_yv₁ (Walk.cons h_v₁v₂ pB)))).IsPath :=
    hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hpMB_path : (pM.append (Walk.cons h_yv₁ (Walk.cons h_v₁v₂ pB))).IsPath :=
    hP_path.of_append_right
  have hpM_path : pM.IsPath := hpMB_path.of_append_left
  have hpB_path : pB.IsPath := hpMB_path.of_append_right.of_cons.of_cons
  -- Extract pairwise distinctness of `u₁, v₁, x, y, v₂`
  have hne5 : u₁ ≠ v₁ ∧ u₁ ≠ x ∧ u₁ ≠ y ∧ u₁ ≠ v₂ ∧
      v₁ ≠ x ∧ v₁ ≠ y ∧ v₁ ≠ v₂ ∧ x ≠ y ∧ x ≠ v₂ ∧ y ≠ v₂ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hnd5
    exact ⟨hnd5.1.1, hnd5.1.2.1, hnd5.1.2.2.1, hnd5.1.2.2.2.1,
      hnd5.2.1.1, hnd5.2.1.2.1, hnd5.2.1.2.2.1,
      hnd5.2.2.1.1, hnd5.2.2.1.2.1, hnd5.2.2.2.1.1⟩
  -- Support disjointness along `P`
  have hdisj_M_rest : pM.support.Disjoint (v₁ :: pB.support) := by
    have hnd := hpMB_path.support_nodup
    rw [Walk.support_append, Walk.support_cons, Walk.support_cons, List.tail_cons,
      List.nodup_append] at hnd
    exact fun z hzM hzR => hnd.2.2 z hzM z hzR rfl
  have hv₁_not_B : v₁ ∉ pB.support := by
    have hnd := hpMB_path.of_append_right.of_cons.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hx_not_M : x ∉ pM.support := fun hm => hx_not_P (by
    rw [hP_eq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]; exact Or.inr (Or.inl hm))
  have hx_not_B : x ∉ pB.support := fun hb => hx_not_P (by
    rw [hP_eq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
    exact Or.inr (Or.inr (by rw [Walk.support_cons, Walk.support_cons]; simp [hb])))
  -- Build `Q₁ := pA ++ (u₁ → v₂ → v₁ → y → x) : P.fst ⇝ x`
  let tail₁ : G.Walk u₁ x :=
    Walk.cons h_v₂u₁.symm (Walk.cons h_v₁v₂.symm (Walk.cons h_yv₁.symm (Walk.cons h_xy.symm Walk.nil)))
  have htail₁_path : tail₁.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [tail₁, Walk.support_cons, hne5.1, hne5.2.1, hne5.2.2.1, hne5.2.2.2.1,
      hne5.2.2.2.2.1, hne5.2.2.2.2.2.1, hne5.2.2.2.2.2.2.1.symm,
      hne5.2.2.2.2.2.2.2.1.symm, hne5.2.2.2.2.2.2.2.2.1.symm, hne5.2.2.2.2.2.2.2.2.2.symm]
  have hQ₁_disj : pA.support.Disjoint tail₁.support.tail := by
    intro z hzA hzT
    simp only [tail₁, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hzT
    rcases hzT with rfl | rfl | rfl | rfl
    · exact hne5.2.2.2.1.symm (hA_disj z hzA (by simp))
    · exact hne5.1.symm (hA_disj z hzA (by simp))
    · exact hne5.2.2.1.symm (hA_disj z hzA (by simp))
    · exact hne5.2.1.symm (hA_disj z hzA (by simp))
  have hQ₁_path : (pA.append tail₁).IsPath :=
    isPath_append_of_disjoint hpA_path htail₁_path hQ₁_disj
  have hne₁ : P.fst ≠ x := fun h => hx_not_P (h ▸ Walk.start_mem_support P.walk)
  let Q₁ : PathPiece G := ⟨P.fst, x, pA.append tail₁, hQ₁_path, hne₁⟩
  -- Build `Q₂ := (x → v₁ → u₁) ++ pM ++ (y → v₂) ++ pB : x ⇝ P.snd`
  have hM_v₂B_path : (pM.append (Walk.cons h_yv₂ pB)).IsPath := by
    have hv₂B_path : (Walk.cons h_yv₂ pB).IsPath :=
      (Walk.cons_isPath_iff h_yv₂ pB).mpr
        ⟨hpB_path, fun hyB => hdisj_M_rest (Walk.end_mem_support pM) (List.mem_cons_of_mem _ hyB)⟩
    refine isPath_append_of_disjoint hpM_path hv₂B_path ?_
    intro z hzM hzB
    rw [Walk.support_cons, List.tail_cons] at hzB
    exact hdisj_M_rest hzM (List.mem_cons_of_mem _ hzB)
  have hv₁_not_MB : v₁ ∉ (pM.append (Walk.cons h_yv₂ pB)).support := by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
    rintro (hv₁M | rfl | hv₁B)
    · exact hdisj_M_rest hv₁M List.mem_cons_self
    · exact hne5.2.2.2.2.2.1 rfl
    · exact hv₁_not_B hv₁B
  have hu₁M_path : (Walk.cons h_u₁v₁.symm (pM.append (Walk.cons h_yv₂ pB))).IsPath :=
    (Walk.cons_isPath_iff h_u₁v₁.symm _).mpr ⟨hM_v₂B_path, hv₁_not_MB⟩
  have hx_not_v₁MB : x ∉ (Walk.cons h_u₁v₁.symm (pM.append (Walk.cons h_yv₂ pB))).support := by
    rw [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
    rintro (rfl | hxM | rfl | hxB)
    · exact hne5.2.2.2.2.1 rfl
    · exact hx_not_M hxM
    · exact hne5.2.2.2.2.2.2.2.1 rfl
    · exact hx_not_B hxB
  have hQ₂_path : (Walk.cons h_v₁x.symm (Walk.cons h_u₁v₁.symm (pM.append (Walk.cons h_yv₂ pB)))).IsPath :=
    (Walk.cons_isPath_iff h_v₁x.symm _).mpr ⟨hu₁M_path, hx_not_v₁MB⟩
  have hne₂ : x ≠ P.snd := fun h => hx_not_P (h ▸ Walk.end_mem_support P.walk)
  let Q₂ : PathPiece G :=
    ⟨x, P.snd, Walk.cons h_v₁x.symm (Walk.cons h_u₁v₁.symm (pM.append (Walk.cons h_yv₂ pB))),
      hQ₂_path, hne₂⟩
  -- Edge decompositions
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ (pM.toSubgraph.edgeSet ∪
        insert s(y, v₁) (insert s(v₁, v₂) pB.toSubgraph.edgeSet)) := by
    rw [hP_eq, edgeSet_append_eq, edgeSet_append_eq, edgeSet_cons_eq, edgeSet_cons_eq]
  have hP_edges_nodup :
      (pA.edges ++ (pM.edges ++ (s(y, v₁) :: s(v₁, v₂) :: pB.edges))).Nodup := by
    have := hP_path.isTrail.edges_nodup
    rwa [Walk.edges_append, Walk.edges_append, Walk.edges_cons, Walk.edges_cons] at this
  have hQ₁_edge : Q₁.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ {s(v₂, u₁), s(v₁, v₂), s(y, v₁), s(x, y)} := by
    ext e
    simp only [Q₁, tail₁, edgeSet_append_eq, Set.mem_union, Walk.mem_edges_toSubgraph,
      Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hA | rfl | rfl | rfl | rfl)
      · exact Or.inl hA
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · rintro (hA | rfl | rfl | rfl | rfl)
      · exact Or.inl hA
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
  have hQ₂_edge : Q₂.walk.toSubgraph.edgeSet =
      {s(v₁, x), s(u₁, v₁), s(y, v₂)} ∪ pM.toSubgraph.edgeSet ∪ pB.toSubgraph.edgeSet := by
    ext e
    simp only [Q₂, edgeSet_cons_eq, edgeSet_append_eq, Set.mem_insert_iff, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | hM | rfl | hB)
      · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inr hM)
      · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr hB
    · rintro (((rfl | rfl | rfl) | hM) | hB)
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl hM))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hB)))
  -- Subsets of `P` and `c`
  have hsubA : pA.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; exact Set.subset_union_left
  have hsubM : pM.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e he; exact Or.inr (Or.inl he)
  have hsubB : pB.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e he; exact Or.inr (Or.inr (Or.inr (Or.inr he)))
  have hyv₁_inP : s(y, v₁) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hv₁v₂_inP : s(v₁, v₂) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_edges]; simp
  have hu₁v₁_inC : s(u₁, v₁) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hv₁x_inC : s(v₁, x) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hxy_inC : s(x, y) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hyv₂_inC : s(y, v₂) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  have hv₂u₁_inC : s(v₂, u₁) ∈ c.toSubgraph.edgeSet := by rw [hc_edges]; simp
  -- Disjointness between `pA`, `pM`, `s(y,v₁)`, `s(v₁,v₂)`, `pB` from `hP_edges_nodup`
  have hA_disj_rest := (List.nodup_append.mp hP_edges_nodup).2.2
  have hM_disj_rest := (List.nodup_append.mp (List.nodup_append.mp hP_edges_nodup).2.1).2.2
  have hrest_nd := (List.nodup_append.mp (List.nodup_append.mp hP_edges_nodup).2.1).2.1
  have hyv₁_not_B : s(y, v₁) ∉ pB.toSubgraph.edgeSet := by
    rw [List.nodup_cons, List.mem_cons, not_or] at hrest_nd
    intro h; exact hrest_nd.1.2 ((Walk.mem_edges_toSubgraph pB).mp h)
  have hv₁v₂_not_B : s(v₁, v₂) ∉ pB.toSubgraph.edgeSet := by
    rw [List.nodup_cons, List.nodup_cons] at hrest_nd
    intro h; exact hrest_nd.2.1 ((Walk.mem_edges_toSubgraph pB).mp h)
  -- Helper: distinct edges among `{u₁, v₁, x, y, v₂}` via `Fin 5` injective embedding
  let f5 : Fin 5 → V := fun
    | 0 => u₁
    | 1 => v₁
    | 2 => x
    | 3 => y
    | 4 => v₂
  have hf5 : Function.Injective f5 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f5] at hij <;>
      first
      | rfl
      | exact absurd hij hne5.1 | exact absurd hij.symm hne5.1
      | exact absurd hij hne5.2.1 | exact absurd hij.symm hne5.2.1
      | exact absurd hij hne5.2.2.1 | exact absurd hij.symm hne5.2.2.1
      | exact absurd hij hne5.2.2.2.1 | exact absurd hij.symm hne5.2.2.2.1
      | exact absurd hij hne5.2.2.2.2.1 | exact absurd hij.symm hne5.2.2.2.2.1
      | exact absurd hij hne5.2.2.2.2.2.1 | exact absurd hij.symm hne5.2.2.2.2.2.1
      | exact absurd hij hne5.2.2.2.2.2.2.1 | exact absurd hij.symm hne5.2.2.2.2.2.2.1
      | exact absurd hij hne5.2.2.2.2.2.2.2.1 | exact absurd hij.symm hne5.2.2.2.2.2.2.2.1
      | exact absurd hij hne5.2.2.2.2.2.2.2.2.1 | exact absurd hij.symm hne5.2.2.2.2.2.2.2.2.1
      | exact absurd hij hne5.2.2.2.2.2.2.2.2.2 | exact absurd hij.symm hne5.2.2.2.2.2.2.2.2.2
  have hsym5_ne : ∀ {i j k l : Fin 5}, s(i, j) ≠ s(k, l) → s(f5 i, f5 j) ≠ s(f5 k, f5 l) := by
    intro i j k l hne heq
    exact hne (Sym2.map.injective hf5 (by simpa only [Sym2.map_mk] using heq))
  refine ⟨Q₁, Q₂, ?_, ?_, ?_⟩
  · -- Disjointness of `Q₁` and `Q₂`
    rw [hQ₁_edge, hQ₂_edge, Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with hA | rfl | rfl | rfl | rfl
    · rcases he2 with ((rfl | rfl | rfl) | hM) | hB
      · exact Set.disjoint_left.mp hdisj (hsubA hA) hv₁x_inC
      · exact Set.disjoint_left.mp hdisj (hsubA hA) hu₁v₁_inC
      · exact Set.disjoint_left.mp hdisj (hsubA hA) hyv₂_inC
      · exact hA_disj_rest e ((Walk.mem_edges_toSubgraph pA).mp hA) e
          (List.mem_append_left _ ((Walk.mem_edges_toSubgraph pM).mp hM)) rfl
      · exact hA_disj_rest e ((Walk.mem_edges_toSubgraph pA).mp hA) e
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            ((Walk.mem_edges_toSubgraph pB).mp hB)))) rfl
    · rcases he2 with ((h | h | h) | hM) | hB
      · exact hsym5_ne (i := 4) (j := 0) (k := 1) (l := 2) (by decide) h
      · exact hsym5_ne (i := 4) (j := 0) (k := 0) (l := 1) (by decide) h
      · exact hsym5_ne (i := 4) (j := 0) (k := 3) (l := 4) (by decide) h
      · exact Set.disjoint_left.mp hdisj (hsubM hM) hv₂u₁_inC
      · exact Set.disjoint_left.mp hdisj (hsubB hB) hv₂u₁_inC
    · rcases he2 with ((h | h | h) | hM) | hB
      · exact Set.disjoint_left.mp hdisj hv₁v₂_inP (h ▸ hv₁x_inC)
      · exact Set.disjoint_left.mp hdisj hv₁v₂_inP (h ▸ hu₁v₁_inC)
      · exact Set.disjoint_left.mp hdisj hv₁v₂_inP (h ▸ hyv₂_inC)
      · exact hM_disj_rest s(v₁, v₂) ((Walk.mem_edges_toSubgraph pM).mp hM) s(v₁, v₂)
          (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      · exact hv₁v₂_not_B hB
    · rcases he2 with ((h | h | h) | hM) | hB
      · exact Set.disjoint_left.mp hdisj hyv₁_inP (h ▸ hv₁x_inC)
      · exact Set.disjoint_left.mp hdisj hyv₁_inP (h ▸ hu₁v₁_inC)
      · exact Set.disjoint_left.mp hdisj hyv₁_inP (h ▸ hyv₂_inC)
      · exact hM_disj_rest s(y, v₁) ((Walk.mem_edges_toSubgraph pM).mp hM) s(y, v₁)
          List.mem_cons_self rfl
      · exact hyv₁_not_B hB
    · rcases he2 with ((h | h | h) | hM) | hB
      · exact hsym5_ne (i := 2) (j := 3) (k := 1) (l := 2) (by decide) h
      · exact hsym5_ne (i := 2) (j := 3) (k := 0) (l := 1) (by decide) h
      · exact hsym5_ne (i := 2) (j := 3) (k := 3) (l := 4) (by decide) h
      · exact Set.disjoint_left.mp hdisj (hsubM hM) hxy_inC
      · exact Set.disjoint_left.mp hdisj (hsubB hB) hxy_inC
  · -- Union equals `P.edgeSet ∪ c.edgeSet`
    rw [hQ₁_edge, hQ₂_edge, hP_edges, hc_edges]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((hA | rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl) | hM) | hB)
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inl hM))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hB))))
    · rintro ((hA | hM | rfl | rfl | hB) | (rfl | rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inl (Or.inr hM))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr hB)
      · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inr (Or.inl rfl))
  · -- Exact `endCount`: `+2` at `x`!
    intro z
    simp only [endCount_cons, endCount_nil, add_zero, Q₁, Q₂]
    by_cases h1 : z = P.fst
    · subst h1; simp [P.ne_ends, hne₁]
    · by_cases h2 : z = P.snd
      · subst h2; simp [P.ne_ends.symm, hne₂.symm]
      · by_cases h3 : z = x
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

/-- **Universal `C₅ ⊆ V(P)` Containment Theorem (ALL `Δ`!):**
If a simple path `P` touches an edge-disjoint 5-cycle `c` (`c.length = 5`) and
`NotTwoPathSplittable P c`, then **EVERY vertex of `c` lies on `P`** (`∀ z ∈ c.support, z ∈ P.walk.support`)! -/
theorem C5_subset_P_of_notTwoPathSplittable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (P : PathPiece G) (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hlen : c.length = 5)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hns : NotTwoPathSplittable P c)
    (htouch : ¬P.walk.support.Disjoint c.support) :
    ∀ z ∈ c.support, z ∈ P.walk.support := by
  -- Extract first hit `u₁` of `P` on `c`
  have hex : ∃ z, z ∈ P.walk.support ∧ z ∈ c.support := by
    by_contra hnone; push Not at hnone; exact htouch hnone
  obtain ⟨u₁, hu₁P, hu₁C, hfirst⟩ := exists_first_hit P.walk (fun z => z ∈ c.support) hex
  -- Rotate `c` to `u₁` and unpack all 5 vertices `u₁ → v₁ → x → y → v₂ → u₁`
  let c₁ : G.Walk u₁ u₁ := c.rotate u₁ hu₁C
  have hc₁ : c₁.IsCycle := hc.rotate hu₁C
  have hc₁_len : c₁.length = 5 := by simpa [c₁, Walk.length_rotate] using hlen
  have hc₁_supp : ∀ z : V, z ∈ c₁.support ↔ z ∈ c.support :=
    fun z => Walk.mem_support_rotate_iff c u₁ hu₁C
  have hc₁_edge : ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ c.edges := fun e => by
    rw [← Walk.mem_edges_toSubgraph, Walk.toSubgraph_rotate c hu₁C, Walk.mem_edges_toSubgraph]
  -- Helper handling the oriented case where the 3rd vertex `x ∉ P.walk.support`
  have kill_unvisited_3rd : ∀ {v₁ x y v₂ : V}
      (h_u₁v₁ : G.Adj u₁ v₁) (h_v₁x : G.Adj v₁ x) (h_xy : G.Adj x y)
      (h_yv₂ : G.Adj y v₂) (h_v₂u₁ : G.Adj v₂ u₁),
      ([u₁, v₁, x, y, v₂] : List V).Nodup →
      (∀ z : V, z ∈ c.support ↔ z ∈ ([u₁, v₁, x, y, v₂] : List V)) →
      c.toSubgraph.edgeSet = {s(u₁, v₁), s(v₁, x), s(x, y), s(y, v₂), s(v₂, u₁)} →
      x ∉ P.walk.support → False := by
    intro v₁ x y v₂ h_u₁v₁ h_v₁x h_xy h_yv₂ h_v₂u₁ hnd5 hsupp5 hedge5 hx_not_P
    have he_u₁v₁ : s(u₁, v₁) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    have he_v₁x : s(v₁, x) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    have he_yv₂ : s(y, v₂) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    have he_v₂u₁ : s(v₂, u₁) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
    -- Apply First-Hit Blocking to BOTH `v₁` and `v₂`!
    obtain ⟨w₁, hw₁C, hw₁_ne, hw₁_not_e, hidx₁⟩ :=
      first_hit_neighbor_pred_in_cycle P c hc hdisj hns hu₁P hfirst he_u₁v₁
    obtain ⟨w₂, hw₂C, hw₂_ne, hw₂_not_e, hidx₂⟩ :=
      first_hit_neighbor_pred_in_cycle P c hc hdisj hns hu₁P hfirst (Sym2.eq_swap ▸ he_v₂u₁)
    -- `w₁ ∈ {y, v₂}` and `w₂ ∈ {x, v₁}`
    have hw₂_eq : w₂ = v₁ := by
      have hm := (hsupp5 w₂).mp hw₂C
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Sym2.eq_swap ▸ he_v₂u₁) hw₂_not_e
      · rfl
      · exfalso
        -- `w₂` is in `(P.walk.dropUntil u₁ hu₁P).support` (since `idxOf w₂ < idxOf v₂`), contradicting `x ∉ P`!
        have hv₂_in : v₂ ∈ (P.walk.dropUntil u₁ hu₁P).support := by
          by_contra hv₂_not
          obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
            cycle_path_first_hit_split P c hc hdisj hu₁P hfirst (Sym2.eq_swap ▸ he_v₂u₁) hv₂_not
          exact hns ⟨P₁, P₂, h12, hcov⟩
        have hlt_len : (P.walk.dropUntil u₁ hu₁P).support.idxOf w₂ <
            (P.walk.dropUntil u₁ hu₁P).support.length :=
          lt_trans hidx₂ (List.idxOf_lt_length_of_mem hv₂_in)
        have hw₂_in_drop : w₂ ∈ (P.walk.dropUntil u₁ hu₁P).support :=
          List.idxOf_lt_length_iff.mp hlt_len
        exact hx_not_P (Walk.support_dropUntil_subset_support P.walk hu₁P hw₂_in_drop)
      · exact absurd he_yv₂ hw₂_not_e
      · exact absurd rfl hw₂_ne
    rw [hw₂_eq] at hidx₂
    have hw₁_eq : w₁ = y := by
      have hm := (hsupp5 w₁).mp hw₁C
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact absurd he_u₁v₁ hw₁_not_e
      · exact absurd rfl hw₁_ne
      · exact absurd (Sym2.eq_swap ▸ he_v₁x) hw₁_not_e
      · rfl
      · omega
    rw [hw₁_eq] at hidx₁
    -- Now `idxOf y < idxOf v₁ < idxOf v₂` on `q = P.walk.dropUntil u₁ hu₁P`,
    -- AND we know `v₁` is immediately preceded by `y` (`s(y, v₁)`) and `v₂` is immediately preceded by `v₁` (`s(v₁, v₂)`)!
    have hv₁_in : v₁ ∈ (P.walk.dropUntil u₁ hu₁P).support := by
      by_contra hv₁_not
      obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
        cycle_path_first_hit_split P c hc hdisj hu₁P hfirst he_u₁v₁ hv₁_not
      exact hns ⟨P₁, P₂, h12, hcov⟩
    have hv₂_in : v₂ ∈ (P.walk.dropUntil u₁ hu₁P).support := by
      by_contra hv₂_not
      obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
        cycle_path_first_hit_split P c hc hdisj hu₁P hfirst (Sym2.eq_swap ▸ he_v₂u₁) hv₂_not
      exact hns ⟨P₁, P₂, h12, hcov⟩
    obtain ⟨w₁', pM, h_w₁v₁, pR₁, hq_eq₁⟩ :=
      split_walk_before_vertex (P.walk.dropUntil u₁ hu₁P) hv₁_in h_u₁v₁.ne.symm
    -- Show `w₁' = y` (by `S4_master` + `idxOf < idxOf v₁`!)
    have hP_eq₁ : P.walk = (P.walk.takeUntil u₁ hu₁P).append (pM.append (Walk.cons h_w₁v₁ pR₁)) := by
      rw [← hq_eq₁, Walk.take_spec]
    have hw₁'_in_c : w₁' ∈ c.support := by
      by_contra hw_not
      obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
        cycle_path_first_hit_posa P c hc (P.walk.takeUntil u₁ hu₁P) pM h_w₁v₁ pR₁ hP_eq₁
          hdisj hfirst he_u₁v₁ hw_not
      exact hns ⟨P₁, P₂, h12, hcov⟩
    have hw₁'_not_c : s(w₁', v₁) ∉ c.edges := by
      intro hmem
      have hinP : s(w₁', v₁) ∈ P.walk.toSubgraph.edgeSet := by
        rw [Walk.mem_edges_toSubgraph, hP_eq₁, Walk.edges_append, Walk.edges_append, Walk.edges_cons]
        simp
      exact Set.disjoint_left.mp hdisj hinP ((Walk.mem_edges_toSubgraph c).mpr hmem)
    have hq_path : (pM.append (Walk.cons h_w₁v₁ pR₁)).IsPath :=
      (hP_eq₁ ▸ P.isPath).of_append_right
    have hidx₁' : (P.walk.dropUntil u₁ hu₁P).support.idxOf w₁' <
        (P.walk.dropUntil u₁ hu₁P).support.idxOf v₁ := by
      rw [hq_eq₁]
      have hsupp : (pM.append (Walk.cons h_w₁v₁ pR₁)).support = pM.support ++ pR₁.support := by
        rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      have hnd := hq_path.support_nodup
      rw [hsupp, List.nodup_append] at hnd
      have hv₁_not_M : v₁ ∉ pM.support := fun hm =>
        hnd.2.2 v₁ hm v₁ (Walk.start_mem_support pR₁) rfl
      rw [hsupp, List.idxOf_append_of_mem (Walk.end_mem_support pM),
        List.idxOf_append_of_notMem hv₁_not_M]
      have := List.idxOf_lt_length_of_mem (Walk.end_mem_support pM)
      omega
    have hw₁'_eq_y : w₁' = y := by
      have hm := (hsupp5 w₁').mp hw₁'_in_c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact absurd he_u₁v₁ hw₁'_not_c
      · exact absurd rfl h_w₁v₁.ne
      · exact absurd (Sym2.eq_swap ▸ he_v₁x) hw₁'_not_c
      · rfl
      · omega
    subst hw₁'_eq_y
    -- Now split `pR₁ : v₁ ⇝ P.snd` at `v₂`! Since `idxOf v₁ < idxOf v₂`, `v₂` lies in `pR₁.support`!
    have hv₂_in_pR₁ : v₂ ∈ pR₁.support := by
      have hsupp : (P.walk.dropUntil u₁ hu₁P).support = pM.support ++ pR₁.support := by
        rw [hq_eq₁, Walk.support_append, Walk.support_cons, List.tail_cons]
      have hv₂_not_M : v₂ ∉ pM.support := by
        intro hv₂M
        have hnd := hq_path.support_nodup
        rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
        have hv₁_not_M : v₁ ∉ pM.support := fun hm =>
          hnd.2.2 v₁ hm v₁ (Walk.start_mem_support pR₁) rfl
        have hlt2 : (P.walk.dropUntil u₁ hu₁P).support.idxOf v₂ < pM.support.length := by
          rw [hsupp, List.idxOf_append_of_mem hv₂M]
          exact List.idxOf_lt_length_of_mem hv₂M
        have hge1 : pM.support.length ≤ (P.walk.dropUntil u₁ hu₁P).support.idxOf v₁ := by
          rw [hsupp, List.idxOf_append_of_notMem hv₁_not_M]; omega
        omega
      rw [hsupp, List.mem_append] at hv₂_in
      exact hv₂_in.resolve_left hv₂_not_M
    have hv₂_ne_v₁ : v₂ ≠ v₁ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
      exact Ne.symm hnd5.2.1.2.2
    obtain ⟨w₂', pN, h_w₂v₂, pB, hpR₁_eq⟩ := split_walk_before_vertex pR₁ hv₂_in_pR₁ hv₂_ne_v₁
    -- Show `w₂' = v₁` (so `pN = Walk.nil`!)
    have hP_eq₂ : P.walk = (P.walk.takeUntil u₁ hu₁P).append
        ((pM.append (Walk.cons h_w₁v₁ pN)).append (Walk.cons h_w₂v₂ pB)) :=
      hP_eq₁.trans (by rw [hpR₁_eq, ← Walk.cons_append, ← Walk.append_assoc])
    have hw₂'_in_c : w₂' ∈ c.support := by
      by_contra hw_not
      obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
        cycle_path_first_hit_posa P c hc (P.walk.takeUntil u₁ hu₁P)
          (pM.append (Walk.cons h_w₁v₁ pN)) h_w₂v₂ pB hP_eq₂
          hdisj hfirst (Sym2.eq_swap ▸ he_v₂u₁) hw_not
      exact hns ⟨P₁, P₂, h12, hcov⟩
    have hw₂'_not_c : s(w₂', v₂) ∉ c.edges := by
      intro hmem
      have hinP : s(w₂', v₂) ∈ P.walk.toSubgraph.edgeSet := by
        rw [Walk.mem_edges_toSubgraph, hP_eq₂, Walk.edges_append, Walk.edges_append, Walk.edges_cons]
        simp
      exact Set.disjoint_left.mp hdisj hinP ((Walk.mem_edges_toSubgraph c).mpr hmem)
    have hw₂'_in_P : w₂' ∈ P.walk.support := by
      rw [hP_eq₂, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      exact Or.inr (Or.inl (Walk.end_mem_support _))
    have hw₂'_eq_v₁ : w₂' = v₁ := by
      have hm := (hsupp5 w₂').mp hw₂'_in_c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Sym2.eq_swap ▸ he_v₂u₁) hw₂'_not_c
      · rfl
      · exact absurd hw₂'_in_P hx_not_P
      · exact absurd he_yv₂ hw₂'_not_c
      · exact absurd rfl h_w₂v₂.ne
    subst hw₂'_eq_v₁
    -- Since `pN : v₁ ⇝ v₁` is a subpath of simple path `P`, `pN = Walk.nil`!
    have hpN_path : pN.IsPath := by
      have h := hq_path
      rw [hpR₁_eq] at h
      exact h.of_append_right.of_cons.of_append_left
    have hpN_nil : pN = Walk.nil := by
      cases pN with
      | nil => rfl
      | cons h' r' =>
        exfalso
        have hnd := hpN_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (Walk.end_mem_support r')
    rw [hpN_nil, Walk.nil_append] at hpR₁_eq
    rw [hpR₁_eq] at hP_eq₁
    -- Now `P.walk = (takeUntil u₁) ++ pM ++ (y → v₁) ++ (v₁ → v₂) ++ pB`! Fire `C5_unvisited_vertex_split`!
    obtain ⟨Q₁, Q₂, h12, hcov, _⟩ :=
      C5_unvisited_vertex_split P c hdisj hedge5 h_u₁v₁ h_v₁x h_xy h_yv₂ h_v₂u₁ hnd5
        (P.walk.takeUntil u₁ hu₁P) pM h_w₁v₁ h_w₂v₂ pB hP_eq₁
        (fun z hzA hz5 => hfirst z hzA ((hsupp5 z).mpr hz5)) hx_not_P
    exact hns ⟨Q₁, Q₂, h12, hcov⟩
  -- Unpack `c₁` into its 5 edges and check all 5 vertices!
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
              -- `c₁ = u₁ → v₁ → x → y → v₂ → u₁` (`v₅ = u₁`)!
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
              have hv₁_in : v₁ ∈ P.walk.support := by
                have he : s(u₁, v₁) ∈ c.edges := by rw [← Walk.mem_edges_toSubgraph, hedge5]; simp
                by_contra hnot
                have hnot' : v₁ ∉ (P.walk.dropUntil u₁ hu₁P).support :=
                  fun hm => hnot (Walk.support_dropUntil_subset_support P.walk hu₁P hm)
                obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
                  cycle_path_first_hit_split P c hc hdisj hu₁P hfirst he hnot'
                exact hns ⟨P₁, P₂, h12, hcov⟩
              have hv₂_in : v₂ ∈ P.walk.support := by
                have he : s(u₁, v₂) ∈ c.edges := by
                  rw [← Walk.mem_edges_toSubgraph, hedge5]; simp [Sym2.eq_swap]
                by_contra hnot
                have hnot' : v₂ ∉ (P.walk.dropUntil u₁ hu₁P).support :=
                  fun hm => hnot (Walk.support_dropUntil_subset_support P.walk hu₁P hm)
                obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
                  cycle_path_first_hit_split P c hc hdisj hu₁P hfirst he hnot'
                exact hns ⟨P₁, P₂, h12, hcov⟩
              intro z hzC
              have hm := (hsupp5 z).mp hzC
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hz | hz | hz | hz | hz
              · rw [hz]; exact hu₁P
              · rw [hz]; exact hv₁_in
              · rw [hz]
                by_contra hx_not
                exact kill_unvisited_3rd h₁ h₂ h₃ h₄ h₅ hnd5 hsupp5 hedge5 hx_not
              · rw [hz]
                by_contra hy_not
                -- Symmetric orientation `u₁ → v₂ → y → x → v₁ → u₁`!
                have hnd5' : ([u₁, v₂, y, x, v₁] : List V).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    not_false_eq_true, List.nodup_nil, and_true] at hnd5 ⊢
                  exact ⟨⟨hnd5.1.2.2.2, hnd5.1.2.2.1, hnd5.1.2.1, hnd5.1.1⟩,
                    ⟨Ne.symm hnd5.2.2.2, Ne.symm hnd5.2.2.1.2, Ne.symm hnd5.2.1.2.2⟩,
                    ⟨Ne.symm hnd5.2.2.1.1, Ne.symm hnd5.2.1.2.1⟩,
                    Ne.symm hnd5.2.1.1⟩
                have hsupp5' : ∀ w : V, w ∈ c.support ↔ w ∈ ([u₁, v₂, y, x, v₁] : List V) := by
                  intro w; rw [hsupp5 w]; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
                have hedge5' : c.toSubgraph.edgeSet =
                    {s(u₁, v₂), s(v₂, y), s(y, x), s(x, v₁), s(v₁, u₁)} := by
                  rw [hedge5]; ext e
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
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
                exact kill_unvisited_3rd h₅.symm h₄.symm h₃.symm h₂.symm h₁.symm hnd5' hsupp5' hedge5' hy_not
              · rw [hz]; exact hv₂_in

/-- **`IsMinCycleDecomp` Bridge (`minimal_C5_subset_P`):**
In ANY minimal-cycle decomposition (for ALL `Δ`!), if a path `P` touches a 5-cycle `C`, then
**`V(C) ⊆ V(P)`**! -/
theorem minimal_C5_subset_P {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hlen : C.walk.length = 5) (htouch : ¬P.walk.support.Disjoint C.walk.support) :
    ∀ z ∈ C.walk.support, z ∈ P.walk.support := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  exact C5_subset_P_of_notTwoPathSplittable P C.walk C.isCycle hlen hdisj
    (minimal_notTwoPathSplittable hmin hij hi hj) htouch

end Erdos583.C3Delta4Close
