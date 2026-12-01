import C5PyberClean

/-!
# Erdős Problem 583 — Two-Cycle Triangle Support, `g = 3` (`P_3` & `K_2 + K_1`), Path Telescope & `shift_even_endpoint` (`C5TelescopeCycles`)

Clean, zero-sorry, zero-warning module on top of `C5PyberClean` (`C5CleanPair` + `C1LocalPivot` +
`C3Deg2Inline`), strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **`two_cycle_triangle_support`**: Any two edge-disjoint simple cycles `c₁, c₂` sharing a vertex
   `b`, with `c` adjacent to `b` on `c₂` and `a ∈ c₁.support \ {b, c}`, decompose into **3**
   edge-disjoint paths with `endCount = 2` at `{a, b, c}` and `0` elsewhere!
2. **`hasCleanPair_of_two_ham_cycles`**: Every 4-regular graph on `n ≥ 6` decomposing into 2
   edge-disjoint Hamiltonian cycles (including `K_{2,2,2}`!) satisfies `HasCleanPair` (hence
   `PTreeStrong` & `PTree`!).
3. **`absorb_path_len2`**: Length-2 chordless path-absorption telescope (`u - x - v`, `¬Adj u v`):
   `endCount u: -1`, `endCount v: +1`, ALL other vertices (including `x`) unchanged, `L'.length = L.length`!
4. **`hasCleanPair_of_g3_P3`**: 100% unconditional `HasCleanPair` for ANY graph (arbitrary `Δ`)
   with `g = 3` even vertices inducing `P_3` (`ac, cb ∈ E, ab ∉ E`).
5. **`hasCleanPair_of_g3_K2_K1`**: 100% unconditional `HasCleanPair` for ANY graph (arbitrary `Δ`)
   with `g = 3` even vertices inducing `K_2 + K_1` (`ab ∈ E`, `c` isolated in `G[E]` with `deg c > 0`).
6. **`shift_even_endpoint`**: Clean 2-path rerouting primitive transferring `endCount v: -2`,
   `endCount w: +2` leaving all other endpoints unchanged.
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C3Deg2Inline

namespace Erdos583.C5TelescopeCycles

/- ### 1. Two-Cycle Triangle-Support Theorem & 2-Hamiltonian-Cycle 4-Regular `HasCleanPair` -/

/-- **Two-Cycle Triangle-Support Lemma:**
Let `c₁ : B.Walk b b` be a simple cycle and `c₂ = Walk.cons hbc p₂` be an edge-disjoint simple
cycle based at `b` starting with edge `b - c`. For ANY `a ∈ c₁.support` with `a ≠ b` and `a ≠ c`,
`c₁ ∪ c₂` decomposes into **3** edge-disjoint simple paths with `endCount = 2` on `{a, b, c}` and
`0` on every other vertex! -/
theorem two_cycle_triangle_support {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    {b c a : W} (hbc : B.Adj b c)
    (c₁ : B.Walk b b) (hc₁ : c₁.IsCycle)
    (p₂ : B.Walk c b) (hc₂ : (Walk.cons hbc p₂).IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet (Walk.cons hbc p₂).toSubgraph.edgeSet)
    (ha : a ∈ c₁.support) (hab : a ≠ b) (hac : a ≠ c) :
    ∃ L : List (PathPiece B),
      L.length = 3 ∧
      PairwiseEdgeDisj L ∧
      edgeUnion L = c₁.toSubgraph.edgeSet ∪ (Walk.cons hbc p₂).toSubgraph.edgeSet ∧
      ∀ v : W, endCount L v = if v = a ∨ v = b ∨ v = c then 2 else 0 := by
  have hcb : c ≠ b := hbc.ne.symm
  have hiff2 := (Walk.cons_isCycle_iff p₂ hbc).mp hc₂
  have hp₂ : p₂.IsPath := hiff2.1
  have hbc_not_p₂ : s(b, c) ∉ p₂.edges := hiff2.2
  have hp₂_edges : (Walk.cons hbc p₂).toSubgraph.edgeSet =
      insert s(b, c) p₂.toSubgraph.edgeSet := by
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
  have hbc_not_c₁ : s(b, c) ∉ c₁.toSubgraph.edgeSet := fun hm =>
    Set.disjoint_left.mp hdisj hm (by rw [hp₂_edges]; exact Set.mem_insert _ _)
  have hdisj_c₁_p₂ : Disjoint c₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet :=
    hdisj.mono_right (by rw [hp₂_edges]; exact Set.subset_insert _ _)
  -- Split `c₁` at `b` and `a` into internally disjoint `P₁ : b ⇝ a` and `P₂ : a ⇝ b`
  obtain ⟨P₁, P₂, hP1f, hP1s, hP2f, hP2s, hP12_disj, hP12_union, hP12_supp⟩ :=
    split_cycle_at_two c₁ hc₁ ha hab
  have hc_not_both : ¬(c ∈ P₁.walk.support ∧ c ∈ P₂.walk.support) := (hP12_supp c hcb hac.symm).2
  -- Build the 3rd piece `P₃` from `p₂ : c ⇝ b`
  let P₃ : PathPiece B := ⟨c, b, p₂, hp₂, hcb⟩
  have hP3_disj_P1 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet :=
    hdisj_c₁_p₂.mono_left (by rw [← hP12_union]; exact Set.subset_union_left)
  have hP3_disj_P2 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet :=
    hdisj_c₁_p₂.mono_left (by rw [← hP12_union]; exact Set.subset_union_right)
  have hbc_not_P1 : s(b, c) ∉ P₁.walk.toSubgraph.edgeSet := fun hm =>
    hbc_not_c₁ (by rw [← hP12_union]; exact Or.inl hm)
  have hbc_not_P2 : s(b, c) ∉ P₂.walk.toSubgraph.edgeSet := fun hm =>
    hbc_not_c₁ (by rw [← hP12_union]; exact Or.inr hm)
  have hbc_not_P3 : s(b, c) ∉ P₃.walk.toSubgraph.edgeSet := by
    simpa [P₃, Walk.mem_edges_toSubgraph] using hbc_not_p₂
  by_cases hc1 : c ∉ P₁.walk.support
  · -- Extend `P₁ : b ⇝ a` by `c - b` to `Q₁ : c ⇝ a`!
    have hcb' : B.Adj c P₁.fst := hP1f.symm ▸ hbc.symm
    have hQ1_path : (Walk.cons hcb' P₁.walk).IsPath := Walk.IsPath.cons P₁.isPath hc1
    have hca : c ≠ P₁.snd := hP1s.symm ▸ hac.symm
    let Q₁ : PathPiece B := ⟨c, P₁.snd, Walk.cons hcb' P₁.walk, hQ1_path, hca⟩
    have hQ1_edges : Q₁.walk.toSubgraph.edgeSet = insert s(b, c) P₁.walk.toSubgraph.edgeSet := by
      ext e
      simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff,
        hP1f, Sym2.eq_swap]
    refine ⟨[Q₁, P₂, P₃], rfl, ?_, ?_, ?_⟩
    · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        false_implies, implies_true, forall_eq_or_imp, List.Pairwise.nil, and_true]
      refine ⟨⟨?_, ?_⟩, hP3_disj_P2⟩
      · rw [hQ1_edges, Set.disjoint_insert_left]; exact ⟨hbc_not_P2, hP12_disj⟩
      · rw [hQ1_edges, Set.disjoint_insert_left]; exact ⟨hbc_not_P3, hP3_disj_P1⟩
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty,
        hQ1_edges, hp₂_edges, ← hP12_union]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
    · intro v
      rw [endCount_cons, endCount_cons, endCount_cons, endCount_nil]
      simp only [Q₁, P₃, hP1s, hP2f, hP2s]
      by_cases hva : v = a
      · subst hva; simp [hab, hac]
      · by_cases hvb : v = b
        · subst hvb; simp [hva, hcb.symm]
        · by_cases hvc : v = c
          · subst hvc; simp [hva, hvb]
          · simp [hva, hvb, hvc]
  · -- `c ∉ P₂.walk.support`: extend `P₂.walk.reverse : b ⇝ a` by `c - b` to `Q₂ : c ⇝ a`!
    push Not at hc1
    have hc2 : c ∉ P₂.walk.support := fun hm => hc_not_both ⟨hc1, hm⟩
    have hcb' : B.Adj c P₂.snd := hP2s.symm ▸ hbc.symm
    have hc2_rev : c ∉ P₂.walk.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
    have hQ2_path : (Walk.cons hcb' P₂.walk.reverse).IsPath :=
      Walk.IsPath.cons P₂.isPath.reverse hc2_rev
    have hca : c ≠ P₂.fst := hP2f.symm ▸ hac.symm
    let Q₂ : PathPiece B := ⟨c, P₂.fst, Walk.cons hcb' P₂.walk.reverse, hQ2_path, hca⟩
    have hQ2_edges : Q₂.walk.toSubgraph.edgeSet = insert s(b, c) P₂.walk.toSubgraph.edgeSet := by
      ext e
      simp only [Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Walk.edges_reverse,
        List.mem_reverse, Set.mem_insert_iff, hP2s, Sym2.eq_swap]
    refine ⟨[P₁, Q₂, P₃], rfl, ?_, ?_, ?_⟩
    · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        false_implies, implies_true, forall_eq_or_imp, List.Pairwise.nil, and_true]
      refine ⟨⟨?_, hP3_disj_P1⟩, ?_⟩
      · rw [hQ2_edges, Set.disjoint_insert_right]; exact ⟨hbc_not_P1, hP12_disj⟩
      · rw [hQ2_edges, Set.disjoint_insert_left]; exact ⟨hbc_not_P3, hP3_disj_P2⟩
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty,
        hQ2_edges, hp₂_edges, ← hP12_union]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
    · intro v
      rw [endCount_cons, endCount_cons, endCount_cons, endCount_nil]
      simp only [Q₂, P₃, hP1f, hP1s, hP2f]
      by_cases hva : v = a
      · subst hva; simp [hab, hac]
      · by_cases hvb : v = b
        · subst hvb; simp [hva, hcb.symm]
        · by_cases hvc : v = c
          · subst hvc; simp [hva, hvb]
          · simp [hva, hvb, hvc]

/-- Rotate a simple cycle `c : B.Walk v₀ v₀` to start at any vertex `u ∈ c.support`. -/
private lemma cycle_rotate_at {W : Type*} [DecidableEq W] {B : SimpleGraph W} {v₀ : W}
    (c : B.Walk v₀ v₀) (hc : c.IsCycle) {u : W} (hu : u ∈ c.support) :
    ∃ (c' : B.Walk u u),
      c'.IsCycle ∧
      c'.toSubgraph.edgeSet = c.toSubgraph.edgeSet ∧
      ∀ w : W, w ∈ c'.support ↔ w ∈ c.support := by
  let c' := c.rotate u hu
  refine ⟨c', hc.rotate hu, ?_, fun w => Walk.mem_support_rotate_iff c u hu⟩
  rw [Walk.toSubgraph_rotate c hu]

private lemma walk_mem_edges_getVert {W : Type*} {B : SimpleGraph W} :
    ∀ {x y : W} (p : B.Walk x y) {e : Sym2 W}, e ∈ p.edges →
      ∃ k : ℕ, k < p.length ∧ e = s(p.getVert k, p.getVert (k + 1))
  | _, _, .nil, _, he => by simp at he
  | _, _, .cons _ q, _, he => by
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, heq⟩ := walk_mem_edges_getVert q hq
      exact ⟨k + 1, by simp; omega, heq⟩

/-- **Every 2-Hamiltonian-Cycle 4-Regular Graph (`n ≥ 6`) Satisfies `HasCleanPair`!**
In particular, this kills the octahedron `K_{2,2,2}` (`n = 6`, 4-regular) and EVERY 4-regular graph
decomposing into two edge-disjoint Hamiltonian cycles (`n ≥ 6`)! -/
theorem hasCleanPair_of_two_ham_cycles {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {v₁ v₂ : W} (c₁ : B.Walk v₁ v₁) (c₂ : B.Walk v₂ v₂)
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hcov : c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet = B.edgeSet)
    (hham₁ : ∀ w : W, w ∈ c₁.support) (hham₂ : ∀ w : W, w ∈ c₂.support)
    (hn : 6 ≤ Fintype.card W) : HasCleanPair B := by
  -- Extract 6 distinct consecutive vertices `u₀, u₁, u₂, u₃, u₄, u₅` along `c₂`!
  have hlen₂ : c₂.length = Fintype.card W := by
    have hnodup := hc₂.support_nodup
    have hsub : c₂.support.tail.toFinset = Finset.univ := by
      ext w
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      have hw := hham₂ w
      cases hsup : c₂.support with
      | nil => exact absurd (Walk.support_ne_nil c₂) (by simp [hsup])
      | cons hd tl =>
        rw [hsup] at hw
        rcases List.mem_cons.mp hw with hw_hd | htl
        · -- `hd = v₂` is ALSO the last element of `c₂.support`, hence in `tl` since `c₂.length ≥ 3`!
          have hlast : c₂.support.getLast (Walk.support_ne_nil c₂) = v₂ := Walk.getLast_support c₂
          have hlen_gt : 1 < c₂.support.length := by
            have := hc₂.three_le_length; rw [Walk.length_support]; omega
          have htl_ne : tl ≠ [] := by
            intro hnil; rw [hsup, hnil] at hlen_gt; simp at hlen_gt
          have hhd : hd = v₂ := by
            have h0 := Walk.head_support c₂; simp [hsup] at h0; exact h0
          rw [hw_hd, hhd, ← hlast]
          have hgl : c₂.support.getLast (Walk.support_ne_nil c₂) = tl.getLast htl_ne := by
            simp [hsup, List.getLast_cons htl_ne]
          rw [hgl]; exact List.getLast_mem htl_ne
        · exact htl
    have hcard : c₂.support.tail.length = Fintype.card W := by
      rw [← List.toFinset_card_of_nodup hnodup, hsub, Finset.card_univ]
    have hlen_tail : c₂.support.tail.length = c₂.length := by simp [Walk.length_support]
    omega
  have hget_inj : ∀ i j : ℕ, i < c₂.length → j < c₂.length →
      c₂.getVert i = c₂.getVert j → i = j := by
    intro i j hi hj heq
    have hnodup : c₂.support.tail.Nodup := hc₂.support_nodup
    have hget_tail : ∀ k (hk : k < c₂.length),
        c₂.support.tail[k]'(by simp [Walk.length_support]; exact hk) = c₂.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem c₂ (by omega)]
    have hget_inj_tail : ∀ a b : ℕ, (ha : a < c₂.length) → (hb : b < c₂.length) →
        c₂.getVert (a + 1) = c₂.getVert (b + 1) → a = b := by
      intro a b ha hb hEq
      have h1 := hget_tail a ha
      have h2 := hget_tail b hb
      have hfin : (⟨a, by simp [Walk.length_support]; exact ha⟩ : Fin c₂.support.tail.length) =
          ⟨b, by simp [Walk.length_support]; exact hb⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) (by simp only [h1, h2, hEq])
      exact congrArg Fin.val hfin
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · subst hi0
      have h0 : c₂.getVert 0 = c₂.getVert c₂.length := by simp
      rw [h0] at heq
      have heq' : c₂.getVert ((c₂.length - 1) + 1) = c₂.getVert ((j - 1) + 1) := by
        rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      have := hget_inj_tail (c₂.length - 1) (j - 1) (by omega) (by omega) heq'
      omega
    · subst hj0
      have h0 : c₂.getVert 0 = c₂.getVert c₂.length := by simp
      rw [h0] at heq
      have heq' : c₂.getVert ((i - 1) + 1) = c₂.getVert ((c₂.length - 1) + 1) := by
        rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      have := hget_inj_tail (i - 1) (c₂.length - 1) (by omega) (by omega) heq'
      omega
    · have heq' : c₂.getVert ((i - 1) + 1) = c₂.getVert ((j - 1) + 1) := by
        rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      have := hget_inj_tail (i - 1) (j - 1) (by omega) (by omega) heq'
      omega
  -- Helper: from ANY vertex `u` and any `a` distinct from `u` and its rotated successor `v`,
  -- build a 3-path decomposition with `endCount = 2` on `{a, u, v}` and `0` elsewhere!
  have mk_triple : ∀ (u : W), ∃ (v : W), v ≠ u ∧ B.Adj u v ∧
      ∀ (a : W), a ≠ u → a ≠ v →
        ∃ L : List (PathPiece B),
          IsPathListDecomp B L ∧
          ∀ w : W, endCount L w = if w = a ∨ w = u ∨ w = v then 2 else 0 := by
    intro u
    obtain ⟨c₂', hc₂', hc₂'_e, _⟩ := cycle_rotate_at c₂ hc₂ (hham₂ u)
    obtain ⟨c₁', hc₁', hc₁'_e, hc₁'_s⟩ := cycle_rotate_at c₁ hc₁ (hham₁ u)
    cases c₂' with
    | nil => exact absurd hc₂' Walk.not_isCycle_nil
    | @cons _ v _ huv p₂ =>
      refine ⟨v, huv.ne.symm, huv, ?_⟩
      intro a hau hav
      have hdisj' : Disjoint c₁'.toSubgraph.edgeSet (Walk.cons huv p₂).toSubgraph.edgeSet := by
        rw [hc₁'_e, hc₂'_e]; exact hdisj
      obtain ⟨L, _, hpd, hunion, hec⟩ :=
        two_cycle_triangle_support huv c₁' hc₁' p₂ hc₂' hdisj'
          ((hc₁'_s a).mpr (hham₁ a)) hau hav
      refine ⟨L, ⟨hpd, ?_⟩, hec⟩
      rw [hunion, hc₁'_e, hc₂'_e, hcov]
  -- Pick `u₀ = v₂`: get `v₀` (its neighbor on `c₂`!) and pick `a₀` from the remaining `n - 2 ≥ 4` vertices;
  -- then pick `u₃` from `univ \ {u₀, v₀, a₀}` (size `≥ 3`):
  -- WAIT: `v₃` (the rotated neighbor of `u₃` on `c₂`) MUST ALSO avoid `{u₀, v₀, a₀}`!
  -- To guarantee BOTH `u₃` AND its rotated neighbor `v₃` avoid `{u₀, v₀, a₀}`, pick `u₀ = c₂.getVert 0`,
  -- notice `c₂`'s first edge is `u₀ - u₁` (so `v₀ = u₁`!), set `a₀ = u₂`, and then on `c₂.drop 3`
  -- (or just pick `u₃ = c₂.getVert 4` whose TWO neighbors on `c₂` are `u₃ = getVert 3` and `u₅ = getVert 5`,
  -- BOTH of which are in `{u₃, u₄, u₅}`, disjoint from `{u₀, u₁, u₂}`!!)!
  let u : Fin 6 → W := fun i => c₂.getVert i.val
  have hu_inj : Function.Injective u := fun i j hij =>
    Fin.ext (hget_inj i.val j.val (by omega) (by omega) hij)
  -- Check that `c₂`'s TWO neighbors of `u 4` are `u 3` and `u 5`, so WHATEVER neighbor `v₄` of `u 4`
  -- appears first in `c₂.rotate (hham₂ (u 4))`, `v₄ ∈ {u 3, u 5}`!
  -- Even simpler: prove `∀ w, s(u 4, w) ∈ c₂.edges → w = u 3 ∨ w = u 5`!
  have hu4_nbrs : ∀ w : W, s(u 4, w) ∈ c₂.edges → w = u 3 ∨ w = u 5 := by
    intro w hw
    rcases walk_mem_edges_getVert c₂ hw with ⟨k, hk, hpair⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpair
    rcases hpair with ⟨h4k, hwk⟩ | ⟨h4k1, hwk⟩
    · have hk4 : k = 4 := hget_inj k 4 hk (by omega) h4k.symm
      subst hk4; right; exact hwk
    · by_cases hkl : k + 1 = c₂.length
      · have h0 : c₂.getVert (k + 1) = c₂.getVert 0 := by rw [hkl]; simp
        rw [h0] at h4k1
        have := hget_inj 0 4 (by omega) (by omega) h4k1.symm
        omega
      · have hk3 : k + 1 = 4 := hget_inj (k + 1) 4 (by omega) (by omega) h4k1.symm
        have hk_eq : k = 3 := by omega
        subst hk_eq; left; exact hwk
  have hu1_nbrs : ∀ w : W, s(u 1, w) ∈ c₂.edges → w = u 0 ∨ w = u 2 := by
    intro w hw
    rcases walk_mem_edges_getVert c₂ hw with ⟨k, hk, hpair⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpair
    rcases hpair with ⟨h1k, hwk⟩ | ⟨h1k1, hwk⟩
    · have hk1 : k = 1 := hget_inj k 1 hk (by omega) h1k.symm
      subst hk1; right; exact hwk
    · by_cases hkl : k + 1 = c₂.length
      · have h0 : c₂.getVert (k + 1) = c₂.getVert 0 := by rw [hkl]; simp
        rw [h0] at h1k1
        have := hget_inj 0 1 (by omega) (by omega) h1k1.symm
        omega
      · have hk1 : k + 1 = 1 := hget_inj (k + 1) 1 (by omega) (by omega) h1k1.symm
        have hk0 : k = 0 := by omega
        subst hk0; left; exact hwk
  -- Build `L₁` supported on `{u 0, u 1, u 2}` and `L₂` supported on `{u 3, u 4, u 5}`!
  have mk_from_mid : ∀ (x y z : W), x ≠ y → y ≠ z → x ≠ z →
      (∀ w : W, s(y, w) ∈ c₂.edges → w = x ∨ w = z) →
      ∃ L : List (PathPiece B),
        IsPathListDecomp B L ∧
        ∀ w : W, endCount L w = if w = x ∨ w = y ∨ w = z then 2 else 0 := by
    intro x y z hxy hyz hxz hynbr
    obtain ⟨c₂', hc₂', hc₂'_e, _⟩ := cycle_rotate_at c₂ hc₂ (hham₂ y)
    obtain ⟨c₁', hc₁', hc₁'_e, hc₁'_s⟩ := cycle_rotate_at c₁ hc₁ (hham₁ y)
    cases c₂' with
    | nil => exact absurd hc₂' Walk.not_isCycle_nil
    | @cons _ v _ hyv p₂ =>
      have hv_in : s(y, v) ∈ c₂.edges := by
        rw [← Walk.mem_edges_toSubgraph, ← hc₂'_e, Walk.mem_edges_toSubgraph, Walk.edges_cons]
        exact List.mem_cons_self
      have hdisj' : Disjoint c₁'.toSubgraph.edgeSet (Walk.cons hyv p₂).toSubgraph.edgeSet := by
        rw [hc₁'_e, hc₂'_e]; exact hdisj
      rcases hynbr v hv_in with rfl | rfl
      · obtain ⟨L, _, hpd, hunion, hec⟩ :=
          two_cycle_triangle_support hyv c₁' hc₁' p₂ hc₂' hdisj'
            ((hc₁'_s z).mpr (hham₁ z)) hyz.symm hxz.symm
        refine ⟨L, ⟨hpd, by rw [hunion, hc₁'_e, hc₂'_e, hcov]⟩, fun w => ?_⟩
        rw [hec w]; congr 1; exact propext (by tauto)
      · obtain ⟨L, _, hpd, hunion, hec⟩ :=
          two_cycle_triangle_support hyv c₁' hc₁' p₂ hc₂' hdisj'
            ((hc₁'_s x).mpr (hham₁ x)) hxy hxz
        refine ⟨L, ⟨hpd, by rw [hunion, hc₁'_e, hc₂'_e, hcov]⟩, fun w => ?_⟩
        rw [hec w]
  obtain ⟨L₁, hL₁, he₁⟩ := mk_from_mid (u 0) (u 1) (u 2)
    (hu_inj.ne (by decide)) (hu_inj.ne (by decide)) (hu_inj.ne (by decide)) hu1_nbrs
  obtain ⟨L₂, hL₂, he₂⟩ := mk_from_mid (u 3) (u 4) (u 5)
    (hu_inj.ne (by decide)) (hu_inj.ne (by decide)) (hu_inj.ne (by decide)) hu4_nbrs
  have hdisj_sets : ∀ w : W, ¬((w = u 0 ∨ w = u 1 ∨ w = u 2) ∧ (w = u 3 ∨ w = u 4 ∨ w = u 5)) := by
    rintro w ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      exact absurd (hu_inj h) (by decide)
  have hall_even : ∀ w : W, Even (B.degree w) := by
    intro w
    rw [← Nat.not_odd_iff_even]
    intro hodd
    have hge1 := C5BlockExt.one_le_endCount_of_odd_degree hL₁ hodd
    have hge2 := C5BlockExt.one_le_endCount_of_odd_degree hL₂ hodd
    rw [he₁ w] at hge1; rw [he₂ w] at hge2
    have hm1 : w = u 0 ∨ w = u 1 ∨ w = u 2 := by by_contra h; simp [h] at hge1
    have hm2 : w = u 3 ∨ w = u 4 ∨ w = u 5 := by by_contra h; simp [h] at hge2
    exact hdisj_sets w ⟨hm1, hm2⟩
  refine ⟨L₁, L₂,
    ⟨hL₁, fun w ho => absurd (hall_even w) (Nat.not_even_iff_odd.mpr ho),
      fun w _ => by rw [he₁ w]; split_ifs <;> simp⟩,
    ⟨hL₂, fun w ho => absurd (hall_even w) (Nat.not_even_iff_odd.mpr ho),
      fun w _ => by rw [he₂ w]; split_ifs <;> simp⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1e := (mem_evenSupport.mp hw1).2
  have h2e := (mem_evenSupport.mp hw2).2
  rw [he₁ w] at h1e; rw [he₂ w] at h2e
  have hm1 : w = u 0 ∨ w = u 1 ∨ w = u 2 := by by_contra h; simp [h] at h1e
  have hm2 : w = u 3 ∨ w = u 4 ∨ w = u 5 := by by_contra h; simp [h] at h2e
  exact hdisj_sets w ⟨hm1, hm2⟩

/- ### 2. Length-2 Chordless Path-Absorption Telescope (`absorb_path_len2`) -/

/-- **Length-2 Chordless Path-Absorption Telescope:**
Given a pairwise edge-disjoint path list `L` and a chordless 2-edge uncovered path `u - x - v`
(`u ≠ v`, `¬G.Adj u v`), absorbs BOTH edges `{s(u, x), s(x, v)}` with ZERO new paths,
`endCount u: -1`, `endCount v: +1`, and ALL other vertices (including `x`!) 100% unchanged! -/
theorem absorb_path_len2 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    {u x v : V} (hux : G.Adj u x) (hxv : G.Adj x v) (huv : u ≠ v) (hnuv : ¬G.Adj u v)
    (hnot1 : s(u, x) ∉ edgeUnion L) (hnot2 : s(x, v) ∉ edgeUnion L)
    (hu_pos : 1 ≤ endCount L u)
    (hx_nb : ∀ w : V, s(x, w) ∈ edgeUnion L → 1 ≤ endCount L w)
    (hv_nb : ∀ w : V, s(v, w) ∈ edgeUnion L → 1 ≤ endCount L w) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(x, v) (insert s(u, x) (edgeUnion L)) ∧
      endCount L' u + 1 = endCount L u ∧
      endCount L' v = endCount L v + 1 ∧
      ∀ w : V, w ≠ u → w ≠ v → endCount L' w = endCount L w := by
  have hnot1' : s(x, u) ∉ edgeUnion L := by rwa [Sym2.eq_swap]
  -- Step 1: Absorb `s(x, u)` around pivot `x` (`endCount u: -1, endCount x: +1`)
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_union, hL₁_x, hL₁_u, hL₁_other⟩ :=
    local_absorb_uncovered_edge L hL x u hux.symm hnot1' hu_pos hx_nb
  have hnot2' : s(v, x) ∉ edgeUnion L₁ := by
    rw [hL₁_union]
    rintro (heq | hm)
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨hvx, _⟩ | ⟨hvu, _⟩
      · exact hxv.ne.symm hvx
      · exact huv hvu.symm
    · exact hnot2 (by rwa [Sym2.eq_swap])
  have hx_pos1 : 1 ≤ endCount L₁ x := by omega
  have hv_nb1 : ∀ w : V, s(v, w) ∈ edgeUnion L₁ → 1 ≤ endCount L₁ w := by
    intro w hw
    rw [hL₁_union] at hw
    rcases hw with heq | hm
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨hvx, _⟩ | ⟨hvu, _⟩
      · exact absurd hvx hxv.ne.symm
      · exact absurd hvu.symm huv
    · have hvw_adj : G.Adj v w := by
        rcases Set.mem_iUnion₂.mp hm with ⟨P, _, hP⟩
        exact Walk.adj_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph _).mp hP)
      have hwu : w ≠ u := fun h => hnuv (h ▸ hvw_adj).symm
      by_cases hwx : w = x
      · subst hwx; exact hx_pos1
      · rw [hL₁_other w hwx hwu]; exact hv_nb w hm
  -- Step 2: Absorb `s(v, x)` around pivot `v` (`endCount x: -1` restored, `endCount v: +1`)
  obtain ⟨L', hL'_len, hL'_disj, hL'_union, hL'_v, hL'_x, hL'_other⟩ :=
    local_absorb_uncovered_edge L₁ hL₁_disj v x hxv.symm hnot2' hx_pos1 hv_nb1
  refine ⟨L', hL'_len.trans hL₁_len, hL'_disj, ?_, ?_, ?_, ?_⟩
  · rw [hL'_union, hL₁_union, Sym2.eq_swap (a := v) (b := x), Sym2.eq_swap (a := x) (b := u)]
  · rw [hL'_other u huv hux.ne, hL₁_u]
  · rw [hL'_v, hL₁_other v hxv.ne.symm huv.symm]
  · intro w hwu hwv
    by_cases hwx : w = x
    · subst hwx; omega
    · rw [hL'_other w hwv hwx, hL₁_other w hwx hwu]

/- ### 3. Unconditional `g = 3` (`P_3` & `K_2 + K_1`) `HasCleanPair` Theorems (ALL `Δ`!) -/

/-- Helper: degree formulas for deleting a 2-edge path `a - c - b` (`a ≠ b`, `B.Adj a c`, `B.Adj c b`). -/
private lemma degree_delP3 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hab : a ≠ b) (hac : B.Adj a c) (hcb : B.Adj c b)
    [DecidableRel (delEdges B {s(a, c), s(c, b)}).Adj] :
    let H := delEdges B {s(a, c), s(c, b)}
    H.degree a + 1 = B.degree a ∧
    H.degree b + 1 = B.degree b ∧
    H.degree c + 2 = B.degree c ∧
    ∀ v : W, v ≠ a → v ≠ b → v ≠ c → H.degree v = B.degree v := by
  let S : Set (Sym2 W) := {s(a, c), s(c, b)}
  let H := delEdges B S
  have hHa : H.neighborFinset a = (B.neighborFinset a).erase c := by
    ext z
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    change (B.Adj a z ∧ s(a, z) ∉ S) ↔ z ≠ c ∧ B.Adj a z
    constructor
    · rintro ⟨haz, hnot⟩
      refine ⟨?_, haz⟩
      rintro rfl; exact hnot (Or.inl rfl)
    · rintro ⟨hzc, haz⟩
      refine ⟨haz, ?_⟩
      rintro (heq | heq)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hzc h
        · exact hac.ne h
      · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hac.ne h
        · exact hab h
  have hHb : H.neighborFinset b = (B.neighborFinset b).erase c := by
    ext z
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    change (B.Adj b z ∧ s(b, z) ∉ S) ↔ z ≠ c ∧ B.Adj b z
    constructor
    · rintro ⟨hbz, hnot⟩
      refine ⟨?_, hbz⟩
      rintro rfl; exact hnot (Or.inr Sym2.eq_swap)
    · rintro ⟨hzc, hbz⟩
      refine ⟨hbz, ?_⟩
      rintro (heq | heq)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hab h.symm
        · exact hcb.ne h.symm
      · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact hcb.ne h.symm
        · exact hzc h
  have hHc : H.neighborFinset c = (B.neighborFinset c) \ {a, b} := by
    ext z
    rw [mem_neighborFinset, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    change (B.Adj c z ∧ s(c, z) ∉ S) ↔ B.Adj c z ∧ ¬(z = a ∨ z = b)
    constructor
    · rintro ⟨hcz, hnot⟩
      refine ⟨hcz, ?_⟩
      rintro (rfl | rfl)
      · exact hnot (Or.inl Sym2.eq_swap)
      · exact hnot (Or.inr rfl)
    · rintro ⟨hcz, hnot⟩
      refine ⟨hcz, ?_⟩
      rintro (heq | heq)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact hac.ne h.symm
        · exact hnot (Or.inl h)
      · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hnot (Or.inr h)
        · exact hcb.ne h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc_in : c ∈ B.neighborFinset a := (mem_neighborFinset B a c).mpr hac
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree, hHa,
      Finset.card_erase_of_mem hc_in]
    have hpos : 0 < (B.neighborFinset a).card := Finset.card_pos.mpr ⟨c, hc_in⟩
    omega
  · have hc_in : c ∈ B.neighborFinset b := (mem_neighborFinset B b c).mpr hcb.symm
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree, hHb,
      Finset.card_erase_of_mem hc_in]
    have hpos : 0 < (B.neighborFinset b).card := Finset.card_pos.mpr ⟨c, hc_in⟩
    omega
  · have hab_sub : ({a, b} : Finset W) ⊆ B.neighborFinset c := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact (mem_neighborFinset B c a).mpr hac.symm
      · rw [hz]; exact (mem_neighborFinset B c b).mpr hcb
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree, hHc]
    have hcard := Finset.card_sdiff_add_card_eq_card hab_sub
    rw [Finset.card_pair hab] at hcard; exact hcard
  · intro v hva hvb hvc
    have hHv : H.neighborFinset v = B.neighborFinset v := by
      ext z
      rw [mem_neighborFinset, mem_neighborFinset]
      change (B.Adj v z ∧ s(v, z) ∉ S) ↔ B.Adj v z
      constructor
      · exact fun h => h.1
      · intro hvz
        refine ⟨hvz, ?_⟩
        rintro (heq | heq)
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hva h
          · exact hvc h
        · simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hvc h
          · exact hvb h
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree, hHv]

/-- **Unconditional `g = 3, G[E] ≅ P_3` `HasCleanPair` Theorem (ALL `Δ` — `H1` AND `H2`!):**
If `B : SimpleGraph W` has exactly 3 even-degree vertices `a, b, c` inducing a chordless `P_3`
(`B.Adj a c`, `B.Adj c b`, `¬B.Adj a b`), then `HasCleanPair B` holds unconditionally with
`evenSupport B L₁ = {a}` and `evenSupport B L₂ = {b}`! -/
theorem hasCleanPair_of_g3_P3 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hab : a ≠ b) (hac : B.Adj a c) (hcb : B.Adj c b) (hnab : ¬B.Adj a b)
    (ha_ev : Even (B.degree a)) (hb_ev : Even (B.degree b)) (hc_ev : Even (B.degree c))
    (hodd : ∀ v : W, v ≠ a → v ≠ b → v ≠ c → Odd (B.degree v)) : HasCleanPair B := by
  classical
  let S : Set (Sym2 W) := {s(a, c), s(c, b)}
  let H := delEdges B S
  have hH_le : H ≤ B := delEdges_le B S
  obtain ⟨hdeg_a, hdeg_b, hdeg_c, hdeg_o⟩ := degree_delP3 B hab hac hcb
  change H.degree a + 1 = B.degree a at hdeg_a
  change H.degree b + 1 = B.degree b at hdeg_b
  change H.degree c + 2 = B.degree c at hdeg_c
  change ∀ v : W, v ≠ a → v ≠ b → v ≠ c → H.degree v = B.degree v at hdeg_o
  have hc_ev_H : Even (H.degree c) := by
    rcases hc_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hodd_H : ∀ v : W, v ≠ c → Odd (H.degree v) := by
    intro v hvc
    by_cases hva : v = a
    · subst hva; rcases ha_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    · by_cases hvb : v = b
      · subst hvb; rcases hb_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      · rw [hdeg_o v hva hvb hvc]; exact hodd v hva hvb hvc
  obtain ⟨L_H, hdec_H, _, hc0_H, hne_H⟩ := lovasz_one_even_list H c hc_ev_H hodd_H
  let L₀ := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  have hL₀_disj : PairwiseEdgeDisj L₀ := hdec_H.1.map _ _
  have hL₀_union : edgeUnion L₀ = H.edgeSet := by
    rw [edgeUnion_map, hdec_H.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u v => exact he'
    · intro he; induction e using Sym2.ind with | _ u v => exact ⟨s(u, v), he, by simp [homLe]⟩
  have hL₀_ec : ∀ v : W, endCount L₀ v = endCount L_H v := fun v =>
    endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
  have hnot_ac : s(a, c) ∉ edgeUnion L₀ := by
    rw [hL₀_union]; intro hm; exact hm.2 (Or.inl rfl)
  have hnot_cb : s(c, b) ∉ edgeUnion L₀ := by
    rw [hL₀_union]; intro hm; exact hm.2 (Or.inr rfl)
  -- Helper: absorb `u - c - v` (`u, v` being `{a, b}` in either order!) to get `endCount v = 2`,
  -- `endCount u = 0`, `endCount c = 0`, all others `1`!
  have mk_clean : ∀ (u v : W), (u = a ∧ v = b ∨ u = b ∧ v = a) →
      ∃ L : List (PathPiece B),
        IsCleanDecomp B L ∧
        endCount L v = 2 ∧ endCount L u = 0 ∧ endCount L c = 0 := by
    intro u v huv_case
    have huv : u ≠ v := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
    have huc : B.Adj u c := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hac; exact hcb.symm]
    have hcv : B.Adj c v := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcb; exact hac.symm]
    have hnuv : ¬B.Adj u v := by
      rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnab
      · exact fun h => hnab h.symm
    have hnot_uc : s(u, c) ∉ edgeUnion L₀ := by
      rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_ac
      · rwa [Sym2.eq_swap]
    have hnot_cv : s(c, v) ∉ edgeUnion L₀ := by
      rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_cb
      · rwa [Sym2.eq_swap]
    have hu_pos : 1 ≤ endCount L₀ u := by rw [hL₀_ec u, hne_H u huc.ne]
    have hc_nb : ∀ w : W, s(c, w) ∈ edgeUnion L₀ → 1 ≤ endCount L₀ w := by
      intro w hw
      have hcw : B.Adj c w := by
        rcases Set.mem_iUnion₂.mp hw with ⟨P, _, hP⟩
        exact Walk.adj_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph _).mp hP)
      rw [hL₀_ec w, hne_H w hcw.ne.symm]
    have hv_nb : ∀ w : W, s(v, w) ∈ edgeUnion L₀ → 1 ≤ endCount L₀ w := by
      intro w hw
      have hvw : B.Adj v w := by
        rcases Set.mem_iUnion₂.mp hw with ⟨P, _, hP⟩
        exact Walk.adj_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph _).mp hP)
      have hwc : w ≠ c := by
        rintro rfl; exact hnot_cv (by rwa [Sym2.eq_swap])
      rw [hL₀_ec w, hne_H w hwc]
    obtain ⟨L, _, hL_disj, hL_union, hL_u, hL_v, hL_other⟩ :=
      absorb_path_len2 L₀ hL₀_disj huc hcv huv hnuv hnot_uc hnot_cv hu_pos hc_nb hv_nb
    have hL_edge : edgeUnion L = B.edgeSet := by
      rw [hL_union, hL₀_union]
      ext e
      simp only [Set.mem_insert_iff, H, delEdges_edgeSet, Set.mem_sdiff, S, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases huv_case with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
      · rw [hu_eq, hv_eq]
        constructor
        · rintro (rfl | rfl | ⟨heB, _⟩)
          · exact hcb
          · exact hac
          · exact heB
        · intro heB
          by_cases h1 : e = s(c, b)
          · exact Or.inl h1
          · by_cases h2 : e = s(a, c)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨heB, by tauto⟩)
      · rw [hu_eq, hv_eq]
        constructor
        · rintro (rfl | rfl | ⟨heB, _⟩)
          · exact hac.symm
          · exact hcb.symm
          · exact heB
        · intro heB
          by_cases h1 : e = s(c, a)
          · exact Or.inl h1
          · by_cases h2 : e = s(b, c)
            · exact Or.inr (Or.inl h2)
            · refine Or.inr (Or.inr ⟨heB, ?_⟩)
              rintro (rfl | rfl)
              · exact h1 Sym2.eq_swap
              · exact h2 Sym2.eq_swap
    have hu0 : endCount L u = 0 := by rw [hL₀_ec u, hne_H u huc.ne] at hL_u; omega
    have hv2 : endCount L v = 2 := by rw [hL₀_ec v, hne_H v hcv.ne.symm] at hL_v; omega
    have hc0 : endCount L c = 0 := by rw [hL_other c huc.ne.symm hcv.ne, hL₀_ec c, hc0_H]
    refine ⟨L, ⟨⟨hL_disj, hL_edge⟩, ?_, ?_⟩, hv2, hu0, hc0⟩
    · intro w hw_odd
      have hwa : w ≠ a := fun h => (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ ha_ev)
      have hwb : w ≠ b := fun h => (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ hb_ev)
      have hwc : w ≠ c := fun h => (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ hc_ev)
      have hwu : w ≠ u := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hwv : w ≠ v := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rw [hL_other w hwu hwv, hL₀_ec w, hne_H w hwc]
    · intro w hw_ev
      by_cases hwu : w = u
      · subst hwu; exact Or.inl hu0
      · by_cases hwv : w = v
        · subst hwv; exact Or.inr hv2
        · by_cases hwc : w = c
          · subst hwc; exact Or.inl hc0
          · exfalso
            have hwa : w ≠ a := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hwb : w ≠ b := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            exact (Nat.not_even_iff_odd.mpr (hodd w hwa hwb hwc)) hw_ev
  obtain ⟨L₁, hclean₁, hb2_1, ha0_1, hc0_1⟩ := mk_clean a b (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨L₂, hclean₂, ha2_2, hb0_2, hc0_2⟩ := mk_clean b a (Or.inr ⟨rfl, rfl⟩)
  refine ⟨L₁, L₂, hclean₁, hclean₂, ?_⟩
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1e := (mem_evenSupport.mp hw1).2
  have h2e := (mem_evenSupport.mp hw2).2
  by_cases hwa : w = a
  · subst hwa; omega
  · by_cases hwb : w = b
    · subst hwb; omega
    · by_cases hwc : w = c
      · subst hwc; omega
      · exact (Nat.not_even_iff_odd.mpr (hodd w hwa hwb hwc)) (mem_evenSupport.mp hw1).1

/-- **Unconditional `g = 3, G[E] ≅ K_2 + K_1` `HasCleanPair` Theorem (ALL `Δ` — `H1` AND `H2`!):**
If `B : SimpleGraph W` has exactly 3 even-degree vertices `a, b, c` with `B.Adj a b`, `¬B.Adj c a`,
`¬B.Adj c b`, and `∃ u, B.Adj c u` (i.e. `deg c ≥ 2`), then `HasCleanPair B` holds unconditionally
with `evenSupport B L₁ = {b, c}` and `evenSupport B L₂ = {a}`! -/
theorem hasCleanPair_of_g3_K2_K1 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hab : B.Adj a b) (hnca : ¬B.Adj c a) (hncb : ¬B.Adj c b)
    (hca : c ≠ a) (hcb : c ≠ b)
    (hc_adj : ∃ u : W, B.Adj c u)
    (ha_ev : Even (B.degree a)) (hb_ev : Even (B.degree b)) (hc_ev : Even (B.degree c))
    (hodd : ∀ v : W, v ≠ a → v ≠ b → v ≠ c → Odd (B.degree v)) : HasCleanPair B := by
  classical
  let H := delEdges B {s(a, b)}
  have hH_le : H ≤ B := delEdges_le B {s(a, b)}
  obtain ⟨hdeg_a, hdeg_b, hdeg_o⟩ := degree_delEdge B hab
  have hc_ev_H : Even (H.degree c) := by rw [hdeg_o c hca hcb]; exact hc_ev
  have hodd_H : ∀ v : W, v ≠ c → Odd (H.degree v) := by
    intro v hvc
    by_cases hva : v = a
    · rw [hva]
      rcases ha_ev with ⟨r, hr⟩
      have hpos : 1 ≤ B.degree a := by
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset B a b).mpr hab⟩
      have hda : H.degree a + 1 = B.degree a := hdeg_a
      exact ⟨r - 1, by omega⟩
    · by_cases hvb : v = b
      · rw [hvb]
        rcases hb_ev with ⟨r, hr⟩
        have hpos : 1 ≤ B.degree b := by
          rw [← B.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨a, (mem_neighborFinset B b a).mpr hab.symm⟩
        have hdb : H.degree b + 1 = B.degree b := hdeg_b
        exact ⟨r - 1, by omega⟩
      · rw [hdeg_o v hva hvb]; exact hodd v hva hvb hvc
  obtain ⟨L_H, hdec_H, _, hc0_H, hne_H⟩ := lovasz_one_even_list H c hc_ev_H hodd_H
  -- Build `L₁` (`S₁ = {b, c}`): split `L_H` internally at `c`, then absorb `s(b, a)` around `b`!
  obtain ⟨u, hcu⟩ := hc_adj
  have hcu_H : H.Adj c u := ⟨hcu, by
    intro heq
    simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hca h; exact hcb h]⟩
  obtain ⟨L_Hs, hdec_Hs, hc2_Hs, hne_Hs⟩ := exists_split_at_internal hdec_H hcu_H hc0_H
  have map_H : ∀ (L' : List (PathPiece H)), IsPathListDecomp H L' →
      let LM := L'.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      PairwiseEdgeDisj LM ∧ edgeUnion LM = H.edgeSet ∧ ∀ v : W, endCount LM v = endCount L' v := by
    intro L' hdec'
    refine ⟨hdec'.1.map _ _, ?_, fun v => endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L' v⟩
    rw [edgeUnion_map, hdec'.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  obtain ⟨hLM1_disj, hLM1_union, hLM1_ec⟩ := map_H L_Hs hdec_Hs
  let LM1 := L_Hs.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  have hnot_ba1 : s(b, a) ∉ edgeUnion LM1 := by
    rw [hLM1_union]; intro hm; exact hm.2 Sym2.eq_swap
  have ha_pos1 : 1 ≤ endCount LM1 a := by
    rw [hLM1_ec a, hne_Hs a hca.symm, hne_H a hca.symm]
  have hb_nb1 : ∀ w : W, s(b, w) ∈ edgeUnion LM1 → 1 ≤ endCount LM1 w := by
    intro w _
    rw [hLM1_ec w]
    by_cases hwc : w = c
    · subst hwc; omega
    · rw [hne_Hs w hwc, hne_H w hwc]
  obtain ⟨L₁, _, hL₁_disj, hL₁_union, hL₁_b, hL₁_a, hL₁_other⟩ :=
    local_absorb_uncovered_edge LM1 hLM1_disj b a hab.symm hnot_ba1 ha_pos1 hb_nb1
  -- Build `L₂` (`S₂ = {a}`): keep `e(c) = 0` in `L_H`, absorb `s(a, b)` around `a` (`¬B.Adj c a`!)!
  obtain ⟨hLM2_disj, hLM2_union, hLM2_ec⟩ := map_H L_H hdec_H
  let LM2 := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  have hnot_ab2 : s(a, b) ∉ edgeUnion LM2 := by
    rw [hLM2_union]; intro hm; exact hm.2 rfl
  have hb_pos2 : 1 ≤ endCount LM2 b := by rw [hLM2_ec b, hne_H b hcb.symm]
  have ha_nb2 : ∀ w : W, s(a, w) ∈ edgeUnion LM2 → 1 ≤ endCount LM2 w := by
    intro w hw
    have haw : B.Adj a w := by
      rcases Set.mem_iUnion₂.mp hw with ⟨P, _, hP⟩
      exact Walk.adj_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph _).mp hP)
    have hwc : w ≠ c := fun h => hnca (h ▸ haw).symm
    rw [hLM2_ec w, hne_H w hwc]
  obtain ⟨L₂, _, hL₂_disj, hL₂_union, hL₂_a, hL₂_b, hL₂_other⟩ :=
    local_absorb_uncovered_edge LM2 hLM2_disj a b hab hnot_ab2 hb_pos2 ha_nb2
  -- Verify `IsCleanDecomp B L₁`, `IsCleanDecomp B L₂`, and disjointness!
  have hL₁_edge : edgeUnion L₁ = B.edgeSet := by
    rw [hL₁_union, hLM1_union]
    ext e; simp only [Set.mem_insert_iff, H, delEdges_edgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨heB, _⟩); exact hab.symm; exact heB
    · intro heB
      by_cases he : e = s(b, a)
      · exact Or.inl he
      · exact Or.inr ⟨heB, fun h => he (h.trans Sym2.eq_swap)⟩
  have hL₂_edge : edgeUnion L₂ = B.edgeSet := by
    rw [hL₂_union, hLM2_union]
    ext e; simp only [Set.mem_insert_iff, H, delEdges_edgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨heB, _⟩); exact hab; exact heB
    · intro heB
      by_cases he : e = s(a, b)
      · exact Or.inl he
      · exact Or.inr ⟨heB, he⟩
  have ha0_1 : endCount L₁ a = 0 := by rw [hLM1_ec a, hne_Hs a hca.symm, hne_H a hca.symm] at hL₁_a; omega
  have hb2_1 : endCount L₁ b = 2 := by rw [hLM1_ec b, hne_Hs b hcb.symm, hne_H b hcb.symm] at hL₁_b; omega
  have hc2_1 : endCount L₁ c = 2 := by rw [hL₁_other c hcb hca, hLM1_ec c, hc2_Hs]
  have ha2_2 : endCount L₂ a = 2 := by rw [hLM2_ec a, hne_H a hca.symm] at hL₂_a; omega
  have hb0_2 : endCount L₂ b = 0 := by rw [hLM2_ec b, hne_H b hcb.symm] at hL₂_b; omega
  have hc0_2 : endCount L₂ c = 0 := by rw [hL₂_other c hca hcb, hLM2_ec c, hc0_H]
  have hclean₁ : IsCleanDecomp B L₁ := by
    refine ⟨⟨hL₁_disj, hL₁_edge⟩, ?_, ?_⟩
    · intro v hv_odd
      have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
      have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
      have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev)
      rw [hL₁_other v hvb hva, hLM1_ec v, hne_Hs v hvc, hne_H v hvc]
    · intro v hv_ev
      by_cases hva : v = a
      · subst hva; exact Or.inl ha0_1
      · by_cases hvb : v = b
        · subst hvb; exact Or.inr hb2_1
        · by_cases hvc : v = c
          · subst hvc; exact Or.inr hc2_1
          · exact absurd hv_ev (Nat.not_even_iff_odd.mpr (hodd v hva hvb hvc))
  have hclean₂ : IsCleanDecomp B L₂ := by
    refine ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩
    · intro v hv_odd
      have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
      have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
      have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev)
      rw [hL₂_other v hva hvb, hLM2_ec v, hne_H v hvc]
    · intro v hv_ev
      by_cases hva : v = a
      · subst hva; exact Or.inr ha2_2
      · by_cases hvb : v = b
        · subst hvb; exact Or.inl hb0_2
        · by_cases hvc : v = c
          · subst hvc; exact Or.inl hc0_2
          · exact absurd hv_ev (Nat.not_even_iff_odd.mpr (hodd v hva hvb hvc))
  refine ⟨L₁, L₂, hclean₁, hclean₂, ?_⟩
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1e := (mem_evenSupport.mp hw1).2
  have h2e := (mem_evenSupport.mp hw2).2
  by_cases hwa : w = a
  · subst hwa; omega
  · by_cases hwb : w = b
    · subst hwb; omega
    · by_cases hwc : w = c
      · subst hwc; omega
      · exact (Nat.not_even_iff_odd.mpr (hodd w hwa hwb hwc)) (mem_evenSupport.mp hw1).1

/- ### 4. Clean Even-Endpoint Transfer Primitive (`shift_even_endpoint`) -/

/-- **Two-Path Even-Endpoint Transfer (`shift_even_endpoint`):**
Given two edge-disjoint paths `p₁ : B.Walk v a` and `p₂ : B.Walk v b` starting at a shared
endpoint `v`, and an internal vertex `w ∈ p₂.support` (`w ≠ v`, `w ≠ b`) whose prefix
`p₂.takeUntil w hw` meets `p₁.support` ONLY at `v`, reroutes `{p₁, p₂}` into two edge-disjoint
simple paths `Q₁ : w ⇝ a` and `Q₂ : w ⇝ b` covering the EXACT same edges (`e(v): -2`, `e(w): +2`,
all other endpoints unchanged)! -/
theorem shift_even_endpoint {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    {v a b w : W} (p₁ : B.Walk v a) (p₂ : B.Walk v b)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet)
    (hw : w ∈ p₂.support) (hwv : w ≠ v) (hwb : w ≠ b)
    (hprefix_disj : ∀ z : W, z ∈ (p₂.takeUntil w hw).support → z ∈ p₁.support → z = v) :
    ∃ (Q₁ Q₂ : PathPiece B),
      Q₁.fst = w ∧ Q₁.snd = a ∧ Q₂.fst = w ∧ Q₂.snd = b ∧
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet := by
  let p₂L := p₂.takeUntil w hw
  let p₂R := p₂.dropUntil w hw
  have hp₂_eq : p₂L.append p₂R = p₂ := Walk.take_spec p₂ hw
  have hp₂L_path : p₂L.IsPath := hp₂.takeUntil hw
  have hp₂R_path : p₂R.IsPath := hp₂.dropUntil hw
  -- `p₂L.reverse : w ⇝ v` appended to `p₁ : v ⇝ a` is a simple path `q₁ : w ⇝ a`!
  let q₁ := p₂L.reverse.append p₁
  have hq₁_path : q₁.IsPath := by
    have hnodup_L : p₂L.reverse.support.Nodup := by
      rw [Walk.support_reverse, List.nodup_reverse]; exact hp₂L_path.support_nodup
    have hnodup_1 : p₁.support.Nodup := hp₁.support_nodup
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, List.nodup_append]
    refine ⟨hnodup_L, hnodup_1.sublist (List.tail_sublist _), ?_⟩
    intro x hxL y hy1 hxy
    subst hxy
    have hxL_mem : x ∈ p₂L.support := by
      rwa [Walk.support_reverse, List.mem_reverse] at hxL
    have hx1_mem : x ∈ p₁.support := List.mem_of_mem_tail hy1
    have hxv : x = v := hprefix_disj x hxL_mem hx1_mem
    rw [hxv] at hy1
    have hcons : p₁.support = v :: p₁.support.tail := by
      cases h : p₁.support with
      | nil => exact absurd h (Walk.support_ne_nil p₁)
      | cons hd tl =>
        have hhd : hd = v := by
          have := Walk.head_support p₁
          simp [h] at this
          exact this
        simp [hhd]
    rw [hcons, List.nodup_cons] at hnodup_1
    exact hnodup_1.1 hy1
  have hwa : w ≠ a := by
    intro h
    have hw1 : w ∈ p₁.support := h ▸ Walk.end_mem_support p₁
    exact hwv (hprefix_disj w (Walk.end_mem_support p₂L) hw1)
  let Q₁ : PathPiece B := ⟨w, a, q₁, hq₁_path, hwa⟩
  let Q₂ : PathPiece B := ⟨w, b, p₂R, hp₂R_path, hwb⟩
  have hq₁_edges : q₁.toSubgraph.edgeSet = p₂L.toSubgraph.edgeSet ∪ p₁.toSubgraph.edgeSet := by
    ext e
    simp only [q₁, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append,
      Walk.edges_reverse, List.mem_reverse, Set.mem_union]
  have hp₂_edges : p₂.toSubgraph.edgeSet = p₂L.toSubgraph.edgeSet ∪ p₂R.toSubgraph.edgeSet := by
    rw [← hp₂_eq]
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
  have hLR_disj : Disjoint p₂L.toSubgraph.edgeSet p₂R.toSubgraph.edgeSet := by
    have hnodup_e : p₂.edges.Nodup := hp₂.edges_nodup
    rw [← hp₂_eq, Walk.edges_append, List.nodup_append] at hnodup_e
    rw [Set.disjoint_left]
    intro e heL heR
    exact hnodup_e.2.2 e ((Walk.mem_edges_toSubgraph _).mp heL)
      e ((Walk.mem_edges_toSubgraph _).mp heR) rfl
  refine ⟨Q₁, Q₂, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change Disjoint q₁.toSubgraph.edgeSet p₂R.toSubgraph.edgeSet
    rw [hq₁_edges, Set.disjoint_union_left]
    exact ⟨hLR_disj, hdisj.mono_right (by rw [hp₂_edges]; exact Set.subset_union_right)⟩
  · change q₁.toSubgraph.edgeSet ∪ p₂R.toSubgraph.edgeSet =
      p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet
    rw [hq₁_edges, hp₂_edges]
    ext e; simp only [Set.mem_union]; tauto

end Erdos583.C5TelescopeCycles
