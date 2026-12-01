import C5K4

/-!
# Erdős Problem 583 — Compact Self-Contained `PTree` for Cycles, Cactus Graphs & `Δ ≤ 2` Blocks (Coworker 3)

Imports **ONLY `C5K4`** (zero `C3Pyber` dependency!) and uses `C5BlockReduction.PathPiece`/`PTree`
directly (~28 KB total, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. `pTree_of_hamiltonianCycle`: Any finite graph whose edge set is traced by a Hamiltonian cycle
   satisfies `C5BlockReduction.PTree`.
2. `isCycleGraph_of_connected_two_regular` & `pTree_of_connected_two_regular`: Every finite
   connected 2-regular graph is a Hamiltonian cycle graph and satisfies `PTree`.
3. `pTree_of_two_connected_max_deg_le_two`: Every 2-connected graph `B` with `∀ v, B.degree v ≤ 2`
   satisfies `C5BlockReduction.PTree B` (eliminating all `Δ(B) ≤ 2` blocks so reduction hypotheses
   immediately gain `∃ v, 3 ≤ B.degree v`).
4. `erdos_583_of_cactus` & `erdos_583_of_max_deg_le_two`: Unconditional proofs of
   `Erdos583.erdos_583` for all finite cactus graphs and all finite connected graphs with `Δ ≤ 2`.
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt Erdos583.C5K4

namespace Erdos583.C3Deg2Inline

/-! ## 1. Exact Cycle & Path Splitting + `PTree` for Hamiltonian Cycle Graphs -/

private lemma pairwiseEdgeDisj_append {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)}
    (h₁ : PairwiseEdgeDisj L₁) (h₂ : PairwiseEdgeDisj L₂)
    (hdisj : Disjoint (edgeUnion L₁) (edgeUnion L₂)) :
    PairwiseEdgeDisj (L₁ ++ L₂) := by
  rw [PairwiseEdgeDisj, List.pairwise_append]
  refine ⟨h₁, h₂, fun P hP Q hQ => ?_⟩
  exact hdisj.mono (fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩)
    (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩)

private lemma end_mem_support_tail_of_ne {W : Type*} {B : SimpleGraph W} {a b : W}
    (q : B.Walk a b) (hab : a ≠ b) : b ∈ q.support.tail := by
  cases q with
  | nil => exact absurd rfl hab
  | cons _ q' => exact Walk.end_mem_support q'

private lemma mem_support_split_iff {W : Type*} [DecidableEq W] {B : SimpleGraph W} {u v x : W}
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

/-- Cycle 2-split: any cycle `c : B.Walk y y` and `z ∈ c.support` (`z ≠ y`) split `c` into two
edge-disjoint simple paths `y ⇝ z` and `z ⇝ y` partitioning `c.support \ {y, z}`. -/
lemma split_cycle_at_two {W : Type*} [DecidableEq W] {B : SimpleGraph W} {y z : W}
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

/-- Path finset-split: split a simple path `P` at all internal vertices lying in `S`. -/
lemma split_path_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (P : PathPiece B) (S : Finset W) :
    ∃ L : List (PathPiece B),
      PairwiseEdgeDisj L ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∧
      ∀ w : W, endCount L w =
        (if w = P.fst ∨ w = P.snd then 1 else 0) +
        (if w ∈ S ∧ w ∈ P.walk.support ∧ w ≠ P.fst ∧ w ≠ P.snd then 2 else 0) := by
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
      refine ⟨L₁ ++ L₂, pairwiseEdgeDisj_append hpd₁ hpd₂ (by rw [hu₁, hu₂]; exact hdisj₁₂), ?_, ?_⟩
      · rw [edgeUnion_append, hu₁, hu₂, hunion₁₂]
      · intro w
        rw [endCount_append, he₁ w, he₂ w]
        by_cases hwx : w = x
        · subst hwx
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
            · have h1e : ¬ (w = P₁.fst ∨ w = P₁.snd) := by simp [P₁, hwf, hwx]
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

/-- Cycle finset-split: split a cycle `c` at any `S` (`|S| ≥ 2`, `S ⊆ c.support`), yielding
endpoint count `2` on `S` and `0` outside `S`. -/
lemma split_cycle_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W} {v₀ : W}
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
  refine ⟨L₁ ++ L₂, pairwiseEdgeDisj_append hpd₁ hpd₂ (by rw [hu₁, hu₂]; exact hdisj₁₂), ?_, ?_⟩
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

/-- Any finite graph whose edge set is traced by a Hamiltonian cycle satisfies
`C5BlockReduction.PTree`. -/
theorem pTree_of_hamiltonianCycle {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} {v₀ : W} (c : B.Walk v₀ v₀) (hc : c.IsCycle)
    (hedge : c.toSubgraph.edgeSet = B.edgeSet)
    (hham : ∀ w : W, w ∈ c.support) :
    PTree B := by
  have hcard : 3 ≤ Fintype.card W := by
    have hlen_tail : c.support.tail.length = c.length := by simp [Walk.length_support]
    calc 3 ≤ c.length := hc.three_le_length
      _ = c.support.tail.length := hlen_tail.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hc.support_nodup).symm
      _ ≤ Fintype.card W := Finset.card_le_univ _
  intro y t ht
  let S2 : Finset W := (Finset.univ.erase y).filter (fun v => t v = 2)
  by_cases hS2 : 2 ≤ S2.card
  · obtain ⟨L, hpd, hu, hend⟩ := split_cycle_at_finset c hc S2 hS2 (fun w _ => hham w)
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
  · have hex_non_y : (Finset.univ.erase y).Nonempty := by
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
        have hvS2 : v ∈ S2 := Finset.mem_filter.mpr ⟨hv, by omega⟩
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
        have hdz : Nat.dist 2 (t z) ≤ 1 := by unfold Nat.dist; omega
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

/-! ## 2. Cactus Graphs & 2-Connected Blocks with `Δ ≤ 2` -/

/-- A graph `B` is a simple cycle graph if its edge set is traced by a Hamiltonian cycle. -/
def IsCycleGraph {W : Type*} (B : SimpleGraph W) : Prop :=
  ∃ (v₀ : W) (c : B.Walk v₀ v₀),
    c.IsCycle ∧ c.toSubgraph.edgeSet = B.edgeSet ∧ ∀ w : W, w ∈ c.support

/-- A finite connected graph is a cactus graph if every maximal 2-connected block is a cycle. -/
def IsCactusGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ S : Finset V, IsTwoConnBlock G S → IsCycleGraph (G.induce (S : Set V))

/-- **Unconditional Proof of Erdős Problem 583 for ALL Cactus Graphs.** -/
theorem erdos_583_of_cactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hCactus : IsCactusGraph G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_pTree_blocks_local G hCactus.1 ?_
  intro S hBlk
  obtain ⟨_, c, hc, hedge, hsupp⟩ := hCactus.2 S hBlk
  exact pTree_of_hamiltonianCycle c hc hedge hsupp

private lemma eq_of_mem_edges_cons_isPath {W : Type*} {B : SimpleGraph W}
    {a b c : W} {h : B.Adj a b} {p' : B.Walk b c}
    (hp : (Walk.cons h p').IsPath) {z : W} (hz : s(a, z) ∈ (Walk.cons h p').edges) :
    z = b := by
  rw [Walk.edges_cons, List.mem_cons] at hz
  rcases hz with heq | hmem
  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h.ne
  · exfalso
    have ha_supp : a ∈ p'.support := Walk.fst_mem_support_of_mem_edges p' hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 ha_supp

private lemma exists_two_edges_of_internal {W : Type*} {B : SimpleGraph W} :
    ∀ {u v : W} (p : B.Walk u v), p.IsPath →
      ∀ {w : W}, w ∈ p.support → w ≠ u → w ≠ v →
        ∃ x y : W, x ≠ y ∧ s(x, w) ∈ p.edges ∧ s(y, w) ∈ p.edges
  | _, _, Walk.nil, _, _, hw, hwu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact absurd hw hwu
  | u, v, Walk.cons (v := b) h_ub p', hp, w, hw, hwu, hwv => by
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.mem_cons] at hw
    have hw' : w ∈ p'.support := hw.resolve_left hwu
    by_cases hwb : w = b
    · subst hwb
      cases p' with
      | nil => exact absurd rfl hwv
      | @cons _ c _ h_wc p'' =>
        refine ⟨u, c, ?_, ?_, ?_⟩
        · intro huc; subst huc; exact hnd.1 (by simp)
        · rw [Walk.edges_cons]; exact List.mem_cons_self
        · rw [Walk.edges_cons, Walk.edges_cons]
          exact List.mem_cons_of_mem _ (by rw [Sym2.eq_swap]; exact List.mem_cons_self)
    · obtain ⟨x, y, hxy, hx, hy⟩ :=
        exists_two_edges_of_internal p' hp.of_cons hw' hwb hwv
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

/-- Every finite connected 2-regular simple graph is a simple cycle graph (`IsCycleGraph`). -/
theorem isCycleGraph_of_connected_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hConn : B.Connected) (hDeg : ∀ v : W, B.degree v = 2) :
    IsCycleGraph B := by
  classical
  let P_len : ℕ → Prop := fun n => ∃ (u v : W) (p : B.Walk u v), p.IsPath ∧ p.length = n
  let S : Finset ℕ := (Finset.range (Fintype.card W)).filter P_len
  obtain ⟨v₀⟩ := hConn.nonempty
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, P_len]
    exact ⟨Fintype.card_pos_iff.mpr ⟨v₀⟩, v₀, v₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨m, hmS, hmMax⟩ := S.exists_max_image id ⟨0, h0S⟩
  simp only [S, Finset.mem_filter, Finset.mem_range, P_len] at hmS
  obtain ⟨_, u, v, p, hp, hplen⟩ := hmS
  have hp_max : ∀ {a b : W} (q : B.Walk a b), q.IsPath → q.length ≤ p.length := by
    intro a b q hq
    have hq_lt : q.length < Fintype.card W := by
      have hcard : q.support.toFinset.card ≤ Fintype.card W := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support] at hcard
      omega
    have hqS : q.length ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, P_len]
      exact ⟨hq_lt, a, b, q, hq, rfl⟩
    have := hmMax q.length hqS
    dsimp only [id] at this
    omega
  have hp_pos : 1 ≤ p.length := by
    by_contra h0
    have hcardv : (B.neighborFinset v).card = 2 := by
      rw [card_neighborFinset_eq_degree]; exact hDeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    have hvw : B.Adj v w := (mem_neighborFinset B v w).mp hw
    have hq_path : (Walk.cons hvw Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne])
    have := hp_max (Walk.cons hvw Walk.nil) hq_path
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega
  have hrev_path : p.reverse.IsPath := hp.reverse
  cases hrev : p.reverse with
  | nil =>
    have := congrArg Walk.length hrev
    simp only [Walk.length_reverse, Walk.length_nil] at this
    omega
  | @cons _ prev _ h_vp q' =>
    have hrev_path' : (Walk.cons h_vp q').IsPath := hrev ▸ hrev_path
    have hvp_mem : s(v, prev) ∈ p.edges := by
      rw [← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons]
      exact List.mem_cons_self
    have hprev_nb : prev ∈ B.neighborFinset v := (mem_neighborFinset B v prev).mpr h_vp
    have herase_card : ((B.neighborFinset v).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hprev_nb, card_neighborFinset_eq_degree, hDeg v]
    obtain ⟨w, hw_erase⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset v).erase prev).card)
    have hw_ne_prev : w ≠ prev := (Finset.mem_erase.mp hw_erase).1
    have h_vw : B.Adj v w := (mem_neighborFinset B v w).mp (Finset.mem_erase.mp hw_erase).2
    have hw_supp : w ∈ p.support := by
      by_contra hnot
      have hcat : (p.concat h_vw).IsPath := by
        refine Walk.IsPath.mk' ?_
        rw [Walk.support_concat, List.nodup_append]
        refine ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hnot hx
      have := hp_max (p.concat h_vw) hcat
      rw [Walk.length_concat] at this
      omega
    have hvw_not_edges : s(v, w) ∉ p.edges := by
      intro hmem
      have hmem' : s(v, w) ∈ (Walk.cons h_vp q').edges := by
        rw [← hrev, Walk.edges_reverse, List.mem_reverse]; exact hmem
      exact hw_ne_prev (eq_of_mem_edges_cons_isPath hrev_path' hmem')
    have hw_eq_u : w = u := by
      by_contra hwu
      have hwv : w ≠ v := h_vw.ne.symm
      obtain ⟨x, y, hxy, hxw, hyw⟩ := exists_two_edges_of_internal p hp hw_supp hwu hwv
      have hvx : v ≠ x := fun h => by subst h; exact hvw_not_edges hxw
      have hvy : v ≠ y := fun h => by subst h; exact hvw_not_edges hyw
      have hsub : ({x, y, v} : Finset W) ⊆ B.neighborFinset w := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact (Walk.adj_of_mem_edges p hxw).symm
        · exact (Walk.adj_of_mem_edges p hyw).symm
        · exact h_vw.symm
      have hcard3 : ({x, y, v} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hvy)]
        simp [hxy, Ne.symm hvx]
      have hle : ({x, y, v} : Finset W).card ≤ (B.neighborFinset w).card :=
        Finset.card_le_card hsub
      rw [hcard3, card_neighborFinset_eq_degree, hDeg w] at hle
      omega
    subst hw_eq_u
    let c : B.Walk v v := Walk.cons h_vw p
    have hc_cyc : c.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
      · rw [Walk.edges_cons, List.nodup_cons]
        exact ⟨hvw_not_edges, hp.edges_nodup⟩
      · rw [Walk.support_cons, List.tail_cons]
        exact hp.support_nodup
    have hclosed : ∀ {x y : W}, x ∈ c.support → B.Adj x y →
        s(x, y) ∈ c.edges ∧ y ∈ c.support := by
      intro x y hx hxy
      have htwo : ∃ a b : W, a ≠ b ∧ s(a, x) ∈ c.edges ∧ s(b, x) ∈ c.edges := by
        have hx_p : x ∈ p.support := by
          rw [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | h
          · exact Walk.end_mem_support p
          · exact h
        by_cases hxv : x = v
        · subst hxv
          refine ⟨prev, w, Ne.symm hw_ne_prev, ?_, ?_⟩
          · rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ (by rw [Sym2.eq_swap]; exact hvp_mem)
          · rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
        · by_cases hxw : x = w
          · subst hxw
            cases hp_eq : p with
            | nil =>
              have := congrArg Walk.length hp_eq
              simp only [Walk.length_nil] at this; omega
            | @cons _ nxt _ h_wn p'' =>
              have hne_nv : nxt ≠ v := by
                intro h; subst h; apply hvw_not_edges
                rw [hp_eq, Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
              refine ⟨nxt, v, hne_nv, ?_, ?_⟩
              · rw [Walk.edges_cons]
                refine List.mem_cons_of_mem _ ?_
                rw [hp_eq, Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
              · rw [Walk.edges_cons]; exact List.mem_cons_self
          · obtain ⟨a, b, hab, ha, hb⟩ := exists_two_edges_of_internal p hp hx_p hxw hxv
            exact ⟨a, b, hab, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
      obtain ⟨a, b, hab, hax, hbx⟩ := htwo
      have hsub : ({a, b} : Finset W) ⊆ B.neighborFinset x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact (Walk.adj_of_mem_edges c hax).symm
        · exact (Walk.adj_of_mem_edges c hbx).symm
      have heq_nb : ({a, b} : Finset W) = B.neighborFinset x :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hDeg x])
      have hy_ab : y ∈ ({a, b} : Finset W) := by
        rw [heq_nb, mem_neighborFinset]; exact hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_ab
      rcases hy_ab with rfl | rfl
      · exact ⟨by rw [Sym2.eq_swap]; exact hax, Walk.fst_mem_support_of_mem_edges c hax⟩
      · exact ⟨by rw [Sym2.eq_swap]; exact hbx, Walk.fst_mem_support_of_mem_edges c hbx⟩
    have hsupp_all : ∀ z : W, z ∈ c.support := by
      have hwalk : ∀ {a b : W} (q : B.Walk a b), a ∈ c.support → b ∈ c.support := by
        intro a b q
        induction q with
        | nil => exact id
        | cons h_ab q' ih => intro ha; exact ih (hclosed ha h_ab).2
      intro z
      obtain ⟨q⟩ := hConn v z
      exact hwalk q (Walk.start_mem_support c)
    have hedge_all : c.toSubgraph.edgeSet = B.edgeSet := by
      ext e
      induction e using Sym2.ind with | _ x y =>
      rw [Walk.mem_edges_toSubgraph, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => Walk.adj_of_mem_edges c h, fun h => (hclosed (hsupp_all x) h).1⟩
    exact ⟨v, c, hc_cyc, hedge_all, hsupp_all⟩

/-- Every finite connected 2-regular graph satisfies `C5BlockReduction.PTree`. -/
theorem pTree_of_connected_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hConn : B.Connected) (hDeg : ∀ v : W, B.degree v = 2) :
    PTree B := by
  obtain ⟨_, c, hc, hedge, hsupp⟩ := isCycleGraph_of_connected_two_regular B hConn hDeg
  exact pTree_of_hamiltonianCycle c hc hedge hsupp

/-- **Every 2-connected graph with maximum degree `≤ 2` satisfies `C5BlockReduction.PTree`!** -/
theorem pTree_of_two_connected_max_deg_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hMax : ∀ v : W, B.degree v ≤ 2) :
    PTree B := by
  have hDeg : ∀ v : W, B.degree v = 2 := fun v =>
    le_antisymm (hMax v) (two_le_degree_of_isTwoConnected h2c v)
  exact pTree_of_connected_two_regular B h2c.2.1 hDeg

/-- **Unconditional Proof of Erdős Problem 583 for all connected graphs with `Δ(G) ≤ 2`.** -/
theorem erdos_583_of_max_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hMax : ∀ v : V, G.degree v ≤ 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  refine erdos_583_of_pTree_blocks_local G hG ?_
  intro S hBlk
  refine pTree_of_two_connected_max_deg_le_two (G.induce (S : Set V)) hBlk.1 ?_
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hcard : ((G.induce (S : Set V)).neighborFinset v).card ≤ (G.neighborFinset v.1).card := by
    calc ((G.induce (S : Set V)).neighborFinset v).card
        = (((G.induce (S : Set V)).neighborFinset v).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborFinset v.1).card := by
          refine Finset.card_le_card ?_
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact (mem_neighborFinset G v.1 u.1).mpr ((mem_neighborFinset _ v u).mp hu)
  rw [card_neighborFinset_eq_degree] at hcard
  exact le_trans hcard (hMax v.1)

end Erdos583.C3Deg2Inline
