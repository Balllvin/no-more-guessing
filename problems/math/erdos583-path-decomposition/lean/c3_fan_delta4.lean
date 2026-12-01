import C6EvenExt
import C3Deg2Inline

/-!
# Erdős Problem 583 — Fan's Disjoint Pivot-Chain Theorem & Favaron–Kouider (`Δ ≤ 4`) Eulerian Reduction (Coworker 3)

Proves (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `partition_at_most_two_per_fiber`: Pure combinatorics lemma — any map `f : α → β` with fibers
   of size `≤ 2` on `B : Finset α` admits `A ⊆ B` with `Set.InjOn f A` and `(B \ A).card ≤ B.card / 2`.
2. `star_decomp_at_pivot`: Any star `{s(p, r) | r ∈ R}` at `p` decomposes into `(R.card + 1) / 2`
   edge-disjoint simple paths (`1`-edge or `2`-edge paths through `p`).
3. `fan_absorb_at_isolated_pivot`: Given a path list `L` in `G` avoiding vertex `p` and neighbors
   `B` of `p` with `∀ b ∈ B, 1 ≤ endCount L b`, absorbs ALL edges `{s(p, b) | b ∈ B}` using at most
   `(B.card / 2 + 1) / 2` new paths (and at most **`1` new path** whenever `B.card ≤ 4`!).
4. `fan_disjoint_pivot_chains` (**Full Fan 2005 Addible / Disjoint Pivot-Chain Theorem**):
   Given ANY pairwise edge-disjoint path list `L` (even with paths passing through `p`!),
   pivot `p`, uncovered neighbors `B` of `p`, and `∀ v ≠ p, 1 ≤ endCount L v`, simultaneously
   executes `≥ (B.card + 1) / 2` disjoint pivot chains (0 new paths) and covers the remaining
   `≤ B.card / 2` edges in at most `(B.card / 2 + 1) / 2` new paths (`≤ 1` new path for `B.card ≤ 4`!).
5. `erdos_583_eulerian_delta_le_four` (**Favaron–Kouider 1988 Reduction**):
   For any 2-connected Eulerian graph `G` with `Δ(G) ≤ 4`: if `Δ ≤ 2` then unconditional via
   `C3Deg2Inline`; if `∃ v, G.degree v = 4` and `G - v` decomposes into `≤ (|V| - 1) / 2` paths,
   then `G` decomposes into `≤ ⌈|V| / 2⌉` edge-disjoint simple paths!
-/

set_option linter.style.moduleDocstring false
set_option linter.style.existsImplication false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction Erdos583.C5BlockExt
  Erdos583.C6AllOdd Erdos583.C3Deg2Inline

namespace Erdos583.C3FanDelta4

/-! ## 1. Pure Fiber Partition & Star Path Decomposition -/

/-- If `f` has fibers of size `≤ 2` on `B : Finset α`, then there is a subset `A ⊆ B` on which
`f` is injective with `(B \ A).card ≤ B.card / 2`. -/
lemma partition_at_most_two_per_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (f : α → β)
    (hfib : ∀ i : β, (B.filter (fun x => f x = i)).card ≤ 2) :
    ∃ A : Finset α, A ⊆ B ∧ Set.InjOn f A ∧ (B \ A).card ≤ B.card / 2 := by
  classical
  have hex : ∀ i : {y : β // y ∈ B.image f}, ∃ x : α, x ∈ B ∧ f x = i.val := fun i =>
    Finset.mem_image.mp i.property
  choose rep hrep using hex
  let A : Finset α := (B.image f).attach.image rep
  have hA_sub : A ⊆ B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (hrep i).1
  have hrep_inj : Function.Injective rep := by
    intro i j hij
    have hi := (hrep i).2
    have hj := (hrep j).2
    rw [hij] at hi
    exact Subtype.ext (hi.symm.trans hj)
  have hA_inj : Set.InjOn f A := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have hi := (hrep i).2
    have hj := (hrep j).2
    have hij : i = j := Subtype.ext (hi.symm.trans (hxy.trans hj))
    subst hij; rfl
  have hA_card : A.card = (B.image f).card := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_attach]
  have hB_le : B.card ≤ 2 * (B.image f).card := by
    calc B.card
        = ∑ i ∈ B.image f, (B.filter (fun x => f x = i)).card :=
          Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem f hx)
      _ ≤ ∑ _i ∈ B.image f, 2 := Finset.sum_le_sum (fun i _ => hfib i)
      _ = 2 * (B.image f).card := by simp [Nat.mul_comm]
  have hsdiff : (B \ A).card = B.card - A.card := Finset.card_sdiff_of_subset hA_sub
  refine ⟨A, hA_sub, hA_inj, ?_⟩
  omega

/-- Any star `{s(p, r) | r ∈ R}` at pivot `p` decomposes into `(R.card + 1) / 2` pairwise
edge-disjoint simple paths (`1`-edge or `2`-edge paths through `p`). -/
lemma star_decomp_at_pivot {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (p : V) (R : Finset V) (hadj : ∀ r ∈ R, G.Adj p r) :
    ∃ L : List (PathPiece G),
      PairwiseEdgeDisj L ∧
      edgeUnion L = {e | ∃ r ∈ R, e = s(p, r)} ∧
      L.length = (R.card + 1) / 2 := by
  suffices ∀ (n : ℕ) (R : Finset V), R.card = n → (∀ r ∈ R, G.Adj p r) →
      ∃ L : List (PathPiece G),
        PairwiseEdgeDisj L ∧
        edgeUnion L = {e | ∃ r ∈ R, e = s(p, r)} ∧
        L.length = (n + 1) / 2 by
    exact this R.card R rfl hadj
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hcard hR
    rcases n with _ | _ | m
    · have hRe : R = ∅ := Finset.card_eq_zero.mp hcard
      subst hRe
      refine ⟨[], by simp [PairwiseEdgeDisj], ?_, rfl⟩
      ext e; simp [edgeUnion]
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
      subst hr
      have hpr : G.Adj p r := hR r (Finset.mem_singleton_self r)
      let P : PathPiece G :=
        ⟨p, r, Walk.cons hpr Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hpr.ne]), hpr.ne⟩
      refine ⟨[P], by simp [PairwiseEdgeDisj], ?_, rfl⟩
      ext e
      simp only [edgeUnion, List.mem_singleton, Set.iUnion_iUnion_eq_left, P,
        Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, Finset.mem_singleton,
        exists_eq_left, Set.mem_ofPred_eq]
    · obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      let R' := (R.erase r₁).erase r₂
      have hr2' : r₂ ∈ R.erase r₁ := Finset.mem_erase.mpr ⟨hr12.symm, hr₂⟩
      have hR'_card : R'.card = m := by
        rw [Finset.card_erase_of_mem hr2', Finset.card_erase_of_mem hr₁]; omega
      have hR'_adj : ∀ r ∈ R', G.Adj p r := fun r hr =>
        hR r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
      obtain ⟨L', hpd', hu', hlen'⟩ := ih m (by omega) R' hR'_card hR'_adj
      have hpr1 : G.Adj p r₁ := hR r₁ hr₁
      have hpr2 : G.Adj p r₂ := hR r₂ hr₂
      let w : G.Walk r₁ r₂ := Walk.cons hpr1.symm (Walk.cons hpr2 Walk.nil)
      have hw : w.IsPath :=
        Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hpr2.ne]))
          (by simp [hpr1.ne.symm, hr12])
      let P : PathPiece G := ⟨r₁, r₂, w, hw, hr12⟩
      have hP_edge : P.walk.toSubgraph.edgeSet = {s(p, r₁), s(p, r₂)} := by
        ext e
        simp only [P, w, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [Sym2.eq_swap (a := r₁) (b := p)]
      have hdisj : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L') := by
        rw [hP_edge, hu', Set.disjoint_left]
        rintro e heP ⟨r, hr, rfl⟩
        have hr_ne1 : r ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
        have hr_ne2 : r ≠ r₂ := (Finset.mem_erase.mp hr).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heP
        rcases heP with heq | heq
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hr_ne1 h
          · exact hpr1.ne h
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hr_ne2 h
          · exact hpr2.ne h
      refine ⟨P :: L', ?_, ?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        exact ⟨fun Q hQ => hdisj.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩), hpd'⟩
      · rw [edgeUnion_cons, hP_edge, hu']
        ext e
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ((rfl | rfl) | ⟨r, hr, rfl⟩)
          · exact ⟨r₁, hr₁, rfl⟩
          · exact ⟨r₂, hr₂, rfl⟩
          · exact ⟨r, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr), rfl⟩
        · rintro ⟨r, hr, rfl⟩
          by_cases h1 : r = r₁
          · subst h1; left; left; rfl
          · by_cases h2 : r = r₂
            · subst h2; left; right; rfl
            · right; exact ⟨r, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hr⟩⟩, rfl⟩
      · simp [hlen']; omega

/-- Helper: append two edge-disjoint `PathPiece` lists. -/
private lemma pairwiseEdgeDisj_append {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)}
    (h₁ : PairwiseEdgeDisj L₁) (h₂ : PairwiseEdgeDisj L₂)
    (hdisj : Disjoint (edgeUnion L₁) (edgeUnion L₂)) :
    PairwiseEdgeDisj (L₁ ++ L₂) := by
  rw [PairwiseEdgeDisj, List.pairwise_append]
  exact ⟨h₁, h₂, fun P hP Q hQ =>
    hdisj.mono (fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩)
      (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩)⟩

/-- Helper: extend a single `PathPiece` `Q` avoiding `p` by an edge `(a, p)` at its endpoint `a`. -/
private lemma extend_piece_at_end {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {p a : V} (ha : a = Q.fst ∨ a = Q.snd)
    (hpa : G.Adj p a) (hp_not : p ∉ Q.walk.support) :
    ∃ Q' : PathPiece G,
      Q'.walk.toSubgraph.edgeSet = insert s(p, a) Q.walk.toSubgraph.edgeSet := by
  obtain ⟨Q₁, hQ₁_snd, hQ₁_edge, hQ₁_supp⟩ := orient_snd Q a ha
  have hp_not1 : p ∉ Q₁.walk.support := by rwa [hQ₁_supp.1]
  have hQ₁_path : (Q₁.walk.concat (hQ₁_snd.symm ▸ hpa.symm)).IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_concat, List.nodup_append]
    refine ⟨Q₁.isPath.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact hp_not1 hx
  have hne : Q₁.fst ≠ p := fun h => hp_not1 (h ▸ Walk.start_mem_support Q₁.walk)
  refine ⟨⟨Q₁.fst, p, Q₁.walk.concat (hQ₁_snd.symm ▸ hpa.symm), hQ₁_path, hne⟩, ?_⟩
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
    List.mem_append, List.mem_singleton, Set.mem_insert_iff]
  rw [← Walk.mem_edges_toSubgraph Q₁.walk, hQ₁_edge, Walk.mem_edges_toSubgraph,
    hQ₁_snd, Sym2.eq_swap (a := a) (b := p)]
  tauto

/-! ## 2. Version A: Fan Absorption at an Isolated Pivot (`p ∉ V(P)` for all `P ∈ L`) -/

/-- **Fan Absorption at an Isolated Pivot (`G - p` case):**
Given any pairwise edge-disjoint path list `L` avoiding `p` (`∀ P ∈ L, p ∉ P.walk.support`) and
a set `B` of neighbors of `p` with `∀ b ∈ B, 1 ≤ endCount L b`, ALL edges `{s(p, b) | b ∈ B}`
are absorbed into `L` using at most `(B.card / 2 + 1) / 2` new paths!
(No assumption on vertices outside `B`!) -/
theorem fan_absorb_at_isolated_pivot {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (hp_out : ∀ P ∈ L, p ∉ P.walk.support)
    (B : Finset V) (hadj : ∀ b ∈ B, G.Adj p b)
    (hend : ∀ b ∈ B, 1 ≤ endCount L b) :
    ∃ L' : List (PathPiece G),
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ b ∈ B, e = s(p, b)} ∧
      L'.length ≤ L.length + (B.card / 2 + 1) / 2 := by
  classical
  -- Step 1: For each `b ∈ B`, choose a path index `idx b : Fin L.length` with `b` an endpoint!
  have hex_idx : ∀ b : V, ∃ i : ℕ, (b ∈ B → ∃ hi : i < L.length, b = (L[i]'hi).fst ∨ b = (L[i]'hi).snd) := by
    intro b
    by_cases hb : b ∈ B
    · have hpos : 0 < L.countP (fun P => decide (b = P.fst ∨ b = P.snd)) := by
        have := hend b hb; unfold endCount at this; omega
      obtain ⟨P, hPL, hPb⟩ := List.countP_pos_iff.mp hpos
      rw [List.mem_iff_getElem] at hPL
      rcases hPL with ⟨i, hi, rfl⟩
      exact ⟨i, fun _ => ⟨hi, of_decide_eq_true hPb⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose idx hidx using hex_idx
  -- Every fiber of `idx` on `B` has size `≤ 2` (subset of `{L[i].fst, L[i].snd}`).
  have hfib : ∀ i : ℕ, (B.filter (fun b => idx b = i)).card ≤ 2 := by
    intro i
    by_cases hi : i < L.length
    · have hsub : B.filter (fun b => idx b = i) ⊆ {(L[i]'hi).fst, (L[i]'hi).snd} := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbB, hbi⟩
        obtain ⟨hi', hend_b⟩ := hidx b hbB
        simp only [Finset.mem_insert, Finset.mem_singleton]
        subst hbi
        exact hend_b
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    · have hemp : B.filter (fun b => idx b = i) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hbB hbi
        obtain ⟨hi', _⟩ := hidx b hbB
        omega
      rw [hemp]; simp
  obtain ⟨A, hA_sub, hA_inj, hR_card⟩ := partition_at_most_two_per_fiber B idx hfib
  -- Step 2: Simultaneously extend each distinct `L[idx a]` (`a ∈ A`) by edge `(a, p)`.
  have hnot_in_L : ∀ b ∈ B, s(p, b) ∉ edgeUnion L := by
    intro b _ hm
    rcases Set.mem_iUnion₂.mp hm with ⟨P, hPL, heP⟩
    have hp_supp : p ∈ P.walk.support :=
      Walk.fst_mem_support_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph P.walk).mp heP)
    exact hp_out P hPL hp_supp
  have hex_new : ∀ i : Fin L.length, ∃ Q' : PathPiece G,
      (∀ a ∈ A, idx a = i.val → Q'.walk.toSubgraph.edgeSet =
          insert s(p, a) (L[i.val]).walk.toSubgraph.edgeSet) ∧
      ((∀ a ∈ A, idx a ≠ i.val) → Q' = L[i.val]) := by
    intro i
    by_cases hex : ∃ a ∈ A, idx a = i.val
    · rcases hex with ⟨a, haA, hai⟩
      have haB : a ∈ B := hA_sub haA
      obtain ⟨hi', ha_end⟩ := hidx a haB
      have ha_end' : a = (L[i.val]).fst ∨ a = (L[i.val]).snd := by
        have : L[idx a]'hi' = L[i.val] := by congr 1
        rwa [← this]
      obtain ⟨Q', hQ'⟩ := extend_piece_at_end L[i.val] ha_end' (hadj a haB) (hp_out _ (List.getElem_mem i.isLt))
      refine ⟨Q', ?_, fun hall => absurd hai (hall a haA)⟩
      intro a' ha'A ha'i
      have haeq : a' = a := hA_inj ha'A haA (ha'i.trans hai.symm)
      subst haeq; exact hQ'
    · push Not at hex
      exact ⟨L[i.val], fun a haA hai => absurd hai (hex a haA), fun _ => rfl⟩
  choose fQ hfQ using hex_new
  let L₁ : List (PathPiece G) := List.ofFn fQ
  have hL₁_len : L₁.length = L.length := List.length_ofFn
  have hget_L₁ : ∀ (k : ℕ) (hk : k < L₁.length), L₁[k]'hk = fQ ⟨k, hL₁_len ▸ hk⟩ :=
    fun k hk => List.getElem_ofFn hk
  have hL₁_disj : PairwiseEdgeDisj L₁ := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hget_L₁ i hi, hget_L₁ j hj, Set.disjoint_left]
    intro e hei hej
    have hdisj_orig : Disjoint (L[i]'(by omega)).walk.toSubgraph.edgeSet (L[j]'(by omega)).walk.toSubgraph.edgeSet :=
      List.pairwise_iff_getElem.mp hL i j (by omega) (by omega) hij
    have hcase : ∀ (k : Fin L.length), e ∈ (fQ k).walk.toSubgraph.edgeSet →
        e ∈ (L[k.val]).walk.toSubgraph.edgeSet ∨ ∃ a ∈ A, idx a = k.val ∧ e = s(p, a) := by
      intro k hk
      by_cases hex : ∃ a ∈ A, idx a = k.val
      · rcases hex with ⟨a, haA, hak⟩
        rw [(hfQ k).1 a haA hak, Set.mem_insert_iff] at hk
        rcases hk with rfl | hk'
        · exact Or.inr ⟨a, haA, hak, rfl⟩
        · exact Or.inl hk'
      · push Not at hex
        rw [(hfQ k).2 hex] at hk
        exact Or.inl hk
    rcases hcase ⟨i, hL₁_len ▸ hi⟩ hei with hi_orig | ⟨a₁, ha₁A, ha₁i, rfl⟩
    · rcases hcase ⟨j, hL₁_len ▸ hj⟩ hej with hj_orig | ⟨a₂, ha₂A, _, rfl⟩
      · exact Set.disjoint_left.mp hdisj_orig hi_orig hj_orig
      · exact hnot_in_L a₂ (hA_sub ha₂A) (Set.mem_iUnion₂.mpr ⟨L[i]'(by omega), List.getElem_mem (by omega), hi_orig⟩)
    · rcases hcase ⟨j, hL₁_len ▸ hj⟩ hej with hj_orig | ⟨a₂, ha₂A, ha₂j, heq⟩
      · exact hnot_in_L a₁ (hA_sub ha₁A) (Set.mem_iUnion₂.mpr ⟨L[j]'(by omega), List.getElem_mem (by omega), hj_orig⟩)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, haeq⟩ | ⟨hpa, _⟩
        · subst haeq; dsimp only at ha₁i ha₂j; omega
        · exact (hadj a₂ (hA_sub ha₂A)).ne hpa
  have hL₁_union : edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ A, e = s(p, a)} := by
    ext e
    simp only [edgeUnion, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨Q, hQ, heQ⟩
      rw [List.mem_iff_getElem] at hQ
      rcases hQ with ⟨i, hi, rfl⟩
      rw [hget_L₁ i hi] at heQ
      by_cases hex : ∃ a ∈ A, idx a = i
      · rcases hex with ⟨a, haA, hai⟩
        rw [(hfQ ⟨i, hL₁_len ▸ hi⟩).1 a haA hai, Set.mem_insert_iff] at heQ
        rcases heQ with rfl | heL
        · exact Or.inr ⟨a, haA, rfl⟩
        · exact Or.inl ⟨L[i]'(by omega), List.getElem_mem (by omega), heL⟩
      · push Not at hex
        rw [(hfQ ⟨i, hL₁_len ▸ hi⟩).2 hex] at heQ
        exact Or.inl ⟨L[i]'(by omega), List.getElem_mem (by omega), heQ⟩
    · rintro (⟨P, hPL, heP⟩ | ⟨a, haA, rfl⟩)
      · rw [List.mem_iff_getElem] at hPL
        rcases hPL with ⟨i, hi, rfl⟩
        refine ⟨fQ ⟨i, hi⟩, by simp [L₁], ?_⟩
        by_cases hex : ∃ a ∈ A, idx a = i
        · rcases hex with ⟨a, haA, hai⟩
          rw [(hfQ ⟨i, hi⟩).1 a haA hai]; exact Set.mem_insert_of_mem _ heP
        · push Not at hex
          rw [(hfQ ⟨i, hi⟩).2 hex]; exact heP
      · obtain ⟨hi, _⟩ := hidx a (hA_sub haA)
        refine ⟨fQ ⟨idx a, hi⟩, by simp [L₁], ?_⟩
        rw [(hfQ ⟨idx a, hi⟩).1 a haA rfl]; exact Set.mem_insert _ _
  -- Step 3: Decompose the remaining star `R := B \ A` into `(R.card + 1) / 2` paths and append!
  let R := B \ A
  obtain ⟨L₂, hL₂_disj, hL₂_union, hL₂_len⟩ :=
    star_decomp_at_pivot p R (fun r hr => hadj r (Finset.mem_sdiff.mp hr).1)
  have hdisj_12 : Disjoint (edgeUnion L₁) (edgeUnion L₂) := by
    rw [hL₁_union, hL₂_union, Set.disjoint_left]
    rintro e (heL | ⟨a, haA, rfl⟩) ⟨r, hrR, heq⟩
    · rw [heq] at heL
      exact hnot_in_L r (Finset.mem_sdiff.mp hrR).1 heL
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · subst h; exact (Finset.mem_sdiff.mp hrR).2 haA
      · exact (hadj r (Finset.mem_sdiff.mp hrR).1).ne h
  refine ⟨L₁ ++ L₂, pairwiseEdgeDisj_append hL₁_disj hL₂_disj hdisj_12, ?_, ?_⟩
  · rw [C5BlockReduction.edgeUnion_append, hL₁_union, hL₂_union]
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((heL | ⟨a, haA, rfl⟩) | ⟨r, hrR, rfl⟩)
      · exact Or.inl heL
      · exact Or.inr ⟨a, hA_sub haA, rfl⟩
      · exact Or.inr ⟨r, (Finset.mem_sdiff.mp hrR).1, rfl⟩
    · rintro (heL | ⟨b, hbB, rfl⟩)
      · exact Or.inl (Or.inl heL)
      · by_cases hbA : b ∈ A
        · exact Or.inl (Or.inr ⟨b, hbA, rfl⟩)
        · exact Or.inr ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbA⟩, rfl⟩
  · rw [List.length_append, hL₁_len, hL₂_len]
    dsimp only [R]
    omega

/-- Specialization of `fan_absorb_at_isolated_pivot` for `|B| ≤ 4`: at most **1** new path! -/
theorem fan_absorb_isolated_le_four {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (hp_out : ∀ P ∈ L, p ∉ P.walk.support)
    (B : Finset V) (hB4 : B.card ≤ 4) (hadj : ∀ b ∈ B, G.Adj p b)
    (hend : ∀ b ∈ B, 1 ≤ endCount L b) :
    ∃ L' : List (PathPiece G),
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ b ∈ B, e = s(p, b)} ∧
      L'.length ≤ L.length + 1 := by
  obtain ⟨L', hpd, hu, hlen⟩ := fan_absorb_at_isolated_pivot L hL p hp_out B hadj hend
  exact ⟨L', hpd, hu, by omega⟩

/-! ## 3. Version B: Full General Fan Disjoint Pivot-Chain Theorem (Paths May Pass Through `p`!) -/

/-- Strengthened `absorb_chain` that also tracks exact index-level preservation:
- every path index `j` NOT in the chain (`∀ i, idx i ≠ j`) is **completely unchanged** (`L'[j] = L[j]`),
- every path index `j` NOT equal to the sink `idx (Fin.last m)` preserves `IsFirstStepFrom` for
  every endpoint `z` not in `range w`!
This allows executing arbitrarily many vertex-disjoint chains with distinct sink paths sequentially
without any interference! -/
private theorem absorb_chain_tracking {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (m : ℕ) :
    ∀ (L : List (PathPiece G)) (_hL : PairwiseEdgeDisj L)
      (p : V) (w : Fin (m + 1) → V) (idx : Fin (m + 1) → Fin L.length),
      Function.Injective w →
      (∀ i, w i ≠ p) →
      G.Adj p (w 0) →
      s(p, w 0) ∉ edgeUnion L →
      (∀ i : Fin (m + 1), w i = (L[idx i]).fst ∨ w i = (L[idx i]).snd) →
      (∀ (i : Fin m), IsFirstStepFrom (L[idx i.castSucc]) p (w i.castSucc) (w i.succ)) →
      p ∉ (L[idx (Fin.last m)]).walk.support →
      ∃ L' : List (PathPiece G),
        ∃ hlen : L'.length = L.length,
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
        (∀ j : Fin L.length, (∀ i, idx i ≠ j) → L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val]) ∧
        (∀ (j : Fin L.length) (z u : V), j ≠ idx (Fin.last m) → (∀ i, z ≠ w i) →
          (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
          IsFirstStepFrom (L[j.val]) p z u →
          (z = (L'[j.val]'(hlen.symm ▸ j.isLt)).fst ∨ z = (L'[j.val]'(hlen.symm ▸ j.isLt)).snd) ∧
          IsFirstStepFrom (L'[j.val]'(hlen.symm ▸ j.isLt)) p z u) := by
  induction m with
  | zero =>
    intro L hL p w idx _ hne_p hadj hnot hends _ hp_not
    let i0 : Fin L.length := idx 0
    obtain ⟨Q', hQ'_edge⟩ := extend_piece_at_end L[i0.val] (hends 0) hadj hp_not
    let L' := L.set i0.val Q'
    have hlen : L'.length = L.length := List.length_set
    have hpd' : PairwiseEdgeDisj L' :=
      pairwiseEdgeDisj_set hL i0 Q' (fun j hj => by
        rw [hQ'_edge, Set.disjoint_insert_left]
        refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hlt).symm
        · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hgt)
    have hu' : edgeUnion L' = insert s(p, w 0) (edgeUnion L) := by
      have hset := edgeUnion_set L i0 Q' hL
      have hmem0 : (L[i0.val]).walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun e he => Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, he⟩
      ext e
      rw [hset, hQ'_edge]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
      constructor
      · rintro ((rfl | he0) | ⟨heL, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (hmem0 he0)
        · exact Or.inr heL
      · rintro (rfl | heL)
        · exact Or.inl (Or.inl rfl)
        · by_cases he0 : e ∈ (L[i0.val]).walk.toSubgraph.edgeSet
          · exact Or.inl (Or.inr he0)
          · exact Or.inr ⟨heL, he0⟩
    refine ⟨L', hlen, hpd', hu', ?_, ?_⟩
    · intro j hj
      have hne : j.val ≠ i0.val := fun h => hj 0 (Fin.ext h.symm)
      exact List.getElem_set_ne hne.symm _
    · intro j z u hj _ hze hfs
      have hne : j.val ≠ i0.val := Fin.val_ne_of_ne hj
      have hget : L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val] := List.getElem_set_ne hne.symm _
      rw [hget]; exact ⟨hze, hfs⟩
  | succ m ih =>
    intro L hL p w idx hwinj hne_p hadj hnot hends hsteps hp_not
    let i0 : Fin L.length := idx 0
    have hstep0 : IsFirstStepFrom (L[i0.val]) p (w 0) (w 1) := hsteps 0
    have hnot_i0 : s(p, w 0) ∉ (L[i0.val]).walk.toSubgraph.edgeSet :=
      fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, hm⟩)
    obtain ⟨z₀, Q', hQ_ends, hQ'_fst, hQ'_snd, hQ'_supp, hQ'_edge, hQ'_keep⟩ :=
      flip_half_path (L[i0.val]) hstep0 hadj hnot_i0
    let L₁ := L.set i0.val Q'
    have hlen1 : L₁.length = L.length := List.length_set
    have hpw1_orig : s(p, w 1) ∈ (L[i0.val]).walk.toSubgraph.edgeSet :=
      isFirstStepFrom_edge_mem hstep0
    have hL₁_disj : PairwiseEdgeDisj L₁ :=
      pairwiseEdgeDisj_set hL i0 Q' (fun j hj => by
        rw [hQ'_edge, Set.disjoint_insert_left]
        refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
        have hd : Disjoint (L[i0.val]).walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hlt).symm
          · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hgt
        exact hd.mono_left Set.sdiff_subset)
    have hpw1_not_L₁ : s(p, w 1) ∉ edgeUnion L₁ := by
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      rintro ((heq | ⟨_, hne⟩) | ⟨_, hnot0⟩)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h10⟩ | ⟨h1p, _⟩
        · exact absurd (congrArg Fin.val (hwinj h10)) (by simp)
        · exact hne_p 0 h1p.symm
      · exact hne rfl
      · exact hnot0 hpw1_orig
    have hL₁_union : insert s(p, w 1) (edgeUnion L₁) = insert s(p, w 0) (edgeUnion L) := by
      have hmem0 : (L[i0.val]).walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun e he => Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, he⟩
      ext e
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | (rfl | ⟨he0, _⟩) | ⟨heL, _⟩)
        · exact Or.inr (hmem0 hpw1_orig)
        · exact Or.inl rfl
        · exact Or.inr (hmem0 he0)
        · exact Or.inr heL
      · rintro (rfl | heL)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · by_cases he1 : e = s(p, w 1)
          · exact Or.inl he1
          · by_cases he0 : e ∈ (L[i0.val]).walk.toSubgraph.edgeSet
            · exact Or.inr (Or.inl (Or.inr ⟨he0, he1⟩))
            · exact Or.inr (Or.inr ⟨heL, he0⟩)
    -- Helper: how `L₁` relates to `L` at any index `j` and vertex `z ≠ w 0`!
    have hL₁_pres : ∀ (j : Fin L.length) (z : V), z ≠ w 0 →
        (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
        (z = (L₁[j.val]'(hlen1.symm ▸ j.isLt)).fst ∨ z = (L₁[j.val]'(hlen1.symm ▸ j.isLt)).snd) ∧
        (∀ u, IsFirstStepFrom (L[j.val]) p z u → IsFirstStepFrom (L₁[j.val]'(hlen1.symm ▸ j.isLt)) p z u) := by
      intro j z hzw0 hze
      by_cases hj : j = i0
      · subst hj
        have hget : L₁[i0.val]'(hlen1.symm ▸ i0.isLt) = Q' := List.getElem_set_self _
        rw [hget]
        have hzz₀ : z = z₀ := by
          rcases hQ_ends with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;> rcases hze with h | h
          · rw [hf] at h; exact h
          · rw [hs] at h; exact absurd h hzw0
          · rw [hf] at h; exact absurd h hzw0
          · rw [hs] at h; exact h
        subst hzz₀
        exact ⟨Or.inl hQ'_fst.symm, fun u hfs => hQ'_keep u hfs⟩
      · have hget : L₁[j.val]'(hlen1.symm ▸ j.isLt) = L[j.val] :=
          List.getElem_set_ne (Fin.val_ne_of_ne hj).symm _
        rw [hget]
        exact ⟨hze, fun _ hfs => hfs⟩
    -- Build tail chain on `L₁` of length `m`!
    let w' : Fin (m + 1) → V := fun i => w i.succ
    let idx' : Fin (m + 1) → Fin L₁.length := fun i => ⟨(idx i.succ).val, hlen1.symm ▸ (idx i.succ).isLt⟩
    have hp_not_last : p ∉ (L₁[idx' (Fin.last m)]).walk.support := by
      change p ∉ (L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt)).walk.support
      by_cases hlast : idx (Fin.last (m + 1)) = i0
      · have hget : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) = Q' := by
          have : (idx (Fin.last (m + 1))).val = i0.val := congrArg Fin.val hlast
          simp only [L₁, this, List.getElem_set_self]
        rw [hget, hQ'_supp]
        have : L[i0.val] = L[(idx (Fin.last (m + 1))).val] := by
          have hval : i0.val = (idx (Fin.last (m + 1))).val := (congrArg Fin.val hlast).symm
          simp only [hval]
        rw [this]
        exact hp_not
      · rw [List.getElem_set_ne (Fin.val_ne_of_ne hlast).symm]
        exact hp_not
    have hadj1 : G.Adj p (w' 0) :=
      Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp hpw1_orig)
    obtain ⟨L', hlen2, hL'_disj, hL'_union, hL'_unch, hL'_pres⟩ :=
      ih L₁ hL₁_disj p w' idx'
        (fun a b h => Fin.succ_injective _ (hwinj h))
        (fun i => hne_p i.succ)
        hadj1
        hpw1_not_L₁
        (fun i => (hL₁_pres (idx i.succ) (w i.succ) (fun h => absurd (hwinj h) (Fin.succ_ne_zero i))
          (hends i.succ)).1)
        (fun i => (hL₁_pres (idx i.castSucc.succ) (w i.castSucc.succ)
          (fun h => absurd (hwinj h) (Fin.succ_ne_zero _)) (hends _)).2 (w i.succ.succ)
          (hsteps i.succ))
        hp_not_last
    refine ⟨L', hlen2.trans hlen1, hL'_disj, hL'_union.trans hL₁_union, ?_, ?_⟩
    · intro j hj
      have h1 : L'[j.val]'((hlen2.trans hlen1).symm ▸ j.isLt) = L₁[j.val]'(hlen1.symm ▸ j.isLt) :=
        hL'_unch ⟨j.val, hlen1.symm ▸ j.isLt⟩ (fun i h =>
          hj i.succ (Fin.ext (by simpa [idx'] using congrArg Fin.val h)))
      have h2 : L₁[j.val]'(hlen1.symm ▸ j.isLt) = L[j.val] :=
        List.getElem_set_ne (fun h => hj 0 (Fin.ext h)) _
      exact h1.trans h2
    · intro j z u hj hz hze hfs
      have h1 := hL₁_pres j z (hz 0) hze
      have hj' : (⟨j.val, hlen1.symm ▸ j.isLt⟩ : Fin L₁.length) ≠ idx' (Fin.last m) :=
        fun h => hj (Fin.ext (by simpa [idx'] using congrArg Fin.val h))
      exact hL'_pres ⟨j.val, hlen1.symm ▸ j.isLt⟩ z u hj' (fun i => hz i.succ) h1.1 (h1.2 u hfs)

/-- **Full General Fan (2005) Addible / Disjoint Pivot-Chain Theorem:**
Given ANY pairwise edge-disjoint path list `L` (paths may pass through `p`!), pivot `p`,
uncovered neighbors `B` of `p`, and `∀ v ≠ p, 1 ≤ endCount L v`, ALL edges `{s(p, b) | b ∈ B}`
are absorbed into `L` using at most `(B.card / 2 + 1) / 2` new paths!
(In particular, for `|B| ≤ 4`, at most **1** new path!) -/
theorem fan_disjoint_pivot_chains {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj p b)
    (hnot : ∀ b ∈ B, s(p, b) ∉ edgeUnion L)
    (hend_pos : ∀ v : V, v ≠ p → 1 ≤ endCount L v) :
    ∃ L' : List (PathPiece G),
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ b ∈ B, e = s(p, b)} ∧
      L'.length ≤ L.length + (B.card / 2 + 1) / 2 := by
  classical
  by_cases hBe : B = ∅
  · subst hBe
    refine ⟨L, hL, ?_, by simp⟩
    ext e; simp
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
  -- Step 1: Build global `idx` and partial-injective `step` on `U := {u : V // u ≠ p}`!
  let U := {u : V // u ≠ p}
  let u₀ : U := ⟨b₀, (hadj b₀ hb₀).ne.symm⟩
  have hex_idx : ∀ v : U, ∃ i : Fin L.length, v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hend_pos v.val v.property; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx
  have hex_step : ∀ v : U, ∃ o : Option U,
      (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
      (∃ w : U, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp v.property.symm
      exact ⟨some ⟨w, (isFirstStepFrom_ne hw).1.symm⟩, Or.inr ⟨⟨w, (isFirstStepFrom_ne hw).1.symm⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step
  have hB_not_range : ∀ (b : V) (hbB : b ∈ B) (v : U), step v ≠ some ⟨b, (hadj b hbB).ne.symm⟩ := by
    intro b hbB v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwb : w = ⟨b, (hadj b hbB).ne.symm⟩ := Option.some.inj h
      rw [hwb] at hfs
      exact hnot b hbB (Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w : U, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hnone, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hnone] at h1; cases h1
    · rcases hstep v₂ with ⟨hnone, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hnone] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd (isFirstStepFrom_edge_mem hfs1) (isFirstStepFrom_edge_mem hfs2)
  -- Step 2: Define `iter y k` for every `y : U` with `∀ v, step v ≠ some y`.
  let iter : U → ℕ → Option U := fun y k => Nat.rec (some y) (fun _ acc => acc.bind step) k
  have hiter_disj_or_eq : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (i j : ℕ) (u : U),
      iter ⟨b₁, (hadj b₁ hb₁).ne.symm⟩ i = some u →
      iter ⟨b₂, (hadj b₂ hb₂).ne.symm⟩ j = some u →
      b₁ = b₂ ∧ i = j := by
    intro b₁ b₂ hb₁ hb₂ i
    induction i with
    | zero =>
      intro j u hi hj
      have hu : u = ⟨b₁, (hadj b₁ hb₁).ne.symm⟩ := (Option.some.inj hi).symm
      subst hu
      cases j with
      | zero => exact ⟨congrArg Subtype.val (Option.some.inj hj).symm, rfl⟩
      | succ j' =>
        exfalso
        change (iter _ j').bind step = some _ at hj
        cases hprev : iter ⟨b₂, (hadj b₂ hb₂).ne.symm⟩ j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hB_not_range b₁ hb₁ v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = ⟨b₂, (hadj b₂ hb₂).ne.symm⟩ := (Option.some.inj hj).symm
        subst hu
        change (iter _ i').bind step = some _ at hi
        cases hprev : iter ⟨b₁, (hadj b₁ hb₁).ne.symm⟩ i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hB_not_range b₂ hb₂ v hi
      | succ j' =>
        change (iter _ i').bind step = some u at hi
        change (iter _ j').bind step = some u at hj
        cases h1 : iter ⟨b₁, (hadj b₁ hb₁).ne.symm⟩ i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter ⟨b₂, (hadj b₂ hb₂).ne.symm⟩ j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            obtain ⟨hb, hij⟩ := ih j' v₁ h1 h2
            exact ⟨hb, congrArg Nat.succ hij⟩
  -- Every `b ∈ B` reaches `none` in finite steps, giving length `mlen b` and chain `ch b`.
  have hex_chain : ∀ b : V, ∃ (m : ℕ) (w : Fin (m + 1) → U),
      ∀ hbB : b ∈ B,
        (∀ i : Fin (m + 1), iter ⟨b, (hadj b hbB).ne.symm⟩ i.val = some (w i)) ∧
        step (w (Fin.last m)) = none := by
    intro b
    by_cases hbB : b ∈ B
    · let y₀ : U := ⟨b, (hadj b hbB).ne.symm⟩
      have hex_none : ∃ k : ℕ, iter y₀ k = none := by
        refine Classical.byContradiction fun hall => ?_
        push Not at hall
        let N := Fintype.card U
        have hsome : ∀ i : Fin (N + 1), ∃ u, iter y₀ i.val = some u :=
          fun i => Option.ne_none_iff_exists'.mp (hall i.val)
        choose val hval using hsome
        obtain ⟨a, c, hac, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val (by simp [N])
        exact hac (Fin.ext (hiter_disj_or_eq hbB hbB a.val c.val (val a) (hval a) (heq ▸ hval c)).2)
      let kmin := @Nat.find (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_spec : iter y₀ kmin = none :=
        @Nat.find_spec (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_pos : 0 < kmin := by
        by_contra h0; have : kmin = 0 := by omega
        rw [this] at hkmin_spec; cases hkmin_spec
      let m := kmin - 1
      have hsome_le : ∀ i : Fin (m + 1), ∃ u : U, iter y₀ i.val = some u := fun i =>
        Option.ne_none_iff_exists'.mp
          (@Nat.find_min (fun n => iter y₀ n = none) (Classical.decPred _) hex_none i.val (by omega))
      choose w hw using hsome_le
      refine ⟨m, w, fun _ => ⟨hw, ?_⟩⟩
      have hlast : iter y₀ (m + 1) = none := by
        have hm1 : m + 1 = kmin := by omega
        rw [hm1]; exact hkmin_spec
      change (iter y₀ m).bind step = none at hlast
      have hwlast := hw (Fin.last m)
      simp only [Fin.val_last] at hwlast
      rw [hwlast, Option.bind_some] at hlast
      exact hlast
    · exact ⟨0, fun _ => u₀, fun h => absurd h hbB⟩
  choose mlen ch hch using hex_chain
  -- Step 3: Sink path index `sidx b := idx (ch b (Fin.last (mlen b)))` has fibers of size ≤ 2 on `B`!
  let sink : V → U := fun b => ch b (Fin.last (mlen b))
  let sidx : V → Fin L.length := fun b => idx (sink b)
  have hsink_inj : Set.InjOn sink B := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (hch b₁ hb₁).1 (Fin.last (mlen b₁))
    have h2 := (hch b₂ hb₂).1 (Fin.last (mlen b₂))
    dsimp only [sink] at heq
    rw [← heq] at h2
    exact (hiter_disj_or_eq hb₁ hb₂ _ _ (sink b₁) h1 h2).1
  have hfib : ∀ i : Fin L.length, (B.filter (fun b => sidx b = i)).card ≤ 2 := by
    intro i
    have hsub : (B.filter (fun b => sidx b = i)).image (fun b => (sink b).val) ⊆
        {(L[i.val]).fst, (L[i.val]).snd} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hbi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hend := hidx (sink b)
      have hget : L[(sidx b).val] = L[i.val] := by
        have hval : (sidx b).val = i.val := congrArg Fin.val hbi
        simp only [hval]
      change (sink b).val = (L[(sidx b).val]).fst ∨ (sink b).val = (L[(sidx b).val]).snd at hend
      rwa [hget] at hend
    have hval_inj : Set.InjOn (fun b => (sink b).val) (B.filter (fun b => sidx b = i)) := by
      intro b₁ hb₁ b₂ hb₂ heq
      exact hsink_inj (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 (Subtype.ext heq)
    calc (B.filter (fun b => sidx b = i)).card
        = ((B.filter (fun b => sidx b = i)).image (fun b => (sink b).val)).card :=
          (Finset.card_image_of_injOn hval_inj).symm
      _ ≤ ({(L[i.val]).fst, (L[i.val]).snd} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  obtain ⟨A, hA_sub, hA_inj, hR_card⟩ := partition_at_most_two_per_fiber B sidx hfib
  -- Helper: `p ∉ (L[sidx b]).walk.support` for every `b ∈ B`, so `sidx b` is NEVER an internal step index!
  have hp_not_sink : ∀ b ∈ B, p ∉ (L[sidx b]).walk.support := by
    intro b hbB
    have hnone := (hch b hbB).2
    rcases hstep (sink b) with ⟨_, hnot_p⟩ | ⟨_, hsome, _⟩
    · exact hnot_p
    · rw [hsome] at hnone; cases hnone
  -- Step 4: Execute all chains for `a ∈ A` sequentially via `absorb_chain_tracking`!
  -- Prove a clean induction on any `Nodup` sublist `T : List V` of `A`:
  have hexec_sub : ∀ (T : List V), T.Nodup → (∀ a ∈ T, a ∈ A) →
      ∃ L₁ : List (PathPiece G),
        ∃ hlen : L₁.length = L.length,
        PairwiseEdgeDisj L₁ ∧
        edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ T, e = s(p, a)} ∧
        (∀ a ∈ A, a ∉ T →
          (∀ i : Fin (mlen a + 1), (ch a i).val = (L₁[(idx (ch a i)).val]'(hlen.symm ▸ (idx (ch a i)).isLt)).fst ∨
                                   (ch a i).val = (L₁[(idx (ch a i)).val]'(hlen.symm ▸ (idx (ch a i)).isLt)).snd) ∧
          (∀ i : Fin (mlen a), IsFirstStepFrom (L₁[(idx (ch a i.castSucc)).val]'(hlen.symm ▸ (idx (ch a i.castSucc)).isLt))
                                 p (ch a i.castSucc).val (ch a i.succ).val) ∧
          p ∉ (L₁[(sidx a).val]'(hlen.symm ▸ (sidx a).isLt)).walk.support) := by
    intro T
    induction T with
    | nil =>
      intro _ _
      refine ⟨L, rfl, hL, by ext e; simp, ?_⟩
      intro a haA _
      have haB : a ∈ B := hA_sub haA
      refine ⟨fun i => hidx (ch a i), ?_, hp_not_sink a haB⟩
      intro i
      have hi1 := (hch a haB).1 i.castSucc
      have hi2 := (hch a haB).1 i.succ
      simp only [Fin.val_castSucc] at hi1
      change (iter ⟨a, (hadj a haB).ne.symm⟩ i.val).bind step = some (ch a i.succ) at hi2
      rw [hi1, Option.bind_some] at hi2
      rcases hstep (ch a i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
      · rw [hnone] at hi2; cases hi2
      · rw [hsome] at hi2
        have hw : w = ch a i.succ := Option.some.inj hi2
        rwa [← hw]
    | cons a₀ T ih =>
      intro hnd hTA
      rw [List.nodup_cons] at hnd
      have ha₀A : a₀ ∈ A := hTA a₀ List.mem_cons_self
      have ha₀B : a₀ ∈ B := hA_sub ha₀A
      obtain ⟨L₀, hlen₀, hL₀_disj, hL₀_union, hL₀_rem⟩ :=
        ih hnd.2 (fun a ha => hTA a (List.mem_cons_of_mem _ ha))
      obtain ⟨ha₀_ends, ha₀_steps, ha₀_sink_not⟩ := hL₀_rem a₀ ha₀A hnd.1
      have hch0_eq : (ch a₀ 0).val = a₀ := by
        have h0 := (hch a₀ ha₀B).1 0
        exact congrArg Subtype.val (Option.some.inj h0).symm
      have ha₀_not_L₀ : s(p, (ch a₀ 0).val) ∉ edgeUnion L₀ := by
        rw [hch0_eq, hL₀_union]
        rintro (hm | ⟨a, haT, heq⟩)
        · exact hnot a₀ ha₀B hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · subst h; exact hnd.1 haT
          · exact (hadj a (hA_sub (hTA a (List.mem_cons_of_mem _ haT)))).ne h
      let w₀ : Fin (mlen a₀ + 1) → V := fun i => (ch a₀ i).val
      let idx₀ : Fin (mlen a₀ + 1) → Fin L₀.length :=
        fun i => ⟨(idx (ch a₀ i)).val, hlen₀.symm ▸ (idx (ch a₀ i)).isLt⟩
      have hw₀_inj : Function.Injective w₀ := fun i j hij =>
        Fin.ext (hiter_disj_or_eq ha₀B ha₀B i.val j.val (ch a₀ i)
          ((hch a₀ ha₀B).1 i) (Subtype.ext hij ▸ (hch a₀ ha₀B).1 j)).2
      have hadj0 : G.Adj p (w₀ 0) := by dsimp only [w₀]; rw [hch0_eq]; exact hadj a₀ ha₀B
      obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_unch, hL₁_pres⟩ :=
        absorb_chain_tracking (mlen a₀) L₀ hL₀_disj p w₀ idx₀
          hw₀_inj (fun i => (ch a₀ i).property) hadj0
          ha₀_not_L₀ ha₀_ends ha₀_steps ha₀_sink_not
      refine ⟨L₁, hlen₁.trans hlen₀, hL₁_disj, ?_, ?_⟩
      · rw [hL₁_union, hL₀_union]
        have hch0_w0 : w₀ 0 = a₀ := hch0_eq
        rw [hch0_w0]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro (rfl | heL | ⟨a, haT, rfl⟩)
          · exact Or.inr ⟨a₀, Or.inl rfl, rfl⟩
          · exact Or.inl heL
          · exact Or.inr ⟨a, Or.inr haT, rfl⟩
        · rintro (heL | ⟨a, rfl | haT, rfl⟩)
          · exact Or.inr (Or.inl heL)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, haT, rfl⟩)
      · intro a haA ha_not_cons
        rw [List.mem_cons, not_or] at ha_not_cons
        have ha_ne_a₀ : a ≠ a₀ := ha_not_cons.1
        have haB : a ∈ B := hA_sub haA
        obtain ⟨ha_ends, ha_steps, ha_sink_not⟩ := hL₀_rem a haA ha_not_cons.2
        have hdisj_ch : ∀ (i : Fin (mlen a + 1)) (k : Fin (mlen a₀ + 1)), (ch a i).val ≠ w₀ k := by
          intro i k heq
          have := (hiter_disj_or_eq haB ha₀B i.val k.val (ch a i)
            ((hch a haB).1 i) (Subtype.ext heq ▸ (hch a₀ ha₀B).1 k)).1
          exact ha_ne_a₀ this
        -- Crucial: `sidx a` is NOT in `range idx₀` at all!
        have hsidx_not_in_idx₀ : ∀ k : Fin (mlen a₀ + 1), idx₀ k ≠ ⟨(sidx a).val, hlen₀.symm ▸ (sidx a).isLt⟩ := by
          intro k heq
          have heq' : idx (ch a₀ k) = sidx a := Fin.ext (by simpa [idx₀] using congrArg Fin.val heq)
          by_cases hlast : k = Fin.last (mlen a₀)
          · subst hlast
            exact ha_ne_a₀ (hA_inj haA ha₀A heq'.symm)
          · have hk_lt : k.val < mlen a₀ := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => hlast (Fin.ext h))
            have hk1 := (hch a₀ ha₀B).1 k
            have hk2 := (hch a₀ ha₀B).1 ⟨k.val + 1, by omega⟩
            change (iter _ k.val).bind step = some _ at hk2
            rw [hk1, Option.bind_some] at hk2
            rcases hstep (ch a₀ k) with ⟨hnone, _⟩ | ⟨_, _, hfs⟩
            · rw [hnone] at hk2; cases hk2
            · have hp_in : p ∈ (L[(idx (ch a₀ k)).val]).walk.support :=
                Walk.fst_mem_support_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
              have hget : L[(idx (ch a₀ k)).val] = L[(sidx a).val] := by
                have hval : (idx (ch a₀ k)).val = (sidx a).val := congrArg Fin.val heq'
                simp only [hval]
              rw [hget] at hp_in
              exact hp_not_sink a haB hp_in
        have hsidx_unch : L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt) =
            L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt) :=
          hL₁_unch ⟨(sidx a).val, hlen₀.symm ▸ (sidx a).isLt⟩ hsidx_not_in_idx₀
        have hstep_ne_sink₀ : ∀ (i : Fin (mlen a)),
            (⟨(idx (ch a i.castSucc)).val, hlen₀.symm ▸ (idx (ch a i.castSucc)).isLt⟩ : Fin L₀.length) ≠
              idx₀ (Fin.last (mlen a₀)) := by
          intro i heq
          have heq' : idx (ch a i.castSucc) = sidx a₀ := Fin.ext (by simpa [idx₀, sidx, sink] using congrArg Fin.val heq)
          have hk1 := (hch a haB).1 i.castSucc
          have hk2 := (hch a haB).1 i.succ
          simp only [Fin.val_castSucc] at hk1
          change (iter _ i.val).bind step = some _ at hk2
          rw [hk1, Option.bind_some] at hk2
          rcases hstep (ch a i.castSucc) with ⟨hnone, _⟩ | ⟨_, _, hfs0⟩
          · rw [hnone] at hk2; cases hk2
          · have hp_in : p ∈ (L[(idx (ch a i.castSucc)).val]).walk.support :=
              Walk.fst_mem_support_of_mem_edges _
                ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs0))
            have hget : L[(idx (ch a i.castSucc)).val] = L[(sidx a₀).val] := by
              have hval : (idx (ch a i.castSucc)).val = (sidx a₀).val := congrArg Fin.val heq'
              simp only [hval]
            rw [hget] at hp_in
            exact hp_not_sink a₀ ha₀B hp_in
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases hlast : i = Fin.last (mlen a)
          · subst hlast
            have h1 := ha_ends (Fin.last (mlen a))
            change (sink a).val = (L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt)).fst ∨
                   (sink a).val = (L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt)).snd at h1
            change (sink a).val = (L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt)).fst ∨
                   (sink a).val = (L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt)).snd
            rw [hsidx_unch]; exact h1
          · have hi_lt : i.val < mlen a := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
            let i' : Fin (mlen a) := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            exact (hL₁_pres ⟨(idx (ch a i'.castSucc)).val, hlen₀.symm ▸ (idx (ch a i'.castSucc)).isLt⟩
              (ch a i'.castSucc).val (ch a i'.succ).val (hstep_ne_sink₀ i') (hdisj_ch i'.castSucc)
              (ha_ends i'.castSucc) (ha_steps i')).1
        · intro i
          exact (hL₁_pres ⟨(idx (ch a i.castSucc)).val, hlen₀.symm ▸ (idx (ch a i.castSucc)).isLt⟩
            (ch a i.castSucc).val (ch a i.succ).val (hstep_ne_sink₀ i) (hdisj_ch i.castSucc)
            (ha_ends i.castSucc) (ha_steps i)).2
        · rw [hsidx_unch]; exact ha_sink_not
  -- Execute on `A.toList`!
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_union, _⟩ :=
    hexec_sub A.toList (Finset.nodup_toList A) (fun a ha => (Finset.mem_toList).mp ha)
  have hL₁_union' : edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ A, e = s(p, a)} := by
    rw [hL₁_union]; ext e; simp [Finset.mem_toList]
  -- Step 5: Decompose remaining `R := B \ A` into `(R.card + 1) / 2` star paths and append!
  let R := B \ A
  obtain ⟨L₂, hL₂_disj, hL₂_union, hL₂_len⟩ :=
    star_decomp_at_pivot p R (fun r hr => hadj r (Finset.mem_sdiff.mp hr).1)
  have hdisj_12 : Disjoint (edgeUnion L₁) (edgeUnion L₂) := by
    rw [hL₁_union', hL₂_union, Set.disjoint_left]
    rintro e (heL | ⟨a, haA, rfl⟩) ⟨r, hrR, heq⟩
    · rw [heq] at heL; exact hnot r (Finset.mem_sdiff.mp hrR).1 heL
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · subst h; exact (Finset.mem_sdiff.mp hrR).2 haA
      · exact (hadj r (Finset.mem_sdiff.mp hrR).1).ne h
  refine ⟨L₁ ++ L₂, pairwiseEdgeDisj_append hL₁_disj hL₂_disj hdisj_12, ?_, ?_⟩
  · rw [C5BlockReduction.edgeUnion_append, hL₁_union', hL₂_union]
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((heL | ⟨a, haA, rfl⟩) | ⟨r, hrR, rfl⟩)
      · exact Or.inl heL
      · exact Or.inr ⟨a, hA_sub haA, rfl⟩
      · exact Or.inr ⟨r, (Finset.mem_sdiff.mp hrR).1, rfl⟩
    · rintro (heL | ⟨b, hbB, rfl⟩)
      · exact Or.inl (Or.inl heL)
      · by_cases hbA : b ∈ A
        · exact Or.inl (Or.inr ⟨b, hbA, rfl⟩)
        · exact Or.inr ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbA⟩, rfl⟩
  · rw [List.length_append, hL₁_len, hL₂_len]
    dsimp only [R]
    omega

/-- Specialization of `fan_disjoint_pivot_chains` for `|B| ≤ 4`: at most **1** new path! -/
theorem fan_disjoint_pivot_chains_le_four {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (B : Finset V) (hB4 : B.card ≤ 4) (hadj : ∀ b ∈ B, G.Adj p b)
    (hnot : ∀ b ∈ B, s(p, b) ∉ edgeUnion L)
    (hend_pos : ∀ v : V, v ≠ p → 1 ≤ endCount L v) :
    ∃ L' : List (PathPiece G),
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ b ∈ B, e = s(p, b)} ∧
      L'.length ≤ L.length + 1 := by
  obtain ⟨L', hpd, hu, hlen⟩ := fan_disjoint_pivot_chains L hL p B hadj hnot hend_pos
  exact ⟨L', hpd, hu, by omega⟩

/-! ## 4. Favaron–Kouider (1988) Reduction for 2-Connected Eulerian Graphs with `Δ ≤ 4` -/

/-- **Favaron–Kouider (1988) Reduction for 2-Connected Eulerian Graphs with `Δ ≤ 4`:**
Let `G` be a 2-connected Eulerian graph (`∀ v, Even (G.degree v)`) with `Δ(G) ≤ 4`.
- If `∀ v, G.degree v ≤ 2`, then `G` satisfies `Erdos583` unconditionally (`C3Deg2Inline`).
- If `∃ v, G.degree v = 4` and `G - v` (which is connected with 4 odd-degree vertices!) admits a
  path decomposition of size `≤ (|V| - 1) / 2`, then `fan_absorb_isolated_le_four` immediately
  absorbs `v` and its 4 incident edges with at most 1 new path, giving an `Erdos583` path
  decomposition of `G` of size `≤ ⌈|V| / 2⌉`! -/
theorem erdos_583_eulerian_delta_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    (hEul : ∀ v : V, Even (G.degree v))
    (hMax4 : ∀ v : V, G.degree v ≤ 4)
    (hSub : ∀ v : V, G.degree v = 4 →
      ∃ L' : List (PathPiece (G.induce ({v}ᶜ : Set V))),
        IsPathListDecomp (G.induce ({v}ᶜ : Set V)) L' ∧
        L'.length ≤ (Fintype.card V - 1) / 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  by_cases hmax2 : ∀ v : V, G.degree v ≤ 2
  · exact erdos_583_of_max_deg_le_two G h2c.2.1 hmax2
  · push Not at hmax2
    rcases hmax2 with ⟨v, hv_gt2⟩
    have hv4 : G.degree v = 4 := by
      rcases hEul v with ⟨k, hk⟩
      have := hMax4 v
      omega
    obtain ⟨L', ⟨hpd', hu'⟩, hlen'⟩ := hSub v hv4
    let S : Set V := ({v}ᶜ : Set V)
    let emb : G.induce S →g G :=
      { toFun := Subtype.val
        map_rel' := fun h => h }
    have hemb_inj : Function.Injective emb := Subtype.val_injective
    let L : List (PathPiece G) := L'.map (PathPiece.map emb hemb_inj)
    have hL_pd : PairwiseEdgeDisj L := hpd'.map emb hemb_inj
    have hL_len : L.length = L'.length := List.length_map _
    have hL_avoid : ∀ P ∈ L, v ∉ P.walk.support := by
      intro P hPL hvP
      rcases List.mem_map.mp hPL with ⟨Q, _, rfl⟩
      rw [PathPiece.map_support] at hvP
      rcases List.mem_map.mp hvP with ⟨u, _, hu_eq⟩
      exact u.property (Set.mem_singleton_iff.mpr hu_eq)
    let B : Finset V := G.neighborFinset v
    have hB_card : B.card = 4 := by rw [card_neighborFinset_eq_degree]; exact hv4
    have hB_adj : ∀ b ∈ B, G.Adj v b := fun b hb => (mem_neighborFinset G v b).mp hb
    -- Every `b ∈ B` has ODD degree in `G - v`, hence `1 ≤ endCount L' ⟨b, _⟩ = endCount L b`!
    have hB_end : ∀ b ∈ B, 1 ≤ endCount L b := by
      intro b hbB
      have hvb : G.Adj v b := hB_adj b hbB
      have hbv : b ≠ v := hvb.ne.symm
      let b' : S := ⟨b, hbv⟩
      have hodd_b' : Odd ((G.induce S).degree b') := by
        -- `G.neighborFinset b` = insert `v` ((G.induce S).neighborFinset b' mapped by Subtype.val)
        have hnb_eq : G.neighborFinset b =
            insert v (((G.induce S).neighborFinset b').image Subtype.val) := by
          ext x
          simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hbx
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨⟨x, hxv⟩, hbx, rfl⟩
          · rintro (rfl | ⟨u, hu, rfl⟩)
            · exact hvb.symm
            · exact hu
        have hv_not_img : v ∉ ((G.induce S).neighborFinset b').image Subtype.val := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
          exact u.property (Set.mem_singleton_iff.mpr hu)
        have hdeg_eq : G.degree b = (G.induce S).degree b' + 1 := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb_eq,
            Finset.card_insert_of_notMem hv_not_img, Finset.card_image_of_injective _ Subtype.val_injective]
        rcases hEul b with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      have h1 : 1 ≤ endCount L' b' := one_le_endCount_of_odd_degree ⟨hpd', hu'⟩ hodd_b'
      have heq : endCount L b = endCount L' b' := endCount_map_apply emb hemb_inj L' b'
      omega
    obtain ⟨L_final, hfinal_pd, hfinal_union, hfinal_len⟩ :=
      fan_absorb_isolated_le_four L hL_pd v hL_avoid B (by omega) hB_adj hB_end
    have hfinal_dec : IsPathListDecomp G L_final := by
      refine ⟨hfinal_pd, ?_⟩
      rw [hfinal_union, edgeUnion_map, hu']
      ext e
      induction e using Sym2.ind with | _ x y =>
      simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨e₀, he₀, heq⟩ | ⟨b, hbB, heq⟩)
        · induction e₀ using Sym2.ind with | _ a c =>
          simp only [SimpleGraph.mem_edgeSet] at he₀
          have : s(emb a, emb c) = s(x, y) := heq
          change s(x, y) ∈ G.edgeSet
          rw [← this]; exact he₀
        · change s(x, y) ∈ G.edgeSet
          rw [heq]; exact hB_adj b hbB
      · intro hxy
        by_cases hxv : x = v
        · subst hxv
          exact Or.inr ⟨y, (mem_neighborFinset G x y).mpr hxy, rfl⟩
        · by_cases hyv : y = v
          · subst hyv
            exact Or.inr ⟨x, (mem_neighborFinset G y x).mpr hxy.symm, Sym2.eq_swap⟩
          · left
            refine ⟨s(⟨x, hxv⟩, ⟨y, hyv⟩), hxy, rfl⟩
    obtain ⟨D, hDP, hDdec, hDcard⟩ := hfinal_dec.toFinset_decomp
    refine ⟨D, hDP, hDdec, ?_⟩
    rw [ceil_div_two_eq]
    have hcard_pos : 1 ≤ Fintype.card V := by have := h2c.1; omega
    omega

end Erdos583.C3FanDelta4

