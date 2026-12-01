import C5ForestCleanPair
import C1OrderedEvenMatching

/-!
# Erdős Problem 583 — `g = 3` (`K₃`) `PTree` Upgrade & Triangle-Free Cactus Cycle Lifts (`C5G3AndCactus`)

Proves — **0 `sorry`, 0 warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**,
across **ALL maximum degrees `Δ` (both `H1` and `H2`)**:

1. **`g3_K3_clean_two_support`**: For ANY graph `B` with `g = 3` even-degree vertices `{a, b, c}`
   forming `K₃`, unconditionally constructs a clean decomposition `L_{ab}` with `endCount L_{ab} a = 2`,
   `endCount L_{ab} b = 2`, `endCount L_{ab} c = 0`, and `endCount L_{ab} v = 1` for all odd `v`.
2. **`pTree_of_g3_K3_of_floor_half`**: For ANY `g = 3, K₃` graph `B` (`2 ≤ |W|`, ALL `Δ`), **ANY**
   pure path decomposition `L₀` of size `L₀.length ≤ Fintype.card W / 2` (NOT EVEN CLEAN!)
   immediately implies **FULL `PTree B`**! (Upgrades `C6FanTriangles` / any `⌊n/2⌋` solver on
   `g = 3, K₃` straight to `PTree B`!)
3. **`pTree_of_g3_of_floor_half`**: Unified `g = 3` theorem combining `C5ForestCleanPair.pTree_of_evenForest`
   (handling `3K₁, K₂ + K₁, P₃` unconditionally!) with `pTree_of_g3_K3_of_floor_half` (`K₃`).
4. **`hasCleanPair_of_g3_K3_deg2`** & **`pTree_of_g3_K3_deg2`**: Unconditional `HasCleanPair B` and
   `PTree B` for any 2-connected `g = 3, K₃` block with `deg(a) = 2` and `deg(c) ≤ 4`!
5. **`clean_absorb_ordered_even_matching_ext`**: Generalized ordered even-matching clean lift
   allowing external even neighbors `w ∉ V(M)` that already satisfy `1 ≤ endCount L' w`!
6. **`hasCleanPair_of_odd_end_cycle_lift`** (`C_{2m+1}`, `m ≥ 2`, ANY cut-vertex `v₀`!) and
   **`hasCleanPair_of_isolated_even_cycle_lift`** (`C_{2m}`, `m ≥ 2`!): Unconditional inductive
   `HasCleanPair` lifts for odd end-block cycles of any cactus and all isolated even cycles `C_{2m}`!
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1SemiMatching
open Erdos583.C1OrderedEvenMatching
open Erdos583.C5ForestCleanPair

namespace Erdos583.C5G3AndCactus

private lemma dist_eq_add_sub (x y : ℕ) : Nat.dist x y = (x - y) + (y - x) := rfl

/- ### 1. Unconditional `g = 3, K₃` Two-Support Clean Decomposition & `⌊n/2⌋ ⇒ PTree` Upgrade -/

/-- Degree formula when deleting the two edges `{s(c, a), s(c, b)}` of a length-2 path `a - c - b`. -/
private lemma degree_delTwoAt {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hca : B.Adj c a) (hcb : B.Adj c b) (hab : a ≠ b)
    [DecidableRel (delEdges B {s(c, a), s(c, b)}).Adj] :
    (delEdges B {s(c, a), s(c, b)}).degree c + 2 = B.degree c ∧
    (delEdges B {s(c, a), s(c, b)}).degree a + 1 = B.degree a ∧
    (delEdges B {s(c, a), s(c, b)}).degree b + 1 = B.degree b ∧
    (∀ v : W, v ≠ a → v ≠ b → v ≠ c → (delEdges B {s(c, a), s(c, b)}).degree v = B.degree v) := by
  let S : Set (Sym2 W) := {s(c, a), s(c, b)}
  let H := delEdges B S
  have hHc : H.neighborFinset c = (B.neighborFinset c) \ {a, b} := by
    ext z
    rw [mem_neighborFinset, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change (B.Adj c z ∧ s(c, z) ∉ S) ↔ B.Adj c z ∧ ¬(z = a ∨ z = b)
    constructor
    · rintro ⟨hcz, hnot⟩
      exact ⟨hcz, by rintro (rfl | rfl); exact hnot (Or.inl rfl); exact hnot (Or.inr rfl)⟩
    · rintro ⟨hcz, hnot⟩
      refine ⟨hcz, ?_⟩
      rintro (heq | heq)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hza⟩ | ⟨hca', _⟩
        · exact hnot (Or.inl hza)
        · exact hca.ne hca'
      · rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨_, hzb⟩ | ⟨hcb', _⟩
        · exact hnot (Or.inr hzb)
        · exact hcb.ne hcb'
  have hab_sub : ({a, b} : Finset W) ⊆ B.neighborFinset c := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hza | hzb
    · rw [hza]; exact (mem_neighborFinset B c a).mpr hca
    · rw [hzb]; exact (mem_neighborFinset B c b).mpr hcb
  have hcard_ab : ({a, b} : Finset W).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  have hdeg_c : H.degree c + 2 = B.degree c := by
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree, hHc, ← hcard_ab]
    exact Finset.card_sdiff_add_card_eq_card hab_sub
  have hdeg_end : ∀ x y : W, B.Adj c x → x ≠ y →
      (∀ e ∈ S, e = s(c, x) ∨ e = s(c, y)) → s(c, x) ∈ S → H.degree x + 1 = B.degree x := by
    intro x y hcx hxy hS_eq hcxS
    have hHx : H.neighborFinset x = (B.neighborFinset x).erase c := by
      ext z
      rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
      change (B.Adj x z ∧ s(x, z) ∉ S) ↔ z ≠ c ∧ B.Adj x z
      constructor
      · rintro ⟨hxz, hnot⟩
        exact ⟨fun hzc => hnot (by rw [hzc, Sym2.eq_swap]; exact hcxS), hxz⟩
      · rintro ⟨hzc, hxz⟩
        refine ⟨hxz, fun hm => ?_⟩
        rcases hS_eq _ hm with heq | heq <;>
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hcx.ne h1.symm
          · exact hzc h2
    have hc_in : c ∈ B.neighborFinset x := (mem_neighborFinset B x c).mpr hcx.symm
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree, hHx,
      Finset.card_erase_of_mem hc_in]
    have hpos : 0 < (B.neighborFinset x).card := Finset.card_pos.mpr ⟨c, hc_in⟩
    omega
  refine ⟨hdeg_c,
    hdeg_end a b hca hab (fun _ h => h) (Or.inl rfl),
    hdeg_end b a hcb hab.symm (fun _ h => Or.symm h) (Or.inr rfl), ?_⟩
  intro v hva hvb hvc
  have hHv : H.neighborFinset v = B.neighborFinset v := by
    ext z
    rw [mem_neighborFinset, mem_neighborFinset]
    change (B.Adj v z ∧ s(v, z) ∉ S) ↔ B.Adj v z
    constructor
    · exact fun h => h.1
    · intro hvz
      refine ⟨hvz, ?_⟩
      rintro (heq | heq)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvc', _⟩ | ⟨hva', _⟩
        · exact hvc hvc'
        · exact hva hva'
      · rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨hvc', _⟩ | ⟨hvb', _⟩
        · exact hvc hvc'
        · exact hvb hvb'
  change H.degree v = B.degree v
  rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree, hHv]

/-- **Unconditional `g = 3, K₃` Two-Support Clean Decomposition (`g3_K3_clean_two_support`):**
If `B : SimpleGraph W` has exactly 3 even-degree vertices `a, b, c` with `B.Adj c a`, `B.Adj c b`,
and `a ≠ b`, then `B` unconditionally admits a clean pure path decomposition `L` with
`endCount L a = 2`, `endCount L b = 2`, `endCount L c = 0`, and `endCount L v = 1` for all odd `v`! -/
theorem g3_K3_clean_two_support {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hca : B.Adj c a) (hcb : B.Adj c b) (hab : a ≠ b)
    (ha_ev : Even (B.degree a)) (hb_ev : Even (B.degree b)) (hc_ev : Even (B.degree c))
    (hodd : ∀ v : W, v ≠ a → v ≠ b → v ≠ c → Odd (B.degree v)) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      endCount L a = 2 ∧ endCount L b = 2 ∧ endCount L c = 0 := by
  classical
  let S : Set (Sym2 W) := {s(c, a), s(c, b)}
  let H := delEdges B S
  have hH_le : H ≤ B := delEdges_le B S
  obtain ⟨hdeg_c, hdeg_a, hdeg_b, hdeg_o⟩ := degree_delTwoAt B hca hcb hab
  have hpos_a : 1 ≤ B.degree a := by
    rw [← B.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨c, (mem_neighborFinset B a c).mpr hca.symm⟩
  have hpos_b : 1 ≤ B.degree b := by
    rw [← B.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨c, (mem_neighborFinset B b c).mpr hcb.symm⟩
  have hpos_c : 2 ≤ B.degree c := by
    have hsub : ({a, b} : Finset W) ⊆ B.neighborFinset c := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb
      · rw [hza]; exact (mem_neighborFinset B c a).mpr hca
      · rw [hzb]; exact (mem_neighborFinset B c b).mpr hcb
    rw [← B.card_neighborFinset_eq_degree]
    have h2 : ({a, b} : Finset W).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    exact h2 ▸ Finset.card_le_card hsub
  have hc_ev_H : Even (H.degree c) := by
    have hdc : H.degree c + 2 = B.degree c := hdeg_c
    rcases hc_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hodd_H : ∀ v : W, v ≠ c → Odd (H.degree v) := by
    intro v hvc
    by_cases hva : v = a
    · rw [hva]; have hda : H.degree a + 1 = B.degree a := hdeg_a
      rcases ha_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    · by_cases hvb : v = b
      · rw [hvb]; have hdb : H.degree b + 1 = B.degree b := hdeg_b
        rcases hb_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      · rw [hdeg_o v hva hvb hvc]; exact hodd v hva hvb hvc
  obtain ⟨L_H, hdec_H, _, hc0_H, hne_H⟩ := lovasz_one_even_list H c hc_ev_H hodd_H
  let LM := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  have hLM_disj : PairwiseEdgeDisj LM := hdec_H.1.map _ _
  have hLM_union : edgeUnion LM = H.edgeSet := by
    rw [edgeUnion_map, hdec_H.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hLM_ec : ∀ v : W, endCount LM v = endCount L_H v := fun v =>
    endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
  -- Append the 2-edge simple path `P_acb : a - c - b`!
  let w_acb : B.Walk a b := Walk.cons hca.symm (Walk.cons hcb .nil)
  have hw_path : w_acb.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hcb.ne]))
      (by simp [hca.ne.symm, hab])
  let P_acb : PathPiece B := ⟨a, b, w_acb, hw_path, hab⟩
  have hP_edges : P_acb.walk.toSubgraph.edgeSet = S := by
    ext e
    simp only [P_acb, w_acb, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, S, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_swap]
  have hP_disj : ∀ Q ∈ LM, Disjoint P_acb.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro Q hQ
    rw [hP_edges, Set.disjoint_left]
    intro e heS heQ
    have heH : e ∈ H.edgeSet := hLM_union ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [delEdges_edgeSet] at heH
    exact heH.2 heS
  refine ⟨P_acb :: LM, ⟨⟨List.pairwise_cons.mpr ⟨hP_disj, hLM_disj⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [edgeUnion_cons, hP_edges, hLM_union]
    ext e; simp only [Set.mem_union, H, delEdges_edgeSet, Set.mem_sdiff, S, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | ⟨heB, _⟩)
      · exact hca
      · exact hcb
      · exact heB
    · intro heB
      by_cases h1 : e = s(c, a) ∨ e = s(c, b)
      · exact Or.inl h1
      · exact Or.inr ⟨heB, h1⟩
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
    have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev)
    rw [endCount_cons]; simp only [P_acb, hva, hvb, or_self, ↓reduceIte, Nat.zero_add, hLM_ec v, hne_H v hvc]
  · intro v hv_ev
    rw [endCount_cons]; simp only [P_acb, hLM_ec v]
    by_cases hva : v = a
    · rw [hva, if_pos (Or.inl rfl), hne_H a hca.ne.symm]; right; omega
    · by_cases hvb : v = b
      · rw [hvb, if_pos (Or.inr rfl), hne_H b hcb.ne.symm]; right; omega
      · by_cases hvc : v = c
        · rw [hvc, if_neg (by simp [hca.ne, hcb.ne]), hc0_H]; left; omega
        · exact absurd hv_ev (Nat.not_even_iff_odd.mpr (hodd v hva hvb hvc))
  · rw [endCount_cons]; simp [P_acb, hLM_ec a, hne_H a hca.ne.symm]
  · rw [endCount_cons]; simp [P_acb, hLM_ec b, hne_H b hcb.ne.symm]
  · rw [endCount_cons]; simp [P_acb, hca.ne, hcb.ne, hLM_ec c, hc0_H]

/-- **LANDMARK UPGRADE (`pTree_of_g3_K3_of_floor_half` — ALL `Δ`!):**
For ANY finite graph `B : SimpleGraph W` whose ONLY 3 even-degree vertices `{a, b, c}` form a
triangle `K₃`, **ANY** pure path decomposition `L₀` of size `L₀.length ≤ Fintype.card W / 2`
(NOT EVEN CLEAN!) immediately implies **FULL `PTree B`**! -/
theorem pTree_of_g3_K3_of_floor_half {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hab : B.Adj a b) (hbc : B.Adj b c) (hca : B.Adj c a)
    (ha_ev : Even (B.degree a)) (hb_ev : Even (B.degree b)) (hc_ev : Even (B.degree c))
    (hodd : ∀ v : W, v ≠ a → v ≠ b → v ≠ c → Odd (B.degree v))
    (hfloor : ∃ L₀ : List (PathPiece B), IsPathListDecomp B L₀ ∧ L₀.length ≤ Fintype.card W / 2) :
    PTree B := by
  classical
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_ca : c ≠ a := hca.ne
  obtain ⟨Lab, hcl_ab, hab_a, hab_b, hab_c⟩ :=
    g3_K3_clean_two_support B hca hbc.symm hne_ab ha_ev hb_ev hc_ev hodd
  obtain ⟨Lbc, hcl_bc, hbc_b, hbc_c, hbc_a⟩ :=
    g3_K3_clean_two_support B hab hca.symm hne_bc hb_ev hc_ev ha_ev
      (fun v h1 h2 h3 => hodd v h3 h1 h2)
  obtain ⟨Lca, hcl_ca, hca_c, hca_a, hca_b⟩ :=
    g3_K3_clean_two_support B hbc hab.symm hne_ca hc_ev ha_ev hb_ev
      (fun v h1 h2 h3 => hodd v h2 h3 h1)
  have hE_card : ({a, b, c} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ca.symm]),
        Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
  have hVO_card : (Finset.univ \ ({a, b, c} : Finset W)).card + 3 = Fintype.card W := by
    rw [← hE_card, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  -- Helper: bound `∑_{v ∈ univ.erase y} dist (e v) (t v)` for any clean `L` by separating `{a, b, c}`!
  have eval_clean : ∀ (L : List (PathPiece B)), IsCleanDecomp B L →
      ∀ (y : W) (t : W → ℕ), (∀ v, v ≠ y → t v ≤ 2) →
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        (Finset.univ.erase y \ {a, b, c}).card +
        ∑ v ∈ ({a, b, c} : Finset W).erase y, Nat.dist (endCount L v) (t v) := by
    intro L hcl y t ht
    have hsplit : Finset.univ.erase y =
        (Finset.univ.erase y \ {a, b, c}) ∪ (({a, b, c} : Finset W).erase y) := by
      ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hdisj : Disjoint (Finset.univ.erase y \ {a, b, c}) (({a, b, c} : Finset W).erase y) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_erase.mp h2).2
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj]
    have hodd_le : (∑ v ∈ Finset.univ.erase y \ {a, b, c}, Nat.dist (endCount L v) (t v)) ≤
        (Finset.univ.erase y \ {a, b, c}).card := by
      calc ∑ v ∈ Finset.univ.erase y \ {a, b, c}, Nat.dist (endCount L v) (t v)
          ≤ ∑ _v ∈ Finset.univ.erase y \ {a, b, c}, 1 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1
            have hnotE := (Finset.mem_sdiff.mp hv).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotE
            rw [hcl.2.1 v (hodd v hnotE.1 hnotE.2.1 hnotE.2.2)]
            have htv := ht v hvy
            rw [dist_eq_add_sub]; omega
        _ = (Finset.univ.erase y \ {a, b, c}).card := by simp
    omega
  -- Helper: on any clean `L`, if `endCount L z = 0` and `z ∈ {a, b, c}`, `z` has an incident edge so can split!
  have has_adj_E : ∀ z ∈ ({a, b, c} : Finset W), ∃ u : W, B.Adj z u := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨b, hab⟩
    · exact ⟨c, hbc⟩
    · exact ⟨a, hca⟩
  -- Helper for `y ∈ {a, b, c}` (symmetric in `a, b, c`!)
  have case_y_in_E : ∀ (x₁ x₂ x₃ : W), x₁ ≠ x₂ → x₂ ≠ x₃ → x₃ ≠ x₁ →
      ({a, b, c} : Finset W) = {x₁, x₂, x₃} →
      ∀ (L12 L23 L31 : List (PathPiece B)),
        IsCleanDecomp B L12 → IsCleanDecomp B L23 → IsCleanDecomp B L31 →
        endCount L12 x₁ = 2 → endCount L12 x₂ = 2 → endCount L12 x₃ = 0 →
        endCount L23 x₂ = 2 → endCount L23 x₃ = 2 → endCount L23 x₁ = 0 →
        endCount L31 x₃ = 2 → endCount L31 x₁ = 2 → endCount L31 x₂ = 0 →
        ∀ (t : W → ℕ), (∀ v, v ≠ x₃ → t v ≤ 2) →
        ∃ L : List (PathPiece B), IsPathListDecomp B L ∧
          (∑ v ∈ Finset.univ.erase x₃, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
          endCount L x₃ + (∑ v ∈ Finset.univ.erase x₃, Nat.dist (endCount L v) (t v)) ≤
            Fintype.card W + 1 := by
    intro x₁ x₂ x₃ h12 h23 h31 hset L12 L23 L31 hc12 hc23 hc31
      e12_1 e12_2 e12_3 e23_2 e23_3 e23_1 e31_3 e31_1 e31_2 t ht
    have herase : ({a, b, c} : Finset W).erase x₃ = {x₁, x₂} := by
      rw [hset]; ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv3, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hv3
      · rintro (rfl | rfl)
        · exact ⟨h31.symm, Or.inl rfl⟩
        · exact ⟨h23, Or.inr (Or.inl rfl)⟩
    have hcard_rest : (Finset.univ.erase x₃ \ {a, b, c}).card = Fintype.card W - 3 := by
      have heq : Finset.univ.erase x₃ \ {a, b, c} = Finset.univ \ {a, b, c} := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · exact fun h => h.2
        · intro hnot; exact ⟨fun h => hnot (h ▸ (by rw [hset]; simp)), hnot⟩
      rw [heq]; omega
    have hsum_pair : ∀ L : List (PathPiece B),
        ∑ v ∈ ({a, b, c} : Finset W).erase x₃, Nat.dist (endCount L v) (t v) =
          Nat.dist (endCount L x₁) (t x₁) + Nat.dist (endCount L x₂) (t x₂) := by
      intro L; rw [herase, Finset.sum_pair h12]
    have ht1 : t x₁ ≤ 2 := ht x₁ h31.symm
    have ht2 : t x₂ ≤ 2 := ht x₂ h23
    by_cases h1 : t x₁ = 0
    · refine ⟨L23, hc23.1, ?_, ?_⟩
      · have hle := eval_clean L23 hc23 x₃ t ht
        rw [hcard_rest, hsum_pair, e23_1, e23_2, h1, dist_eq_add_sub, dist_eq_add_sub] at hle; omega
      · have hle := eval_clean L23 hc23 x₃ t ht
        rw [hcard_rest, hsum_pair, e23_1, e23_2, h1, dist_eq_add_sub, dist_eq_add_sub] at hle
        rw [e23_3]; omega
    · by_cases h2 : t x₂ = 0
      · refine ⟨L31, hc31.1, ?_, ?_⟩
        · have hle := eval_clean L31 hc31 x₃ t ht
          rw [hcard_rest, hsum_pair, e31_1, e31_2, h2, dist_eq_add_sub, dist_eq_add_sub] at hle; omega
        · have hle := eval_clean L31 hc31 x₃ t ht
          rw [hcard_rest, hsum_pair, e31_1, e31_2, h2, dist_eq_add_sub, dist_eq_add_sub] at hle
          rw [e31_3]; omega
      · refine ⟨L12, hc12.1, ?_, ?_⟩
        · have hle := eval_clean L12 hc12 x₃ t ht
          rw [hcard_rest, hsum_pair, e12_1, e12_2, dist_eq_add_sub, dist_eq_add_sub] at hle; omega
        · have hle := eval_clean L12 hc12 x₃ t ht
          rw [hcard_rest, hsum_pair, e12_1, e12_2, dist_eq_add_sub, dist_eq_add_sub] at hle
          rw [e12_3]; omega
  intro y t ht
  by_cases hyc : y = c
  · rw [hyc] at ht ⊢
    exact case_y_in_E a b c hne_ab hne_bc hne_ca rfl Lab Lbc Lca hcl_ab hcl_bc hcl_ca
      hab_a hab_b hab_c hbc_b hbc_c hbc_a hca_c hca_a hca_b t ht
  · by_cases hya : y = a
    · rw [hya] at ht ⊢
      exact case_y_in_E b c a hne_bc hne_ca hne_ab
        (by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        Lbc Lca Lab hcl_bc hcl_ca hcl_ab
        hbc_b hbc_c hbc_a hca_c hca_a hca_b hab_a hab_b hab_c t ht
    · by_cases hyb : y = b
      · rw [hyb] at ht ⊢
        exact case_y_in_E c a b hne_ca hne_ab hne_bc
          (by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          Lca Lab Lbc hcl_ca hcl_ab hcl_bc
          hca_c hca_a hca_b hab_a hab_b hab_c hbc_b hbc_c hbc_a t ht
      · -- `y ∈ V_O` (`y ∉ {a, b, c}`)!
        have hy_notE : y ∉ ({a, b, c} : Finset W) := by simp [hya, hyb, hyc]
        have herase_E : ({a, b, c} : Finset W).erase y = {a, b, c} := Finset.erase_eq_of_notMem hy_notE
        have hcard_rest : (Finset.univ.erase y \ {a, b, c}).card + 4 = Fintype.card W := by
          have heq : Finset.univ.erase y \ {a, b, c} = (Finset.univ \ {a, b, c}).erase y := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notE⟩)]
          have hpos : 0 < (Finset.univ \ ({a, b, c} : Finset W)).card :=
            Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notE⟩⟩
          omega
        have hta : t a ≤ 2 := ht a (Ne.symm hya)
        have htb : t b ≤ 2 := ht b (Ne.symm hyb)
        have htc : t c ≤ 2 := ht c (Ne.symm hyc)
        -- Helper: if `L` is clean with `e(z) = 0`, optionally split at `z` if `t z = 2`!
        have try_clean : ∀ (L : List (PathPiece B)), IsCleanDecomp B L →
            ∀ (x₁ x₂ z : W), x₁ ≠ x₂ → x₂ ≠ z → z ≠ x₁ →
            ({a, b, c} : Finset W) = {x₁, x₂, z} →
            endCount L x₁ = 2 → endCount L x₂ = 2 → endCount L z = 0 →
            (t x₁ ≥ 1 ∧ t x₂ ≥ 1) ∨ (t x₁ ≥ 1 ∧ t z = 0) ∨ (t x₂ ≥ 1 ∧ t z = 0) →
            ∃ L' : List (PathPiece B), IsPathListDecomp B L' ∧
              (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v)) + 1 ≤ Fintype.card W ∧
              endCount L' y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v)) ≤
                Fintype.card W + 1 := by
          intro L hcl x₁ x₂ z h12 h2z hz1 hset e1 e2 ez hcond
          have hsum3 : ∀ L' : List (PathPiece B),
              ∑ v ∈ ({a, b, c} : Finset W).erase y, Nat.dist (endCount L' v) (t v) =
                Nat.dist (endCount L' x₁) (t x₁) + Nat.dist (endCount L' x₂) (t x₂) +
                  Nat.dist (endCount L' z) (t z) := by
            intro L'
            rw [herase_E, hset, Finset.sum_insert (by simp [h12, hz1.symm]), Finset.sum_pair h2z]
            omega
          have hx1_le : t x₁ ≤ 2 := ht x₁ (fun h => hy_notE (by rw [hset, h]; simp))
          have hx2_le : t x₂ ≤ 2 := ht x₂ (fun h => hy_notE (by rw [hset, h]; simp))
          have hz_le : t z ≤ 2 := ht z (fun h => hy_notE (by rw [hset, h]; simp))
          by_cases htz2 : t z = 2
          · obtain ⟨u, hzu⟩ := has_adj_E z (by rw [hset]; simp)
            obtain ⟨Ls, hdec_s, ez_s, ho_s⟩ := exists_split_at_internal hcl.1 hzu ez
            have hcl_s : IsCleanDecomp B Ls := by
              refine ⟨hdec_s, ?_, ?_⟩
              · intro v hv_odd
                have hvz : v ≠ z := by
                  intro heqv
                  have hz_in : z ∈ ({a, b, c} : Finset W) := by rw [hset]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
                  rw [heqv] at hv_odd
                  rcases hz_in with hza | hzb | hzc
                  · rw [hza] at hv_odd; exact (Nat.not_even_iff_odd.mpr hv_odd) ha_ev
                  · rw [hzb] at hv_odd; exact (Nat.not_even_iff_odd.mpr hv_odd) hb_ev
                  · rw [hzc] at hv_odd; exact (Nat.not_even_iff_odd.mpr hv_odd) hc_ev
                rw [ho_s v hvz]; exact hcl.2.1 v hv_odd
              · intro v hv_ev
                by_cases hvz : v = z
                · rw [hvz]; exact Or.inr ez_s
                · rw [ho_s v hvz]; exact hcl.2.2 v hv_ev
            have hle := eval_clean Ls hcl_s y t ht
            rw [hsum3, ho_s x₁ hz1.symm, ho_s x₂ h2z, e1, e2, ez_s, htz2,
                dist_eq_add_sub, dist_eq_add_sub, dist_eq_add_sub] at hle
            have hey : endCount Ls y = 1 := hcl_s.2.1 y (hodd y hya hyb hyc)
            refine ⟨Ls, hdec_s, ?_, ?_⟩ <;> omega
          · have hle := eval_clean L hcl y t ht
            rw [hsum3, e1, e2, ez, dist_eq_add_sub, dist_eq_add_sub, dist_eq_add_sub] at hle
            have hey : endCount L y = 1 := hcl.2.1 y (hodd y hya hyb hyc)
            refine ⟨L, hcl.1, ?_, ?_⟩ <;> omega
        -- Case split on whether `(t a, t b, t c) = (0, 0, 0)`!
        by_cases hall0 : t a = 0 ∧ t b = 0 ∧ t c = 0
        · -- The SINGLE case `(t a, t b, t c) = (0, 0, 0)` with `y ∈ V_O`: use `L₀` (`|L₀| ≤ n / 2`)!!
          obtain ⟨L₀, hdec₀, hlen₀⟩ := hfloor
          have hsum_all : ∑ v : W, endCount L₀ v = 2 * L₀.length := sum_endCount_eq_two_mul_length L₀
          have hodd_ge1 : ∀ v ∈ Finset.univ \ ({a, b, c} : Finset W), 1 ≤ endCount L₀ v := by
            intro v hv
            have hnotE := (Finset.mem_sdiff.mp hv).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotE
            exact Erdos583.C5BlockExt.one_le_endCount_of_odd_degree hdec₀ (hodd v hnotE.1 hnotE.2.1 hnotE.2.2)
          -- Split `∑ v : W, endCount L₀ v = endCount L₀ y + ∑_{VO \ {y}} e + ∑_{E} e`
          have hsplit_all : Finset.univ =
              insert y ((Finset.univ.erase y \ {a, b, c}) ∪ ({a, b, c} : Finset W)) := by
            ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
              Finset.mem_erase, and_true, Finset.mem_singleton, true_iff]
            tauto
          have hy_not_u : y ∉ (Finset.univ.erase y \ {a, b, c}) ∪ ({a, b, c} : Finset W) := by
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, not_or, not_and]
            exact ⟨fun h => absurd rfl h.1, hy_notE⟩
          have hdisj_u : Disjoint (Finset.univ.erase y \ {a, b, c}) ({a, b, c} : Finset W) := by
            rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h1).2 h2
          have hsum_decomp : endCount L₀ y +
              (∑ v ∈ Finset.univ.erase y \ {a, b, c}, endCount L₀ v) +
              (∑ v ∈ ({a, b, c} : Finset W), endCount L₀ v) = 2 * L₀.length := by
            rw [← hsum_all]
            conv_rhs => rw [hsplit_all]
            rw [Finset.sum_insert hy_not_u, Finset.sum_union hdisj_u]
            omega
          -- On `v ∈ Finset.univ.erase y \ {a, b, c}`: `dist (e v) (t v) ≤ e v` (since `t v ≤ 2` and `1 ≤ e v`!)
          have hdist_odd : ∀ v ∈ Finset.univ.erase y \ {a, b, c},
              Nat.dist (endCount L₀ v) (t v) ≤ endCount L₀ v := by
            intro v hv
            have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1
            have hv_ge1 : 1 ≤ endCount L₀ v :=
              hodd_ge1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩)
            have htv := ht v hvy
            rw [dist_eq_add_sub]; omega
          have hdist_E : ∑ v ∈ ({a, b, c} : Finset W), Nat.dist (endCount L₀ v) (t v) =
              ∑ v ∈ ({a, b, c} : Finset W), endCount L₀ v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with hva' | hvb' | hvc'
            · rw [hva', hall0.1, dist_eq_add_sub]; omega
            · rw [hvb', hall0.2.1, dist_eq_add_sub]; omega
            · rw [hvc', hall0.2.2, dist_eq_add_sub]; omega
          have hsplit_erase : Finset.univ.erase y =
              (Finset.univ.erase y \ {a, b, c}) ∪ ({a, b, c} : Finset W) := by
            ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
              Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hvy; by_cases h : v = a ∨ v = b ∨ v = c <;> tauto
            · rintro (⟨hvy, _⟩ | hva' | hvb' | hvc')
              · exact hvy
              · exact hva'.symm ▸ Ne.symm hya
              · exact hvb'.symm ▸ Ne.symm hyb
              · exact hvc'.symm ▸ Ne.symm hyc
          have hPhi_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L₀ v) (t v) ≤
              (∑ v ∈ Finset.univ.erase y \ {a, b, c}, endCount L₀ v) +
              (∑ v ∈ ({a, b, c} : Finset W), endCount L₀ v) := by
            conv_lhs => rw [hsplit_erase]
            rw [Finset.sum_union hdisj_u, hdist_E]
            have := Finset.sum_le_sum hdist_odd
            omega
          have hy_ge1 : 1 ≤ endCount L₀ y :=
            hodd_ge1 y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notE⟩)
          have h2L : 2 * L₀.length ≤ Fintype.card W := by omega
          refine ⟨L₀, hdec₀, ?_, ?_⟩ <;> omega
        · -- At least one of `t a, t b, t c` is `≥ 1`!
          have hset_cab : ({a, b, c} : Finset W) = {c, a, b} := by
            ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h|h|h <;> simp [h], fun h => by rcases h with h|h|h <;> simp [h]⟩
          have hset_bca : ({a, b, c} : Finset W) = {b, c, a} := by
            ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h|h|h <;> simp [h], fun h => by rcases h with h|h|h <;> simp [h]⟩
          by_cases ha1 : t a ≥ 1
          · by_cases hb1 : t b ≥ 1
            · exact try_clean Lab hcl_ab a b c hne_ab hne_bc hne_ca rfl hab_a hab_b hab_c
                (Or.inl ⟨ha1, hb1⟩)
            · have hb0 : t b = 0 := by omega
              exact try_clean Lca hcl_ca c a b hne_ca hne_ab hne_bc hset_cab
                hca_c hca_a hca_b (Or.inr (Or.inr ⟨ha1, hb0⟩))
          · have ha0 : t a = 0 := by omega
            by_cases hb1 : t b ≥ 1
            · exact try_clean Lbc hcl_bc b c a hne_bc hne_ca hne_ab hset_bca
                hbc_b hbc_c hbc_a (Or.inr (Or.inl ⟨hb1, ha0⟩))
            · have hb0 : t b = 0 := by omega
              have hc1 : t c ≥ 1 := by omega
              exact try_clean Lbc hcl_bc b c a hne_bc hne_ca hne_ab hset_bca
                hbc_b hbc_c hbc_a (Or.inr (Or.inr ⟨hc1, ha0⟩))

/-- **Unified `g = 3` `PTree` Theorem (`pTree_of_g3_of_floor_half` — ALL `Δ`!):**
For ANY 2-connected graph `B : SimpleGraph W` with exactly 3 even-degree vertices `{a, b, c}`:
- If `B[V_E] ≠ K₃` (`3K₁`, `K₂ + K₁`, or `P₃`), `PTree B` holds **UNCONDITIONALLY**!
- If `B[V_E] = K₃`, ANY `⌊n/2⌋` pure path decomposition of `B` implies `PTree B`! -/
theorem pTree_of_g3_of_floor_half {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    {a b c : W} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha_ev : Even (B.degree a)) (hb_ev : Even (B.degree b)) (hc_ev : Even (B.degree c))
    (hodd : ∀ v : W, v ≠ a → v ≠ b → v ≠ c → Odd (B.degree v))
    (hK3 : B.Adj a b → B.Adj b c → B.Adj c a →
      ∃ L₀ : List (PathPiece B), IsPathListDecomp B L₀ ∧ L₀.length ≤ Fintype.card W / 2) :
    PTree B := by
  by_cases htri : B.Adj a b ∧ B.Adj b c ∧ B.Adj c a
  · exact pTree_of_g3_K3_of_floor_half B htri.1 htri.2.1 htri.2.2 ha_ev hb_ev hc_ev hodd
      (hK3 htri.1 htri.2.1 htri.2.2)
  · -- `evenSubgraph B` has only 3 active vertices `{a, b, c}` and is NOT `K₃`, hence is a forest!
    refine pTree_of_evenForest B h2c ?_
    intro v cyc hcyc
    have hlen3 : 3 ≤ cyc.length := hcyc.three_le_length
    -- Every vertex of `cyc` is in `{a, b, c}`!
    have hmem_E : ∀ w ∈ cyc.support, w = a ∨ w = b ∨ w = c := by
      intro w hw
      have hne_nil : ¬cyc.Nil := fun h => by have := Walk.Nil.length_eq_zero h; omega
      have hadj_w : ∃ z, (evenSubgraph B).Adj w z := by
        cases hcyc_eq : cyc with
        | nil => exact absurd (by simp [hcyc_eq]) hne_nil
        | @cons _ u _ hvu q =>
          rw [hcyc_eq] at hw
          have hmem_e : ∃ e ∈ (Walk.cons hvu q).edges, w ∈ e := by
            rcases List.mem_cons.mp hw with hwv | hq
            · exact ⟨s(v, u), List.mem_cons_self .., hwv ▸ Sym2.mem_mk_left _ _⟩
            · have : ∀ {x y : W} (r : (evenSubgraph B).Walk x y), w ∈ r.support →
                  w = x ∨ ∃ e ∈ r.edges, w ∈ e := by
                intro x y r
                induction r with
                | nil => intro h; left; simpa using h
                | @cons x' y' z' hxy' r' ih =>
                  intro h
                  rcases List.mem_cons.mp h with hwx' | hr'
                  · exact Or.inl hwx'
                  · rcases ih hr' with hwy' | ⟨e, he, hwe⟩
                    · exact Or.inr ⟨s(x', y'), List.mem_cons_self .., hwy' ▸ Sym2.mem_mk_right _ _⟩
                    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hwe⟩
              rcases this q hq with hwu | ⟨e, he, hwe⟩
              · exact ⟨s(v, u), List.mem_cons_self .., hwu ▸ Sym2.mem_mk_right _ _⟩
              · exact ⟨e, List.mem_cons_of_mem _ he, hwe⟩
          rcases hmem_e with ⟨e, he, hwe⟩
          induction e using Sym2.ind with | _ x y =>
          have hxy := Walk.adj_of_mem_edges _ he
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact ⟨y, hxy⟩
          · exact ⟨x, hxy.symm⟩
      rcases hadj_w with ⟨z, hwz⟩
      by_contra hnot
      push Not at hnot
      exact (Nat.not_even_iff_odd.mpr (hodd w hnot.1 hnot.2.1 hnot.2.2)) hwz.2.1
    -- `cyc.support.tail` is Nodup of length `cyc.length ≥ 3`, subset of `{a, b, c}` (card 3)!
    have hnd := hcyc.support_nodup
    have hsub : cyc.support.tail.toFinset ⊆ ({a, b, c} : Finset W) := by
      intro w hw
      have h1 := hmem_E w (List.mem_of_mem_tail (List.mem_toFinset.mp hw))
      simpa using h1
    have hcard_tail : cyc.support.tail.toFinset.card = cyc.length := by
      rw [List.toFinset_card_of_nodup hnd]; simp [Walk.length_support]
    have hE_card : ({a, b, c} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hlen_eq3 : cyc.length = 3 := by
      have := Finset.card_le_card hsub; omega
    -- A 3-cycle in `evenSubgraph B` on `{a, b, c}` has all 3 edges `a-b, b-c, c-a`!
    cases cyc with
    | nil => simp at hlen_eq3
    | @cons _ x₁ _ hvx₁ q₁ =>
      cases q₁ with
      | nil => simp at hlen_eq3
      | @cons _ x₂ _ hx₁x₂ q₂ =>
        cases q₂ with
        | nil => simp at hlen_eq3
        | @cons _ x₃ _ hx₂x₃ q₃ =>
          cases q₃ with
          | nil =>
            have h1 := hmem_E v (by simp)
            have h2 := hmem_E x₁ (by simp)
            have h3 := hmem_E x₂ (by simp)
            have hne1 : v ≠ x₁ := hvx₁.1.ne
            have hne2 : x₁ ≠ x₂ := hx₁x₂.1.ne
            have hne3 : x₂ ≠ v := hx₂x₃.1.ne
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
              rcases h3 with rfl | rfl | rfl
            all_goals first
              | exact absurd rfl hne1
              | exact absurd rfl hne2
              | exact absurd rfl hne3
              | exact htri ⟨hvx₁.1, hx₁x₂.1, hx₂x₃.1⟩
              | exact htri ⟨hx₂x₃.1.symm, hx₁x₂.1.symm, hvx₁.1.symm⟩
              | exact htri ⟨hx₁x₂.1, hx₂x₃.1, hvx₁.1⟩
              | exact htri ⟨hvx₁.1.symm, hx₂x₃.1.symm, hx₁x₂.1.symm⟩
              | exact htri ⟨hx₂x₃.1, hvx₁.1, hx₁x₂.1⟩
              | exact htri ⟨hx₁x₂.1.symm, hvx₁.1.symm, hx₂x₃.1.symm⟩
          | cons _ _ => simp at hlen_eq3

/- ### 2. Generalized Ordered Even-Matching Clean Lift (`clean_absorb_ordered_even_matching_ext`) -/

/-- **Generalized Ordered Even-Matching Clean Lift (`clean_absorb_ordered_even_matching_ext`):**
Extends `C1OrderedEvenMatching.clean_absorb_ordered_even_matching` to allow external even neighbors
`w ∉ V(M)` of `p_i` that ALREADY satisfy `1 ≤ endCount L' w`! -/
theorem clean_absorb_ordered_even_matching_ext {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : List (V × V)) (hM : IsDisjMatching G M)
    (heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2))
    (hSemi_py : ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
      j < i → ¬G.Adj (M[i]).1 (M[j]).2)
    [DecidableRel (delEdges G (matchingEdgeSet M)).Adj]
    {L' : List (PathPiece (delEdges G (matchingEdgeSet M)))}
    (hclean' : IsCleanDecomp (delEdges G (matchingEdgeSet M)) L')
    (hN_good : ∀ q ∈ M, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
      (∃ r ∈ M, w = r.1 ∨ w = r.2) ∨ 1 ≤ endCount L' w) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length = L'.length ∧
      (∀ (i : ℕ) (hi : i < M.length), endCount L (M[i]).1 = 2 ∧ endCount L (M[i]).2 = 0) ∧
      (∀ v : V, (∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2) → endCount L v = endCount L' v) := by
  classical
  let G' := delEdges G (matchingEdgeSet M)
  have hle : G' ≤ G := delEdges_le G _
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  let L₀ : List (PathPiece G) := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL₀_len : L₀.length = L'.length := List.length_map _
  have hL₀_pd : PairwiseEdgeDisj L₀ := hclean'.1.1.map _ _
  have hL₀_end : ∀ v : V, endCount L₀ v = endCount L' v :=
    fun v => endCount_map_apply (homLe hle) (homLe_injective hle) L' v
  have hL₀_union : edgeUnion L₀ = G.edgeSet \ matchingEdgeSet M := by
    rw [edgeUnion_map, hclean'.1.2, delEdges_edgeSet]
    ext e; simp only [Set.mem_image, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hodd_in : ∀ q ∈ M, Odd (G'.degree q.1) ∧ Odd (G'.degree q.2) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hdeg_in q hq
    obtain ⟨he1, he2⟩ := heven_in q hq
    have hp1 : 1 ≤ G.degree q.1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨q.2, (mem_neighborFinset G q.1 q.2).mpr (hM.1 q hq)⟩
    have hp2 : 1 ≤ G.degree q.2 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨q.1, (mem_neighborFinset G q.2 q.1).mpr (hM.1 q hq).symm⟩
    have h1' : G'.degree q.1 + 1 = G.degree q.1 := h1
    have h2' : G'.degree q.2 + 1 = G.degree q.2 := h2
    rcases he1 with ⟨r1, hr1⟩; rcases he2 with ⟨r2, hr2⟩
    exact ⟨⟨r1 - 1, by omega⟩, ⟨r2 - 1, by omega⟩⟩
  -- Induct on prefix `k ≤ M.length` absorbing `M[0], ..., M[k-1]`!
  have hpref : ∀ (k : ℕ) (hk : k ≤ M.length),
      ∃ L : List (PathPiece G),
        L.length = L₀.length ∧
        PairwiseEdgeDisj L ∧
        edgeUnion L = (G.edgeSet \ matchingEdgeSet M) ∪
          {e | ∃ (j : ℕ) (hj : j < k), e = s((M[j]'(lt_of_lt_of_le hj hk)).1, (M[j]'(lt_of_lt_of_le hj hk)).2)} ∧
        (∀ (j : ℕ) (hj : j < k),
          endCount L (M[j]'(lt_of_lt_of_le hj hk)).1 = 2 ∧
          endCount L (M[j]'(lt_of_lt_of_le hj hk)).2 = 0) ∧
        (∀ v : V, (∀ (j : ℕ) (hj : j < k),
          v ≠ (M[j]'(lt_of_lt_of_le hj hk)).1 ∧ v ≠ (M[j]'(lt_of_lt_of_le hj hk)).2) →
          endCount L v = endCount L₀ v) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨L₀, rfl, hL₀_pd, by rw [hL₀_union]; ext e; simp,
        fun j hj => by omega, fun v _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨Lk, hlen_k, hpd_k, hunion_k, hin_k, hout_k⟩ := ih (Nat.le_of_succ_le hk)
      let pk := (M[k]'hk).1
      let yk := (M[k]'hk).2
      have hMk_mem : M[k]'hk ∈ M := List.getElem_mem hk
      have hadj_k : G.Adj pk yk := hM.1 _ hMk_mem
      have hpk_not_prev : ∀ (j : ℕ) (hj : j < k),
          pk ≠ (M[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))).1 ∧
          pk ≠ (M[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))).2 := fun j hj => by
        have hd := hM.2 k j hk (lt_of_lt_of_le hj (Nat.le_of_succ_le hk)) (by omega)
        exact ⟨hd.1, hd.2.1⟩
      have hyk_not_prev : ∀ (j : ℕ) (hj : j < k),
          yk ≠ (M[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))).1 ∧
          yk ≠ (M[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))).2 := fun j hj => by
        have hd := hM.2 k j hk (lt_of_lt_of_le hj (Nat.le_of_succ_le hk)) (by omega)
        exact ⟨hd.2.2.1, hd.2.2.2⟩
      have hnot_k : s(pk, yk) ∉ edgeUnion Lk := by
        rw [hunion_k]
        rintro (⟨_, hnotM⟩ | ⟨j, hj, heq⟩)
        · exact hnotM ⟨M[k]'hk, hMk_mem, rfl⟩
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hpk_not_prev j hj).1 h1
          · exact (hpk_not_prev j hj).2 h1
      have hyk_ec : endCount Lk yk = 1 := by
        rw [hout_k yk hyk_not_prev, hL₀_end yk, hclean'.2.1 yk (hodd_in _ hMk_mem).2]
      have hpk_ec : endCount Lk pk = 1 := by
        rw [hout_k pk hpk_not_prev, hL₀_end pk, hclean'.2.1 pk (hodd_in _ hMk_mem).1]
      have hnb_pos : ∀ w : V, s(pk, w) ∈ edgeUnion Lk → 1 ≤ endCount Lk w := by
        intro w hw
        have hpkw : G.Adj pk w := by
          rcases Set.mem_iUnion₂.mp hw with ⟨P, _, hP⟩
          exact Walk.adj_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph _).mp hP)
        by_cases hprev : ∃ (j : ℕ) (hj : j < k),
            w = (M[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))).1 ∨
            w = (M[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))).2
        · rcases hprev with ⟨j, hj, rfl | rfl⟩
          · rw [(hin_k j hj).1]; omega
          · exact absurd hpkw (hSemi_py j k (lt_of_lt_of_le hj (Nat.le_of_succ_le hk)) hk hj)
        · push Not at hprev
          rw [hout_k w hprev, hL₀_end w]
          by_cases hw_ev : Even (G.degree w)
          · rcases hN_good _ hMk_mem w hpkw hw_ev with ⟨r, hrM, rfl | rfl⟩ | hpos_w
            · rw [hclean'.2.1 r.1 (hodd_in r hrM).1]
            · rw [hclean'.2.1 r.2 (hodd_in r hrM).2]
            · exact hpos_w
          · have hw_odd : Odd (G.degree w) := Nat.not_even_iff_odd.mp hw_ev
            have hw_notM : ∀ q ∈ M, w ≠ q.1 ∧ w ≠ q.2 := by
              intro q hq; constructor <;>
                (intro h; subst h; first
                  | exact hw_ev (heven_in q hq).1
                  | exact hw_ev (heven_in q hq).2)
            rw [hclean'.2.1 w (by rw [hdeg_out w hw_notM]; exact hw_odd)]
      obtain ⟨L', hlen', hpd', hunion', hpk', hyk', hother'⟩ :=
        local_absorb_uncovered_edge Lk hpd_k pk yk hadj_k hnot_k (by omega) hnb_pos
      refine ⟨L', hlen'.trans hlen_k, hpd', ?_, ?_, ?_⟩
      · rw [hunion', hunion_k]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hleft | ⟨j, hj, rfl⟩)
          · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
          · exact Or.inl hleft
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · rintro (hleft | ⟨j, hj, rfl⟩)
          · exact Or.inr (Or.inl hleft)
          · by_cases hjk : j = k
            · subst hjk; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
      · intro j hj
        by_cases hjk : j = k
        · subst hjk
          change endCount L' pk = 2 ∧ endCount L' yk = 0
          omega
        · have hj' : j < k := by omega
          have hne1 : (M[j]'(lt_of_lt_of_le hj' (Nat.le_of_succ_le hk))).1 ≠ pk := (hpk_not_prev j hj').1.symm
          have hne2 : (M[j]'(lt_of_lt_of_le hj' (Nat.le_of_succ_le hk))).1 ≠ yk := (hyk_not_prev j hj').1.symm
          have hne3 : (M[j]'(lt_of_lt_of_le hj' (Nat.le_of_succ_le hk))).2 ≠ pk := (hpk_not_prev j hj').2.symm
          have hne4 : (M[j]'(lt_of_lt_of_le hj' (Nat.le_of_succ_le hk))).2 ≠ yk := (hyk_not_prev j hj').2.symm
          rw [hother' _ hne1 hne2, hother' _ hne3 hne4]
          exact hin_k j hj'
      · intro v hv
        have hvp : v ≠ pk := (hv k (Nat.lt_succ_self k)).1
        have hvy : v ≠ yk := (hv k (Nat.lt_succ_self k)).2
        rw [hother' v hvp hvy]
        exact hout_k v (fun j hj => hv j (Nat.lt_succ_of_lt hj))
  obtain ⟨L, hlen, hpd, hunion, hin, hout⟩ := hpref M.length le_rfl
  have hedge : edgeUnion L = G.edgeSet := by
    rw [hunion]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, matchingEdgeSet]
    constructor
    · rintro (⟨heG, _⟩ | ⟨j, hj, rfl⟩)
      · exact heG
      · exact hM.1 _ (List.getElem_mem hj)
    · intro heG
      by_cases hm : ∃ q ∈ M, e = s(q.1, q.2)
      · rcases hm with ⟨q, hqM, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hqM
        exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl ⟨heG, hm⟩
  have hout_M : ∀ v : V, (∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2) → endCount L v = endCount L' v := by
    intro v hv
    rw [hout v (fun j hj => hv _ (List.getElem_mem hj)), hL₀_end v]
  refine ⟨L, ⟨⟨hpd, hedge⟩, ?_, ?_⟩, hlen.trans hL₀_len, hin, hout_M⟩
  · intro v hv_odd
    have hv_notM : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
      intro q hq; constructor <;>
        (intro h; subst h; first
          | exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in q hq).1
          | exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in q hq).2)
    rw [hout_M v hv_notM, hclean'.2.1 v (by rw [hdeg_out v hv_notM]; exact hv_odd)]
  · intro v hv_ev
    by_cases hvM : ∃ (i : ℕ) (hi : i < M.length), v = (M[i]'hi).1 ∨ v = (M[i]'hi).2
    · rcases hvM with ⟨i, hi, rfl | rfl⟩
      · exact Or.inr (hin i hi).1
      · exact Or.inl (hin i hi).2
    · push Not at hvM
      have hv_notM : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
        intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq; exact hvM i hi
      rw [hout_M v hv_notM]
      exact hclean'.2.2 v (by rw [hdeg_out v hv_notM]; exact hv_ev)

/- ### 3. Unconditional `HasCleanPair` Lifts for Odd End-Cycles `C_{2m+1}` (`m ≥ 2`) & Isolated Even Cycles `C_{2m}` (`m ≥ 2`) -/

/-- Helper: build an `IsDisjMatching` from an injective vertex list `f : Fin (2 * m) → V` with edges
`f (2*i) ~ f (2*i+1)`. -/
private lemma matchingEdgeSet_eq_of_pairs {V : Type*} (M₁ M₂ : List (V × V))
    (h1 : ∀ p ∈ M₁, ∃ q ∈ M₂, s(p.1, p.2) = s(q.1, q.2))
    (h2 : ∀ q ∈ M₂, ∃ p ∈ M₁, s(q.1, q.2) = s(p.1, p.2)) :
    matchingEdgeSet M₁ = matchingEdgeSet M₂ := by
  ext e; simp only [matchingEdgeSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩; obtain ⟨q, hq, heq⟩ := h1 p hp; exact ⟨q, hq, heq⟩
  · rintro ⟨q, hq, rfl⟩; obtain ⟨p, hp, heq⟩ := h2 q hq; exact ⟨p, hp, heq⟩

/-- **Odd End-Cycle `C_{2m+1}` (`m ≥ 2`) Unconditional `HasCleanPair` Lift (ANY cut-vertex `v₀`, ALL `Δ`!):**
Let `v : Fin (2 * m + 1) → V` (`m ≥ 2`) be an injective cycle `v 0 - v 1 - ... - v (2m) - v 0` in
`evenSubgraph G` where `v 1, ..., v (2m)` ALL have degree 2 in `evenSubgraph G` (i.e. their ONLY
even neighbors in `G` are their two cycle neighbors!), while `v 0` may have ARBITRARY degree in
`evenSubgraph G`!
Let `M = [(v 2, v 1), (v 4, v 3), ..., (v (2m-2), v (2m-3)), (v (2m-1), v (2m))]`.
Then **`HasCleanPair (delEdges G (matchingEdgeSet M)) → HasCleanPair G`** unconditionally! -/
theorem hasCleanPair_of_odd_end_cycle_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m)
    (v : Fin (2 * m + 1) → V) (hv_inj : Function.Injective v)
    (hv_ev : ∀ i : Fin (2 * m + 1), Even (G.degree (v i)))
    (hv_adj : ∀ i : Fin (2 * m + 1), G.Adj (v i) (v ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩))
    (hv_deg2 : ∀ (i : Fin (2 * m + 1)), 0 < i.val → ∀ w : V, G.Adj (v i) w → Even (G.degree w) →
      w = v ⟨i.val - 1, by omega⟩ ∨ w = v ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩)
    (M₁ : List (V × V))
    (hM1_def : M₁ = (List.finRange m).map fun i =>
      if i.val + 1 < m then
        (v ⟨2 * i.val + 2, by omega⟩, v ⟨2 * i.val + 1, by omega⟩)
      else
        (v ⟨2 * m - 1, by omega⟩, v ⟨2 * m, by omega⟩))
    [DecidableRel (delEdges G (matchingEdgeSet M₁)).Adj]
    (hcp' : HasCleanPair (delEdges G (matchingEdgeSet M₁))) : HasCleanPair G := by
  classical
  -- Construct `M₂` (complementary orientation of the EXACT same matching edges, reversed order)!
  let M₂ : List (V × V) := (List.finRange m).map fun i =>
    if i.val = 0 then
      (v ⟨2 * m, by omega⟩, v ⟨2 * m - 1, by omega⟩)
    else
      (v ⟨2 * (m - 1 - i.val) + 1, by omega⟩, v ⟨2 * (m - 1 - i.val) + 2, by omega⟩)
  have hM1_len : M₁.length = m := by rw [hM1_def, List.length_map, List.length_finRange]
  have hM2_len : M₂.length = m := by simp [M₂]
  have hM1_get : ∀ (i : ℕ) (hi : i < M₁.length),
      M₁[i] = if i + 1 < m then (v ⟨2 * i + 2, by omega⟩, v ⟨2 * i + 1, by omega⟩)
              else (v ⟨2 * m - 1, by omega⟩, v ⟨2 * m, by omega⟩) := by
    intro i hi; subst hM1_def; simp
  have hM2_get : ∀ (i : ℕ) (hi : i < M₂.length),
      M₂[i] = if i = 0 then (v ⟨2 * m, by omega⟩, v ⟨2 * m - 1, by omega⟩)
              else (v ⟨2 * (m - 1 - i) + 1, by omega⟩, v ⟨2 * (m - 1 - i) + 2, by omega⟩) := by
    intro i hi; simp [M₂]
  -- Helper: adjacent consecutive indices `k` and `k + 1` in `Fin (2*m+1)`
  have hadj_consec : ∀ (k : ℕ) (hk : k + 1 < 2 * m + 1), G.Adj (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) := by
    intro k hk
    have h := hv_adj ⟨k, by omega⟩
    have hmod : (k + 1) % (2 * m + 1) = k + 1 := Nat.mod_eq_of_lt hk
    simpa [hmod] using h
  -- `M₁` and `M₂` are valid `IsDisjMatching G` with IDENTICAL `matchingEdgeSet`!
  have hM1_disj : IsDisjMatching G M₁ := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hM1_get i hi]; split_ifs with hlt
      · exact (hadj_consec (2 * i + 1) (by omega)).symm
      · convert hadj_consec (2 * m - 1) (by omega) using 2; exact Fin.ext (by dsimp; omega)
    · intro i j hi hj hij
      rw [hM1_get i hi, hM1_get j hj]
      split_ifs with h1 h2 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro h; have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
  have hM2_disj : IsDisjMatching G M₂ := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hM2_get i hi]; split_ifs with h0
      · convert (hadj_consec (2 * m - 1) (by omega)).symm using 2; exact Fin.ext (by dsimp; omega)
      · exact hadj_consec (2 * (m - 1 - i) + 1) (by omega)
    · intro i j hi hj hij
      rw [hM2_get i hi, hM2_get j hj]
      split_ifs with h1 h2 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro h; have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
  have hME_eq : matchingEdgeSet M₁ = matchingEdgeSet M₂ := by
    refine matchingEdgeSet_eq_of_pairs M₁ M₂ ?_ ?_
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hM1_get i hi]; split_ifs with hlt
      · refine ⟨M₂[m - 1 - i]'(by omega), List.getElem_mem _, ?_⟩
        rw [hM2_get (m - 1 - i) (by omega), if_neg (by omega), Sym2.eq_swap]
        exact congrArg₂ (fun x y => s(x, y))
          (congrArg v (Fin.ext (by dsimp; omega))) (congrArg v (Fin.ext (by dsimp; omega)))
      · refine ⟨M₂[0]'(by omega), List.getElem_mem _, ?_⟩
        rw [hM2_get 0 (by omega), if_pos rfl, Sym2.eq_swap]
    · intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [hM2_get i hi]; split_ifs with h0
      · refine ⟨M₁[m - 1]'(by omega), List.getElem_mem _, ?_⟩
        rw [hM1_get (m - 1) (by omega), if_neg (by omega), Sym2.eq_swap]
      · refine ⟨M₁[m - 1 - i]'(by omega), List.getElem_mem _, ?_⟩
        rw [hM1_get (m - 1 - i) (by omega), if_pos (by omega), Sym2.eq_swap]
  -- Every vertex `v k` (`1 ≤ k ≤ 2m`) is in `M₁` (and `v 0` is NOT in `M₁`!)
  have hv_in_M1 : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k < 2 * m + 1),
      ∃ r ∈ M₁, v ⟨k, hk⟩ = r.1 ∨ v ⟨k, hk⟩ = r.2 := by
    intro k hk0 hk
    by_cases hlast : k ≥ 2 * m - 1
    · refine ⟨M₁[m - 1]'(by omega), List.getElem_mem _, ?_⟩
      rw [hM1_get (m - 1) (by omega), if_neg (by omega)]
      by_cases hk2m : k = 2 * m
      · right; exact congrArg v (Fin.ext (by dsimp; omega))
      · left; exact congrArg v (Fin.ext (by dsimp; omega))
    · let i := (k - 1) / 2
      refine ⟨M₁[i]'(by omega), List.getElem_mem _, ?_⟩
      rw [hM1_get i (by omega), if_pos (by omega)]
      by_cases hpar : k % 2 = 0
      · left; congr 1; exact Fin.ext (by dsimp [i]; omega)
      · right; congr 1; exact Fin.ext (by dsimp [i]; omega)
  have hv0_not_M1 : ∀ q ∈ M₁, v ⟨0, by omega⟩ ≠ q.1 ∧ v ⟨0, by omega⟩ ≠ q.2 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM1_get i hi]; split_ifs <;>
      exact ⟨fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega,
             fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega⟩
  -- Align `(L₁', L₂')` of `G' = delEdges G (matchingEdgeSet M₁)` so `1 ≤ endCount L₂' (v 0)`!
  let G' := delEdges G (matchingEdgeSet M₁)
  obtain ⟨_, hdeg_out⟩ := degree_delEdges_matching G M₁ hM1_disj
  have hv0_ev_G' : Even (G'.degree (v ⟨0, by omega⟩)) := by
    rw [hdeg_out _ hv0_not_M1]; exact hv_ev ⟨0, by omega⟩
  have hv0_adj_G' : G'.Adj (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) := by
    refine ⟨hadj_consec 0 (by omega), ?_⟩
    rintro ⟨q, hqM, heq⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hv0_not_M1 q hqM).1 h1
    · exact (hv0_not_M1 q hqM).2 h1
  obtain ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀⟩ := hcp'
  have hex_aligned : ∃ L₁' L₂' : List (PathPiece G'),
      IsCleanDecomp G' L₁' ∧ IsCleanDecomp G' L₂' ∧
      Disjoint (evenSupport G' L₁') (evenSupport G' L₂') ∧
      1 ≤ endCount L₂' (v ⟨0, by omega⟩) := by
    rcases hcl₂₀.2.2 _ hv0_ev_G' with h2_0 | h2_2
    · rcases hcl₁₀.2.2 _ hv0_ev_G' with h1_0 | h1_2
      · obtain ⟨L₂s, hdec₂s, hv0_2, ho₂s⟩ := exists_split_at_internal hcl₂₀.1 hv0_adj_G' h2_0
        have hcl₂s : IsCleanDecomp G' L₂s := by
          refine ⟨hdec₂s, ?_, ?_⟩
          · intro w hw_odd
            have hw0 : w ≠ v ⟨0, by omega⟩ := fun h =>
              (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ hv0_ev_G')
            rw [ho₂s w hw0]; exact hcl₂₀.2.1 w hw_odd
          · intro w hw_ev
            by_cases hw0 : w = v ⟨0, by omega⟩
            · subst hw0; exact Or.inr hv0_2
            · rw [ho₂s w hw0]; exact hcl₂₀.2.2 w hw_ev
        refine ⟨L₁₀, L₂s, hcl₁₀, hcl₂s, ?_, by omega⟩
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        by_cases hw0 : w = v ⟨0, by omega⟩
        · subst hw0; have := (mem_evenSupport.mp hw1).2; omega
        · have hw2' : w ∈ evenSupport G' L₂₀ := by
            rw [mem_evenSupport] at hw2 ⊢
            have h2 := hw2.2; rw [ho₂s w hw0] at h2; exact ⟨hw2.1, h2⟩
          exact Finset.disjoint_left.mp hdisj₀ hw1 hw2'
      · exact ⟨L₂₀, L₁₀, hcl₂₀, hcl₁₀, hdisj₀.symm, by omega⟩
    · exact ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀, by omega⟩
  obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj', hv0_pos₂⟩ := hex_aligned
  -- Verify `M₁` hypotheses on `L₁'` (ZERO dependence on `v 0`!)
  have hM1_ev : ∀ q ∈ M₁, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM1_get i hi]
    by_cases hlt : i + 1 < m
    · rw [if_pos hlt]; exact ⟨hv_ev _, hv_ev _⟩
    · rw [if_neg hlt]; exact ⟨hv_ev _, hv_ev _⟩
  have hM1_semi : ∀ (j i : ℕ) (hj : j < M₁.length) (hi : i < M₁.length),
      j < i → ¬G.Adj (M₁[i]).1 (M₁[j]).2 := by
    intro j i hj hi hji hadj
    rw [hM1_get i hi, hM1_get j hj] at hadj
    split_ifs at hadj with hi1 hj1
    · rcases hv_deg2 ⟨2 * i + 2, by omega⟩ (by dsimp; omega) _ hadj (hv_ev _) with h | h
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1; omega
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [Nat.mod_eq_of_lt (by omega : 2 * i + 2 + 1 < 2 * m + 1)] at h1; omega
    · omega
    · rcases hv_deg2 ⟨2 * m - 1, by omega⟩ (by dsimp; omega) _ hadj (hv_ev _) with h | h
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1; omega
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [Nat.mod_eq_of_lt (by omega : 2 * m - 1 + 1 < 2 * m + 1)] at h1; omega
    · omega
  have hM1_N : ∀ q ∈ M₁, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
      (∃ r ∈ M₁, w = r.1 ∨ w = r.2) ∨ 1 ≤ endCount L₁' w := by
    intro q hq w hqw hw_ev
    left
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM1_get i hi] at hqw; split_ifs at hqw with hi1
    · rcases hv_deg2 ⟨2 * i + 2, by omega⟩ (by dsimp; omega) w hqw hw_ev with rfl | rfl
      · exact hv_in_M1 (2 * i + 2 - 1) (by omega) (by omega)
      · have hmod : (2 * i + 2 + 1) % (2 * m + 1) = 2 * i + 3 := Nat.mod_eq_of_lt (by omega)
        have h := hv_in_M1 (2 * i + 3) (by omega) (by omega)
        simpa [hmod] using h
    · rcases hv_deg2 ⟨2 * m - 1, by omega⟩ (by dsimp; omega) w hqw hw_ev with rfl | rfl
      · exact hv_in_M1 (2 * m - 1 - 1) (by omega) (by omega)
      · have hmod : (2 * m - 1 + 1) % (2 * m + 1) = 2 * m := by
          have : 2 * m - 1 + 1 = 2 * m := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have h := hv_in_M1 (2 * m) (by omega) (by omega)
        simpa [hmod] using h
  obtain ⟨LG₁, hclG₁, _, hLG1_in, hLG1_out⟩ :=
    clean_absorb_ordered_even_matching_ext G M₁ hM1_disj hM1_ev hM1_semi hcl₁' hM1_N
  -- Transport `L₂'` along the identity `G' = delEdges G (matchingEdgeSet M₂)` and apply `M₂`!
  let G₂' := delEdges G (matchingEdgeSet M₂)
  have hG_eq : G' = G₂' := by dsimp only [G', G₂']; rw [hME_eq]
  have hle12 : G' ≤ G₂' := hG_eq ▸ le_rfl
  have hle21 : G₂' ≤ G' := hG_eq ▸ le_rfl
  let L₂'' : List (PathPiece G₂') := L₂'.map (PathPiece.map (homLe hle12) (homLe_injective hle12))
  have hL₂''_ec : ∀ w : V, endCount L₂'' w = endCount L₂' w := fun w =>
    endCount_map_apply (homLe hle12) (homLe_injective hle12) L₂' w
  have hdeg_eq : ∀ w : V, G₂'.degree w = G'.degree w := by
    intro w
    rw [← G₂'.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
    congr 1; ext z; simp only [mem_neighborFinset]
    exact ⟨fun h => hle21 h, fun h => hle12 h⟩
  have hcl₂'' : IsCleanDecomp G₂' L₂'' := by
    refine ⟨⟨hcl₂'.1.1.map _ _, ?_⟩, ?_, ?_⟩
    · rw [edgeUnion_map, hcl₂'.1.2]
      ext e; simp only [Set.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ x y => exact hle12 he'
      · intro he
        induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), hle21 he, by simp [homLe]⟩
    · intro w hw; rw [hL₂''_ec w]; exact hcl₂'.2.1 w (by rwa [← hdeg_eq w])
    · intro w hw; rw [hL₂''_ec w]; exact hcl₂'.2.2 w (by rwa [← hdeg_eq w])
  have hM2_ev : ∀ q ∈ M₂, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM2_get i hi]
    by_cases h0 : i = 0
    · rw [if_pos h0]; exact ⟨hv_ev _, hv_ev _⟩
    · rw [if_neg h0]; exact ⟨hv_ev _, hv_ev _⟩
  have hM2_semi : ∀ (j i : ℕ) (hj : j < M₂.length) (hi : i < M₂.length),
      j < i → ¬G.Adj (M₂[i]).1 (M₂[j]).2 := by
    intro j i hj hi hji hadj
    rw [hM2_get i hi, hM2_get j hj] at hadj
    split_ifs at hadj with hi0 hj0
    · omega
    · omega
    · rcases hv_deg2 ⟨2 * (m - 1 - i) + 1, by omega⟩ (by dsimp; omega) _ hadj (hv_ev _) with h | h
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1; omega
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [Nat.mod_eq_of_lt (by omega : 2 * (m - 1 - i) + 1 + 1 < 2 * m + 1)] at h1; omega
    · rcases hv_deg2 ⟨2 * (m - 1 - i) + 1, by omega⟩ (by dsimp; omega) _ hadj (hv_ev _) with h | h
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1; omega
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [Nat.mod_eq_of_lt (by omega : 2 * (m - 1 - i) + 1 + 1 < 2 * m + 1)] at h1; omega
  have hv_in_M2 : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k < 2 * m + 1),
      ∃ r ∈ M₂, v ⟨k, hk⟩ = r.1 ∨ v ⟨k, hk⟩ = r.2 := by
    intro k hk0 hk
    by_cases hlast : k ≥ 2 * m - 1
    · refine ⟨M₂[0]'(by omega), List.getElem_mem _, ?_⟩
      rw [hM2_get 0 (by omega), if_pos rfl]
      by_cases hk2m : k = 2 * m
      · left; exact congrArg v (Fin.ext (by dsimp; omega))
      · right; exact congrArg v (Fin.ext (by dsimp; omega))
    · let idx0 := (k - 1) / 2
      let i := m - 1 - idx0
      refine ⟨M₂[i]'(by omega), List.getElem_mem _, ?_⟩
      rw [hM2_get i (by omega), if_neg (by omega)]
      have heq : m - 1 - i = idx0 := by dsimp [i, idx0]; omega
      by_cases hpar : k % 2 = 0
      · right; congr 1; exact Fin.ext (by simp [heq]; dsimp [idx0]; omega)
      · left; congr 1; exact Fin.ext (by simp [heq]; dsimp [idx0]; omega)
  have hM2_N : ∀ q ∈ M₂, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
      (∃ r ∈ M₂, w = r.1 ∨ w = r.2) ∨ 1 ≤ endCount L₂'' w := by
    intro q hq w hqw hw_ev
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM2_get i hi] at hqw; split_ifs at hqw with hi0
    · rcases hv_deg2 ⟨2 * m, by omega⟩ (by dsimp; omega) w hqw hw_ev with rfl | rfl
      · exact Or.inl (hv_in_M2 (2 * m - 1) (by omega) (by omega))
      · right; rw [hL₂''_ec]
        have hmod : (2 * m + 1) % (2 * m + 1) = 0 := Nat.mod_self _
        simpa [hmod] using hv0_pos₂
    · rcases hv_deg2 ⟨2 * (m - 1 - i) + 1, by omega⟩ (by dsimp; omega) w hqw hw_ev with rfl | rfl
      · by_cases hzero : 2 * (m - 1 - i) + 1 - 1 = 0
        · right; rw [hL₂''_ec]; simpa [hzero] using hv0_pos₂
        · exact Or.inl (hv_in_M2 (2 * (m - 1 - i) + 1 - 1) (by omega) (by omega))
      · have hmod : (2 * (m - 1 - i) + 1 + 1) % (2 * m + 1) = 2 * (m - 1 - i) + 2 :=
          Nat.mod_eq_of_lt (by omega)
        left; have h := hv_in_M2 (2 * (m - 1 - i) + 2) (by omega) (by omega)
        simpa [hmod] using h
  obtain ⟨LG₂, hclG₂, _, hLG2_in, hLG2_out⟩ :=
    clean_absorb_ordered_even_matching_ext G M₂ hM2_disj hM2_ev hM2_semi hcl₂'' hM2_N
  -- Verify `Disjoint (evenSupport G LG₁) (evenSupport G LG₂)`!
  refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1e := (mem_evenSupport.mp hw1).2
  have h2e := (mem_evenSupport.mp hw2).2
  by_cases hwM : ∃ (i : ℕ) (hi : i < M₁.length), w = (M₁[i]'hi).1 ∨ w = (M₁[i]'hi).2
  · rcases hwM with ⟨i, hi, rfl | rfl⟩
    · -- `w = (M₁[i]).1` is `(M₂[j]).2`, so `endCount LG₂ w = 0`!
      rw [hM1_get i hi] at h2e
      split_ifs at h2e with hlt
      · have h0 := (hLG2_in (m - 1 - i) (by omega)).2
        rw [hM2_get (m - 1 - i) (by omega), if_neg (by omega)] at h0
        dsimp only at h2e h0
        have heq1 : m - 1 - (m - 1 - i) = i := by omega
        simp only [heq1] at h0; omega
      · have h0 := (hLG2_in 0 (by omega)).2
        rw [hM2_get 0 (by omega), if_pos rfl] at h0
        dsimp only at h2e h0; omega
    · have h0 := (hLG1_in i hi).2; omega
  · push Not at hwM
    have hw_notM1 : ∀ q ∈ M₁, w ≠ q.1 ∧ w ≠ q.2 := fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq; exact hwM i hi
    have hw_notM2 : ∀ q ∈ M₂, w ≠ q.1 ∧ w ≠ q.2 := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [hM2_get i hi]; split_ifs with h0
      · have h := hwM (m - 1) (by omega)
        rw [hM1_get (m - 1) (by omega), if_neg (by omega)] at h
        exact ⟨h.2, h.1⟩
      · have h := hwM (m - 1 - i) (by omega)
        rw [hM1_get (m - 1 - i) (by omega), if_pos (by omega)] at h
        exact ⟨h.2, h.1⟩
    have hw_ev_G' : Even (G'.degree w) := by rw [hdeg_out w hw_notM1]; exact (mem_evenSupport.mp hw1).1
    rw [hLG1_out w hw_notM1] at h1e
    rw [hLG2_out w hw_notM2, hL₂''_ec w] at h2e
    exact Finset.disjoint_left.mp hdisj'
      (mem_evenSupport.mpr ⟨hw_ev_G', h1e⟩) (mem_evenSupport.mpr ⟨hw_ev_G', h2e⟩)

/-- **Isolated Even-Cycle `C_{2m}` (`m ≥ 2`) Unconditional `HasCleanPair` Lift (ALL `Δ`!):**
Let `v : Fin (2 * m) → V` (`m ≥ 2`) be an injective isolated cycle component `v 0 - v 1 - ... - v (2m-1) - v 0`
in `evenSubgraph G` (every `v i` has degree 2 in `evenSubgraph G`!).
Let `M₁ = [(v 1, v 0), (v 3, v 2), ..., (v (2m-3), v (2m-4)), (v (2m-2), v (2m-1))]`.
Then **`HasCleanPair (delEdges G (matchingEdgeSet M₁)) → HasCleanPair G`** unconditionally! -/
theorem hasCleanPair_of_isolated_even_cycle_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m)
    (v : Fin (2 * m) → V) (hv_inj : Function.Injective v)
    (hv_ev : ∀ i : Fin (2 * m), Even (G.degree (v i)))
    (hv_adj : ∀ i : Fin (2 * m), G.Adj (v i) (v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))
    (hv_deg2 : ∀ (i : Fin (2 * m)) (w : V), G.Adj (v i) w → Even (G.degree w) →
      w = v ⟨(i.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∨
      w = v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩)
    (M₁ : List (V × V))
    (hM1_def : M₁ = (List.finRange m).map fun i =>
      if i.val + 1 < m then
        (v ⟨2 * i.val + 1, by omega⟩, v ⟨2 * i.val, by omega⟩)
      else
        (v ⟨2 * m - 2, by omega⟩, v ⟨2 * m - 1, by omega⟩))
    [DecidableRel (delEdges G (matchingEdgeSet M₁)).Adj]
    (hcp' : HasCleanPair (delEdges G (matchingEdgeSet M₁))) : HasCleanPair G := by
  classical
  let M₂ : List (V × V) := (List.finRange m).map fun i =>
    if i.val = 0 then
      (v ⟨2 * m - 1, by omega⟩, v ⟨2 * m - 2, by omega⟩)
    else
      (v ⟨2 * (m - 1 - i.val), by omega⟩, v ⟨2 * (m - 1 - i.val) + 1, by omega⟩)
  have hM1_len : M₁.length = m := by rw [hM1_def, List.length_map, List.length_finRange]
  have hM2_len : M₂.length = m := by simp [M₂]
  have hM1_get : ∀ (i : ℕ) (hi : i < M₁.length),
      M₁[i] = if i + 1 < m then (v ⟨2 * i + 1, by omega⟩, v ⟨2 * i, by omega⟩)
              else (v ⟨2 * m - 2, by omega⟩, v ⟨2 * m - 1, by omega⟩) := by
    intro i hi; subst hM1_def; simp
  have hM2_get : ∀ (i : ℕ) (hi : i < M₂.length),
      M₂[i] = if i = 0 then (v ⟨2 * m - 1, by omega⟩, v ⟨2 * m - 2, by omega⟩)
              else (v ⟨2 * (m - 1 - i), by omega⟩, v ⟨2 * (m - 1 - i) + 1, by omega⟩) := by
    intro i hi; simp [M₂]
  have hadj_consec : ∀ (k : ℕ) (hk : k + 1 < 2 * m), G.Adj (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) := by
    intro k hk
    have h := hv_adj ⟨k, by omega⟩
    have hmod : (k + 1) % (2 * m) = k + 1 := Nat.mod_eq_of_lt hk
    simpa [hmod] using h
  have hM1_disj : IsDisjMatching G M₁ := by
    refine ⟨?_, ?_⟩
    · intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hM1_get i hi]; split_ifs
      · exact (hadj_consec (2 * i) (by omega)).symm
      · convert hadj_consec (2 * m - 2) (by omega) using 2; exact Fin.ext (by dsimp; omega)
    · intro i j hi hj hij
      rw [hM1_get i hi, hM1_get j hj]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro h; have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
  have hM2_disj : IsDisjMatching G M₂ := by
    refine ⟨?_, ?_⟩
    · intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hM2_get i hi]; split_ifs
      · convert (hadj_consec (2 * m - 2) (by omega)).symm using 2; exact Fin.ext (by dsimp; omega)
      · exact hadj_consec (2 * (m - 1 - i)) (by omega)
    · intro i j hi hj hij
      rw [hM2_get i hi, hM2_get j hj]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro h; have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
  have hME_eq : matchingEdgeSet M₁ = matchingEdgeSet M₂ := by
    refine matchingEdgeSet_eq_of_pairs M₁ M₂ ?_ ?_
    · intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hM1_get i hi]; split_ifs with hlt
      · refine ⟨M₂[m - 1 - i]'(by omega), List.getElem_mem _, ?_⟩
        rw [hM2_get (m - 1 - i) (by omega), if_neg (by omega), Sym2.eq_swap]
        exact congrArg₂ (fun x y => s(x, y))
          (congrArg v (Fin.ext (by dsimp; omega))) (congrArg v (Fin.ext (by dsimp; omega)))
      · refine ⟨M₂[0]'(by omega), List.getElem_mem _, ?_⟩
        rw [hM2_get 0 (by omega), if_pos rfl, Sym2.eq_swap]
    · intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [hM2_get i hi]; split_ifs with h0
      · refine ⟨M₁[m - 1]'(by omega), List.getElem_mem _, ?_⟩
        rw [hM1_get (m - 1) (by omega), if_neg (by omega), Sym2.eq_swap]
      · refine ⟨M₁[m - 1 - i]'(by omega), List.getElem_mem _, ?_⟩
        rw [hM1_get (m - 1 - i) (by omega), if_pos (by omega), Sym2.eq_swap]
  have hv_in_M1 : ∀ (k : ℕ) (hk : k < 2 * m), ∃ r ∈ M₁, v ⟨k, hk⟩ = r.1 ∨ v ⟨k, hk⟩ = r.2 := by
    intro k hk
    by_cases hlast : k ≥ 2 * m - 2
    · refine ⟨M₁[m - 1]'(by omega), List.getElem_mem _, ?_⟩
      rw [hM1_get (m - 1) (by omega), if_neg (by omega)]
      by_cases h1 : k = 2 * m - 2
      · left; exact congrArg v (Fin.ext (by dsimp; omega))
      · right; exact congrArg v (Fin.ext (by dsimp; omega))
    · let i := k / 2
      refine ⟨M₁[i]'(by omega), List.getElem_mem _, ?_⟩
      rw [hM1_get i (by omega), if_pos (by omega)]
      by_cases hpar : k % 2 = 0
      · right; exact congrArg v (Fin.ext (by dsimp [i]; omega))
      · left; exact congrArg v (Fin.ext (by dsimp [i]; omega))
  have hv_in_M2 : ∀ (k : ℕ) (hk : k < 2 * m), ∃ r ∈ M₂, v ⟨k, hk⟩ = r.1 ∨ v ⟨k, hk⟩ = r.2 := by
    intro k hk
    by_cases hlast : k ≥ 2 * m - 2
    · refine ⟨M₂[0]'(by omega), List.getElem_mem _, ?_⟩
      rw [hM2_get 0 (by omega), if_pos rfl]
      by_cases h1 : k = 2 * m - 2
      · right; exact congrArg v (Fin.ext (by dsimp; omega))
      · left; exact congrArg v (Fin.ext (by dsimp; omega))
    · let idx0 := k / 2
      let i := m - 1 - idx0
      refine ⟨M₂[i]'(by omega), List.getElem_mem _, ?_⟩
      rw [hM2_get i (by omega), if_neg (by omega)]
      have heq : m - 1 - i = idx0 := by dsimp [i, idx0]; omega
      by_cases hpar : k % 2 = 0
      · left; congr 1; exact Fin.ext (by simp [heq]; dsimp [idx0]; omega)
      · right; congr 1; exact Fin.ext (by simp [heq]; dsimp [idx0]; omega)
  let G' := delEdges G (matchingEdgeSet M₁)
  obtain ⟨_, hdeg_out⟩ := degree_delEdges_matching G M₁ hM1_disj
  obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj'⟩ := hcp'
  have hM1_ev : ∀ q ∈ M₁, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM1_get i hi]
    by_cases hlt : i + 1 < m
    · rw [if_pos hlt]; exact ⟨hv_ev _, hv_ev _⟩
    · rw [if_neg hlt]; exact ⟨hv_ev _, hv_ev _⟩
  have hmod_sub_pos : ∀ a : ℕ, 0 < a → a < 2 * m → (a + 2 * m - 1) % (2 * m) = a - 1 := by
    intro a h0 hlt
    rw [show a + 2 * m - 1 = (a - 1) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hM1_semi : ∀ (j i : ℕ) (hj : j < M₁.length) (hi : i < M₁.length),
      j < i → ¬G.Adj (M₁[i]).1 (M₁[j]).2 := by
    intro j i hj hi hji hadj
    rw [hM1_get i hi, hM1_get j hj] at hadj
    split_ifs at hadj with hi1 hj1
    · rcases hv_deg2 ⟨2 * i + 1, by omega⟩ _ hadj (hv_ev _) with h | h
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [hmod_sub_pos (2 * i + 1) (by omega) (by omega)] at h1; omega
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [Nat.mod_eq_of_lt (by omega : 2 * i + 1 + 1 < 2 * m)] at h1; omega
    · omega
    · rcases hv_deg2 ⟨2 * m - 2, by omega⟩ _ hadj (hv_ev _) with h | h
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [hmod_sub_pos (2 * m - 2) (by omega) (by omega)] at h1; omega
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [Nat.mod_eq_of_lt (by omega : 2 * m - 2 + 1 < 2 * m)] at h1; omega
    · omega
  have hM1_N : ∀ q ∈ M₁, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
      (∃ r ∈ M₁, w = r.1 ∨ w = r.2) ∨ 1 ≤ endCount L₁' w := by
    intro q hq w hqw hw_ev
    left; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM1_get i hi] at hqw; split_ifs at hqw
    · rcases hv_deg2 ⟨2 * i + 1, by omega⟩ w hqw hw_ev with rfl | rfl <;> exact hv_in_M1 _ _
    · rcases hv_deg2 ⟨2 * m - 2, by omega⟩ w hqw hw_ev with rfl | rfl <;> exact hv_in_M1 _ _
  obtain ⟨LG₁, hclG₁, _, hLG1_in, hLG1_out⟩ :=
    clean_absorb_ordered_even_matching_ext G M₁ hM1_disj hM1_ev hM1_semi hcl₁' hM1_N
  let G₂' := delEdges G (matchingEdgeSet M₂)
  have hG_eq : G' = G₂' := by dsimp only [G', G₂']; rw [hME_eq]
  have hle12 : G' ≤ G₂' := hG_eq ▸ le_rfl
  have hle21 : G₂' ≤ G' := hG_eq ▸ le_rfl
  let L₂'' : List (PathPiece G₂') := L₂'.map (PathPiece.map (homLe hle12) (homLe_injective hle12))
  have hL₂''_ec : ∀ w : V, endCount L₂'' w = endCount L₂' w := fun w =>
    endCount_map_apply (homLe hle12) (homLe_injective hle12) L₂' w
  have hdeg_eq : ∀ w : V, G₂'.degree w = G'.degree w := by
    intro w
    rw [← G₂'.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
    congr 1; ext z; simp only [mem_neighborFinset]
    exact ⟨fun h => hle21 h, fun h => hle12 h⟩
  have hcl₂'' : IsCleanDecomp G₂' L₂'' := by
    refine ⟨⟨hcl₂'.1.1.map _ _, ?_⟩, ?_, ?_⟩
    · rw [edgeUnion_map, hcl₂'.1.2]
      ext e; simp only [Set.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact hle12 he'
      · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), hle21 he, by simp [homLe]⟩
    · intro w hw; rw [hL₂''_ec w]; exact hcl₂'.2.1 w (by rwa [← hdeg_eq w])
    · intro w hw; rw [hL₂''_ec w]; exact hcl₂'.2.2 w (by rwa [← hdeg_eq w])
  have hM2_ev : ∀ q ∈ M₂, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM2_get i hi]
    by_cases h0 : i = 0
    · rw [if_pos h0]; exact ⟨hv_ev _, hv_ev _⟩
    · rw [if_neg h0]; exact ⟨hv_ev _, hv_ev _⟩
  have hM2_semi : ∀ (j i : ℕ) (hj : j < M₂.length) (hi : i < M₂.length),
      j < i → ¬G.Adj (M₂[i]).1 (M₂[j]).2 := by
    intro j i hj hi hji hadj
    rw [hM2_get i hi, hM2_get j hj] at hadj
    split_ifs at hadj with hi0 hj0
    · omega
    · omega
    · rcases hv_deg2 ⟨2 * (m - 1 - i), by omega⟩ _ hadj (hv_ev _) with h | h
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        by_cases hz : 2 * (m - 1 - i) = 0
        · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)] at h1; omega
        · rw [hmod_sub_pos (2 * (m - 1 - i)) (by omega) (by omega)] at h1; omega
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [Nat.mod_eq_of_lt (by omega : 2 * (m - 1 - i) + 1 < 2 * m)] at h1; omega
    · rcases hv_deg2 ⟨2 * (m - 1 - i), by omega⟩ _ hadj (hv_ev _) with h | h
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        by_cases hz : 2 * (m - 1 - i) = 0
        · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)] at h1; omega
        · rw [hmod_sub_pos (2 * (m - 1 - i)) (by omega) (by omega)] at h1; omega
      · have h1 := congrArg Fin.val (hv_inj h); dsimp at h1
        rw [Nat.mod_eq_of_lt (by omega : 2 * (m - 1 - i) + 1 < 2 * m)] at h1; omega
  have hM2_N : ∀ q ∈ M₂, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
      (∃ r ∈ M₂, w = r.1 ∨ w = r.2) ∨ 1 ≤ endCount L₂'' w := by
    intro q hq w hqw hw_ev
    left; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hM2_get i hi] at hqw; split_ifs at hqw
    · rcases hv_deg2 ⟨2 * m - 1, by omega⟩ w hqw hw_ev with rfl | rfl <;> exact hv_in_M2 _ _
    · rcases hv_deg2 ⟨2 * (m - 1 - i), by omega⟩ w hqw hw_ev with rfl | rfl <;> exact hv_in_M2 _ _
  obtain ⟨LG₂, hclG₂, _, hLG2_in, hLG2_out⟩ :=
    clean_absorb_ordered_even_matching_ext G M₂ hM2_disj hM2_ev hM2_semi hcl₂'' hM2_N
  refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1e := (mem_evenSupport.mp hw1).2
  have h2e := (mem_evenSupport.mp hw2).2
  by_cases hwM : ∃ (i : ℕ) (hi : i < M₁.length), w = (M₁[i]'hi).1 ∨ w = (M₁[i]'hi).2
  · rcases hwM with ⟨i, hi, rfl | rfl⟩
    · rw [hM1_get i hi] at h2e
      split_ifs at h2e with hlt
      · have h0 := (hLG2_in (m - 1 - i) (by omega)).2
        rw [hM2_get (m - 1 - i) (by omega), if_neg (by omega)] at h0
        dsimp only at h2e h0
        have heq1 : m - 1 - (m - 1 - i) = i := by omega
        simp only [heq1] at h0; omega
      · have h0 := (hLG2_in 0 (by omega)).2
        rw [hM2_get 0 (by omega), if_pos rfl] at h0
        dsimp only at h2e h0; omega
    · have h0 := (hLG1_in i hi).2; omega
  · push Not at hwM
    have hw_notM1 : ∀ q ∈ M₁, w ≠ q.1 ∧ w ≠ q.2 := fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq; exact hwM i hi
    have hw_notM2 : ∀ q ∈ M₂, w ≠ q.1 ∧ w ≠ q.2 := by
      intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [hM2_get i hi]; split_ifs with h0
      · have h := hwM (m - 1) (by omega)
        rw [hM1_get (m - 1) (by omega), if_neg (by omega)] at h; exact ⟨h.2, h.1⟩
      · have h := hwM (m - 1 - i) (by omega)
        rw [hM1_get (m - 1 - i) (by omega), if_pos (by omega)] at h; exact ⟨h.2, h.1⟩
    have hw_ev_G' : Even (G'.degree w) := by rw [hdeg_out w hw_notM1]; exact (mem_evenSupport.mp hw1).1
    rw [hLG1_out w hw_notM1] at h1e
    rw [hLG2_out w hw_notM2, hL₂''_ec w] at h2e
    exact Finset.disjoint_left.mp hdisj'
      (mem_evenSupport.mpr ⟨hw_ev_G', h1e⟩) (mem_evenSupport.mpr ⟨hw_ev_G', h2e⟩)

end Erdos583.C5G3AndCactus
