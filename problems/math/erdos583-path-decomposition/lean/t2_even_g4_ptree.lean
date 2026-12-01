import C6UncondG6
import T2Card7PTree

/-!
# Extended H2/Small-Block Reduction (`T2EvenG4PTree`): Unconditional `PTree B` for `|V_E| ≤ 2` (ALL `n`, ALL `Δ`)
# and `|V(B)| = 8, |V_E| = 4` (ALL `Δ`)

Exports:
1. `pTree_of_halfClean_twoConnected`: `HalfClean B → PTree B` for any 2-connected graph `B`.
2. `halfClean_of_evenVerts_card_le_two` & `pTree_of_evenVerts_card_le_two`: Unconditional
   `HalfClean B` and `PTree B` for EVERY 2-connected graph `B` with `|V_E(B)| ≤ 2` (ALL `n`, ALL `Δ`).
3. `halfCleanAt_even_g4_not_K3K1`: Unconditional `HalfCleanAt B B₀` for EVERY 2-connected
   even-order graph `B` with `|V_E(B)| = 4` whenever `¬(B[V_E] = K₃ ⊔ {v} ∧ B₀ = K₃)` (ALL `n`, ALL `Δ`).
4. `clean_even_g4_K3K1_of_common_nbr`: Unconditional clean decomposition `L` of length `≤ n / 2`
   with `endCount L v = 2` for EVERY even-order graph `B` with `B[V_E] = K₃({x, y, z}) ⊔ {v}`
   whenever `v` and `{x, y, z}` share a common neighbor `o ∈ V_O(B)` (ALL `n`, ALL `Δ`).
5. `pTree_of_card_eight_four_even`: Unconditional `PTree B` for EVERY 2-connected graph `B`
   with `|V(B)| = 8` and `|V_E(B)| = 4` (ALL `Δ`, ZERO hypotheses).
-/

namespace Erdos583.T2EvenG4PTree

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C3H2BookProofs7And8
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6UncondG6

/- ## 1. Basic Clean-Decomposition Counting & `HalfClean → PTree` -/

/-- Every vertex in a 2-connected graph has degree at least 2. -/
lemma min_deg_ge_two {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (v : W) : 2 ≤ B.degree v := by
  by_contra hlt
  push Not at hlt
  have hcard : 3 ≤ Fintype.card W := h2c.1
  have h1 : B.degree v ≤ 1 := by omega
  by_cases h0 : B.degree v = 0
  · obtain ⟨u, huv⟩ : ∃ u : W, u ≠ v := by
      by_contra hall; push Not at hall
      have hle : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
      omega
    obtain ⟨w, hwu, hwv⟩ : ∃ w : W, w ≠ u ∧ w ≠ v := by
      have hne : (Finset.univ.erase u |>.erase v).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (Finset.univ.erase u).card = Fintype.card W - 1 := by simp
        have h2 : ((Finset.univ.erase u).erase v).card = (Finset.univ.erase u).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
        omega
      obtain ⟨w, hw⟩ := hne
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      exact ⟨w, hw.2, hw.1⟩
    have hconn := h2c.2.2 w
    obtain ⟨p⟩ := hconn ⟨v, hwv.symm⟩ ⟨u, hwu.symm⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ b _ hadj _ =>
      have hdeg_pos : 0 < B.degree v := by
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b.val, (mem_neighborFinset B v b.val).mpr hadj⟩
      omega
  · have hdeg1 : B.degree v = 1 := by omega
    rw [← B.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
    obtain ⟨u, hu⟩ := hdeg1
    have huv : B.Adj v u := (mem_neighborFinset B v u).mp (by rw [hu]; exact Finset.mem_singleton_self u)
    obtain ⟨w, hwu, hwv⟩ : ∃ w : W, w ≠ u ∧ w ≠ v := by
      have hne : (Finset.univ.erase u |>.erase v).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (Finset.univ.erase u).card = Fintype.card W - 1 := by simp
        have h2 : ((Finset.univ.erase u).erase v).card = (Finset.univ.erase u).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne, Finset.mem_univ v⟩)
        omega
      obtain ⟨w, hw⟩ := hne
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      exact ⟨w, hw.2, hw.1⟩
    have hconn := h2c.2.2 u
    obtain ⟨p⟩ := hconn ⟨v, huv.ne⟩ ⟨w, hwu⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ b _ hadj _ =>
      have hb_mem : b.val ∈ B.neighborFinset v := (mem_neighborFinset B v b.val).mpr hadj
      rw [hu, Finset.mem_singleton] at hb_mem
      exact b.property hb_mem

/-- The sum of `endCount L v` over all vertices `v` equals `2 * L.length`. -/
lemma sum_endCount_eq_two_mul_length {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} (L : List (PathPiece B)) :
    ∑ v : W, endCount L v = 2 * L.length := by
  induction L with
  | nil => simp [endCount]
  | cons P L ih =>
    have hstep : ∀ v : W, endCount (P :: L) v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L v := by
      intro v; simp only [endCount, List.countP_cons, decide_eq_true_eq]; split_ifs <;> omega
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    simp only [List.length_cons]
    have hsum2 : (∑ v : W, if v = P.fst ∨ v = P.snd then 1 else 0) = 2 := by
      have hsum : (∑ v : W, if v = P.fst ∨ v = P.snd then 1 else 0) =
          (Finset.univ.filter (fun v : W => v = P.fst ∨ v = P.snd)).card := by
        simp [Finset.sum_boole]
      have heq : (Finset.univ.filter (fun v : W => v = P.fst ∨ v = P.snd)) = {P.fst, P.snd} := by
        ext v; simp
      rw [hsum, heq, Finset.card_pair P.ne_ends]
    omega

/-- Handshaking identity for any clean decomposition `L` of `B`:
`2 * |evenSupport B L| + (|V| - |V_E(B)|) = 2 * L.length`. -/
lemma two_mul_evenSupport_add_odd_eq {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {L : List (PathPiece B)} (hclean : IsCleanDecomp B L) :
    2 * (evenSupport B L).card + (Fintype.card W - (C1OrderedEvenMatching.evenVerts B).card) =
      2 * L.length := by
  classical
  have hsum := sum_endCount_eq_two_mul_length L
  set E := C1OrderedEvenMatching.evenVerts B
  set O := Finset.univ \ E
  have hsplit : ∑ v : W, endCount L v = (∑ v ∈ E, endCount L v) + (∑ v ∈ O, endCount L v) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    have hu : E ∪ O = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ E)
    rw [hu]
  have hO_sum : ∑ v ∈ O, endCount L v = O.card := by
    have h1 : ∀ v ∈ O, endCount L v = 1 := fun v hv => by
      have hnotE : v ∉ E := (Finset.mem_sdiff.mp hv).2
      have hodd : Odd (B.degree v) := by
        rw [← Nat.not_even_iff_odd]
        intro hev; exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩)
      exact hclean.2.1 v hodd
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hE_sum : ∑ v ∈ E, endCount L v = 2 * (evenSupport B L).card := by
    have hsub : evenSupport B L ⊆ E := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (mem_evenSupport.mp hv).1⟩
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ v ∈ E \ evenSupport B L, endCount L v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hvE := (Finset.mem_sdiff.mp hv).1
      have hvNot := (Finset.mem_sdiff.mp hv).2
      have hev : Even (B.degree v) := (Finset.mem_filter.mp hvE).2
      rcases hclean.2.2 v hev with h0 | h2
      · exact h0
      · exfalso; exact hvNot (mem_evenSupport.mpr ⟨hev, h2⟩)
    have htwo : ∑ v ∈ evenSupport B L, endCount L v = 2 * (evenSupport B L).card := by
      have h2 : ∀ v ∈ evenSupport B L, endCount L v = 2 := fun v hv => (mem_evenSupport.mp hv).2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hO_card : O.card = Fintype.card W - E.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ]
  omega

/-- If `Even |W|` and `L` is clean with `L.length ≤ |W| / 2`, then
`2 * |evenSupport B L| ≤ |V_E(B)|`. -/
lemma two_mul_evenSupport_le_of_clean_len {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (heven : Even (Fintype.card W))
    {L : List (PathPiece B)} (hclean : IsCleanDecomp B L)
    (hlen : L.length ≤ Fintype.card W / 2) :
    2 * (evenSupport B L).card ≤ (C1OrderedEvenMatching.evenVerts B).card := by
  have h := two_mul_evenSupport_add_odd_eq hclean
  have hle : (C1OrderedEvenMatching.evenVerts B).card ≤ Fintype.card W := by
    calc (C1OrderedEvenMatching.evenVerts B).card ≤ (Finset.univ : Finset W).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card W := Finset.card_univ
  rcases heven with ⟨k, hk⟩
  omega

/-- Every 2-connected graph `B` satisfying `HalfClean B` satisfies `PTree B`. -/
theorem pTree_of_halfClean_twoConnected {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hHC : HalfClean B) :
    PTree B := by
  classical
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := by
    intro v _
    have hge2 := min_deg_ge_two h2c v
    rw [← B.card_neighborFinset_eq_degree] at hge2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  intro y t ht
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  have hB₀_ev : ∀ v ∈ B₀, Even (B.degree v) := fun v hv => (Finset.mem_filter.mp hv).2.1
  obtain ⟨L₀, hclean, hhalf⟩ := hHC B₀ hB₀_ev
  obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
  change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card ≤
    (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
  have hec_y_le2 : endCount L₀ y ≤ 2 := by
    rcases Nat.even_or_odd (B.degree y) with hev | hodd
    · rcases hclean.2.2 y hev with h0 | h2 <;> omega
    · have := hclean.2.1 y hodd; omega
  have hcard_er : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  exact ⟨L, hdec, by omega, by omega⟩

/- ## 2. Unconditional `|V_E(B)| ≤ 2` (ALL `n`, ALL `Δ`) -/

/-- If `|V_E(B)| ≤ 2`, then `B[V_E(B)]` is a forest (`IsEvenForest B`). -/
lemma isEvenForest_of_evenVerts_card_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : (C1OrderedEvenMatching.evenVerts B).card ≤ 2) :
    IsEvenForest B := by
  intro v c hc
  have hge3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hcard_supp : 3 ≤ c.support.tail.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen_tail]; exact hge3
  have hsub : c.support.tail.toFinset ⊆ C1OrderedEvenMatching.evenVerts B := by
    have hmem_edge : ∀ {a b : W} (q : (evenSubgraph B).Walk a b),
        0 < q.length → ∀ z ∈ q.support, ∃ e ∈ q.edges, z ∈ e := by
      intro a b q
      induction q with
      | nil => intro h; simp at h
      | @cons a1 b1 c1 h1 q1 ih =>
        intro _ z hz
        rcases (by simpa using hz : z = a1 ∨ z ∈ q1.support) with rfl | hz1
        · exact ⟨s(z, b1), by simp, by simp⟩
        · cases q1 with
          | nil =>
            have : z = b1 := by simpa using hz1
            exact ⟨s(a1, b1), by simp, this ▸ by simp⟩
          | cons h2 q2 =>
            obtain ⟨e, he, hze⟩ := ih (by simp) z hz1
            exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
    intro w hw
    have hw_mem : w ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp hw)
    obtain ⟨e, he, hwe⟩ := hmem_edge c (by omega) w hw_mem
    have he_adj : e ∈ (evenSubgraph B).edgeSet := Walk.edges_subset_edgeSet c he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he_adj
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, he_adj.2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, he_adj.2.2⟩
  have hle := Finset.card_le_card hsub
  omega

/-- Unconditional `HalfClean B` for EVERY graph `B` with `|V_E(B)| ≤ 2` (ALL `n`, ALL `Δ`). -/
theorem halfClean_of_evenVerts_card_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : (C1OrderedEvenMatching.evenVerts B).card ≤ 2) :
    HalfClean B :=
  halfClean_of_evenForest B (isEvenForest_of_evenVerts_card_le_two B hcard)

/-- Unconditional `PTree B` for EVERY 2-connected graph `B` with `|V_E(B)| ≤ 2` (ALL `n`, ALL `Δ`). -/
theorem pTree_of_evenVerts_card_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hcard : (C1OrderedEvenMatching.evenVerts B).card ≤ 2) :
    PTree B :=
  pTree_of_halfClean_twoConnected B h2c (halfClean_of_evenVerts_card_le_two B hcard)

/- ## 3. Unconditional `|V_E(B)| = 4` HalfClean Engine (ALL even `n`, ALL `Δ`) -/

/-- If `evenVerts B = {a, b, c, d}` and `{b, c, d}` is an independent set in `B`,
then every edge of `B[V_E]` is incident to `a`, so `B[V_E]` is a star — hence `IsEvenForest B`! -/
private lemma isEvenForest_of_star_evenVerts {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {a b c d : W}
    (heq : C1OrderedEvenMatching.evenVerts B = {a, b, c, d})
    (hbc : ¬ B.Adj b c) (hbd : ¬ B.Adj b d) (hcd : ¬ B.Adj c d) :
    IsEvenForest B := by
  have hedge_a : ∀ x y : W, (evenSubgraph B).Adj x y → x = a ∨ y = a := by
    intro x y hxy
    have hadj : B.Adj x y := hxy.1
    have hx : x ∈ ({a, b, c, d} : Finset W) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy.2.1⟩
    have hy : y ∈ ({a, b, c, d} : Finset W) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.2.2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hadj (B.loopless.irrefl _)
      · exact absurd hadj hbc
      · exact absurd hadj hbd
    · rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hadj.symm hbc
      · exact absurd hadj (B.loopless.irrefl _)
      · exact absurd hadj hcd
    · rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hadj.symm hbd
      · exact absurd hadj.symm hcd
      · exact absurd hadj (B.loopless.irrefl _)
  intro v p hp
  have hge3 : 3 ≤ p.length := hp.three_le_length
  have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
  have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
  have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have htail_get : ∀ i : ℕ, (hi : i < p.length) →
      p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
    intro i hi
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
  have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j →
      p.getVert (i + 1) ≠ p.getVert (j + 1) := by
    intro i j hi hj hij heqv
    have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    have h1 := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
      (by simpa only [htail_get i hi, htail_get j hj] using heqv)
    exact hij (Fin.mk.inj h1)
  have hget0 : p.getVert 0 = p.getVert p.length := by
    rw [Walk.getVert_zero, Walk.getVert_length]
  rcases hedge_a _ _ hadj01 with h0 | h1
  · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0.trans h.symm)
    rcases hedge_a _ _ hadj12 with h1' | h2
    · exact h1ne h1'
    · have h2eq : p.getVert 2 = p.getVert p.length := h2.trans (h0.symm.trans hget0)
      exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
        (by simpa [show p.length - 1 + 1 = p.length by omega] using h2eq)
  · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1.trans h.symm)
    rcases hedge_a _ _ hadj23 with h2' | h3
    · exact h2ne h2'
    · have h13 : p.getVert 1 = p.getVert 3 := h1.trans h3.symm
      by_cases hlen3 : p.length = 3
      · have h03 : p.getVert 0 = p.getVert 3 := hlen3 ▸ hget0
        exact hadj01.1.ne (h03.trans h13.symm)
      · exact hne_get 0 2 (by omega) (by omega) (by omega) h13

/-- Helper: given a 4-element `evenVerts B` and `B₀ ⊆ evenVerts B` with `B₀.card = 1`,
`B` admits a clean decomposition `L` with `2 * (B₀ ∩ evenSupport B L).card ≤ 1` (ALL even `n`, ALL `Δ`). -/
private lemma halfCleanAt_even_g4_card1 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (heven : Even (Fintype.card W)) (h2c : IsTwoConnected B)
    (hg4 : (C1OrderedEvenMatching.evenVerts B).card = 4)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B)
    (hB₀_card : B₀.card = 1) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  obtain ⟨a, hB₀_eq⟩ := Finset.card_eq_one.mp hB₀_card
  have haE : a ∈ C1OrderedEvenMatching.evenVerts B := hB₀_sub (hB₀_eq.symm ▸ Finset.mem_singleton_self a)
  set R := (C1OrderedEvenMatching.evenVerts B).erase a
  have hR_card : R.card = 3 := by rw [Finset.card_erase_of_mem haE, hg4]
  obtain ⟨b, c, d, hbc_ne, hbd_ne, hcd_ne, hR_eq⟩ := Finset.card_eq_three.mp hR_card
  have hab_ne : a ≠ b := (Finset.mem_erase.mp (hR_eq.symm ▸ (by simp : b ∈ ({b, c, d} : Finset W)))).1.symm
  have hac_ne : a ≠ c := (Finset.mem_erase.mp (hR_eq.symm ▸ (by simp : c ∈ ({b, c, d} : Finset W)))).1.symm
  have had_ne : a ≠ d := (Finset.mem_erase.mp (hR_eq.symm ▸ (by simp : d ∈ ({b, c, d} : Finset W)))).1.symm
  have hVE_eq : C1OrderedEvenMatching.evenVerts B = {a, b, c, d} := by
    rw [← Finset.insert_erase haE]
    exact congrArg (insert a) hR_eq
  -- If `{b, c, d}` has an edge `s(x, y)` (with third vertex `z`), delete `s(x, y)`, apply
  -- `clean_even_g_two_choose_two` at `z`, and prepend the 1-edge path `[x, y]`!
  by_cases hedge : B.Adj b c ∨ B.Adj b d ∨ B.Adj c d
  · obtain ⟨x, y, z, hxy_adj, hxa, hya, hza, hxz, hyz, hVE_perm⟩ :
        ∃ x y z : W, B.Adj x y ∧ x ≠ a ∧ y ≠ a ∧ z ≠ a ∧ x ≠ z ∧ y ≠ z ∧
          C1OrderedEvenMatching.evenVerts B = {a, x, y, z} := by
      rcases hedge with h | h | h
      · exact ⟨b, c, d, h, hab_ne.symm, hac_ne.symm, had_ne.symm, hbd_ne, hcd_ne, hVE_eq⟩
      · exact ⟨b, d, c, h, hab_ne.symm, had_ne.symm, hac_ne.symm, hbc_ne, hcd_ne.symm,
          by rw [hVE_eq]; ext u; simp [or_comm]⟩
      · exact ⟨c, d, b, h, hac_ne.symm, had_ne.symm, hab_ne.symm, hbc_ne.symm, hbd_ne.symm,
          by rw [hVE_eq]; ext u; simp [or_comm, or_left_comm]⟩
    have hx_ev : Even (B.degree x) :=
      (Finset.mem_filter.mp (show x ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE_perm]; simp)).2
    have hy_ev : Even (B.degree y) :=
      (Finset.mem_filter.mp (show y ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE_perm]; simp)).2
    set H := delEdges B {s(x, y)}
    obtain ⟨hdx, hdy, hdo⟩ := degree_delSingle B hxy_adj
    change H.degree x + 1 = B.degree x at hdx
    change H.degree y + 1 = B.degree y at hdy
    change ∀ v : W, v ≠ x → v ≠ y → H.degree v = B.degree v at hdo
    have hVE_H : C1OrderedEvenMatching.evenVerts H = {z, a} := by
      ext v
      simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hvx : v = x
      · subst v
        have hodd : ¬ Even (H.degree x) := by rcases hx_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
        simp [hodd, hxz, hxa]
      · by_cases hvy : v = y
        · subst v
          have hodd : ¬ Even (H.degree y) := by rcases hy_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
          simp [hodd, hyz, hya]
        · rw [hdo v hvx hvy]
          have hmem : Even (B.degree v) ↔ v ∈ ({a, x, y, z} : Finset W) := by
            rw [← hVE_perm]; simp [C1OrderedEvenMatching.evenVerts]
          rw [hmem]
          simp [hvx, hvy, or_comm]
    have hz_pos : 0 < H.degree z := by
      rw [hdo z hxz.symm hyz.symm]
      have := min_deg_ge_two h2c z; omega
    obtain ⟨L_H, hclean_H, _, _, hec_a⟩ :=
      clean_even_g_two_choose_two H heven hza hVE_H hz_pos
    -- Map `L_H` into `B` and prepend the 1-edge path `Pxy`!
    have hle : H ≤ B := delEdges_le B {s(x, y)}
    let L₁ : List (PathPiece B) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
    let Pxy : PathPiece B :=
      { fst := x
        snd := y
        walk := Walk.cons hxy_adj Walk.nil
        isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy_adj.ne])
        ne_ends := hxy_adj.ne }
    have hL₁_disj : PairwiseEdgeDisj L₁ := hclean_H.1.1.map (homLe hle) (homLe_injective hle)
    have hL₁_u : edgeUnion L₁ = B.edgeSet \ {s(x, y)} := by
      rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean_H.1.2]
      ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
      constructor
      · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u w => exact he'
      · intro he; induction e using Sym2.ind with | _ u w => exact ⟨s(u, w), he, by simp [homLe]⟩
    have hL₁_ec : ∀ v : W, endCount L₁ v = endCount L_H v := fun v =>
      endCount_map_apply (homLe hle) (homLe_injective hle) L_H v
    have hPxy_edges : Pxy.walk.toSubgraph.edgeSet = {s(x, y)} := by
      ext e; simp [Pxy]
    have hpd : PairwiseEdgeDisj (Pxy :: L₁) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨?_, hL₁_disj⟩
      intro Q hQ
      rw [Set.disjoint_left]
      intro e heP heQ
      rw [hPxy_edges, Set.mem_singleton_iff] at heP
      have heU : e ∈ edgeUnion L₁ := Set.mem_biUnion hQ heQ
      rw [hL₁_u, Set.mem_sdiff, Set.mem_singleton_iff] at heU
      exact heU.2 heP
    have hu : edgeUnion (Pxy :: L₁) = B.edgeSet := by
      rw [edgeUnion_cons, hPxy_edges, hL₁_u]
      ext e; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro (rfl | ⟨he, _⟩); exact hxy_adj; exact he
      · intro he; by_cases h : e = s(x, y); exact Or.inl h; exact Or.inr ⟨he, h⟩
    have hec : ∀ v : W, endCount (Pxy :: L₁) v =
        (if v = x ∨ v = y then 1 else 0) + endCount L_H v := by
      intro v
      rw [endCount_cons, hL₁_ec]
    have hclean : IsCleanDecomp B (Pxy :: L₁) := by
      refine ⟨⟨hpd, hu⟩, ?_, ?_⟩
      · intro v hv_odd
        have hvx : v ≠ x := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hx_ev)
        have hvy : v ≠ y := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hy_ev)
        rw [hec v, if_neg (not_or.mpr ⟨hvx, hvy⟩), zero_add]
        exact hclean_H.2.1 v (by rwa [hdo v hvx hvy])
      · intro v hv_ev
        rw [hec v]
        by_cases hvx : v = x
        · subst v
          rw [if_pos (Or.inl rfl)]
          have hH_odd : Odd (H.degree x) := by rcases hx_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          rw [hclean_H.2.1 x hH_odd]; exact Or.inr rfl
        · by_cases hvy : v = y
          · subst v
            rw [if_pos (Or.inr rfl)]
            have hH_odd : Odd (H.degree y) := by rcases hy_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
            rw [hclean_H.2.1 y hH_odd]; exact Or.inr rfl
          · rw [if_neg (not_or.mpr ⟨hvx, hvy⟩), zero_add]
            exact hclean_H.2.2 v (by rwa [hdo v hvx hvy])
    refine ⟨Pxy :: L₁, hclean, ?_⟩
    have ha_notS : a ∉ evenSupport B (Pxy :: L₁) := by
      intro hmem
      have h2 := (mem_evenSupport.mp hmem).2
      rw [hec a, if_neg (not_or.mpr ⟨hxa.symm, hya.symm⟩), hec_a] at h2
      omega
    have hempty : B₀ ∩ evenSupport B (Pxy :: L₁) = ∅ := by
      rw [hB₀_eq, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hva, hvS⟩
      rw [Finset.mem_singleton] at hva
      exact ha_notS (hva ▸ hvS)
    rw [hempty, Finset.card_empty]; omega
  · -- `{b, c, d}` is independent ⇒ `B[V_E]` is a star centered at `a` ⇒ `IsEvenForest B`!
    push Not at hedge
    have hfor : IsEvenForest B :=
      isEvenForest_of_star_evenVerts hVE_eq hedge.1 hedge.2.1 hedge.2.2
    exact halfClean_of_evenForest B hfor B₀ (fun v hv => (Finset.mem_filter.mp (hB₀_sub hv)).2)

/-- **Universal `g = 4` `HalfCleanAt` Theorem (ALL even `n`, ALL `Δ`):**
For EVERY 2-connected even-order graph `B` with `|V_E(B)| = 4` and EVERY `B₀ ⊆ V_E(B)`,
`B` satisfies `HalfCleanAt B B₀` EXCEPT possibly when `B₀.card = 3`, `V_E(B) = {v, x, y, z}`,
`B₀ = {x, y, z}`, and `B[V_E(B)] = K₃({x, y, z}) ⊔ {v}`! -/
theorem halfCleanAt_even_g4_not_K3K1 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (heven : Even (Fintype.card W)) (h2c : IsTwoConnected B)
    (hg4 : (C1OrderedEvenMatching.evenVerts B).card = 4)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B)
    (hnot_exc : ∀ v x y z : W,
      C1OrderedEvenMatching.evenVerts B = {v, x, y, z} →
      v ≠ x → v ≠ y → v ≠ z → x ≠ y → x ≠ z → y ≠ z →
      B₀ = {x, y, z} →
      ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬B.Adj v x ∧ ¬B.Adj v y ∧ ¬B.Adj v z)) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  have hB₀_le4 : B₀.card ≤ 4 := hg4 ▸ Finset.card_le_card hB₀_sub
  by_cases h0 : B₀.card = 0
  · obtain ⟨L, hclean, _⟩ := clean_even_g_le_four_uncond B heven (by omega)
    have hBe : B₀ = ∅ := Finset.card_eq_zero.mp h0
    exact ⟨L, hclean, by simp [hBe]⟩
  by_cases h4 : B₀.card = 4
  · obtain ⟨L, hclean, hlen⟩ := clean_even_g_le_four_uncond B heven (by omega)
    have hS_le2 : 2 * (evenSupport B L).card ≤ 4 :=
      hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
    have hinter : (B₀ ∩ evenSupport B L).card ≤ (evenSupport B L).card :=
      Finset.card_le_card Finset.inter_subset_right
    exact ⟨L, hclean, by omega⟩
  by_cases h1 : B₀.card = 1
  · exact halfCleanAt_even_g4_card1 heven h2c hg4 hB₀_sub h1
  by_cases h2 : B₀.card = 2
  · -- `B₀ = {a, b}`, `V_E \ B₀ = {c, d}`. At least one of `c, d` satisfies `hnot_k3_iso`!
    obtain ⟨a, b, hab, hB₀_eq⟩ := Finset.card_eq_two.mp h2
    have hcomp_card : (C1OrderedEvenMatching.evenVerts B \ B₀).card = 2 := by
      rw [Finset.card_sdiff_of_subset hB₀_sub, hg4, h2]
    obtain ⟨c, d, hcd, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
    have hc_notB : c ∉ B₀ := (Finset.mem_sdiff.mp (hcomp_eq.symm ▸ (by simp : c ∈ ({c, d} : Finset W)))).2
    have hd_notB : d ∉ B₀ := (Finset.mem_sdiff.mp (hcomp_eq.symm ▸ (by simp : d ∈ ({c, d} : Finset W)))).2
    have hac : a ≠ c := fun h => hc_notB (h ▸ hB₀_eq.symm ▸ by simp)
    have had : a ≠ d := fun h => hd_notB (h ▸ hB₀_eq.symm ▸ by simp)
    have hbc : b ≠ c := fun h => hc_notB (h ▸ hB₀_eq.symm ▸ by simp)
    have hbd : b ≠ d := fun h => hd_notB (h ▸ hB₀_eq.symm ▸ by simp)
    have hVE_eq : C1OrderedEvenMatching.evenVerts B = {c, d, a, b} := by
      rw [← Finset.union_sdiff_of_subset hB₀_sub, hcomp_eq, hB₀_eq]
      ext u; simp [or_comm, or_left_comm]
    have hfinish : ∀ w : W, w ∈ C1OrderedEvenMatching.evenVerts B → w ∉ B₀ →
        (∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ Fintype.card W / 2 ∧ endCount L w = 2) →
        ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
      intro w hwE hwNot ⟨L, hclean, hlen, hecw⟩
      have hS_le2 : 2 * (evenSupport B L).card ≤ 4 :=
        hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
      have hwS : w ∈ evenSupport B L := mem_evenSupport.mpr ⟨(Finset.mem_filter.mp hwE).2, hecw⟩
      have hsub : B₀ ∩ evenSupport B L ⊆ (evenSupport B L).erase w := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => hwNot (h ▸ (Finset.mem_inter.mp hu).1), (Finset.mem_inter.mp hu).2⟩
      have hcard_le : (B₀ ∩ evenSupport B L).card ≤ (evenSupport B L).card - 1 := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hwS] at h1; exact h1
      exact ⟨L, hclean, by omega⟩
    by_cases hnot_c : ¬(B.Adj d a ∧ B.Adj a b ∧ B.Adj d b ∧ ¬B.Adj c d ∧ ¬B.Adj c a ∧ ¬B.Adj c b)
    · have hc_pos : 0 < B.degree c := by have := min_deg_ge_two h2c c; omega
      have hcE : c ∈ C1OrderedEvenMatching.evenVerts B := by rw [hVE_eq]; simp
      exact hfinish c hcE hc_notB
        (clean_even_g_four_choose_two B heven hcd hac.symm hbc.symm had.symm hbd.symm hab hVE_eq hc_pos hnot_c)
    · push Not at hnot_c
      -- `d` is adjacent to `a` (since `B.Adj d a`), so `d` satisfies `hnot_k3_iso`!
      have hVE_eq' : C1OrderedEvenMatching.evenVerts B = {d, c, a, b} := by
        rw [hVE_eq]; ext u; simp [or_comm, or_left_comm]
      have hnot_d : ¬(B.Adj c a ∧ B.Adj a b ∧ B.Adj c b ∧ ¬B.Adj d c ∧ ¬B.Adj d a ∧ ¬B.Adj d b) :=
        fun h => h.2.2.2.2.1 hnot_c.1
      have hd_pos : 0 < B.degree d := by have := min_deg_ge_two h2c d; omega
      have hdE : d ∈ C1OrderedEvenMatching.evenVerts B := by rw [hVE_eq']; simp
      exact hfinish d hdE hd_notB
        (clean_even_g_four_choose_two B heven hcd.symm had.symm hbd.symm hac.symm hbc.symm hab hVE_eq' hd_pos hnot_d)
  · -- `B₀.card = 3`!
    have h3 : B₀.card = 3 := by omega
    have hcomp_card : (C1OrderedEvenMatching.evenVerts B \ B₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hB₀_sub, hg4, h3]
    obtain ⟨v, hcomp_eq⟩ := Finset.card_eq_one.mp hcomp_card
    have hvE : v ∈ C1OrderedEvenMatching.evenVerts B :=
      (Finset.mem_sdiff.mp (hcomp_eq.symm ▸ Finset.mem_singleton_self v)).1
    have hvNot : v ∉ B₀ :=
      (Finset.mem_sdiff.mp (hcomp_eq.symm ▸ Finset.mem_singleton_self v)).2
    obtain ⟨x, y, z, hxy, hxz, hyz, hB₀_eq⟩ := Finset.card_eq_three.mp h3
    have hvx : v ≠ x := fun h => hvNot (h ▸ hB₀_eq.symm ▸ by simp)
    have hvy : v ≠ y := fun h => hvNot (h ▸ hB₀_eq.symm ▸ by simp)
    have hvz : v ≠ z := fun h => hvNot (h ▸ hB₀_eq.symm ▸ by simp)
    have hVE_eq : C1OrderedEvenMatching.evenVerts B = {v, x, y, z} := by
      rw [← Finset.union_sdiff_of_subset hB₀_sub, hcomp_eq, hB₀_eq]
      ext u; simp [or_comm, or_left_comm]
    have hnot_k3 : ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬B.Adj v x ∧ ¬B.Adj v y ∧ ¬B.Adj v z) :=
      hnot_exc v x y z hVE_eq hvx hvy hvz hxy hxz hyz hB₀_eq
    have hv_pos : 0 < B.degree v := by have := min_deg_ge_two h2c v; omega
    obtain ⟨L, hclean, hlen, hecv⟩ :=
      clean_even_g_four_choose_two B heven hvx hvy hvz hxy hxz hyz hVE_eq hv_pos hnot_k3
    have hS_le2 : 2 * (evenSupport B L).card ≤ 4 :=
      hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
    have hvS : v ∈ evenSupport B L := mem_evenSupport.mpr ⟨(Finset.mem_filter.mp hvE).2, hecv⟩
    have hsub : B₀ ∩ evenSupport B L ⊆ (evenSupport B L).erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hvNot (h ▸ (Finset.mem_inter.mp hu).1), (Finset.mem_inter.mp hu).2⟩
    have hcard_le : (B₀ ∩ evenSupport B L).card ≤ (evenSupport B L).card - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvS] at h1; exact h1
    exact ⟨L, hclean, by omega⟩

/-- **Unconditional `K₃ ⊔ {v}` Common-Neighbor Absorption (ALL even `n`, ALL `Δ`):**
If `evenVerts B = {v, x, y, z}`, `B[V_E] = K₃({x, y, z}) ⊔ {v}`, and there exists `o`
adjacent to `v` and to at least one of `{x, y, z}`, then `B` admits a clean decomposition `L`
of length `≤ n / 2` with **`endCount L v = 2`**!
Proof: delete the single edge `s(v, o)`, apply `clean_even_g_four_choose_two` at `o` on `H`,
then absorb `s(v, o)` with **ZERO new paths** via `absorb_uncovered_edge_of_nb_surplus`
(since every neighbor of `v` in `B` is odd in `B`, hence has `endCount L₀ ≥ 1`, so `|Z_v| = 0 < 2`)! -/
theorem clean_even_g4_K3K1_of_common_nbr {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (heven : Even (Fintype.card W))
    {v x y z o : W}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hVE_eq : C1OrderedEvenMatching.evenVerts B = {v, x, y, z})
    (hnvx : ¬ B.Adj v x) (hnvy : ¬ B.Adj v y) (hnvz : ¬ B.Adj v z)
    (hvo : B.Adj v o)
    (hoK3 : B.Adj o x ∨ B.Adj o y ∨ B.Adj o z) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ L.length ≤ Fintype.card W / 2 ∧ endCount L v = 2 := by
  classical
  have hov : o ≠ v := hvo.ne.symm
  have hox : o ≠ x := fun h => hnvx (h ▸ hvo)
  have hoy : o ≠ y := fun h => hnvy (h ▸ hvo)
  have hoz : o ≠ z := fun h => hnvz (h ▸ hvo)
  have hv_ev : Even (B.degree v) :=
    (Finset.mem_filter.mp (show v ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE_eq]; simp)).2
  have ho_odd : Odd (B.degree o) := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have hm : o ∈ ({v, x, y, z} : Finset W) :=
      hVE_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ o, hev⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hov rfl
    · exact hox rfl
    · exact hoy rfl
    · exact hoz rfl
  set H := delEdges B {s(v, o)}
  obtain ⟨hdv, hdo_deg, hdu⟩ := degree_delSingle B hvo
  change H.degree v + 1 = B.degree v at hdv
  change H.degree o + 1 = B.degree o at hdo_deg
  change ∀ u : W, u ≠ v → u ≠ o → H.degree u = B.degree u at hdu
  have hv_oddH : Odd (H.degree v) := by rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have ho_evH : Even (H.degree o) := by rcases ho_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hVE_H : C1OrderedEvenMatching.evenVerts H = {o, x, y, z} := by
    ext u
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases huv : u = v
    · subst u
      have hne : ¬ Even (H.degree v) := Nat.not_even_iff_odd.mpr hv_oddH
      simp [hne, hov.symm, hvx, hvy, hvz]
    · by_cases huo : u = o
      · subst u; simp [ho_evH]
      · rw [hdu u huv huo]
        have hmem : Even (B.degree u) ↔ u ∈ ({v, x, y, z} : Finset W) := by
          rw [← hVE_eq]; simp [C1OrderedEvenMatching.evenVerts]
        rw [hmem]; simp [huv, huo]
  have hoK3_H : H.Adj o x ∨ H.Adj o y ∨ H.Adj o z := by
    have hnot_eq : ∀ u : W, u ≠ v → s(o, u) ≠ s(v, o) := by
      intro u huv heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hov h1
      · exact huv h2
    rcases hoK3 with h | h | h
    · exact Or.inl ⟨h, hnot_eq x hvx.symm⟩
    · exact Or.inr (Or.inl ⟨h, hnot_eq y hvy.symm⟩)
    · exact Or.inr (Or.inr ⟨h, hnot_eq z hvz.symm⟩)
  have ho_posH : 0 < H.degree o := by
    rw [← H.card_neighborFinset_eq_degree]
    rcases hoK3_H with h | h | h
    · exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset H o x).mpr h⟩
    · exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset H o y).mpr h⟩
    · exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset H o z).mpr h⟩
  have hnot_k3_H : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬H.Adj o x ∧ ¬H.Adj o y ∧ ¬H.Adj o z) := by
    intro h
    rcases hoK3_H with h1 | h1 | h1
    · exact h.2.2.2.1 h1
    · exact h.2.2.2.2.1 h1
    · exact h.2.2.2.2.2 h1
  obtain ⟨L₀, hclean₀, hlen₀, hec₀_o⟩ :=
    clean_even_g_four_choose_two H heven hox hoy hoz hxy hxz hyz hVE_H ho_posH hnot_k3_H
  -- Map `L₀` into `B` and absorb `s(v, o)` via `absorb_uncovered_edge_of_nb_surplus`!
  have hle : H ≤ B := delEdges_le B {s(v, o)}
  let L₁ : List (PathPiece B) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL₁_len : L₁.length = L₀.length := List.length_map _
  have hL₁_disj : PairwiseEdgeDisj L₁ := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL₁_u : edgeUnion L₁ = B.edgeSet \ {s(v, o)} := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
    · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
  have hL₁_ec : ∀ u : W, endCount L₁ u = endCount L₀ u := fun u =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ u
  have hnot_vo : s(v, o) ∉ edgeUnion L₁ := by rw [hL₁_u]; simp
  have hZ_empty : Finset.univ.filter (fun u : W => B.Adj v u ∧ endCount L₁ u = 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨hvu, hecu0⟩
    rw [hL₁_ec] at hecu0
    by_cases huo : u = o
    · subst u; omega
    · have huv : u ≠ v := hvu.ne.symm
      have hu_oddB : Odd (B.degree u) := by
        rw [← Nat.not_even_iff_odd]
        intro hev
        have hm : u ∈ ({v, x, y, z} : Finset W) :=
          hVE_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hev⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact huv rfl
        · exact hnvx hvu
        · exact hnvy hvu
        · exact hnvz hvu
      have hu_oddH : Odd (H.degree u) := by rwa [hdu u huv huo]
      have := hclean₀.2.1 u hu_oddH; omega
  have hsurp : (Finset.univ.filter (fun u : W => B.Adj v u ∧ endCount L₁ u = 0)).card < endCount L₁ o := by
    rw [hZ_empty, Finset.card_empty, hL₁_ec, hec₀_o]; omega
  obtain ⟨L, hL_len, hL_disj, hL_u, hL_ecv, hL_eco, hL_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj v o hvo hnot_vo hsurp
  have hL₁_ecv : endCount L₁ v = 1 := by rw [hL₁_ec]; exact hclean₀.2.1 v hv_oddH
  have hL₁_eco : endCount L₁ o = 2 := by rw [hL₁_ec]; exact hec₀_o
  refine ⟨L, ⟨⟨hL_disj, ?_⟩, ?_, ?_⟩, by omega, by omega⟩
  · rw [hL_u, hL₁_u]; ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩); exact hvo; exact he
    · intro he; by_cases h : e = s(v, o); exact Or.inl h; exact Or.inr ⟨he, h⟩
  · intro u hu_odd
    by_cases huo : u = o
    · subst u; omega
    · have huv : u ≠ v := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hv_ev)
      rw [hL_ecO u huv huo, hL₁_ec]
      exact hclean₀.2.1 u (by rwa [hdu u huv huo])
  · intro u hu_ev
    by_cases huv : u = v
    · subst u; exact Or.inr (by omega)
    · have huo : u ≠ o := fun h => (Nat.not_even_iff_odd.mpr ho_odd) (h ▸ hu_ev)
      rw [hL_ecO u huv huo, hL₁_ec]
      exact hclean₀.2.2 u (by rwa [hdu u huv huo])

/- ## 4. Unconditional `|V(B)| = 8, |V_E(B)| = 4` Theorem (ALL `Δ`) -/

/-- **UNCONDITIONAL `|V(B)| = 8, |V_E(B)| = 4` THEOREM (`T2EvenG4PTree`):**
Every 2-connected graph `B` with `|V(B)| = 8` and `|V_E(B)| = 4` (ALL `Δ`, ZERO hypotheses!)
satisfies `PTree B`. -/
theorem pTree_of_card_eight_four_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg4 : (C1OrderedEvenMatching.evenVerts B).card = 4) :
    PTree B := by
  classical
  -- Step 1: If Δ(B) ≤ 5, Delta<=5 stage (`Erdos583R2H1Final`) closes it immediately!
  by_cases hΔ5 : ∀ u : W, B.degree u ≤ 5
  · exact Erdos583.R2H1Final.erdos_583_R2_H1 B h2c hΔ5
  -- Step 2: Otherwise `∃ u, 6 ≤ B.degree u`. Prove `HalfClean B`!
  push Not at hΔ5
  obtain ⟨u, hdu⟩ := hΔ5
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  apply pTree_of_halfClean_twoConnected B h2c
  intro B₀ hB₀_ev
  have hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hB₀_ev w hw⟩
  by_cases hnot_exc : ∀ v x y z : W,
      C1OrderedEvenMatching.evenVerts B = {v, x, y, z} →
      v ≠ x → v ≠ y → v ≠ z → x ≠ y → x ≠ z → y ≠ z →
      B₀ = {x, y, z} →
      ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬B.Adj v x ∧ ¬B.Adj v y ∧ ¬B.Adj v z)
  · exact halfCleanAt_even_g4_not_K3K1 heven h2c hg4 hB₀_sub hnot_exc
  · push Not at hnot_exc
    obtain ⟨v, x, y, z, hVE_eq, hvx, hvy, hvz, hxy, hxz, hyz, hB₀_eq, hxy_a, hyz_a, hxz_a, hnvx, hnvy, hnvz⟩ :=
      hnot_exc
    -- Show `∃ o, B.Adj v o ∧ (B.Adj o x ∨ B.Adj o y ∨ B.Adj o z)`!
    have hex_o : ∃ o : W, B.Adj v o ∧ (B.Adj o x ∨ B.Adj o y ∨ B.Adj o z) := by
      have hdu_le7 : B.degree u ≤ 7 := by
        have hlt := B.degree_lt_card_verts u; omega
      rcases Nat.even_or_odd (B.degree u) with hu_ev | hu_odd
      · -- `u ∈ V_E(B)` has `B.degree u = 6`, so `u ∈ {x, y, z}` and `u` is adjacent to ALL of `V_O(B)`!
        have hdu6 : B.degree u = 6 := by rcases hu_ev with ⟨k, hk⟩; omega
        have hu_mem : u ∈ ({v, x, y, z} : Finset W) :=
          hVE_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ev⟩
        have huv : u ≠ v := by
          intro h; subst u
          have hsub : B.neighborFinset v ⊆ Finset.univ \ {v, x, y, z} := by
            intro w hw
            have hvw : B.Adj v w := (mem_neighborFinset B v w).mp hw
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ w, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hvw.ne.symm, fun h => hnvx (h ▸ hvw), fun h => hnvy (h ▸ hvw), fun h => hnvz (h ▸ hvw)⟩
          have hle := Finset.card_le_card hsub
          rw [B.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, hcard, ← hVE_eq, hg4] at hle
          omega
        -- Pick ANY neighbor `o` of `v` (exists since `B.degree v ≥ 2`)!
        have hv_ge2 := min_deg_ge_two h2c v
        rw [← B.card_neighborFinset_eq_degree] at hv_ge2
        obtain ⟨o, hoN⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
        have hvo : B.Adj v o := (mem_neighborFinset B v o).mp hoN
        have hnuv : ¬ B.Adj u v := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with rfl | rfl | rfl | rfl
          · exact absurd rfl huv
          · exact fun h => hnvx h.symm
          · exact fun h => hnvy h.symm
          · exact fun h => hnvz h.symm
        -- Since `B.degree u = 6`, `u` is adjacent to every vertex other than `u` and `v`!
        have hu_adj_o : B.Adj u o := by
          have hou : o ≠ u := by
            intro h; subst h; exact hnuv hvo.symm
          have hov : o ≠ v := hvo.ne.symm
          have hsub : B.neighborFinset u ⊆ (Finset.univ.erase u).erase v := by
            intro w hw
            have huw : B.Adj u w := (mem_neighborFinset B u w).mp hw
            exact Finset.mem_erase.mpr ⟨fun h => hnuv (h ▸ huw),
              Finset.mem_erase.mpr ⟨huw.ne.symm, Finset.mem_univ w⟩⟩
          have hcard_er : ((Finset.univ.erase u).erase v).card = 6 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
          have heq_N : B.neighborFinset u = (Finset.univ.erase u).erase v :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, B.card_neighborFinset_eq_degree, hdu6])
          have ho_mem : o ∈ B.neighborFinset u := by
            rw [heq_N]; exact Finset.mem_erase.mpr ⟨hov, Finset.mem_erase.mpr ⟨hou, Finset.mem_univ o⟩⟩
          exact (mem_neighborFinset B u o).mp ho_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl | rfl | rfl
        · exact absurd rfl huv
        · exact ⟨o, hvo, Or.inl hu_adj_o.symm⟩
        · exact ⟨o, hvo, Or.inr (Or.inl hu_adj_o.symm)⟩
        · exact ⟨o, hvo, Or.inr (Or.inr hu_adj_o.symm)⟩
      · -- `u ∈ V_O(B)` has `B.degree u = 7`, so `u` is adjacent to ALL other vertices (including `v` and `x`)!
        have hdu7 : B.degree u = 7 := by rcases hu_odd with ⟨k, hk⟩; omega
        have heq_N : B.neighborFinset u = Finset.univ.erase u := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro w hw
            exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B u w).mp hw).ne.symm, Finset.mem_univ w⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
              B.card_neighborFinset_eq_degree, hdu7]
        have hu_notE : u ∉ ({v, x, y, z} : Finset W) := by
          intro hm
          have hmE : u ∈ C1OrderedEvenMatching.evenVerts B := by rw [hVE_eq]; exact hm
          have hev : Even (B.degree u) := (Finset.mem_filter.mp hmE).2
          exact Nat.not_even_iff_odd.mpr hu_odd hev
        have hvu_ne : v ≠ u := fun h => hu_notE (h ▸ by simp)
        have hxu_ne : x ≠ u := fun h => hu_notE (h ▸ by simp)
        have hvu : B.Adj v u := ((mem_neighborFinset B u v).mp (by rw [heq_N]; exact Finset.mem_erase.mpr ⟨hvu_ne, Finset.mem_univ v⟩)).symm
        have hux : B.Adj u x := (mem_neighborFinset B u x).mp (by rw [heq_N]; exact Finset.mem_erase.mpr ⟨hxu_ne, Finset.mem_univ x⟩)
        exact ⟨u, hvu, Or.inl hux⟩
    obtain ⟨o, hvo, hoK3⟩ := hex_o
    obtain ⟨L, hclean, hlen, hecv⟩ :=
      clean_even_g4_K3K1_of_common_nbr B heven hvx hvy hvz hxy hxz hyz hVE_eq hnvx hnvy hnvz hvo hoK3
    have hS_le2 : 2 * (evenSupport B L).card ≤ 4 :=
      hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
    have hvE : v ∈ C1OrderedEvenMatching.evenVerts B := by rw [hVE_eq]; simp
    have hvS : v ∈ evenSupport B L := mem_evenSupport.mpr ⟨(Finset.mem_filter.mp hvE).2, hecv⟩
    have hvNot : v ∉ B₀ := by rw [hB₀_eq]; simp [hvx, hvy, hvz]
    have hsub : B₀ ∩ evenSupport B L ⊆ (evenSupport B L).erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hvNot (h ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    have hcard_le : (B₀ ∩ evenSupport B L).card ≤ (evenSupport B L).card - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvS] at h1; exact h1
    have hB₀_c : B₀.card = 3 := by
      rw [hB₀_eq, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    exact ⟨L, hclean, by omega⟩

end Erdos583.T2EvenG4PTree
