import T2Card8G6Base
import T2Card7PTree

/-!
# Extended H2/Small-Block Reduction (`T2Card8G6`): Unconditional `PTree B` for `|V(B)| = 8, |V_E(B)| = 6` (ALL `Δ`)

Proves **unconditionally** (`[propext, Classical.choice, Quot.sound]`, zero hypotheses, zero `sorry`):
- `hasCleanAtTwo_card8_g6`: Every 2-connected 8-vertex graph `B` with `|V_E(B)| = 6` and every
  `w ∈ V_E(B)` admits a clean decomposition `L` with `L.length ≤ 4` and `endCount L w = 2`.
- `halfCleanAt_card8_g6_card3`: Every 2-connected 8-vertex graph `B` with `|V_E(B)| = 6`, `Δ(B) ≥ 6`,
  and `B₀ ⊆ V_E(B)` of size `3` satisfies `HalfCleanAt B B₀` (via `P₁`/`P₂` path deletion to `g = 4`).
- `pTree_of_card_eight_six_even`: Every 2-connected graph `B` with `|V(B)| = 8` and `|V_E(B)| = 6`
  (ALL `Δ`, ZERO hypotheses!) satisfies `PTree B`.
-/

namespace Erdos583.T2Card8G6

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1OrderedEvenMatching
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6OddStarAndG7
open Erdos583.C6UncondG6
open Erdos583.T2EvenG4PTree
open Erdos583.T2Card8G6Base

/- ## 1. `Fin 8 ≃ W` Constructor & Parity-Completion Helpers -/

private noncomputable def mkFin8Equiv {W : Type*} [Fintype W] [DecidableEq W]
    (hcard : Fintype.card W = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : W)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List W).Nodup) : Fin 8 ≃ W :=
  let f : Fin 8 → W := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hinj : Function.Injective f := by
    intro a b hab
    have hl : ([v0, v1, v2, v3, v4, v5, v6, v7] : List W).length = 8 := rfl
    have hget : ∀ k : Fin 8, ([v0, v1, v2, v3, v4, v5, v6, v7] : List W)[k.val] = f k := by
      intro k; fin_cases k <;> rfl
    have h1 := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩)
      (by simpa only [hget a, hget b] using hab)
    exact Fin.ext (Fin.mk.inj h1)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)

private lemma mkFin8Equiv_apply {W : Type*} [Fintype W] [DecidableEq W]
    (hcard : Fintype.card W = 8) (v0 v1 v2 v3 v4 v5 v6 v7 : W)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List W).Nodup) :
    let e := mkFin8Equiv hcard v0 v1 v2 v3 v4 v5 v6 v7 hnd
    e 0 = v0 ∧ e 1 = v1 ∧ e 2 = v2 ∧ e 3 = v3 ∧ e 4 = v4 ∧ e 5 = v5 ∧ e 6 = v6 ∧ e 7 = v7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma symm_adj_of_check {adj : Fin 8 → Fin 8 → Bool}
    (hsym : checkAdjSymmIrrefl adj = true) (i j : Fin 8) :
    adj i j = adj j i := by
  simp only [checkAdjSymmIrrefl, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hsym
  have hi : i ∈ fin8List := by fin_cases i <;> decide
  have hj : j ∈ fin8List := by fin_cases j <;> decide
  exact (hsym i hi).2 j hj

private lemma irrefl_adj_of_check {adj : Fin 8 → Fin 8 → Bool}
    (hsym : checkAdjSymmIrrefl adj = true) (i : Fin 8) :
    adj i i = false := by
  simp only [checkAdjSymmIrrefl, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsym
  have hi : i ∈ fin8List := by fin_cases i <;> decide
  exact (hsym i hi).1

/-- Parity completion for Buckets 1, 2a, 2b (all pairs fixed except `(i, 6)` for `i < 5` and `(6, 7)`). -/
private lemma agree_all_of_core_6 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (e : Fin 8 ≃ W) (adj : Fin 8 → Fin 8 → Bool)
    (hsym : checkAdjSymmIrrefl adj = true)
    (hpar_ev : ∀ i : Fin 8, i.val < 6 → degOf adj i % 2 = 0)
    (hpar_o6 : degOf adj 6 % 2 = 1)
    (hevenB : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6B : Odd (B.degree (e 6)))
    (hcore : ∀ i j : Fin 8, i.val < j.val → ¬(i.val < 5 ∧ j = 6) → ¬(i = 6 ∧ j = 7) →
      (B.Adj (e i) (e j) ↔ adj i j = true)) :
    ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true := by
  have h6 : ∀ i : Fin 8, i.val < 5 → (B.Adj (e i) (e 6) ↔ adj i 6 = true) := by
    intro i hi
    apply adj_iff_of_agree_except_one e adj (i := i) (k := 6)
    · intro j hj6
      by_cases hij : i = j
      · subst hij; rw [irrefl_adj_of_check hsym i]; simp
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hcore i j hlt (fun h => hj6 h.2) (fun h => by omega)
        · rw [symm_adj_of_check hsym i j, SimpleGraph.adj_comm]
          exact hcore j i hgt (fun h => by omega) (fun h => by omega)
    · rw [Nat.even_iff.mp (hevenB i (by omega)), hpar_ev i (by omega)]
  have h67 : B.Adj (e 6) (e 7) ↔ adj 6 7 = true := by
    apply adj_iff_of_agree_except_one e adj (i := 6) (k := 7)
    · intro j hj7
      have hjle : j.val < 7 := by have := j.isLt; have : j.val ≠ 7 := fun h => hj7 (Fin.ext h); omega
      by_cases hj6 : j = 6
      · subst hj6; rw [irrefl_adj_of_check hsym 6]; simp
      · rw [symm_adj_of_check hsym 6 j, SimpleGraph.adj_comm]
        by_cases hj5 : j.val < 5
        · exact h6 j hj5
        · have hj5eq : j = 5 := Fin.ext (by have : j.val ≠ 6 := fun h => hj6 (Fin.ext h); omega)
          subst hj5eq
          exact hcore 5 6 (by decide) (by decide) (by decide)
    · rw [Nat.odd_iff.mp hodd6B, hpar_o6]
  apply symm_iff_of_lt e adj hsym
  intro i j hlt
  by_cases h1 : i.val < 5 ∧ j = 6
  · rw [h1.2]; exact h6 i h1.1
  · by_cases h2 : i = 6 ∧ j = 7
    · rw [h2.1, h2.2]; exact h67
    · exact hcore i j hlt h1 h2

/-- Parity completion for Bucket 3 (all pairs fixed except `(3, 7), (4, 7), (i < 3, 6), (6, 7)`). -/
private lemma agree_all_of_core_b3 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (e : Fin 8 ≃ W) (adj : Fin 8 → Fin 8 → Bool)
    (hsym : checkAdjSymmIrrefl adj = true)
    (hpar_ev : ∀ i : Fin 8, i.val < 6 → degOf adj i % 2 = 0)
    (hpar_o6 : degOf adj 6 % 2 = 1)
    (hevenB : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6B : Odd (B.degree (e 6)))
    (hcore : ∀ i j : Fin 8, i.val < j.val → ¬(i.val < 3 ∧ j = 6) →
      ¬((i = 3 ∨ i = 4 ∨ i = 6) ∧ j = 7) →
      (B.Adj (e i) (e j) ↔ adj i j = true)) :
    ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true := by
  have h37 : B.Adj (e 3) (e 7) ↔ adj 3 7 = true := by
    apply adj_iff_of_agree_except_one e adj (i := 3) (k := 7)
    · intro j hj7
      by_cases hij : (3 : Fin 8) = j
      · subst hij; rw [irrefl_adj_of_check hsym 3]; simp
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hcore 3 j hlt (by intro h; omega) (fun h => hj7 h.2)
        · rw [symm_adj_of_check hsym 3 j, SimpleGraph.adj_comm]
          exact hcore j 3 hgt (by intro h; omega) (by intro h; omega)
    · rw [Nat.even_iff.mp (hevenB 3 (by decide)), hpar_ev 3 (by decide)]
  have h47 : B.Adj (e 4) (e 7) ↔ adj 4 7 = true := by
    apply adj_iff_of_agree_except_one e adj (i := 4) (k := 7)
    · intro j hj7
      by_cases hij : (4 : Fin 8) = j
      · subst hij; rw [irrefl_adj_of_check hsym 4]; simp
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hcore 4 j hlt (by intro h; omega) (fun h => hj7 h.2)
        · rw [symm_adj_of_check hsym 4 j, SimpleGraph.adj_comm]
          exact hcore j 4 hgt (by intro h; omega) (by intro h; omega)
    · rw [Nat.even_iff.mp (hevenB 4 (by decide)), hpar_ev 4 (by decide)]
  have h012_6 : ∀ i : Fin 8, i.val < 3 → (B.Adj (e i) (e 6) ↔ adj i 6 = true) := by
    intro i hi
    apply adj_iff_of_agree_except_one e adj (i := i) (k := 6)
    · intro j hj6
      by_cases hij : i = j
      · subst hij; rw [irrefl_adj_of_check hsym i]; simp
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hcore i j hlt (fun h => hj6 h.2) (fun h => by rcases h.1 with rfl | rfl | rfl <;> omega)
        · rw [symm_adj_of_check hsym i j, SimpleGraph.adj_comm]
          exact hcore j i hgt (by intro h; omega) (by intro h; omega)
    · rw [Nat.even_iff.mp (hevenB i (by omega)), hpar_ev i (by omega)]
  have h67 : B.Adj (e 6) (e 7) ↔ adj 6 7 = true := by
    apply adj_iff_of_agree_except_one e adj (i := 6) (k := 7)
    · intro j hj7
      have hjle : j.val < 7 := by have := j.isLt; have : j.val ≠ 7 := fun h => hj7 (Fin.ext h); omega
      by_cases hj6 : j = 6
      · subst hj6; rw [irrefl_adj_of_check hsym 6]; simp
      · rw [symm_adj_of_check hsym 6 j, SimpleGraph.adj_comm]
        by_cases hj3 : j.val < 3
        · exact h012_6 j hj3
        · exact hcore j 6 (by have : j.val ≠ 6 := fun h => hj6 (Fin.ext h); omega)
            (fun h => hj3 h.1) (by intro h; omega)
    · rw [Nat.odd_iff.mp hodd6B, hpar_o6]
  apply symm_iff_of_lt e adj hsym
  intro i j hlt
  by_cases h1 : i.val < 3 ∧ j = 6
  · rw [h1.2]; exact h012_6 i h1.1
  · by_cases h2 : (i = 3 ∨ i = 4 ∨ i = 6) ∧ j = 7
    · rcases h2 with ⟨rfl | rfl | rfl, rfl⟩
      · exact h37
      · exact h47
      · exact h67
    · exact hcore i j hlt h1 h2

/-- Parity completion for Bucket 4 (all pairs fixed except `(i < 5, 7)` and `(6, 7)`). -/
private lemma agree_all_of_core_b4 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (e : Fin 8 ≃ W) (adj : Fin 8 → Fin 8 → Bool)
    (hsym : checkAdjSymmIrrefl adj = true)
    (hpar_ev : ∀ i : Fin 8, i.val < 6 → degOf adj i % 2 = 0)
    (hpar_o6 : degOf adj 6 % 2 = 1)
    (hevenB : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6B : Odd (B.degree (e 6)))
    (hcore : ∀ i j : Fin 8, i.val < j.val → ¬((i.val < 5 ∨ i = 6) ∧ j = 7) →
      (B.Adj (e i) (e j) ↔ adj i j = true)) :
    ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true := by
  have h04_7 : ∀ i : Fin 8, i.val < 5 → (B.Adj (e i) (e 7) ↔ adj i 7 = true) := by
    intro i hi
    apply adj_iff_of_agree_except_one e adj (i := i) (k := 7)
    · intro j hj7
      by_cases hij : i = j
      · subst hij; rw [irrefl_adj_of_check hsym i]; simp
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hcore i j hlt (fun h => hj7 h.2)
        · rw [symm_adj_of_check hsym i j, SimpleGraph.adj_comm]
          exact hcore j i hgt (by intro h; omega)
    · rw [Nat.even_iff.mp (hevenB i (by omega)), hpar_ev i (by omega)]
  have h67 : B.Adj (e 6) (e 7) ↔ adj 6 7 = true := by
    apply adj_iff_of_agree_except_one e adj (i := 6) (k := 7)
    · intro j hj7
      by_cases hj6 : j = 6
      · subst hj6; rw [irrefl_adj_of_check hsym 6]; simp
      · rw [symm_adj_of_check hsym 6 j, SimpleGraph.adj_comm]
        exact hcore j 6 (by have := j.isLt; have : j.val ≠ 6 := fun h => hj6 (Fin.ext h); have : j.val ≠ 7 := fun h => hj7 (Fin.ext h); omega)
          (by intro h; omega)
    · rw [Nat.odd_iff.mp hodd6B, hpar_o6]
  apply symm_iff_of_lt e adj hsym
  intro i j hlt
  by_cases h1 : (i.val < 5 ∨ i = 6) ∧ j = 7
  · rcases h1 with ⟨hi5 | rfl, rfl⟩
    · exact h04_7 i hi5
    · exact h67
  · exact hcore i j hlt h1

/- ## 2. Structural `¬star3` & `¬forced_oddStar` Deductions -/

/-- If `star3_nonadj_exc1` fails on `B₃ = {a, b, c}` with non-neighbor `f`, then `{a, b, c}` is a `K₃`
and `f` is non-adjacent to AT MOST ONE vertex of `{a, b, c}`! -/
private lemma not_star3_k3_structure {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {a b c f : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfail : ¬ ∃ b_exc ∈ ({a, b, c} : Finset W),
      ∀ x ∈ ({a, b, c} : Finset W), x ≠ b_exc →
        ∃ z ∈ (({a, b, c} : Finset W).erase x ∪ {f}), ¬ G.Adj x z) :
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
    ((G.Adj f a ∧ G.Adj f b) ∨ (G.Adj f a ∧ G.Adj f c) ∨ (G.Adj f b ∧ G.Adj f c)) := by
  have h1 : G.Adj a b := by
    by_contra hna
    apply hfail; refine ⟨c, by simp, ?_⟩
    intro x hx hxc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨b, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hab.symm, by simp⟩), hna⟩
    · exact ⟨a, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hab, by simp⟩), fun h => hna h.symm⟩
    · exact absurd rfl hxc
  have h2 : G.Adj a c := by
    by_contra hna
    apply hfail; refine ⟨b, by simp, ?_⟩
    intro x hx hxb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨c, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hac.symm, by simp⟩), hna⟩
    · exact absurd rfl hxb
    · exact ⟨a, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hac, by simp⟩), fun h => hna h.symm⟩
  have h3 : G.Adj b c := by
    by_contra hna
    apply hfail; refine ⟨a, by simp, ?_⟩
    intro x hx hxa
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact absurd rfl hxa
    · exact ⟨c, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbc.symm, by simp⟩), hna⟩
    · exact ⟨b, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbc, by simp⟩), fun h => hna h.symm⟩
  refine ⟨h1, h2, h3, ?_⟩
  by_cases hfa : G.Adj f a
  · by_cases hfb : G.Adj f b
    · exact Or.inl ⟨hfa, hfb⟩
    · by_cases hfc : G.Adj f c
      · exact Or.inr (Or.inl ⟨hfa, hfc⟩)
      · exfalso; apply hfail; refine ⟨a, by simp, ?_⟩
        intro x hx hxa
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact absurd rfl hxa
        · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h => hfb h.symm⟩
        · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h => hfc h.symm⟩
  · by_cases hfb : G.Adj f b
    · by_cases hfc : G.Adj f c
      · exact Or.inr (Or.inr ⟨hfb, hfc⟩)
      · exfalso; apply hfail; refine ⟨b, by simp, ?_⟩
        intro x hx hxb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h => hfa h.symm⟩
        · exact absurd rfl hxb
        · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h => hfc h.symm⟩
    · exfalso; apply hfail; refine ⟨c, by simp, ?_⟩
      intro x hx hxc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h => hfa h.symm⟩
      · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h => hfb h.symm⟩
      · exact absurd rfl hxc

/-- If `forced_oddStar` fails on a 5-element set `S` for EVERY `b₀ ∈ S`, then every vertex of `S`
has AT MOST ONE non-neighbor in `S` (so the complement of `G[S]` is a matching of size 0, 1, or 2)! -/
private lemma not_forced_oddStar_le1_nonnbr {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {S : Finset W} (hS : S.card = 5)
    (hfail : ∀ b₀ ∈ S, ¬ ∀ d₁ ∈ S.erase b₀, ∀ d₂ ∈ S.erase b₀, d₁ ≠ d₂ →
      (∃ z ∈ (S.erase d₁).erase d₂, ¬ G.Adj d₁ z) ∨
      (∃ z ∈ (S.erase d₁).erase d₂, ¬ G.Adj d₂ z)) :
    ∀ x ∈ S, ∀ y₁ ∈ S, ∀ y₂ ∈ S, x ≠ y₁ → x ≠ y₂ → ¬ G.Adj x y₁ → ¬ G.Adj x y₂ → y₁ = y₂ := by
  intro x hx y₁ hy₁ y₂ hy₂ hxy1 hxy2 hna1 hna2
  by_contra hy12
  -- Extract the remaining 2 vertices `z₁, z₂` of `S \ {x, y₁, y₂}`!
  have hsub3 : ({x, y₁, y₂} : Finset W) ⊆ S := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl; exact hx; exact hy₁; exact hy₂
  have hcard3 : ({x, y₁, y₂} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy1, hxy2]), Finset.card_pair hy12]
  have hrem2 : (S \ {x, y₁, y₂}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub3, hS, hcard3]
  obtain ⟨z₁, z₂, hz12, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hz1_mem : z₁ ∈ S \ {x, y₁, y₂} := hrem_eq.symm ▸ by simp
  have hz2_mem : z₂ ∈ S \ {x, y₁, y₂} := hrem_eq.symm ▸ by simp
  have hz1S : z₁ ∈ S := (Finset.mem_sdiff.mp hz1_mem).1
  have hz2S : z₂ ∈ S := (Finset.mem_sdiff.mp hz2_mem).1
  have hz1_ne : z₁ ≠ x ∧ z₁ ≠ y₁ ∧ z₁ ≠ y₂ := by
    have h := (Finset.mem_sdiff.mp hz1_mem).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hz2_ne : z₂ ≠ x ∧ z₂ ≠ y₁ ∧ z₂ ≠ y₂ := by
    have h := (Finset.mem_sdiff.mp hz2_mem).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hS_eq : S = {x, y₁, y₂, z₁, z₂} := by
    rw [← Finset.union_sdiff_of_subset hsub3, hrem_eq]; ext u; simp [or_left_comm]
  -- Apply `hfail z₁ hz1S`: every pair `d₁ ≠ d₂` in `{x, y₁, y₂, z₂}` has a non-edge to `S \ {d₁, d₂}`!
  apply hfail z₁ hz1S
  intro d₁ hd₁ d₂ hd₂ hd12
  have hd1m : d₁ ∈ ({x, y₁, y₂, z₂} : Finset W) := by
    have h1 := Finset.mem_erase.mp hd₁
    have h2 : d₁ ∈ ({x, y₁, y₂, z₁, z₂} : Finset W) := hS_eq ▸ h1.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
    rcases h2 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd rfl h1.1
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hd2m : d₂ ∈ ({x, y₁, y₂, z₂} : Finset W) := by
    have h1 := Finset.mem_erase.mp hd₂
    have h2 : d₂ ∈ ({x, y₁, y₂, z₁, z₂} : Finset W) := hS_eq ▸ h1.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
    rcases h2 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd rfl h1.1
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hmemA : ∀ w : W, w ∈ S → w ≠ d₁ → w ≠ d₂ → w ∈ (S.erase d₁).erase d₂ := fun w hw h1 h2 =>
    Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hw⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd1m hd2m
  rcases hd1m with rfl | rfl | rfl | rfl <;> rcases hd2m with rfl | rfl | rfl | rfl
  · exact absurd rfl hd12
  · exact Or.inl ⟨y₂, hmemA y₂ hy₂ hxy2.symm (Ne.symm hy12), hna2⟩
  · exact Or.inl ⟨y₁, hmemA y₁ hy₁ hxy1.symm hy12, hna1⟩
  · exact Or.inl ⟨y₁, hmemA y₁ hy₁ hxy1.symm hz2_ne.2.1.symm, hna1⟩
  · exact Or.inr ⟨y₂, hmemA y₂ hy₂ (Ne.symm hy12) hxy2.symm, hna2⟩
  · exact absurd rfl hd12
  · exact Or.inl ⟨x, hmemA x hx hxy1 hxy2, fun h => hna1 h.symm⟩
  · exact Or.inl ⟨x, hmemA x hx hxy1 hz2_ne.1.symm, fun h => hna1 h.symm⟩
  · exact Or.inr ⟨y₁, hmemA y₁ hy₁ hy12 hxy1.symm, hna1⟩
  · exact Or.inl ⟨x, hmemA x hx hxy2 hxy1, fun h => hna2 h.symm⟩
  · exact absurd rfl hd12
  · exact Or.inl ⟨x, hmemA x hx hxy2 hz2_ne.1.symm, fun h => hna2 h.symm⟩
  · exact Or.inr ⟨y₁, hmemA y₁ hy₁ hz2_ne.2.1.symm hxy1.symm, hna1⟩
  · exact Or.inr ⟨x, hmemA x hx hz2_ne.1.symm hxy1, fun h => hna1 h.symm⟩
  · exact Or.inr ⟨x, hmemA x hx hz2_ne.1.symm hxy2, fun h => hna2 h.symm⟩
  · exact absurd rfl hd12

/- ## 3. Bucket Dispatchers (`clean4_of_bucket1..4`) -/

private lemma clean4_of_bucket1 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (e : Fin 8 ≃ W)
    (heven : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6 : Odd (B.degree (e 6))) (hodd7 : Odd (B.degree (e 7)))
    (miss : Fin 3)
    (h5_04 : ∀ i : Fin 8, i.val < 5 → B.Adj (e i) (e 5))
    (h56 : ¬ B.Adj (e 5) (e 6)) (h57 : B.Adj (e 5) (e 7))
    (h04 : ∀ i j : Fin 8, i.val < j.val → j.val < 5 →
      (B.Adj (e i) (e j) ↔ b1Core miss false false false false false i j = true)) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L (e 5) = 2 := by
  let m0 := decide (B.Adj (e 0) (e 7))
  let m1 := decide (B.Adj (e 1) (e 7))
  let m2 := decide (B.Adj (e 2) (e 7))
  let m3 := decide (B.Adj (e 3) (e 7))
  let m4 := decide (B.Adj (e 4) (e 7))
  let k := b1Idx miss m0 m1 m2 m3 m4
  obtain ⟨hsym, hpar, ho6⟩ := b1Row_props k
  have hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ rowAdj (b1Row k.val) i j = true := by
    apply agree_all_of_core_6 e (rowAdj (b1Row k.val)) hsym hpar ho6 heven hodd6
    intro i j hlt h1 h2
    rw [b1Row_core miss m0 m1 m2 m3 m4 i j hlt h1 h2]
    by_cases hj5 : j.val < 5
    · have hci : b1Core miss m0 m1 m2 m3 m4 i j = b1Core miss false false false false false i j := by
        simp [b1Core, hj5, show i.val < 5 by omega]
      rw [hci]; exact h04 i j hlt hj5
    · by_cases hj5eq : j = 5
      · subst hj5eq
        have hi5 : i.val < 5 := by omega
        simp [b1Core, hi5, h5_04 i hi5]
      · by_cases hj6eq : j = 6
        · subst hj6eq
          have hi5 : i = 5 := Fin.ext (by omega)
          subst hi5; simp [b1Core, h56]
        · have hj7eq : j = 7 := Fin.ext (by have := j.isLt; have : j.val ≠ 5 := fun h => hj5eq (Fin.ext h); have : j.val ≠ 6 := fun h => hj6eq (Fin.ext h); omega)
          subst hj7eq
          by_cases hi5eq : i = 5
          · subst hi5eq; simp [b1Core, h57]
          · have hi5 : i.val < 5 := by
              have : i.val ≠ 5 := fun h => hi5eq (Fin.ext h)
              have : i.val ≠ 6 := fun h => h2 ⟨Fin.ext h, rfl⟩
              omega
            fin_cases i <;> simp [b1Core, m0, m1, m2, m3, m4] at hi5 ⊢
  exact clean4_of_checkClean4G6 e (rowAdj (b1Row k.val)) hadj (b1Wit k.val)
    (b1_ok k (checkRowValid_of_adj h2c e heven hodd6 hodd7 (b1Row k.val) hadj))

private lemma clean4_of_bucket2a {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (e : Fin 8 ≃ W)
    (heven : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6 : Odd (B.degree (e 6))) (hodd7 : Odd (B.degree (e 7)))
    (non4 : Bool)
    (h5_03 : ∀ i : Fin 8, i.val < 4 → B.Adj (e i) (e 5))
    (h54 : ¬ B.Adj (e 4) (e 5)) (h56 : B.Adj (e 5) (e 6)) (h57 : B.Adj (e 5) (e 7))
    (hK4 : ∀ i j : Fin 8, i.val < j.val → j.val < 4 → B.Adj (e i) (e j))
    (h4_02 : ∀ i : Fin 8, i.val < 3 → B.Adj (e i) (e 4))
    (h43 : B.Adj (e 3) (e 4) ↔ !non4 = true) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L (e 5) = 2 := by
  let m0 := decide (B.Adj (e 0) (e 7))
  let m1 := decide (B.Adj (e 1) (e 7))
  let m2 := decide (B.Adj (e 2) (e 7))
  let m3 := decide (B.Adj (e 3) (e 7))
  let m4 := decide (B.Adj (e 4) (e 7))
  let k := b2Idx non4 m0 m1 m2 m3 m4
  obtain ⟨hsym, hpar, ho6⟩ := b2aRow_props k
  have hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ rowAdj (b2aRow k.val) i j = true := by
    apply agree_all_of_core_6 e (rowAdj (b2aRow k.val)) hsym hpar ho6 heven hodd6
    intro i j hlt h1 h2
    rw [b2aRow_core non4 m0 m1 m2 m3 m4 i j hlt h1 h2]
    fin_cases j <;> dsimp only at hlt h1 h2 ⊢
    · omega
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2aCore, hK4 0 1 (by decide) (by decide)])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2aCore, hK4 0 2 (by decide) (by decide), hK4 1 2 (by decide) (by decide)])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2aCore, hK4 0 3 (by decide) (by decide), hK4 1 3 (by decide) (by decide), hK4 2 3 (by decide) (by decide)])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2aCore, h4_02 0 (by decide), h4_02 1 (by decide), h4_02 2 (by decide), h43])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2aCore, h5_03 0 (by decide), h5_03 1 (by decide), h5_03 2 (by decide), h5_03 3 (by decide), h54])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (exfalso; exact h1 ⟨by decide, rfl⟩) | (simp [b2aCore, h56])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (exfalso; exact h2 ⟨rfl, rfl⟩) | (simp [b2aCore, h57, m0, m1, m2, m3, m4])
  exact clean4_of_checkClean4G6 e (rowAdj (b2aRow k.val)) hadj (b2aWit k.val)
    (b2a_ok k (checkRowValid_of_adj h2c e heven hodd6 hodd7 (b2aRow k.val) hadj))

private lemma clean4_of_bucket2b {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (e : Fin 8 ≃ W)
    (heven : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6 : Odd (B.degree (e 6))) (hodd7 : Odd (B.degree (e 7)))
    (non4 : Bool)
    (h5_03 : ∀ i : Fin 8, i.val < 4 → B.Adj (e i) (e 5))
    (h54 : ¬ B.Adj (e 4) (e 5)) (h56 : ¬ B.Adj (e 5) (e 6)) (h57 : ¬ B.Adj (e 5) (e 7))
    (hK4 : ∀ i j : Fin 8, i.val < j.val → j.val < 4 → B.Adj (e i) (e j))
    (h4_02 : ∀ i : Fin 8, i.val < 3 → B.Adj (e i) (e 4))
    (h43 : B.Adj (e 3) (e 4) ↔ !non4 = true) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L (e 5) = 2 := by
  let m0 := decide (B.Adj (e 0) (e 7))
  let m1 := decide (B.Adj (e 1) (e 7))
  let m2 := decide (B.Adj (e 2) (e 7))
  let m3 := decide (B.Adj (e 3) (e 7))
  let m4 := decide (B.Adj (e 4) (e 7))
  let k := b2Idx non4 m0 m1 m2 m3 m4
  obtain ⟨hsym, hpar, ho6⟩ := b2bRow_props k
  have hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ rowAdj (b2bRow k.val) i j = true := by
    apply agree_all_of_core_6 e (rowAdj (b2bRow k.val)) hsym hpar ho6 heven hodd6
    intro i j hlt h1 h2
    rw [b2bRow_core non4 m0 m1 m2 m3 m4 i j hlt h1 h2]
    fin_cases j <;> dsimp only at hlt h1 h2 ⊢
    · omega
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2bCore, hK4 0 1 (by decide) (by decide)])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2bCore, hK4 0 2 (by decide) (by decide), hK4 1 2 (by decide) (by decide)])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2bCore, hK4 0 3 (by decide) (by decide), hK4 1 3 (by decide) (by decide), hK4 2 3 (by decide) (by decide)])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2bCore, h4_02 0 (by decide), h4_02 1 (by decide), h4_02 2 (by decide), h43])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b2bCore, h5_03 0 (by decide), h5_03 1 (by decide), h5_03 2 (by decide), h5_03 3 (by decide), h54])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (exfalso; exact h1 ⟨by decide, rfl⟩) | (simp [b2bCore, h56])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (exfalso; exact h2 ⟨rfl, rfl⟩) | (simp [b2bCore, h57, m0, m1, m2, m3, m4])
  exact clean4_of_checkClean4G6 e (rowAdj (b2bRow k.val)) hadj (b2bWit k.val)
    (b2b_ok k (checkRowValid_of_adj h2c e heven hodd6 hodd7 (b2bRow k.val) hadj))

private lemma clean4_of_bucket3 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (e : Fin 8 ≃ W)
    (heven : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6 : Odd (B.degree (e 6))) (hodd7 : Odd (B.degree (e 7)))
    (non3 : Bool) (non4 : Fin 3)
    (h5_02 : B.Adj (e 0) (e 5) ∧ B.Adj (e 1) (e 5) ∧ B.Adj (e 2) (e 5))
    (h53 : ¬ B.Adj (e 3) (e 5)) (h54 : ¬ B.Adj (e 4) (e 5))
    (h56 : B.Adj (e 5) (e 6)) (h57 : ¬ B.Adj (e 5) (e 7))
    (hK3 : B.Adj (e 0) (e 1) ∧ B.Adj (e 0) (e 2) ∧ B.Adj (e 1) (e 2))
    (h3_01 : B.Adj (e 0) (e 3) ∧ B.Adj (e 1) (e 3))
    (h32 : B.Adj (e 2) (e 3) ↔ !non3 = true)
    (h40 : B.Adj (e 0) (e 4))
    (h41 : B.Adj (e 1) (e 4) ↔ !(non4 == 2) = true)
    (h42 : B.Adj (e 2) (e 4) ↔ !(non4 == 1) = true) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L (e 5) = 2 := by
  let e34 := decide (B.Adj (e 3) (e 4))
  let e36 := decide (B.Adj (e 3) (e 6))
  let e46 := decide (B.Adj (e 4) (e 6))
  let m0 := decide (B.Adj (e 0) (e 7))
  let m1 := decide (B.Adj (e 1) (e 7))
  let m2 := decide (B.Adj (e 2) (e 7))
  let k := b3Idx non3 non4 e34 e36 e46 m0 m1 m2
  obtain ⟨hsym, hpar, ho6⟩ := b3Row_props k
  have hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ rowAdj (b3Row k.val) i j = true := by
    apply agree_all_of_core_b3 e (rowAdj (b3Row k.val)) hsym hpar ho6 heven hodd6
    intro i j hlt h1 h2
    rw [b3Row_core non3 non4 e34 e36 e46 m0 m1 m2 i j hlt h1 h2]
    fin_cases j <;> dsimp only at hlt h1 h2 ⊢
    · omega
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b3Core, hK3.1])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b3Core, hK3.2.1, hK3.2.2])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b3Core, h3_01.1, h3_01.2, h32])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b3Core, h40, h41, h42, e34])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (simp [b3Core, h5_02.1, h5_02.2.1, h5_02.2.2, h53, h54])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (exfalso; exact h1 ⟨by decide, rfl⟩) | (simp [b3Core, e36, e46, h56])
    · fin_cases i <;> dsimp only at hlt h1 h2 ⊢ <;> first | omega | (exfalso; exact h2 ⟨by decide, rfl⟩) | (simp [b3Core, h57, m0, m1, m2])
  exact clean4_of_checkClean4G6 e (rowAdj (b3Row k.val)) hadj (b3Wit k.val)
    (b3_ok k (checkRowValid_of_adj h2c e heven hodd6 hodd7 (b3Row k.val) hadj))

private lemma clean4_of_bucket4 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (e : Fin 8 ≃ W)
    (heven : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6 : Odd (B.degree (e 6))) (hodd7 : Odd (B.degree (e 7)))
    (k : Fin 17)
    (h5_04 : ∀ i : Fin 8, i.val < 5 → ¬ B.Adj (e i) (e 5))
    (h56 : B.Adj (e 5) (e 6)) (h57 : B.Adj (e 5) (e 7))
    (hcore06 : ∀ i j : Fin 8, i.val < j.val → j.val < 7 → j ≠ 5 → i ≠ 5 →
      (B.Adj (e i) (e j) ↔ b4Core k i j = true)) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L (e 5) = 2 := by
  obtain ⟨hsym, hpar, ho6⟩ := b4Row_props k
  have hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ rowAdj (b4Row k.val) i j = true := by
    apply agree_all_of_core_b4 e (rowAdj (b4Row k.val)) hsym hpar ho6 heven hodd6
    intro i j hlt h1
    rw [b4Row_core k i j hlt h1]
    by_cases hj5 : j = 5
    · subst hj5
      have hi5 : i.val < 5 := by omega
      have hb4f : b4Core k i 5 = false := by
        fin_cases i <;> first | omega | (fin_cases k <;> decide)
      rw [hb4f]; simp [h5_04 i hi5]
    · by_cases hi5 : i = 5
      · subst hi5
        have hj67 : j = 6 ∨ j = 7 := by have := j.isLt; omega
        rcases hj67 with rfl | rfl
        · simp [b4Core, h56]
        · simp [b4Core, h57]
      · have hjlt7 : j.val < 7 := by
          have := j.isLt
          by_contra hge
          have hj7 : j = 7 := Fin.ext (by omega)
          have : i.val < 5 ∨ i = 6 := by
            have : i.val ≠ 5 := fun h => hi5 (Fin.ext h)
            have : i.val < 7 := by omega
            omega
          exact h1 ⟨this, hj7⟩
        exact hcore06 i j hlt hjlt7 hj5 hi5
  exact clean4_of_checkClean4G6 e (rowAdj (b4Row k.val)) hadj (b4Wit k.val)
    (b4_ok k (checkRowValid_of_adj h2c e heven hodd6 hodd7 (b4Row k.val) hadj))

/- ## 4. General `g = 6` `HasCleanAtTwo` Engine on `|V(B)| = 8` -/

/-- Helper: extract a 2-element odd vertex set `{o₁, o₂}` when `|V| = 8` and `|V_E| = 6`. -/
private lemma exists_two_odd_of_card8_g6 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6) :
    ∃ o₁ o₂ : W, o₁ ≠ o₂ ∧
      Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂} ∧
      Odd (B.degree o₁) ∧ Odd (B.degree o₂) := by
  have hc2 : (Finset.univ \ C1OrderedEvenMatching.evenVerts B).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hg6]
  obtain ⟨o₁, o₂, ho12, heq⟩ := Finset.card_eq_two.mp hc2
  have hodd : ∀ u : W, u ∈ ({o₁, o₂} : Finset W) → Odd (B.degree u) := by
    intro u hu
    have hnot : u ∉ C1OrderedEvenMatching.evenVerts B := (Finset.mem_sdiff.mp (heq.symm ▸ hu)).2
    rw [← Nat.not_even_iff_odd]
    intro hev; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hev⟩)
  exact ⟨o₁, o₂, ho12, heq, hodd o₁ (by simp), hodd o₂ (by simp)⟩

/-- Helper: `deg_VE(w) = 1` in any even-order graph `G` with `|V_E(G)| = 6` immediately gives
`L.length ≤ n / 2` and `endCount L w = 2`! -/
private lemma hasCleanAtTwo_of_dve1 {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (heven : Even (Fintype.card W))
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card = 6)
    {w u : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts G)
    (huE : u ∈ C1OrderedEvenMatching.evenVerts G)
    (hwu : G.Adj w u)
    (huniq : ∀ z ∈ C1OrderedEvenMatching.evenVerts G, G.Adj w z → z = u) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length ≤ Fintype.card W / 2 ∧ endCount L w = 2 := by
  classical
  have hw_ev : Even (G.degree w) := (Finset.mem_filter.mp hwE).2
  have hu_ev : Even (G.degree u) := (Finset.mem_filter.mp huE).2
  set H := delEdges G {s(u, w)}
  obtain ⟨hdu, hdw, hdo⟩ := degree_delSingle G hwu.symm
  change H.degree u + 1 = G.degree u at hdu
  change H.degree w + 1 = G.degree w at hdw
  change ∀ z : W, z ≠ u → z ≠ w → H.degree z = G.degree z at hdo
  have hVE_H : C1OrderedEvenMatching.evenVerts H = (C1OrderedEvenMatching.evenVerts G \ {u, w}) := by
    ext z
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases hzu : z = u
    · subst z; have : ¬ Even (H.degree u) := by rcases hu_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
      simp [this]
    · by_cases hzw : z = w
      · subst z; have : ¬ Even (H.degree w) := by rcases hw_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
        simp [this]
      · rw [hdo z hzu hzw]; simp [hzu, hzw]
  have hcard_H : (C1OrderedEvenMatching.evenVerts H).card = 4 := by
    rw [hVE_H, Finset.card_sdiff_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl; exact huE; exact hwE),
      hg6, Finset.card_pair hwu.ne.symm]
  obtain ⟨L₀, hclean₀, hlen₀⟩ := clean_even_g_le_four_uncond H heven (by omega)
  have hnb_pos : ∀ z : W, G.Adj w z → z ≠ u → 1 ≤ endCount L₀ z := by
    intro z hwz hzu
    have hzw : z ≠ w := hwz.ne.symm
    have hz_oddG : Odd (G.degree z) := by
      rw [← Nat.not_even_iff_odd]; intro hev
      exact hzu (huniq z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hev⟩) hwz)
    have hz_oddH : Odd (H.degree z) := by rwa [hdo z hzu hzw]
    rw [hclean₀.2.1 z hz_oddH]
  obtain ⟨L, hclean, hlen, hecw, _, _⟩ :=
    clean_absorb_single_edge_of_no_zero_nb G hwu.symm hu_ev hw_ev hclean₀ hnb_pos
  exact ⟨L, hclean, by omega, hecw⟩

/-- Helper: `deg_VE(w) = 2` (even neighbors `u₁, u₂`) in an 8-vertex graph `G` with `|V_E(G)| = 6`
gives `L.length ≤ 4` and `endCount L w = 2` whenever for one ordering `(a, b) ∈ {(u₁, u₂), (u₂, u₁)}`,
either `G[{b, x, y, z}] ≠ K₃ ⊔ {b}` OR `b` and `{x, y, z}` share a common neighbor in `G - {a, w}`! -/
private lemma hasCleanAtTwo_of_dve2_step {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8)
    {w u₁ u₂ x y z : W}
    (hnd6 : ([w, u₁, u₂, x, y, z] : List W).Nodup)
    (hVE : C1OrderedEvenMatching.evenVerts G = {w, u₁, u₂, x, y, z})
    (hw1 : G.Adj w u₁) (hw2 : G.Adj w u₂)
    (hnwx : ¬ G.Adj w x) (hnwy : ¬ G.Adj w y) (hnwz : ¬ G.Adj w z)
    (hu2_pos : 0 < G.degree u₂)
    (hgood : ¬(G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ ¬ G.Adj u₂ x ∧ ¬ G.Adj u₂ y ∧ ¬ G.Adj u₂ z) ∨
      ∃ o : W, o ≠ u₂ ∧ o ≠ x ∧ o ≠ y ∧ o ≠ z ∧ G.Adj u₂ o ∧ (G.Adj o x ∨ G.Adj o y ∨ G.Adj o z)) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have hne : w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
      u₁ ≠ u₂ ∧ u₁ ≠ x ∧ u₁ ≠ y ∧ u₁ ≠ z ∧
      u₂ ≠ x ∧ u₂ ≠ y ∧ u₂ ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd6
    tauto
  have hw_ev : Even (G.degree w) := (Finset.mem_filter.mp (show w ∈ C1OrderedEvenMatching.evenVerts G by rw [hVE]; simp)).2
  have hu1_ev : Even (G.degree u₁) := (Finset.mem_filter.mp (show u₁ ∈ C1OrderedEvenMatching.evenVerts G by rw [hVE]; simp)).2
  set H := delEdges G {s(u₁, w)}
  obtain ⟨hdu1, hdw, hdo⟩ := degree_delSingle G hw1.symm
  change H.degree u₁ + 1 = G.degree u₁ at hdu1
  change H.degree w + 1 = G.degree w at hdw
  change ∀ v : W, v ≠ u₁ → v ≠ w → H.degree v = G.degree v at hdo
  have hVE_H : C1OrderedEvenMatching.evenVerts H = {u₂, x, y, z} := by
    ext v
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hv1 : v = u₁
    · subst v; have : ¬ Even (H.degree u₁) := by rcases hu1_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
      simp [this, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1]
    · by_cases hvw : v = w
      · subst v; have : ¬ Even (H.degree w) := by rcases hw_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
        simp [this, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1]
      · rw [hdo v hv1 hvw]
        have hm : Even (G.degree v) ↔ v ∈ ({w, u₁, u₂, x, y, z} : Finset W) := by
          rw [← hVE]; simp [C1OrderedEvenMatching.evenVerts]
        rw [hm]; simp [hv1, hvw]
  have hadj_H : ∀ a b : W, (a ≠ u₁ ∧ a ≠ w) ∨ (b ≠ u₁ ∧ b ≠ w) → (H.Adj a b ↔ G.Adj a b) := by
    intro a b hab
    change (G.Adj a b ∧ s(a, b) ≠ s(u₁, w)) ↔ G.Adj a b
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> contradiction
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  have hL0 : ∃ L₀ : List (PathPiece H), IsCleanDecomp H L₀ ∧ L₀.length ≤ 4 ∧ endCount L₀ u₂ = 2 := by
    rcases hgood with hnotk3 | ⟨o, ho2, hox, hoy, hoz, hu2o, hoK3⟩
    · have hnotk3_H : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬ H.Adj u₂ x ∧ ¬ H.Adj u₂ y ∧ ¬ H.Adj u₂ z) := by
        intro h; apply hnotk3
        refine ⟨(hadj_H x y (Or.inl ⟨hne.2.2.2.2.2.2.1.symm, hne.2.2.1.symm⟩)).mp h.1,
          (hadj_H y z (Or.inl ⟨hne.2.2.2.2.2.2.2.1.symm, hne.2.2.2.1.symm⟩)).mp h.2.1,
          (hadj_H x z (Or.inl ⟨hne.2.2.2.2.2.2.1.symm, hne.2.2.1.symm⟩)).mp h.2.2.1,
          fun h' => h.2.2.2.1 ((hadj_H u₂ x (Or.inl ⟨hne.2.2.2.2.2.1.symm, hne.2.1.symm⟩)).mpr h'),
          fun h' => h.2.2.2.2.1 ((hadj_H u₂ y (Or.inl ⟨hne.2.2.2.2.2.1.symm, hne.2.1.symm⟩)).mpr h'),
          fun h' => h.2.2.2.2.2 ((hadj_H u₂ z (Or.inl ⟨hne.2.2.2.2.2.1.symm, hne.2.1.symm⟩)).mpr h')⟩
      have hu2_posH : 0 < H.degree u₂ := by rw [hdo u₂ hne.2.2.2.2.2.1.symm hne.2.1.symm]; exact hu2_pos
      obtain ⟨L₀, hc₀, hl₀, hec₀⟩ := clean_even_g_four_choose_two H heven
        hne.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.1
        hne.2.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        hVE_H hu2_posH hnotk3_H
      exact ⟨L₀, hc₀, by omega, hec₀⟩
    · by_cases hnotk3_H : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬ H.Adj u₂ x ∧ ¬ H.Adj u₂ y ∧ ¬ H.Adj u₂ z)
      · have hu2_posH : 0 < H.degree u₂ := by rw [hdo u₂ hne.2.2.2.2.2.1.symm hne.2.1.symm]; exact hu2_pos
        obtain ⟨L₀, hc₀, hl₀, hec₀⟩ := clean_even_g_four_choose_two H heven
          hne.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.1
          hne.2.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          hVE_H hu2_posH hnotk3_H
        exact ⟨L₀, hc₀, by omega, hec₀⟩
      · push Not at hnotk3_H
        have hu2o_H : H.Adj u₂ o := (hadj_H u₂ o (Or.inl ⟨hne.2.2.2.2.2.1.symm, hne.2.1.symm⟩)).mpr hu2o
        have hoK3_H : H.Adj o x ∨ H.Adj o y ∨ H.Adj o z := by
          rcases hoK3 with h | h | h
          · exact Or.inl ((hadj_H o x (Or.inr ⟨hne.2.2.2.2.2.2.1.symm, hne.2.2.1.symm⟩)).mpr h)
          · exact Or.inr (Or.inl ((hadj_H o y (Or.inr ⟨hne.2.2.2.2.2.2.2.1.symm, hne.2.2.2.1.symm⟩)).mpr h))
          · exact Or.inr (Or.inr ((hadj_H o z (Or.inr ⟨hne.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.1.symm⟩)).mpr h))
        obtain ⟨L₀, hc₀, hl₀, hec₀⟩ := clean_even_g4_K3K1_of_common_nbr H heven
          hne.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.1
          hne.2.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          hVE_H hnotk3_H.2.2.2.1 hnotk3_H.2.2.2.2.1 hnotk3_H.2.2.2.2.2 hu2o_H hoK3_H
        exact ⟨L₀, hc₀, by omega, hec₀⟩
  obtain ⟨L₀, hclean₀, hlen₀, hec₀_u2⟩ := hL0
  have hnb_pos : ∀ v : W, G.Adj w v → v ≠ u₁ → 1 ≤ endCount L₀ v := by
    intro v hwv hv1
    by_cases hv2 : v = u₂
    · subst v; omega
    · have hvw : v ≠ w := hwv.ne.symm
      have hv_oddG : Odd (G.degree v) := by
        rw [← Nat.not_even_iff_odd]; intro hev
        have hm : v ∈ ({w, u₁, u₂, x, y, z} : Finset W) :=
          hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hvw rfl
        · exact hv1 rfl
        · exact hv2 rfl
        · exact hnwx hwv
        · exact hnwy hwv
        · exact hnwz hwv
      have hv_oddH : Odd (H.degree v) := by rwa [hdo v hv1 hvw]
      rw [hclean₀.2.1 v hv_oddH]
  obtain ⟨L, hclean, hlen, hecw, _, _⟩ :=
    clean_absorb_single_edge_of_no_zero_nb G hw1.symm hu1_ev hw_ev hclean₀ hnb_pos
  exact ⟨L, hclean, by omega, hecw⟩

/-- Helper: given a 4-element set `S = {a, b, c, d}` and a vertex `f` such that `star3` fails for
all 4 triples of `S` with `f`, `{a, b, c, d}` is a `K₄` and at most one of `{a, b, c, d}` is
non-adjacent to `f`! -/
private lemma not_star3_k4_structure {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {a b c d f : W}
    (hnd : ([a, b, c, d] : List W).Nodup)
    (hfail : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset W) ⊆ {a, b, c, d} →
      ¬ ∃ b_exc ∈ ({x, y, z} : Finset W),
        ∀ u ∈ ({x, y, z} : Finset W), u ≠ b_exc →
          ∃ v ∈ (({x, y, z} : Finset W).erase u ∪ {f}), ¬ G.Adj u v) :
    (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d) ∧
    (∃ p0 p1 p2 p3 : W, ([p0, p1, p2, p3] : List W).Nodup ∧
      ({p0, p1, p2, p3} : Finset W) = {a, b, c, d} ∧
      G.Adj f p0 ∧ G.Adj f p1 ∧ G.Adj f p2) := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd; tauto
  have h1 := not_star3_k3_structure hne.1 hne.2.1 hne.2.2.2.1
    (hfail a b c hne.1 hne.2.1 hne.2.2.2.1 (by intro u hu; simp at hu ⊢; tauto))
  have h2 := not_star3_k3_structure hne.1 hne.2.2.1 hne.2.2.2.2.1
    (hfail a b d hne.1 hne.2.2.1 hne.2.2.2.2.1 (by intro u hu; simp at hu ⊢; tauto))
  have h3 := not_star3_k3_structure hne.2.1 hne.2.2.1 hne.2.2.2.2.2
    (hfail a c d hne.2.1 hne.2.2.1 hne.2.2.2.2.2 (by intro u hu; simp at hu ⊢; tauto))
  refine ⟨⟨h1.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h3.2.2.1⟩, ?_⟩
  by_cases hfa : G.Adj f a
  · by_cases hfb : G.Adj f b
    · by_cases hfc : G.Adj f c
      · exact ⟨a, b, c, d, hnd, rfl, hfa, hfb, hfc⟩
      · have hfd : G.Adj f d := by rcases h3.2.2.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩; exact absurd h hfc; exact h; exact absurd h hfc
        exact ⟨a, b, d, c, by simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.symm],
          by ext u; simp [or_comm], hfa, hfb, hfd⟩
    · have hfc : G.Adj f c := by rcases h1.2.2.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩; exact absurd h hfb; exact h; exact absurd h hfb
      have hfd : G.Adj f d := by rcases h2.2.2.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩; exact absurd h hfb; exact h; exact absurd h hfb
      exact ⟨a, c, d, b, by simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2],
        by ext u; simp [or_comm, or_left_comm], hfa, hfc, hfd⟩
  · have hfb : G.Adj f b := by rcases h1.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hfa; exact absurd h hfa; exact h
    have hfc : G.Adj f c := by rcases h1.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exact absurd h hfa; exact absurd h hfa; exact h
    have hfd : G.Adj f d := by rcases h2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exact absurd h hfa; exact absurd h hfa; exact h
    exact ⟨b, c, d, a, by simp [hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2],
      by ext u; simp [or_comm, or_left_comm], hfb, hfc, hfd⟩

/-- Helper: given a 5-element set `S` where every vertex has at most 1 non-neighbor in `S`,
order `S` as `[v0, v1, v2, v3, v4]` so that `G[S]` matches `b1Core miss` for some `miss : Fin 3`! -/
private lemma order_five_matching_compl {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {S : Finset W} (hS : S.card = 5)
    (hle1 : ∀ x ∈ S, ∀ y₁ ∈ S, ∀ y₂ ∈ S, x ≠ y₁ → x ≠ y₂ → ¬ G.Adj x y₁ → ¬ G.Adj x y₂ → y₁ = y₂) :
    ∃ (v0 v1 v2 v3 v4 : W) (miss : Fin 3),
      ([v0, v1, v2, v3, v4] : List W).Nodup ∧
      ({v0, v1, v2, v3, v4} : Finset W) = S ∧
      ∀ (i j : Fin 8), i.val < j.val → j.val < 5 →
        (G.Adj (![v0, v1, v2, v3, v4, v0, v0, v0] i) (![v0, v1, v2, v3, v4, v0, v0, v0] j) ↔
          b1Core miss false false false false false i j = true) := by
  by_cases hne1 : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b
  · obtain ⟨a, haS, b, hbS, hab, hnab⟩ := hne1
    have hsub2 : ({a, b} : Finset W) ⊆ S := by
      intro u hu; simp at hu; rcases hu with rfl | rfl; exact haS; exact hbS
    have hrem3 : (S \ {a, b}).card = 3 := by
      rw [Finset.card_sdiff_of_subset hsub2, hS, Finset.card_pair hab]
    obtain ⟨c, d, f, hcd, hcf, hdf, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
    have hmem : c ∈ S \ {a, b} ∧ d ∈ S \ {a, b} ∧ f ∈ S \ {a, b} := by
      rw [hrem_eq]; simp
    have hS3 : c ∈ S ∧ d ∈ S ∧ f ∈ S := ⟨(Finset.mem_sdiff.mp hmem.1).1, (Finset.mem_sdiff.mp hmem.2.1).1, (Finset.mem_sdiff.mp hmem.2.2).1⟩
    have hne_ab : ∀ u ∈ ({c, d, f} : Finset W), u ≠ a ∧ u ≠ b := by
      intro u hu
      have h := (Finset.mem_sdiff.mp (hrem_eq.symm ▸ hu)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    have hadj_ab : ∀ u ∈ ({c, d, f} : Finset W), G.Adj u a ∧ G.Adj u b := by
      intro u hu
      have huS : u ∈ S := (Finset.mem_sdiff.mp (hrem_eq.symm ▸ hu)).1
      have hne' := hne_ab u hu
      refine ⟨?_, ?_⟩
      · by_contra hna; exact hne'.2 (hle1 a haS u huS b hbS hne'.1.symm hab (fun h => hna h.symm) hnab)
      · by_contra hna; exact hne'.1 (hle1 b hbS u huS a haS hne'.2.symm hab.symm (fun h => hna h.symm) (fun h => hnab h.symm))
    have hS_eq : ∀ p0 p1 p2 : W, ({p0, p1, p2} : Finset W) = {c, d, f} →
        ({p0, p1, p2, a, b} : Finset W) = S := by
      intro p0 p1 p2 hp
      rw [← Finset.union_sdiff_of_subset hsub2, hrem_eq, ← hp]; ext u; simp [or_comm, or_left_comm]
    -- Check if `{c, d, f}` has a missing edge!
    by_cases hne2 : ¬ G.Adj c d ∨ ¬ G.Adj c f ∨ ¬ G.Adj d f
    · obtain ⟨p0, p1, p2, hp_nd, hp_eq, hnp12⟩ :
          ∃ p0 p1 p2 : W, ([p0, p1, p2] : List W).Nodup ∧ ({p0, p1, p2} : Finset W) = {c, d, f} ∧ ¬ G.Adj p1 p2 := by
        rcases hne2 with h | h | h
        · exact ⟨f, c, d, by simp [hcf.symm, hdf.symm, hcd], by ext u; simp [or_comm, or_left_comm], h⟩
        · exact ⟨d, c, f, by simp [hcd.symm, hdf, hcf], by ext u; simp [or_left_comm], h⟩
        · exact ⟨c, d, f, by simp [hcd, hcf, hdf], rfl, h⟩
      have hp0_mem : p0 ∈ ({c, d, f} : Finset W) := hp_eq ▸ by simp
      have hp1_mem : p1 ∈ ({c, d, f} : Finset W) := hp_eq ▸ by simp
      have hp2_mem : p2 ∈ ({c, d, f} : Finset W) := hp_eq ▸ by simp
      have hp0S : p0 ∈ S := (Finset.mem_sdiff.mp (hrem_eq.symm ▸ hp0_mem)).1
      have hp1S : p1 ∈ S := (Finset.mem_sdiff.mp (hrem_eq.symm ▸ hp1_mem)).1
      have hp2S : p2 ∈ S := (Finset.mem_sdiff.mp (hrem_eq.symm ▸ hp2_mem)).1
      have hpne : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 := by simp at hp_nd; tauto
      have hp01 : G.Adj p0 p1 := by
        by_contra hna; exact hpne.2.1 (hle1 p1 hp1S p0 hp0S p2 hp2S hpne.1.symm hpne.2.2 (fun h => hna h.symm) hnp12)
      have hp02 : G.Adj p0 p2 := by
        by_contra hna; exact hpne.1 (hle1 p2 hp2S p0 hp0S p1 hp1S hpne.2.1.symm hpne.2.2.symm (fun h => hna h.symm) (fun h => hnp12 h.symm))
      refine ⟨p0, p1, p2, a, b, 2, ?_, hS_eq p0 p1 p2 hp_eq, ?_⟩
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
        exact ⟨⟨hpne.1, hpne.2.1, (hne_ab p0 hp0_mem).1, (hne_ab p0 hp0_mem).2⟩,
          ⟨hpne.2.2, (hne_ab p1 hp1_mem).1, (hne_ab p1 hp1_mem).2⟩,
          ⟨(hne_ab p2 hp2_mem).1, (hne_ab p2 hp2_mem).2⟩, hab⟩
      · intro i j hlt hj5
        fin_cases j <;> dsimp only at hlt hj5 ⊢ <;> first | omega | (fin_cases i <;> dsimp only at hlt hj5 ⊢ <;> first | omega |
          simp [b1Core, hp01, hp02, hnp12, hnab,
            (hadj_ab p0 hp0_mem).1, (hadj_ab p0 hp0_mem).2,
            (hadj_ab p1 hp1_mem).1, (hadj_ab p1 hp1_mem).2,
            (hadj_ab p2 hp2_mem).1, (hadj_ab p2 hp2_mem).2])
    · push Not at hne2
      refine ⟨c, d, f, a, b, 1, ?_, hS_eq c d f rfl, ?_⟩
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
        exact ⟨⟨hcd, hcf, (hne_ab c (by simp)).1, (hne_ab c (by simp)).2⟩,
          ⟨hdf, (hne_ab d (by simp)).1, (hne_ab d (by simp)).2⟩,
          ⟨(hne_ab f (by simp)).1, (hne_ab f (by simp)).2⟩, hab⟩
      · intro i j hlt hj5
        fin_cases j <;> dsimp only at hlt hj5 ⊢ <;> first | omega | (fin_cases i <;> dsimp only at hlt hj5 ⊢ <;> first | omega |
          simp [b1Core, hne2.1, hne2.2.1, hne2.2.2, hnab,
            (hadj_ab c (by simp)).1, (hadj_ab c (by simp)).2,
            (hadj_ab d (by simp)).1, (hadj_ab d (by simp)).2,
            (hadj_ab f (by simp)).1, (hadj_ab f (by simp)).2])
  · push Not at hne1
    obtain ⟨l, hl_nd, hl_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = S :=
      ⟨S.toList, Finset.nodup_toList S, Finset.toList_toFinset S⟩
    have hl_len : l.length = 5 := by rw [← List.toFinset_card_of_nodup hl_nd, hl_eq, hS]
    rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> simp at hl_len
    have hmemS : ∀ u ∈ [v0, v1, v2, v3, v4], u ∈ S := fun u hu => hl_eq ▸ List.mem_toFinset.mpr hu
    have hS_eq : ({v0, v1, v2, v3, v4} : Finset W) = S := by
      rw [← hl_eq]; ext u; simp
    refine ⟨v0, v1, v2, v3, v4, 0, hl_nd, hS_eq, ?_⟩
    have hne5 : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hl_nd; tauto
    intro i j hlt hj5
    fin_cases j <;> dsimp only at hlt hj5 ⊢ <;> first | omega | (fin_cases i <;> dsimp only at hlt hj5 ⊢ <;> first | omega |
      simp [b1Core,
        hne1 v0 (hmemS v0 (by simp)) v1 (hmemS v1 (by simp)) hne5.1,
        hne1 v0 (hmemS v0 (by simp)) v2 (hmemS v2 (by simp)) hne5.2.1,
        hne1 v0 (hmemS v0 (by simp)) v3 (hmemS v3 (by simp)) hne5.2.2.1,
        hne1 v0 (hmemS v0 (by simp)) v4 (hmemS v4 (by simp)) hne5.2.2.2.1,
        hne1 v1 (hmemS v1 (by simp)) v2 (hmemS v2 (by simp)) hne5.2.2.2.2.1,
        hne1 v1 (hmemS v1 (by simp)) v3 (hmemS v3 (by simp)) hne5.2.2.2.2.2.1,
        hne1 v1 (hmemS v1 (by simp)) v4 (hmemS v4 (by simp)) hne5.2.2.2.2.2.2.1,
        hne1 v2 (hmemS v2 (by simp)) v3 (hmemS v3 (by simp)) hne5.2.2.2.2.2.2.2.1,
        hne1 v2 (hmemS v2 (by simp)) v4 (hmemS v4 (by simp)) hne5.2.2.2.2.2.2.2.2.1,
        hne1 v3 (hmemS v3 (by simp)) v4 (hmemS v4 (by simp)) hne5.2.2.2.2.2.2.2.2.2])

/-- Helper: given a 3-element set `A = {a, b, c}` and two vertices `d, e` each non-adjacent to at most
one vertex of `A`, order `A` as `[p0, p1, p2]` so `d` is adjacent to `p0, p1` and `e` is adjacent to `p0`! -/
private lemma order_three_two_le1_nonnbr {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {a b c d e : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : (G.Adj d a ∧ G.Adj d b) ∨ (G.Adj d a ∧ G.Adj d c) ∨ (G.Adj d b ∧ G.Adj d c))
    (he : (G.Adj e a ∧ G.Adj e b) ∨ (G.Adj e a ∧ G.Adj e c) ∨ (G.Adj e b ∧ G.Adj e c)) :
    ∃ p0 p1 p2 : W, p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
      ({p0, p1, p2} : Finset W) = {a, b, c} ∧
      G.Adj p0 d ∧ G.Adj p1 d ∧ G.Adj p0 e ∧ (G.Adj p1 e ∨ G.Adj p2 e) := by
  -- First pick `(q0, q1, q2)` with `G.Adj d q0 ∧ G.Adj d q1`
  obtain ⟨q0, q1, q2, hq01, hq02, hq12, hqeq, hdq0, hdq1⟩ :
      ∃ q0 q1 q2 : W, q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 ∧ ({q0, q1, q2} : Finset W) = {a, b, c} ∧
        G.Adj d q0 ∧ G.Adj d q1 := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a, b, c, hab, hac, hbc, rfl, h1, h2⟩
    · exact ⟨a, c, b, hac, hab, hbc.symm, by ext u; simp [or_comm], h1, h2⟩
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, by ext u; simp [or_comm, or_left_comm], h1, h2⟩
  -- Since `e` is adjacent to at least 2 of `{a, b, c} = {q0, q1, q2}`, `e` is adjacent to at least one of `{q0, q1}`!
  have he_q : (G.Adj e q0 ∧ G.Adj e q1) ∨ (G.Adj e q0 ∧ G.Adj e q2) ∨ (G.Adj e q1 ∧ G.Adj e q2) := by
    have hcnt : ∀ u v : W, u ∈ ({a, b, c} : Finset W) → v ∈ ({a, b, c} : Finset W) → u ≠ v →
        G.Adj e u → G.Adj e v →
        (G.Adj e q0 ∧ G.Adj e q1) ∨ (G.Adj e q0 ∧ G.Adj e q2) ∨ (G.Adj e q1 ∧ G.Adj e q2) := by
      intro u v hu hv huv heu hev
      rw [← hqeq] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl ⟨heu, hev⟩
      · exact Or.inr (Or.inl ⟨heu, hev⟩)
      · exact Or.inl ⟨hev, heu⟩
      · exact absurd rfl huv
      · exact Or.inr (Or.inr ⟨heu, hev⟩)
      · exact Or.inr (Or.inl ⟨hev, heu⟩)
      · exact Or.inr (Or.inr ⟨hev, heu⟩)
      · exact absurd rfl huv
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcnt a b (by simp) (by simp) hab h1 h2
    · exact hcnt a c (by simp) (by simp) hac h1 h2
    · exact hcnt b c (by simp) (by simp) hbc h1 h2
  rcases he_q with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · exact ⟨q0, q1, q2, hq01, hq02, hq12, hqeq, hdq0.symm, hdq1.symm, h0.symm, Or.inl h1.symm⟩
  · exact ⟨q0, q1, q2, hq01, hq02, hq12, hqeq, hdq0.symm, hdq1.symm, h0.symm, Or.inr h2.symm⟩
  · exact ⟨q1, q0, q2, hq01.symm, hq12, hq02, by rw [← hqeq]; ext u; simp [or_left_comm],
      hdq1.symm, hdq0.symm, h1.symm, Or.inr h2.symm⟩

private lemma fin8_mk0 (h : 0 < 8) : (⟨0, h⟩ : Fin 8) = 0 := rfl
private lemma fin8_mk1 (h : 1 < 8) : (⟨1, h⟩ : Fin 8) = 1 := rfl
private lemma fin8_mk2 (h : 2 < 8) : (⟨2, h⟩ : Fin 8) = 2 := rfl
private lemma fin8_mk3 (h : 3 < 8) : (⟨3, h⟩ : Fin 8) = 3 := rfl
private lemma fin8_mk4 (h : 4 < 8) : (⟨4, h⟩ : Fin 8) = 4 := rfl
private lemma fin8_mk5 (h : 5 < 8) : (⟨5, h⟩ : Fin 8) = 5 := rfl
private lemma fin8_mk6 (h : 6 < 8) : (⟨6, h⟩ : Fin 8) = 6 := rfl
private lemma fin8_mk7 (h : 7 < 8) : (⟨7, h⟩ : Fin 8) = 7 := rfl

private lemma b1Core_eq_b4Core (miss : Fin 3) (i j : Fin 8) (hlt : i.val < j.val) (hj5 : j.val < 5) :
    b1Core miss false false false false false i j = b4Core ⟨miss.val, by omega⟩ i j := by
  revert miss i j; decide

private lemma b4Core_i6_true (miss : Fin 3) (i : Fin 8) (hi5 : i.val < 5) :
    b4Core ⟨miss.val, by omega⟩ i 6 = true := by
  revert miss i; decide

private lemma b4Core_d4_eval (e34 : Bool) (i j : Fin 8)
    (hlt : i.val < j.val) (hj7 : j.val < 7) (hj5 : j ≠ 5) (hi5 : i ≠ 5) :
    b4Core (if e34 then 3 else 4) i j =
      (if j == 4 ∧ i == 3 then e34 else if j == 6 ∧ i == 4 then false else true) := by
  revert e34 i j; decide

private lemma b4Core_d3_eval (n3 : Bool) (n4 : Fin 3) (e34 : Bool) (i j : Fin 8)
    (hlt : i.val < j.val) (hj7 : j.val < 7) (hj5 : j ≠ 5) (hi5 : i ≠ 5) :
    b4Core ⟨5 + (if n3 then 6 else 0) + n4.val * 2 + (if e34 then 1 else 0), by
        have := n4.isLt; split_ifs <;> omega⟩ i j =
      (if j == 3 ∧ i == 2 then !n3
       else if j == 4 ∧ i == 1 then !(n4 == 2)
       else if j == 4 ∧ i == 2 then !(n4 == 1)
       else if j == 4 ∧ i == 3 then e34
       else if j == 6 then i.val < 3
       else true) := by
  revert n3 n4 e34 i j; decide

private lemma mkFin8Equiv_card8_g6 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8)
    (_hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (v0 v1 v2 v3 v4 p6 p7 : W)
    (hnd5 : ([v0, v1, v2, v3, v4] : List W).Nodup)
    (h5eq : ({v0, v1, v2, v3, v4} : Finset W) = (C1OrderedEvenMatching.evenVerts B).erase w)
    (h67eq : ({p6, p7} : Finset W) = {o₁, o₂}) (hp67 : p6 ≠ p7) :
    ∃ e : Fin 8 ≃ W,
      e 0 = v0 ∧ e 1 = v1 ∧ e 2 = v2 ∧ e 3 = v3 ∧ e 4 = v4 ∧ e 5 = w ∧ e 6 = p6 ∧ e 7 = p7 ∧
      (∀ i : Fin 8, i.val < 6 → Even (B.degree (e i))) ∧ Odd (B.degree (e 6)) ∧ Odd (B.degree (e 7)) := by
  have ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B :=
    (Finset.mem_sdiff.mp (show o₁ ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B by rw [hVO_eq]; simp)).2
  have ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B :=
    (Finset.mem_sdiff.mp (show o₂ ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B by rw [hVO_eq]; simp)).2
  have hw_ev : Even (B.degree w) := (Finset.mem_filter.mp hwE).2
  have hmem5 : ∀ u ∈ [v0, v1, v2, v3, v4], u ∈ (C1OrderedEvenMatching.evenVerts B).erase w := fun u hu => by
    rw [← h5eq]; simpa using hu
  have hp6_notE : p6 ∉ C1OrderedEvenMatching.evenVerts B := by
    have : p6 ∈ ({o₁, o₂} : Finset W) := h67eq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact ho1_notE; exact ho2_notE
  have hp7_notE : p7 ∉ C1OrderedEvenMatching.evenVerts B := by
    have : p7 ∈ ({o₁, o₂} : Finset W) := h67eq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact ho1_notE; exact ho2_notE
  have hnd8 : ([v0, v1, v2, v3, v4, w, p6, p7] : List W).Nodup := by
    have hne_w : ∀ u ∈ [v0, v1, v2, v3, v4], u ≠ w := fun u hu => (Finset.mem_erase.mp (hmem5 u hu)).1
    have hne_6 : ∀ u ∈ [v0, v1, v2, v3, v4], u ≠ p6 := fun u hu h => hp6_notE (h ▸ (Finset.mem_erase.mp (hmem5 u hu)).2)
    have hne_7 : ∀ u ∈ [v0, v1, v2, v3, v4], u ≠ p7 := fun u hu h => hp7_notE (h ▸ (Finset.mem_erase.mp (hmem5 u hu)).2)
    have hw6 : w ≠ p6 := fun h => hp6_notE (h ▸ hwE)
    have hw7 : w ≠ p7 := fun h => hp7_notE (h ▸ hwE)
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true] at hnd5 ⊢
    refine ⟨⟨hnd5.1.1, hnd5.1.2.1, hnd5.1.2.2.1, hnd5.1.2.2.2, hne_w v0 (by simp), hne_6 v0 (by simp), hne_7 v0 (by simp)⟩,
      ⟨hnd5.2.1.1, hnd5.2.1.2.1, hnd5.2.1.2.2, hne_w v1 (by simp), hne_6 v1 (by simp), hne_7 v1 (by simp)⟩,
      ⟨hnd5.2.2.1.1, hnd5.2.2.1.2, hne_w v2 (by simp), hne_6 v2 (by simp), hne_7 v2 (by simp)⟩,
      ⟨hnd5.2.2.2, hne_w v3 (by simp), hne_6 v3 (by simp), hne_7 v3 (by simp)⟩,
      ⟨hne_w v4 (by simp), hne_6 v4 (by simp), hne_7 v4 (by simp)⟩,
      ⟨hw6, hw7⟩, hp67⟩
  let e := mkFin8Equiv hcard v0 v1 v2 v3 v4 w p6 p7 hnd8
  have happ := mkFin8Equiv_apply hcard v0 v1 v2 v3 v4 w p6 p7 hnd8
  refine ⟨e, happ.1, happ.2.1, happ.2.2.1, happ.2.2.2.1, happ.2.2.2.2.1, happ.2.2.2.2.2.1, happ.2.2.2.2.2.2.1, happ.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · intro i hi
    fin_cases i <;> dsimp only at hi ⊢
    · erw [happ.1]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hmem5 v0 (by simp))).2).2
    · erw [happ.2.1]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hmem5 v1 (by simp))).2).2
    · erw [happ.2.2.1]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hmem5 v2 (by simp))).2).2
    · erw [happ.2.2.2.1]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hmem5 v3 (by simp))).2).2
    · erw [happ.2.2.2.2.1]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hmem5 v4 (by simp))).2).2
    · erw [happ.2.2.2.2.2.1]; exact hw_ev
    · omega
    · omega
  · rw [happ.2.2.2.2.2.2.1]
    have : p6 ∈ ({o₁, o₂} : Finset W) := h67eq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact ho1_odd; exact ho2_odd
  · rw [happ.2.2.2.2.2.2.2]
    have : p7 ∈ ({o₁, o₂} : Finset W) := h67eq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact ho1_odd; exact ho2_odd


private lemma hasCleanAtTwo_card8_g6_dve0_d1 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (_h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (_ho2_odd : Odd (B.degree o₂))
    (ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (_ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (_hw_ev : Even (B.degree w))
    (hwo1 : B.Adj w o₁) (_hwo2 : B.Adj w o₂)
    (_hnwE : ∀ u ∈ C1OrderedEvenMatching.evenVerts B, ¬ B.Adj w u)
    (hNw_eq : B.neighborFinset w = {o₁, o₂})
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_def : H = delEdges B {s(w, o₁)})
    (hduH : ∀ u : W, u ≠ w → u ≠ o₁ → H.degree u = B.degree u)
    (hVE_H : C1OrderedEvenMatching.evenVerts H = insert o₁ ((C1OrderedEvenMatching.evenVerts B).erase w))
    (hg6_H : (C1OrderedEvenMatching.evenVerts H).card = 6)
    (hlift_H : (∃ L₀ : List (PathPiece H), IsCleanDecomp H L₀ ∧ L₀.length ≤ 4 ∧ endCount L₀ o₁ = 2) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2)
    (hadj_H_ne : ∀ a b : W, (a ≠ w ∨ b ≠ o₁) → (a ≠ o₁ ∨ b ≠ w) → (H.Adj a b ↔ B.Adj a b))
    (hd1 : ((B.neighborFinset o₁) ∩ ((C1OrderedEvenMatching.evenVerts B).erase w)).card = 1) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  set S5 := (C1OrderedEvenMatching.evenVerts B).erase w
  set No1 := (B.neighborFinset o₁) ∩ S5
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem hwE, hg6]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hd1
  have hu_mem : u ∈ No1 := hu_eq.symm ▸ Finset.mem_singleton_self u
  have huS5 : u ∈ S5 := (Finset.mem_inter.mp hu_mem).2
  have ho1u : B.Adj o₁ u := (mem_neighborFinset B o₁ u).mp (Finset.mem_inter.mp hu_mem).1
  have huw : u ≠ w := (Finset.mem_erase.mp huS5).1
  apply hlift_H
  obtain ⟨L₀, hc₀, hl₀, hec₀⟩ := hasCleanAtTwo_of_dve1 H heven hg6_H
    (show o₁ ∈ C1OrderedEvenMatching.evenVerts H by rw [hVE_H]; simp)
    (show u ∈ C1OrderedEvenMatching.evenVerts H by rw [hVE_H]; exact Finset.mem_insert_of_mem huS5)
    ((hadj_H_ne o₁ u (Or.inl hwo1.ne.symm) (Or.inr huw)).mpr ho1u)
    (by
      intro z hzE hHz
      have hzB : B.Adj o₁ z := (hH_def ▸ hHz).1
      rw [hVE_H] at hzE
      rcases Finset.mem_insert.mp hzE with rfl | hzS5
      · exact absurd hzB (B.loopless.irrefl _)
      · have : z ∈ No1 := Finset.mem_inter.mpr ⟨(mem_neighborFinset B o₁ z).mpr hzB, hzS5⟩
        rw [hu_eq, Finset.mem_singleton] at this; exact this)
  exact ⟨L₀, hc₀, by omega, hec₀⟩


private lemma hasCleanAtTwo_card8_g6_dve0_d2 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (_hw_ev : Even (B.degree w))
    (hwo1 : B.Adj w o₁) (hwo2 : B.Adj w o₂)
    (hnwE : ∀ u ∈ C1OrderedEvenMatching.evenVerts B, ¬ B.Adj w u)
    (hNw_eq : B.neighborFinset w = {o₁, o₂})
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_def : H = delEdges B {s(w, o₁)})
    (hduH : ∀ u : W, u ≠ w → u ≠ o₁ → H.degree u = B.degree u)
    (hVE_H : C1OrderedEvenMatching.evenVerts H = insert o₁ ((C1OrderedEvenMatching.evenVerts B).erase w))
    (_hg6_H : (C1OrderedEvenMatching.evenVerts H).card = 6)
    (hlift_H : (∃ L₀ : List (PathPiece H), IsCleanDecomp H L₀ ∧ L₀.length ≤ 4 ∧ endCount L₀ o₁ = 2) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2)
    (hadj_H_ne : ∀ a b : W, (a ≠ w ∨ b ≠ o₁) → (a ≠ o₁ ∨ b ≠ w) → (H.Adj a b ↔ B.Adj a b))
    (hd2 : ((B.neighborFinset o₁) ∩ ((C1OrderedEvenMatching.evenVerts B).erase w)).card = 2) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  set S5 := (C1OrderedEvenMatching.evenVerts B).erase w
  set No1 := (B.neighborFinset o₁) ∩ S5
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem hwE, hg6]
  obtain ⟨u₁, u₂, hu12, hNo1_eq⟩ := Finset.card_eq_two.mp hd2
  have hsub2 : ({u₁, u₂} : Finset W) ⊆ S5 := hNo1_eq ▸ Finset.inter_subset_right
  have hrem3 : (S5 \ {u₁, u₂}).card = 3 := by
    rw [Finset.card_sdiff_of_subset hsub2, hS5_card, Finset.card_pair hu12]
  obtain ⟨x, y, z, hxy, hxz, hyz, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
  have hu1N : B.Adj o₁ u₁ := (mem_neighborFinset B o₁ u₁).mp (Finset.mem_inter.mp (show u₁ ∈ No1 by rw [hNo1_eq]; simp)).1
  have hu2N : B.Adj o₁ u₂ := (mem_neighborFinset B o₁ u₂).mp (Finset.mem_inter.mp (show u₂ ∈ No1 by rw [hNo1_eq]; simp)).1
  have hxyz_S5 : x ∈ S5 ∧ y ∈ S5 ∧ z ∈ S5 := ⟨(Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1,
    (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1, (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1⟩
  have hno_xyz : ¬ B.Adj o₁ x ∧ ¬ B.Adj o₁ y ∧ ¬ B.Adj o₁ z := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hm : x ∈ ({u₁, u₂} : Finset W) := hNo1_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B o₁ x).mpr h, hxyz_S5.1⟩
      exact (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : x ∈ ({x, y, z} : Finset W)))).2 hm
    · have hm : y ∈ ({u₁, u₂} : Finset W) := hNo1_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B o₁ y).mpr h, hxyz_S5.2.1⟩
      exact (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : y ∈ ({x, y, z} : Finset W)))).2 hm
    · have hm : z ∈ ({u₁, u₂} : Finset W) := hNo1_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B o₁ z).mpr h, hxyz_S5.2.2⟩
      exact (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : z ∈ ({x, y, z} : Finset W)))).2 hm
  -- By `h2c.2.2 o₂`, `{x, y, z}` is connected to `o₁` in `B - o₂`, so some edge leaves `{x, y, z}` into `{u₁, u₂}`!
  have hcross : ∃ u ∈ ({u₁, u₂} : Finset W), ∃ v ∈ ({x, y, z} : Finset W), B.Adj u v := by
    have hx_ne_o2 : x ≠ o₂ := fun h => ho2_notE (h ▸ (Finset.mem_erase.mp hxyz_S5.1).2)
    have ho1_ne_o2 : o₁ ≠ o₂ := ho12
    obtain ⟨p⟩ := h2c.2.2 o₂ ⟨x, hx_ne_o2⟩ ⟨o₁, ho1_ne_o2⟩
    -- Walk from `x ∈ {x, y, z}` to `o₁ ∉ {x, y, z}` in `B - o₂` must have a first step exiting `{x, y, z}`!
    have hexit : ∀ {a b : {v : W // v ≠ o₂}} (q : (B.induce {v : W | v ≠ o₂}).Walk a b),
        a.val ∈ ({x, y, z} : Finset W) → b.val ∉ ({x, y, z} : Finset W) →
        ∃ u v : W, u ∈ ({x, y, z} : Finset W) ∧ v ∉ ({x, y, z} : Finset W) ∧ v ≠ o₂ ∧ B.Adj u v := by
      intro a b q
      induction q with
      | nil => intro h1 h2; exact absurd h1 h2
      | @cons a1 b1 c1 hadj q1 ih =>
        intro ha hb
        by_cases hb1 : b1.val ∈ ({x, y, z} : Finset W)
        · exact ih hb1 hb
        · exact ⟨a1.val, b1.val, ha, hb1, b1.property, hadj⟩
    have ho1_not_xyz : o₁ ∉ ({x, y, z} : Finset W) := fun h =>
      ho1_notE (Finset.mem_erase.mp (by rw [← hrem_eq] at h; exact (Finset.mem_sdiff.mp h).1)).2
    obtain ⟨v, u, hv_xyz, hu_not_xyz, hu_neo2, hvu⟩ := hexit p (by simp) ho1_not_xyz
    -- `u` cannot be `w` (since `w` is non-adj to `V_E`), nor `o₁` (since `hno_xyz`), nor `o₂`!
    have hu_new : u ≠ w := fun h => hnwE v (Finset.mem_erase.mp (by rw [← hrem_eq] at hv_xyz; exact (Finset.mem_sdiff.mp hv_xyz).1)).2 (h ▸ hvu.symm)
    have hu_neo1 : u ≠ o₁ := by
      intro h; subst h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_xyz
      rcases hv_xyz with rfl | rfl | rfl
      · exact hno_xyz.1 hvu.symm
      · exact hno_xyz.2.1 hvu.symm
      · exact hno_xyz.2.2 hvu.symm
    have huE : u ∈ C1OrderedEvenMatching.evenVerts B := by
      by_contra hnot
      have hm : u ∈ ({o₁, o₂} : Finset W) := hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hu_neo1 rfl; exact hu_neo2 rfl
    have hu_u12 : u ∈ ({u₁, u₂} : Finset W) := by
      by_contra hnot
      have : u ∈ S5 \ {u₁, u₂} := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hu_new, huE⟩, hnot⟩
      rw [hrem_eq] at this; exact hu_not_xyz this
    exact ⟨u, hu_u12, v, hv_xyz, hvu.symm⟩
  -- Put the vertex with an edge to `{x, y, z}` as `b` (so `¬K₃ ⊔ {b}` holds in `H`!)
  have hS5_eq : S5 = {u₁, u₂, x, y, z} := by
    rw [← Finset.union_sdiff_of_subset hsub2, hrem_eq]; ext u; simp [or_left_comm]
  have hne_all : ∀ a b : W, a ∈ ({u₁, u₂} : Finset W) → b ∈ ({x, y, z} : Finset W) → a ≠ b := by
    intro a b ha hb heq; subst heq
    exact (Finset.mem_sdiff.mp (hrem_eq.symm ▸ hb)).2 ha
  have hne_o1 : ∀ u ∈ S5, o₁ ≠ u := fun u hu h => ho1_notE (h ▸ (Finset.mem_erase.mp hu).2)
  obtain ⟨a, b, hab, ha_u12, hb_u12, hba_adj, hb_xyz⟩ :
      ∃ a b : W, a ≠ b ∧ ({a, b} : Finset W) = {u₁, u₂} ∧ B.Adj o₁ a ∧ B.Adj o₁ b ∧
        (B.Adj b x ∨ B.Adj b y ∨ B.Adj b z) := by
    rcases hcross with ⟨u, hu, v, hv, huv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu1 | hu2
    · refine ⟨u₂, u₁, hu12.symm, by ext t; simp [or_comm], hu2N, hu1N, ?_⟩
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (hu1 ▸ huv)
      · exact Or.inr (Or.inl (hu1 ▸ huv))
      · exact Or.inr (Or.inr (hu1 ▸ huv))
    · refine ⟨u₁, u₂, hu12, rfl, hu1N, hu2N, ?_⟩
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (hu2 ▸ huv)
      · exact Or.inr (Or.inl (hu2 ▸ huv))
      · exact Or.inr (Or.inr (hu2 ▸ huv))
  have haS5 : a ∈ S5 := hsub2 (ha_u12.symm ▸ by simp)
  have hbS5 : b ∈ S5 := hsub2 (ha_u12.symm ▸ by simp)
  have hnd6 : ([o₁, a, b, x, y, z] : List W).Nodup := by
    have ha_x := hne_all a x (ha_u12.symm ▸ by simp) (by simp)
    have ha_y := hne_all a y (ha_u12.symm ▸ by simp) (by simp)
    have ha_z := hne_all a z (ha_u12.symm ▸ by simp) (by simp)
    have hb_x := hne_all b x (ha_u12.symm ▸ by simp) (by simp)
    have hb_y := hne_all b y (ha_u12.symm ▸ by simp) (by simp)
    have hb_z := hne_all b z (ha_u12.symm ▸ by simp) (by simp)
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    exact ⟨⟨hne_o1 a haS5, hne_o1 b hbS5, hne_o1 x hxyz_S5.1, hne_o1 y hxyz_S5.2.1, hne_o1 z hxyz_S5.2.2⟩,
      ⟨hab, ha_x, ha_y, ha_z⟩, ⟨hb_x, hb_y, hb_z⟩, ⟨hxy, hxz⟩, hyz⟩
  have hVE_H6 : C1OrderedEvenMatching.evenVerts H = {o₁, a, b, x, y, z} := by
    have h5 : ({u₁, u₂, x, y, z} : Finset W) = {a, b, x, y, z} := by
      have hL : ({u₁, u₂, x, y, z} : Finset W) = {u₁, u₂} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
      have hR : ({a, b, x, y, z} : Finset W) = {a, b} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
      rw [hL, hR, ha_u12]
    rw [hVE_H, hS5_eq, h5]
  have hb_posH : 0 < H.degree b := by
    rw [hduH b (Finset.mem_erase.mp hbS5).1 (hne_o1 b hbS5).symm]; have := min_deg_ge_two h2c b; omega
  have hnotk3 : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬ H.Adj b x ∧ ¬ H.Adj b y ∧ ¬ H.Adj b z) := by
    intro h
    have hbw : b ≠ w := (Finset.mem_erase.mp hbS5).1
    have hbo1 : b ≠ o₁ := (hne_o1 b hbS5).symm
    rcases hb_xyz with h1 | h1 | h1
    · exact h.2.2.2.1 ((hadj_H_ne b x (Or.inl hbw) (Or.inl hbo1)).mpr h1)
    · exact h.2.2.2.2.1 ((hadj_H_ne b y (Or.inl hbw) (Or.inl hbo1)).mpr h1)
    · exact h.2.2.2.2.2 ((hadj_H_ne b z (Or.inl hbw) (Or.inl hbo1)).mpr h1)
  apply hlift_H
  exact hasCleanAtTwo_of_dve2_step H hcard hnd6 hVE_H6
    ((hadj_H_ne o₁ a (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp haS5).1)).mpr hb_u12)
    ((hadj_H_ne o₁ b (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp hbS5).1)).mpr hba_adj)
    (fun h => hno_xyz.1 (hH_def ▸ h).1) (fun h => hno_xyz.2.1 (hH_def ▸ h).1) (fun h => hno_xyz.2.2 (hH_def ▸ h).1)
    hb_posH (Or.inl hnotk3)


private lemma hasCleanAtTwo_card8_g6_dve0_d3 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (_ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (_hw_ev : Even (B.degree w))
    (hwo1 : B.Adj w o₁) (hwo2 : B.Adj w o₂)
    (hnwE : ∀ u ∈ C1OrderedEvenMatching.evenVerts B, ¬ B.Adj w u)
    (_hNw_eq : B.neighborFinset w = {o₁, o₂})
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_def : H = delEdges B {s(w, o₁)})
    (hduH : ∀ u : W, u ≠ w → u ≠ o₁ → H.degree u = B.degree u)
    (hVE_H : C1OrderedEvenMatching.evenVerts H = insert o₁ ((C1OrderedEvenMatching.evenVerts B).erase w))
    (_hg6_H : (C1OrderedEvenMatching.evenVerts H).card = 6)
    (hlift_H : (∃ L₀ : List (PathPiece H), IsCleanDecomp H L₀ ∧ L₀.length ≤ 4 ∧ endCount L₀ o₁ = 2) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2)
    (hadj_H_ne : ∀ a b : W, (a ≠ w ∨ b ≠ o₁) → (a ≠ o₁ ∨ b ≠ w) → (H.Adj a b ↔ B.Adj a b))
    (hd3 : ((B.neighborFinset o₁) ∩ ((C1OrderedEvenMatching.evenVerts B).erase w)).card = 3) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  set S5 := (C1OrderedEvenMatching.evenVerts B).erase w
  set No1 := (B.neighborFinset o₁) ∩ S5
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem hwE, hg6]
  obtain ⟨a, b, c, hab, hac, hbc, hNo1_eq⟩ := Finset.card_eq_three.mp hd3
  have hsub3 : ({a, b, c} : Finset W) ⊆ S5 := hNo1_eq ▸ Finset.inter_subset_right
  have hrem2 : (S5 \ {a, b, c}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub3, hS5_card, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  obtain ⟨d, f, hdf, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have habc_N : B.Adj o₁ a ∧ B.Adj o₁ b ∧ B.Adj o₁ c :=
    ⟨(mem_neighborFinset B o₁ a).mp (Finset.mem_inter.mp (show a ∈ No1 by rw [hNo1_eq]; simp)).1,
     (mem_neighborFinset B o₁ b).mp (Finset.mem_inter.mp (show b ∈ No1 by rw [hNo1_eq]; simp)).1,
     (mem_neighborFinset B o₁ c).mp (Finset.mem_inter.mp (show c ∈ No1 by rw [hNo1_eq]; simp)).1⟩
  have hdf_S5 : d ∈ S5 ∧ f ∈ S5 := ⟨(Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1,
    (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1⟩
  have hno_df : ¬ B.Adj o₁ d ∧ ¬ B.Adj o₁ f := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : d ∈ ({d, f} : Finset W)))).2
        (hNo1_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B o₁ d).mpr h, hdf_S5.1⟩)
    · exact (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : f ∈ ({d, f} : Finset W)))).2
        (hNo1_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B o₁ f).mpr h, hdf_S5.2⟩)
  have hS5_eq : S5 = {a, b, c, d, f} := by
    rw [← Finset.union_sdiff_of_subset hsub3, hrem_eq]; ext u; simp [or_left_comm]
  have hne_o1 : ∀ u ∈ S5, o₁ ≠ u := fun u hu h => ho1_notE (h ▸ (Finset.mem_erase.mp hu).2)
  have hne_df : ∀ u ∈ ({a, b, c} : Finset W), u ≠ d ∧ u ≠ f := by
    intro u hu
    refine ⟨fun h => (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : d ∈ ({d, f} : Finset W)))).2 (h ▸ hu),
            fun h => (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : f ∈ ({d, f} : Finset W)))).2 (h ▸ hu)⟩
  -- Helper to invoke `star3` on `H` at `o₁` with `(e_v, f_v)`!
  have htry_star3 : ∀ (e_v f_v : W), ({e_v, f_v} : Finset W) = {d, f} → e_v ≠ f_v →
      (∃ b_exc ∈ ({a, b, c} : Finset W), ∀ x ∈ ({a, b, c} : Finset W), x ≠ b_exc →
        ∃ z ∈ (({a, b, c} : Finset W).erase x ∪ {f_v}), ¬ B.Adj x z) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
    rintro e_v f_v hefeq hef ⟨b_exc, hbexc, hgood⟩
    have heS5 : e_v ∈ S5 := by
      have : e_v ∈ ({d, f} : Finset W) := hefeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl; exact hdf_S5.1; exact hdf_S5.2
    have hfS5 : f_v ∈ S5 := by
      have : f_v ∈ ({d, f} : Finset W) := hefeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl; exact hdf_S5.1; exact hdf_S5.2
    have hno_fv : ¬ B.Adj o₁ f_v := by
      have : f_v ∈ ({d, f} : Finset W) := hefeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl; exact hno_df.1; exact hno_df.2
    have hne_ev_abc : ∀ u ∈ ({a, b, c} : Finset W), u ≠ e_v ∧ u ≠ f_v := by
      intro u hu
      have h1 := hne_df u hu
      have h2 : e_v ∈ ({d, f} : Finset W) := hefeq ▸ by simp
      have h3 : f_v ∈ ({d, f} : Finset W) := hefeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
      exact ⟨by rcases h2 with rfl | rfl; exact h1.1; exact h1.2,
             by rcases h3 with rfl | rfl; exact h1.1; exact h1.2⟩
    have hVE_H6 : C1OrderedEvenMatching.evenVerts H = {o₁, a, b, c, e_v, f_v} := by
      have h5 : ({a, b, c, d, f} : Finset W) = {a, b, c, e_v, f_v} := by
        have hL : ({a, b, c, d, f} : Finset W) = {a, b, c} ∪ {d, f} := by simp only [Finset.insert_union, Finset.singleton_union]
        have hR : ({a, b, c, e_v, f_v} : Finset W) = {a, b, c} ∪ {e_v, f_v} := by simp only [Finset.insert_union, Finset.singleton_union]
        rw [hL, hR, hefeq]
      rw [hVE_H, hS5_eq, h5]
    have haS5 : a ∈ S5 := hsub3 (by simp)
    have hbS5 : b ∈ S5 := hsub3 (by simp)
    have hcS5 : c ∈ S5 := hsub3 (by simp)
    apply hlift_H
    obtain ⟨L₀, hc₀, hl₀, hec₀⟩ := clean_even_g_six_of_star3_nonadj_exc1_at_a H heven
      (hne_o1 e_v heS5) (hne_o1 f_v hfS5) hab hac (hne_ev_abc a (by simp)).1 (hne_ev_abc a (by simp)).2
      hbc (hne_ev_abc b (by simp)).1 (hne_ev_abc b (by simp)).2
      (hne_ev_abc c (by simp)).1 (hne_ev_abc c (by simp)).2 hef hVE_H6
      ((hadj_H_ne o₁ a (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp haS5).1)).mpr habc_N.1)
      ((hadj_H_ne o₁ b (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp hbS5).1)).mpr habc_N.2.1)
      ((hadj_H_ne o₁ c (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp hcS5).1)).mpr habc_N.2.2)
      (fun h => hno_fv (hH_def ▸ h).1)
      (by rw [hduH e_v (Finset.mem_erase.mp heS5).1 (hne_o1 e_v heS5).symm]; have := min_deg_ge_two h2c e_v; omega)
      hbexc (fun x hx hxb => by obtain ⟨z, hz, hna⟩ := hgood x hx hxb; exact ⟨z, hz, fun h => hna (hH_def ▸ h).1⟩)
    exact ⟨L₀, hc₀, by omega, hec₀⟩
  by_cases hs1 : ∃ b_exc ∈ ({a, b, c} : Finset W), ∀ x ∈ ({a, b, c} : Finset W), x ≠ b_exc →
      ∃ z ∈ (({a, b, c} : Finset W).erase x ∪ {d}), ¬ B.Adj x z
  · exact htry_star3 f d (by ext u; simp [or_comm]) hdf.symm hs1
  by_cases hs2 : ∃ b_exc ∈ ({a, b, c} : Finset W), ∀ x ∈ ({a, b, c} : Finset W), x ≠ b_exc →
      ∃ z ∈ (({a, b, c} : Finset W).erase x ∪ {f}), ¬ B.Adj x z
  · exact htry_star3 d f rfl hdf hs2
  have hst1 := not_star3_k3_structure hab hac hbc hs1
  have hst2 := not_star3_k3_structure hab hac hbc hs2
  obtain ⟨p0, p1, p2, hp01, hp02, hp12, hpeq, hp0d, hp1d, hp0f, hpf12⟩ :=
    order_three_two_le1_nonnbr hab hac hbc hst1.2.2.2 hst2.2.2.2
  have hp_in : p0 ∈ ({a, b, c} : Finset W) ∧ p1 ∈ ({a, b, c} : Finset W) ∧ p2 ∈ ({a, b, c} : Finset W) := by
    rw [← hpeq]; simp
  have hp_K3 : B.Adj p0 p1 ∧ B.Adj p0 p2 ∧ B.Adj p1 p2 := by
    have hall : ∀ u ∈ ({a, b, c} : Finset W), ∀ v ∈ ({a, b, c} : Finset W), u ≠ v → B.Adj u v := by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hst1.1
      · exact hst1.2.1
      · exact hst1.1.symm
      · exact absurd rfl huv
      · exact hst1.2.2.1
      · exact hst1.2.1.symm
      · exact hst1.2.2.1.symm
      · exact absurd rfl huv
    exact ⟨hall p0 hp_in.1 p1 hp_in.2.1 hp01, hall p0 hp_in.1 p2 hp_in.2.2 hp02, hall p1 hp_in.2.1 p2 hp_in.2.2 hp12⟩
  have hp_o1 : B.Adj p0 o₁ ∧ B.Adj p1 o₁ ∧ B.Adj p2 o₁ := by
    have hall : ∀ u ∈ ({a, b, c} : Finset W), B.Adj u o₁ := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl; exact habc_N.1.symm; exact habc_N.2.1.symm; exact habc_N.2.2.symm
    exact ⟨hall p0 hp_in.1, hall p1 hp_in.2.1, hall p2 hp_in.2.2⟩
  have hnd5 : ([p0, p1, p2, d, f] : List W).Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    exact ⟨⟨hp01, hp02, (hne_df p0 hp_in.1).1, (hne_df p0 hp_in.1).2⟩,
      ⟨hp12, (hne_df p1 hp_in.2.1).1, (hne_df p1 hp_in.2.1).2⟩,
      ⟨(hne_df p2 hp_in.2.2).1, (hne_df p2 hp_in.2.2).2⟩, hdf⟩
  have h5eq : ({p0, p1, p2, d, f} : Finset W) = S5 := by
    have hL : ({p0, p1, p2, d, f} : Finset W) = {p0, p1, p2} ∪ {d, f} := by simp only [Finset.insert_union, Finset.singleton_union]
    have hR : ({a, b, c, d, f} : Finset W) = {a, b, c} ∪ {d, f} := by simp only [Finset.insert_union, Finset.singleton_union]
    rw [hS5_eq, hL, hR, hpeq]
  obtain ⟨e, he0, he1, he2, he3, he4, he5, he6, he7, hevB, ho6B, ho7B⟩ := mkFin8Equiv_card8_g6 hcard hg6 hwE hVO_eq ho1_odd ho2_odd p0 p1 p2 d f o₁ o₂ hnd5 h5eq rfl ho12
  let n3 : Bool := decide (¬ B.Adj p2 d)
  let n4 : Fin 3 := if B.Adj p1 f then (if B.Adj p2 f then 0 else 1) else 2
  let e34 : Bool := decide (B.Adj d f)
  let k : Fin 17 := ⟨5 + (if n3 then 6 else 0) + n4.val * 2 + (if e34 then 1 else 0), by
    have := n4.isLt; split_ifs <;> omega⟩
  have hres := clean4_of_bucket4 h2c e hevB ho6B ho7B k
    (by intro i hi; fin_cases i <;> dsimp only at * <;> first | omega |
      (rw [he5]; exact fun h => hnwE (e _) (Finset.mem_erase.mp (show e _ ∈ S5 by rw [← h5eq]; simp [fin8_mk2, fin8_mk3, fin8_mk4, he0, he1, he2, he3, he4])).2 h.symm))
    (by rw [he5, he6]; exact hwo1) (by rw [he5, he7]; exact hwo2)
    (by
      intro i j hlt hj7 hj5 hi5
      rw [b4Core_d3_eval n3 n4 e34 i j hlt hj7 hj5 hi5]
      have hn3_iff : B.Adj p2 d ↔ (!n3) = true := by simp [n3]
      have hn4_1 : B.Adj p1 f ↔ (!(n4 == 2)) = true := by
        by_cases h1 : B.Adj p1 f <;> by_cases h2 : B.Adj p2 f <;> simp [n4, h1, h2]
      have hn4_2 : B.Adj p2 f ↔ (!(n4 == 1)) = true := by
        by_cases h1 : B.Adj p1 f <;> by_cases h2 : B.Adj p2 f <;> simp [n4, h1, h2]
        rcases hpf12 with h | h; exact absurd h h1; exact absurd h h2
      have he34_iff : B.Adj d f ↔ e34 = true := by simp [e34]
      have hnd_o1 : ¬ B.Adj d o₁ := fun h => hno_df.1 h.symm
      have hnf_o1 : ¬ B.Adj f o₁ := fun h => hno_df.2 h.symm
      fin_cases j <;> dsimp only at * <;> first | omega | (exfalso; exact hj5 rfl) | (
        fin_cases i <;> dsimp only at * <;> first | omega | (exfalso; exact hi5 rfl) | (
          simp [fin8_mk2, fin8_mk3, fin8_mk4, fin8_mk6, he0, he1, he2, he3, he4, he6,
            hp_K3.1, hp_K3.2.1, hp_K3.2.2, hp0d, hp1d, hp0f, hn3_iff, hn4_1, hn4_2, he34_iff,
            hp_o1.1, hp_o1.2.1, hp_o1.2.2, hnd_o1, hnf_o1])))
  rw [he5] at hres; exact hres


private lemma hasCleanAtTwo_card8_g6_dve0_d4 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (_ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (_hw_ev : Even (B.degree w))
    (hwo1 : B.Adj w o₁) (hwo2 : B.Adj w o₂)
    (hnwE : ∀ u ∈ C1OrderedEvenMatching.evenVerts B, ¬ B.Adj w u)
    (_hNw_eq : B.neighborFinset w = {o₁, o₂})
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_def : H = delEdges B {s(w, o₁)})
    (hduH : ∀ u : W, u ≠ w → u ≠ o₁ → H.degree u = B.degree u)
    (hVE_H : C1OrderedEvenMatching.evenVerts H = insert o₁ ((C1OrderedEvenMatching.evenVerts B).erase w))
    (_hg6_H : (C1OrderedEvenMatching.evenVerts H).card = 6)
    (hlift_H : (∃ L₀ : List (PathPiece H), IsCleanDecomp H L₀ ∧ L₀.length ≤ 4 ∧ endCount L₀ o₁ = 2) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2)
    (hadj_H_ne : ∀ a b : W, (a ≠ w ∨ b ≠ o₁) → (a ≠ o₁ ∨ b ≠ w) → (H.Adj a b ↔ B.Adj a b))
    (hd4 : ((B.neighborFinset o₁) ∩ ((C1OrderedEvenMatching.evenVerts B).erase w)).card = 4) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  set S5 := (C1OrderedEvenMatching.evenVerts B).erase w
  set No1 := (B.neighborFinset o₁) ∩ S5
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem hwE, hg6]
  have hrem1 : (S5 \ No1).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hS5_card, hd4]
  obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hrem1
  have hfS5 : f ∈ S5 := (Finset.mem_sdiff.mp (hf_eq.symm ▸ Finset.mem_singleton_self f)).1
  have hno_f : ¬ B.Adj o₁ f := fun h =>
    (Finset.mem_sdiff.mp (hf_eq.symm ▸ Finset.mem_singleton_self f)).2
      (Finset.mem_inter.mpr ⟨(mem_neighborFinset B o₁ f).mpr h, hfS5⟩)
  obtain ⟨l, hl_nd, hl_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = No1 :=
    ⟨No1.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
  have hl_len : l.length = 4 := by rw [← List.toFinset_card_of_nodup hl_nd, hl_eq, hd4]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hl_len
  have hNo1_4 : ({a, b, c, d} : Finset W) = No1 := by rw [← hl_eq]; ext u; simp
  have hS5_eq : S5 = {a, b, c, d, f} := by
    have hNo1_sub : No1 ⊆ S5 := Finset.inter_subset_right
    rw [← Finset.union_sdiff_of_subset hNo1_sub, hf_eq, ← hNo1_4]
    simp only [Finset.insert_union, Finset.singleton_union]
  have hne_o1 : ∀ u ∈ S5, o₁ ≠ u := fun u hu h => ho1_notE (h ▸ (Finset.mem_erase.mp hu).2)
  have hne_f : ∀ u ∈ ({a, b, c, d} : Finset W), u ≠ f := fun u hu h =>
    (Finset.mem_sdiff.mp (hf_eq.symm ▸ Finset.mem_singleton_self f)).2 (h ▸ hNo1_4 ▸ hu)
  have hN4 : ∀ u ∈ ({a, b, c, d} : Finset W), B.Adj o₁ u := fun u hu =>
    (mem_neighborFinset B o₁ u).mp (Finset.mem_inter.mp (hNo1_4 ▸ hu)).1
  by_cases hs : ∃ x y z : W, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset W) ⊆ {a, b, c, d} ∧
      ∃ b_exc ∈ ({x, y, z} : Finset W), ∀ u ∈ ({x, y, z} : Finset W), u ≠ b_exc →
        ∃ v ∈ (({x, y, z} : Finset W).erase u ∪ {f}), ¬ B.Adj u v
  · obtain ⟨x, y, z, hxy, hxz, hyz, hsub3, b_exc, hbexc, hgood⟩ := hs
    have hrem1' : (({a, b, c, d} : Finset W) \ {x, y, z}).card = 1 := by
      have h4c : ({a, b, c, d} : Finset W).card = 4 := by rw [hNo1_4, hd4]
      rw [Finset.card_sdiff_of_subset hsub3, h4c,
        Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    obtain ⟨e_v, he_eq⟩ := Finset.card_eq_one.mp hrem1'
    have he4 : e_v ∈ ({a, b, c, d} : Finset W) := (Finset.mem_sdiff.mp (he_eq.symm ▸ Finset.mem_singleton_self e_v)).1
    have he_not3 : e_v ∉ ({x, y, z} : Finset W) := (Finset.mem_sdiff.mp (he_eq.symm ▸ Finset.mem_singleton_self e_v)).2
    have h4eq : ({a, b, c, d} : Finset W) = {x, y, z, e_v} := by
      rw [← Finset.union_sdiff_of_subset hsub3, he_eq]; ext u; simp
    have hVE_H6 : C1OrderedEvenMatching.evenVerts H = {o₁, x, y, z, e_v, f} := by
      have h5 : ({a, b, c, d, f} : Finset W) = {x, y, z, e_v, f} := by
        have hL : ({a, b, c, d, f} : Finset W) = {a, b, c, d} ∪ {f} := by simp only [Finset.insert_union, Finset.singleton_union]
        have hR : ({x, y, z, e_v, f} : Finset W) = {x, y, z, e_v} ∪ {f} := by simp only [Finset.insert_union, Finset.singleton_union]
        rw [hL, hR, h4eq]
      rw [hVE_H, hS5_eq, h5]
    have hxS5 : x ∈ S5 := Finset.inter_subset_right (hNo1_4 ▸ hsub3 (by simp))
    have hyS5 : y ∈ S5 := Finset.inter_subset_right (hNo1_4 ▸ hsub3 (by simp))
    have hzS5 : z ∈ S5 := Finset.inter_subset_right (hNo1_4 ▸ hsub3 (by simp))
    have heS5 : e_v ∈ S5 := Finset.inter_subset_right (hNo1_4 ▸ he4)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_not3
    apply hlift_H
    obtain ⟨L₀, hc₀, hl₀, hec₀⟩ := clean_even_g_six_of_star3_nonadj_exc1_at_a H heven
      (hne_o1 e_v heS5) (hne_o1 f hfS5) hxy hxz (Ne.symm he_not3.1) (hne_f x (hsub3 (by simp)))
      hyz (Ne.symm he_not3.2.1) (hne_f y (hsub3 (by simp)))
      (Ne.symm he_not3.2.2) (hne_f z (hsub3 (by simp))) (hne_f e_v he4) hVE_H6
      ((hadj_H_ne o₁ x (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp hxS5).1)).mpr (hN4 x (hsub3 (by simp))))
      ((hadj_H_ne o₁ y (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp hyS5).1)).mpr (hN4 y (hsub3 (by simp))))
      ((hadj_H_ne o₁ z (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp hzS5).1)).mpr (hN4 z (hsub3 (by simp))))
      (fun h => hno_f (hH_def ▸ h).1)
      (by rw [hduH e_v (Finset.mem_erase.mp heS5).1 (hne_o1 e_v heS5).symm]; have := min_deg_ge_two h2c e_v; omega)
      hbexc (fun u hu hub => by obtain ⟨v, hv, hna⟩ := hgood u hu hub; exact ⟨v, hv, fun h => hna (hH_def ▸ h).1⟩)
    exact ⟨L₀, hc₀, by omega, hec₀⟩
  · obtain ⟨hK4, p0, p1, p2, p3, hp_nd, hp_eq, hfp0, hfp1, hfp2⟩ :=
      not_star3_k4_structure hl_nd (fun x y z hxy hxz hyz hsub h => hs ⟨x, y, z, hxy, hxz, hyz, hsub, h⟩)
    have hp_in : ∀ u ∈ [p0, p1, p2, p3], u ∈ ({a, b, c, d} : Finset W) := fun u hu => by rw [← hp_eq]; simpa using hu
    have hp_K4 : ∀ u ∈ [p0, p1, p2, p3], ∀ v ∈ [p0, p1, p2, p3], u ≠ v → B.Adj u v := by
      intro u hu v hv huv
      have hu4 := hp_in u hu; have hv4 := hp_in v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 hv4
      rcases hu4 with rfl | rfl | rfl | rfl <;> rcases hv4 with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hK4.1
      · exact hK4.2.1
      · exact hK4.2.2.1
      · exact hK4.1.symm
      · exact absurd rfl huv
      · exact hK4.2.2.2.1
      · exact hK4.2.2.2.2.1
      · exact hK4.2.1.symm
      · exact hK4.2.2.2.1.symm
      · exact absurd rfl huv
      · exact hK4.2.2.2.2.2
      · exact hK4.2.2.1.symm
      · exact hK4.2.2.2.2.1.symm
      · exact hK4.2.2.2.2.2.symm
      · exact absurd rfl huv
    have hnd5 : ([p0, p1, p2, p3, f] : List W).Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true] at hp_nd ⊢
      exact ⟨⟨hp_nd.1.1, hp_nd.1.2.1, hp_nd.1.2.2, hne_f p0 (hp_in p0 (by simp))⟩,
        ⟨hp_nd.2.1.1, hp_nd.2.1.2, hne_f p1 (hp_in p1 (by simp))⟩,
        ⟨hp_nd.2.2, hne_f p2 (hp_in p2 (by simp))⟩,
        hne_f p3 (hp_in p3 (by simp))⟩
    have h5eq : ({p0, p1, p2, p3, f} : Finset W) = S5 := by
      have hL : ({p0, p1, p2, p3, f} : Finset W) = {p0, p1, p2, p3} ∪ {f} := by simp only [Finset.insert_union, Finset.singleton_union]
      have hR : ({a, b, c, d, f} : Finset W) = {a, b, c, d} ∪ {f} := by simp only [Finset.insert_union, Finset.singleton_union]
      rw [hS5_eq, hL, hR, hp_eq]
    obtain ⟨e, he0, he1, he2, he3, he4, he5, he6, he7, hevB, ho6B, ho7B⟩ := mkFin8Equiv_card8_g6 hcard hg6 hwE hVO_eq ho1_odd ho2_odd p0 p1 p2 p3 f o₁ o₂ hnd5 h5eq rfl ho12
    let e34 : Bool := decide (B.Adj p3 f)
    let k : Fin 17 := if e34 then 3 else 4
    have hpne : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp_nd; tauto
    have hres := clean4_of_bucket4 h2c e hevB ho6B ho7B k
      (by intro i hi; fin_cases i <;> dsimp only at * <;> first | omega |
        (rw [he5]; exact fun h => hnwE (e _) (Finset.mem_erase.mp (show e _ ∈ S5 by rw [← h5eq]; simp [fin8_mk2, fin8_mk3, fin8_mk4, he0, he1, he2, he3, he4])).2 h.symm))
      (by rw [he5, he6]; exact hwo1) (by rw [he5, he7]; exact hwo2)
      (by
        intro i j hlt hj7 hj5 hi5
        rw [b4Core_d4_eval e34 i j hlt hj7 hj5 hi5]
        have h01 := hp_K4 p0 (by simp) p1 (by simp) hpne.1
        have h02 := hp_K4 p0 (by simp) p2 (by simp) hpne.2.1
        have h03 := hp_K4 p0 (by simp) p3 (by simp) hpne.2.2.1
        have h12 := hp_K4 p1 (by simp) p2 (by simp) hpne.2.2.2.1
        have h13 := hp_K4 p1 (by simp) p3 (by simp) hpne.2.2.2.2.1
        have h23 := hp_K4 p2 (by simp) p3 (by simp) hpne.2.2.2.2.2
        have h06 := (hN4 p0 (hp_in p0 (by simp))).symm
        have h16 := (hN4 p1 (hp_in p1 (by simp))).symm
        have h26 := (hN4 p2 (hp_in p2 (by simp))).symm
        have h36 := (hN4 p3 (hp_in p3 (by simp))).symm
        have h46 : ¬ B.Adj f o₁ := fun h => hno_f h.symm
        have h34_iff : B.Adj p3 f ↔ e34 = true := by simp [e34]
        fin_cases j <;> dsimp only at * <;> first | omega | (exfalso; exact hj5 rfl) | (
          fin_cases i <;> dsimp only at * <;> first | omega | (exfalso; exact hi5 rfl) | (
            simp [fin8_mk2, fin8_mk3, fin8_mk4, fin8_mk6, he0, he1, he2, he3, he4, he6,
              h01, h02, h03, h12, h13, h23, hfp0.symm, hfp1.symm, hfp2.symm, h34_iff,
              h06, h16, h26, h36, h46])))
    rw [he5] at hres; exact hres


private lemma hasCleanAtTwo_card8_g6_dve0_d5 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (_ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (_ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (_hw_ev : Even (B.degree w))
    (hwo1 : B.Adj w o₁) (hwo2 : B.Adj w o₂)
    (hnwE : ∀ u ∈ C1OrderedEvenMatching.evenVerts B, ¬ B.Adj w u)
    (_hNw_eq : B.neighborFinset w = {o₁, o₂})
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_def : H = delEdges B {s(w, o₁)})
    (_hduH : ∀ u : W, u ≠ w → u ≠ o₁ → H.degree u = B.degree u)
    (hVE_H : C1OrderedEvenMatching.evenVerts H = insert o₁ ((C1OrderedEvenMatching.evenVerts B).erase w))
    (_hg6_H : (C1OrderedEvenMatching.evenVerts H).card = 6)
    (hlift_H : (∃ L₀ : List (PathPiece H), IsCleanDecomp H L₀ ∧ L₀.length ≤ 4 ∧ endCount L₀ o₁ = 2) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2)
    (hadj_H_ne : ∀ a b : W, (a ≠ w ∨ b ≠ o₁) → (a ≠ o₁ ∨ b ≠ w) → (H.Adj a b ↔ B.Adj a b))
    (hd5 : ((B.neighborFinset o₁) ∩ ((C1OrderedEvenMatching.evenVerts B).erase w)).card = 5) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  set S5 := (C1OrderedEvenMatching.evenVerts B).erase w
  set No1 := (B.neighborFinset o₁) ∩ S5
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem hwE, hg6]
  have hNo1_eq : No1 = S5 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS5_card, hd5])
  have ho1_all : ∀ x ∈ S5, B.Adj o₁ x := fun x hx =>
    (mem_neighborFinset B o₁ x).mp (Finset.mem_inter.mp (hNo1_eq.symm ▸ hx)).1
  by_cases hf : ∃ b₀ ∈ S5, ∀ d₁ ∈ S5.erase b₀, ∀ d₂ ∈ S5.erase b₀, d₁ ≠ d₂ →
      (∃ z ∈ (S5.erase d₁).erase d₂, ¬ B.Adj d₁ z) ∨ (∃ z ∈ (S5.erase d₁).erase d₂, ¬ B.Adj d₂ z)
  · obtain ⟨b₀, hb₀, hgood⟩ := hf
    apply hlift_H
    obtain ⟨L₀, hc₀, hl₀, hec₀⟩ := clean_even_g_six_of_forced_oddStar_at_a H hS5_card
      (fun x hx => (hadj_H_ne o₁ x (Or.inl hwo1.ne.symm) (Or.inr (Finset.mem_erase.mp hx).1)).mpr (ho1_all x hx))
      hVE_H hb₀ (fun d₁ hd₁ d₂ hd₂ hne => by
        rcases hgood d₁ hd₁ d₂ hd₂ hne with ⟨z, hz, hna⟩ | ⟨z, hz, hna⟩
        · exact Or.inl ⟨z, hz, fun h => hna (hH_def ▸ h).1⟩
        · exact Or.inr ⟨z, hz, fun h => hna (hH_def ▸ h).1⟩)
    exact ⟨L₀, hc₀, by omega, hec₀⟩
  · have hle1 := not_forced_oddStar_le1_nonnbr hS5_card (fun b₀ hb₀ h => hf ⟨b₀, hb₀, h⟩)
    obtain ⟨v0, v1, v2, v3, v4, miss, hnd5, h5eq, hcore5⟩ := order_five_matching_compl hS5_card hle1
    obtain ⟨e, he0, he1, he2, he3, he4, he5, he6, he7, hevB, ho6B, ho7B⟩ := mkFin8Equiv_card8_g6 hcard hg6 hwE hVO_eq ho1_odd ho2_odd v0 v1 v2 v3 v4 o₁ o₂ hnd5 h5eq rfl ho12
    let k : Fin 17 := ⟨miss.val, by have := miss.isLt; omega⟩
    have hres := clean4_of_bucket4 h2c e hevB ho6B ho7B k
      (by intro i hi; fin_cases i <;> dsimp only at * <;> first | omega |
        (rw [he5]; exact fun h => hnwE (e _) (Finset.mem_erase.mp (show e _ ∈ S5 by rw [← h5eq]; simp [fin8_mk2, fin8_mk3, fin8_mk4, he0, he1, he2, he3, he4])).2 h.symm))
      (by rw [he5, he6]; exact hwo1) (by rw [he5, he7]; exact hwo2)
      (by
        intro i j hlt hj7 hj5 hi5
        by_cases hj5lt : j.val < 5
        · have hi5lt : i.val < 5 := by omega
          have heq_f : ∀ t : Fin 8, t.val < 5 → e t = ![v0, v1, v2, v3, v4, v0, v0, v0] t := by
            intro t ht; fin_cases t <;> dsimp only at * <;> first | omega | simp [fin8_mk2, fin8_mk3, fin8_mk4, he0, he1, he2, he3, he4]
          rw [heq_f i hi5lt, heq_f j hj5lt, hcore5 i j hlt hj5lt]
          rw [b1Core_eq_b4Core miss i j hlt hj5lt]
        · have hj6 : j = 6 := Fin.ext (by have : j.val ≠ 5 := fun h => hj5 (Fin.ext h); omega)
          subst hj6
          have hi5lt : i.val < 5 := by have : i.val ≠ 5 := fun h => hi5 (Fin.ext h); omega
          have hio1 : B.Adj (e i) (e 6) := by
            rw [he6]; exact (ho1_all (e i) (by rw [← h5eq]; fin_cases i <;> dsimp only at * <;> first | omega | simp [fin8_mk2, fin8_mk3, fin8_mk4, he0, he1, he2, he3, he4])).symm
          have hb4t : b4Core k i 6 = true := b4Core_i6_true miss i hi5lt
          simp [hio1, hb4t])
    rw [he5] at hres; exact hres


private lemma hasCleanAtTwo_card8_g6_dve0 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (hc0 : ((B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)).card = 0) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have hw_ev : Even (B.degree w) := (Finset.mem_filter.mp hwE).2
  set NE := (B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)
  have hNE_empty : NE = ∅ := Finset.card_eq_zero.mp hc0
  have hnwE : ∀ u ∈ C1OrderedEvenMatching.evenVerts B, ¬ B.Adj w u := fun u huE hwu => by
    have : u ∈ NE := Finset.mem_inter.mpr ⟨(mem_neighborFinset B w u).mpr hwu, huE⟩
    rw [hNE_empty] at this; exact Finset.notMem_empty u this
  have hNw_sub : B.neighborFinset w ⊆ {o₁, o₂} := by
    intro u hu
    have hwu : B.Adj w u := (mem_neighborFinset B w u).mp hu
    have hnotE : u ∉ C1OrderedEvenMatching.evenVerts B := fun hm => hnwE u hm hwu
    rw [← hVO_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnotE⟩
  have hNw_eq : B.neighborFinset w = {o₁, o₂} :=
    Finset.eq_of_subset_of_card_le hNw_sub
      (by rw [Finset.card_pair ho12, B.card_neighborFinset_eq_degree]; exact min_deg_ge_two h2c w)
  have hwo1 : B.Adj w o₁ := (mem_neighborFinset B w o₁).mp (hNw_eq.symm ▸ by simp)
  have hwo2 : B.Adj w o₂ := (mem_neighborFinset B w o₂).mp (hNw_eq.symm ▸ by simp)
  -- Delete `s(w, o₁)` to form `H` with `V_E(H) = (V_E \ {w}) ∪ {o₁}`, and lift `HasCleanAtTwo H o₁`!
  set H := delEdges B {s(w, o₁)}
  obtain ⟨hdwH, hdo1H, hduH⟩ := degree_delSingle B hwo1
  change H.degree w + 1 = B.degree w at hdwH
  change H.degree o₁ + 1 = B.degree o₁ at hdo1H
  change ∀ u : W, u ≠ w → u ≠ o₁ → H.degree u = B.degree u at hduH
  have hw_oddH : Odd (H.degree w) := by rcases hw_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have ho1_evH : Even (H.degree o₁) := by rcases ho1_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hVE_H : C1OrderedEvenMatching.evenVerts H = insert o₁ ((C1OrderedEvenMatching.evenVerts B).erase w) := by
    ext u
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase]
    by_cases huw : u = w
    · subst u; have : ¬ Even (H.degree w) := Nat.not_even_iff_odd.mpr hw_oddH
      simp [this, hwo1.ne]
    · by_cases huo : u = o₁
      · subst u; simp [ho1_evH]
      · rw [hduH u huw huo]; simp [huw, huo]
  have hg6_H : (C1OrderedEvenMatching.evenVerts H).card = 6 := by
    rw [hVE_H, Finset.card_insert_of_notMem (fun hm => ho1_notE (Finset.mem_erase.mp hm).2),
      Finset.card_erase_of_mem hwE, hg6]
  have hlift_H : (∃ L₀ : List (PathPiece H), IsCleanDecomp H L₀ ∧ L₀.length ≤ 4 ∧ endCount L₀ o₁ = 2) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
    rintro ⟨L₀, hclean₀, hlen₀, hec₀_o1⟩
    have hle : H ≤ B := delEdges_le B {s(w, o₁)}
    let L₁ : List (PathPiece B) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
    have hL₁_len : L₁.length = L₀.length := List.length_map _
    have hL₁_disj : PairwiseEdgeDisj L₁ := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
    have hL₁_u : edgeUnion L₁ = B.edgeSet \ {s(w, o₁)} := by
      rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
      ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
      constructor
      · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
      · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
    have hL₁_ec : ∀ u : W, endCount L₁ u = endCount L₀ u := fun u =>
      endCount_map_apply (homLe hle) (homLe_injective hle) L₀ u
    have hnot_wo1 : s(w, o₁) ∉ edgeUnion L₁ := by rw [hL₁_u]; simp
    have hZ_empty : Finset.univ.filter (fun u : W => B.Adj w u ∧ endCount L₁ u = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu_mem : u ∈ ({o₁, o₂} : Finset W) := hNw_eq ▸ (mem_neighborFinset B w u).mpr hu.1
      rw [hL₁_ec] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl
      · omega
      · have ho2_oddH : Odd (H.degree u) := by rwa [hduH u hwo2.ne.symm ho12.symm]
        have := hclean₀.2.1 u ho2_oddH; omega
    have hsurp : (Finset.univ.filter (fun u : W => B.Adj w u ∧ endCount L₁ u = 0)).card < endCount L₁ o₁ := by
      rw [hZ_empty, Finset.card_empty, hL₁_ec, hec₀_o1]; omega
    obtain ⟨L, hL_len, hL_disj, hL_u, hL_ecw, hL_eco1, hL_ecO⟩ :=
      absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj w o₁ hwo1 hnot_wo1 hsurp
    have hL₁_ecw : endCount L₁ w = 1 := by rw [hL₁_ec]; exact hclean₀.2.1 w hw_oddH
    have hL₁_eco1 : endCount L₁ o₁ = 2 := by rw [hL₁_ec]; exact hec₀_o1
    refine ⟨L, ⟨⟨hL_disj, ?_⟩, ?_, ?_⟩, by omega, by omega⟩
    · rw [hL_u, hL₁_u]; ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨he, _⟩); exact hwo1; exact he
      · intro he; by_cases h : e = s(w, o₁); exact Or.inl h; exact Or.inr ⟨he, h⟩
    · intro u hu_odd
      by_cases huo : u = o₁
      · subst u; omega
      · have huw : u ≠ w := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hw_ev)
        rw [hL_ecO u huw huo, hL₁_ec]; exact hclean₀.2.1 u (by rwa [hduH u huw huo])
    · intro u hu_ev
      by_cases huw : u = w
      · subst u; exact Or.inr (by omega)
      · have huo : u ≠ o₁ := fun h => (Nat.not_even_iff_odd.mpr ho1_odd) (h ▸ hu_ev)
        rw [hL_ecO u huw huo, hL₁_ec]; exact hclean₀.2.2 u (by rwa [hduH u huw huo])
  -- Dispatch on `N_E(o₁) = B.neighborFinset o₁ ∩ (V_E \ {w})`!
  set S5 := (C1OrderedEvenMatching.evenVerts B).erase w
  set No1 := (B.neighborFinset o₁) ∩ S5
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem hwE, hg6]
  have hNo1_ge1 : 1 ≤ No1.card := by
    have ho1_ge3 : 3 ≤ B.degree o₁ := by
      have h2 := min_deg_ge_two h2c o₁; rcases ho1_odd with ⟨k, hk⟩; omega
    have hsub : B.neighborFinset o₁ \ {w, o₂} ⊆ No1 := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huN, huNot⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huNot
      have huE : u ∈ C1OrderedEvenMatching.evenVerts B := by
        by_contra hnotE
        have hm : u ∈ ({o₁, o₂} : Finset W) := hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnotE⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ((mem_neighborFinset B u u).mp huN).ne rfl
        · exact huNot.2 rfl
      exact Finset.mem_inter.mpr ⟨huN, Finset.mem_erase.mpr ⟨huNot.1, huE⟩⟩
    have hle := Finset.card_le_card hsub
    have hdiff : B.degree o₁ - 2 ≤ (B.neighborFinset o₁ \ {w, o₂}).card := by
      have h1 := Finset.card_sdiff_add_card_inter (B.neighborFinset o₁) ({w, o₂} : Finset W)
      have h2 : (B.neighborFinset o₁ ∩ {w, o₂}).card ≤ ({w, o₂} : Finset W).card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [B.card_neighborFinset_eq_degree] at h1; rw [Finset.card_pair hwo2.ne] at h2; omega
    omega
  have hNo1_le5 : No1.card ≤ 5 := hS5_card ▸ Finset.card_le_card Finset.inter_subset_right
  have hadj_H_ne : ∀ a b : W, (a ≠ w ∨ b ≠ o₁) → (a ≠ o₁ ∨ b ≠ w) → (H.Adj a b ↔ B.Adj a b) := by
    intro a b h1 h2
    change (B.Adj a b ∧ s(a, b) ≠ s(w, o₁)) ↔ B.Adj a b
    refine ⟨fun h => h.1, fun h => ⟨h, fun heq => ?_⟩⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl

  have hd_cases : No1.card = 1 ∨ No1.card = 2 ∨ No1.card = 3 ∨ No1.card = 4 ∨ No1.card = 5 := by omega
  rcases hd_cases with hd1 | hd2 | hd3 | hd4 | hd5
  · exact hasCleanAtTwo_card8_g6_dve0_d1 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hw_ev hwo1 hwo2 hnwE hNw_eq H rfl hduH hVE_H hg6_H hlift_H hadj_H_ne hd1
  · exact hasCleanAtTwo_card8_g6_dve0_d2 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hw_ev hwo1 hwo2 hnwE hNw_eq H rfl hduH hVE_H hg6_H hlift_H hadj_H_ne hd2
  · exact hasCleanAtTwo_card8_g6_dve0_d3 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hw_ev hwo1 hwo2 hnwE hNw_eq H rfl hduH hVE_H hg6_H hlift_H hadj_H_ne hd3
  · exact hasCleanAtTwo_card8_g6_dve0_d4 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hw_ev hwo1 hwo2 hnwE hNw_eq H rfl hduH hVE_H hg6_H hlift_H hadj_H_ne hd4
  · exact hasCleanAtTwo_card8_g6_dve0_d5 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hw_ev hwo1 hwo2 hnwE hNw_eq H rfl hduH hVE_H hg6_H hlift_H hadj_H_ne hd5

private lemma hasCleanAtTwo_card8_g6_dve1 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (_h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (_ho12 : o₁ ≠ o₂) (_hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (_ho1_odd : Odd (B.degree o₁)) (_ho2_odd : Odd (B.degree o₂))
    (_ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (_ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (hc1 : ((B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)).card = 1) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  have hw_ev : Even (B.degree w) := (Finset.mem_filter.mp hwE).2
  set NE := (B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)
  have hNE_sub : NE ⊆ (C1OrderedEvenMatching.evenVerts B).erase w := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huN, huE⟩
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B w u).mp huN).ne.symm, huE⟩
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
  have hu_mem : u ∈ NE := hu_eq.symm ▸ Finset.mem_singleton_self u
  obtain ⟨L, hc, hl, hec⟩ := hasCleanAtTwo_of_dve1 B heven hg6 hwE (Finset.mem_inter.mp hu_mem).2
    ((mem_neighborFinset B w u).mp (Finset.mem_inter.mp hu_mem).1)
    (fun z hzE hwz => by
      have : z ∈ NE := Finset.mem_inter.mpr ⟨(mem_neighborFinset B w z).mpr hwz, hzE⟩
      rw [hu_eq, Finset.mem_singleton] at this; exact this)
  exact ⟨L, hc, by omega, hec⟩


private lemma hasCleanAtTwo_card8_g6_dve2 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (hc2 : ((B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)).card = 2) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  have hw_ev : Even (B.degree w) := (Finset.mem_filter.mp hwE).2
  set NE := (B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)
  have hNE_sub : NE ⊆ (C1OrderedEvenMatching.evenVerts B).erase w := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huN, huE⟩
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B w u).mp huN).ne.symm, huE⟩
  obtain ⟨u₁, u₂, hu12, hNE_eq⟩ := Finset.card_eq_two.mp hc2
  have hsub2 : ({u₁, u₂} : Finset W) ⊆ (C1OrderedEvenMatching.evenVerts B).erase w := hNE_eq ▸ hNE_sub
  have hrem3 : (((C1OrderedEvenMatching.evenVerts B).erase w) \ {u₁, u₂}).card = 3 := by
    rw [Finset.card_sdiff_of_subset hsub2, Finset.card_erase_of_mem hwE, hg6, Finset.card_pair hu12]
  obtain ⟨x, y, z, hxy, hxz, hyz, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
  have hVE6 : C1OrderedEvenMatching.evenVerts B = {w, u₁, u₂, x, y, z} := by
    rw [← Finset.insert_erase hwE, ← Finset.union_sdiff_of_subset hsub2, hrem_eq]
    ext u; simp [or_left_comm]
  have hw1 : B.Adj w u₁ := (mem_neighborFinset B w u₁).mp (Finset.mem_inter.mp (show u₁ ∈ NE by rw [hNE_eq]; simp)).1
  have hw2 : B.Adj w u₂ := (mem_neighborFinset B w u₂).mp (Finset.mem_inter.mp (show u₂ ∈ NE by rw [hNE_eq]; simp)).1
  have hxyz_S5 : x ∈ (C1OrderedEvenMatching.evenVerts B).erase w ∧
      y ∈ (C1OrderedEvenMatching.evenVerts B).erase w ∧
      z ∈ (C1OrderedEvenMatching.evenVerts B).erase w :=
    ⟨(Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1,
     (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1,
     (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1⟩
  have hnwx : ¬ B.Adj w x := fun h =>
    (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : x ∈ ({x, y, z} : Finset W)))).2
      (hNE_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w x).mpr h, (Finset.mem_erase.mp hxyz_S5.1).2⟩)
  have hnwy : ¬ B.Adj w y := fun h =>
    (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : y ∈ ({x, y, z} : Finset W)))).2
      (hNE_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w y).mpr h, (Finset.mem_erase.mp hxyz_S5.2.1).2⟩)
  have hnwz : ¬ B.Adj w z := fun h =>
    (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : z ∈ ({x, y, z} : Finset W)))).2
      (hNE_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w z).mpr h, (Finset.mem_erase.mp hxyz_S5.2.2).2⟩)
  have hne_all : ∀ a b : W, a ∈ ({u₁, u₂} : Finset W) → b ∈ ({x, y, z} : Finset W) → a ≠ b := fun a b ha hb h =>
    (Finset.mem_sdiff.mp (hrem_eq.symm ▸ hb)).2 (h ▸ ha)
  have hnd6 : ([w, u₁, u₂, x, y, z] : List W).Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    exact ⟨⟨hw1.ne, hw2.ne, (Finset.mem_erase.mp hxyz_S5.1).1.symm, (Finset.mem_erase.mp hxyz_S5.2.1).1.symm, (Finset.mem_erase.mp hxyz_S5.2.2).1.symm⟩,
      ⟨hu12, hne_all u₁ x (by simp) (by simp), hne_all u₁ y (by simp) (by simp), hne_all u₁ z (by simp) (by simp)⟩,
      ⟨hne_all u₂ x (by simp) (by simp), hne_all u₂ y (by simp) (by simp), hne_all u₂ z (by simp) (by simp)⟩,
      ⟨hxy, hxz⟩, hyz⟩
  -- Check if `u₂` satisfies `hgood` in `hasCleanAtTwo_of_dve2_step`!
  by_cases hg2 : ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬ B.Adj u₂ x ∧ ¬ B.Adj u₂ y ∧ ¬ B.Adj u₂ z) ∨
      ∃ o : W, o ≠ u₂ ∧ o ≠ x ∧ o ≠ y ∧ o ≠ z ∧ B.Adj u₂ o ∧ (B.Adj o x ∨ B.Adj o y ∨ B.Adj o z)
  · exact hasCleanAtTwo_of_dve2_step B hcard hnd6 hVE6 hw1 hw2 hnwx hnwy hnwz
      (by have := min_deg_ge_two h2c u₂; omega) hg2
  -- Otherwise try `u₁` (must satisfy `hgood` by 2-connectedness `h2c.2.2 w`!)
  · push Not at hg2
    rcases hg2 with ⟨⟨hxy_a, hyz_a, hxz_a, hnu2x, hnu2y, hnu2z⟩, hno_comm2⟩
    have hnd6' : ([w, u₂, u₁, x, y, z] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd6 ⊢; tauto
    have hVE6' : C1OrderedEvenMatching.evenVerts B = {w, u₂, u₁, x, y, z} := by
      rw [hVE6]; ext u; simp [or_left_comm]
    have hg1 : ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬ B.Adj u₁ x ∧ ¬ B.Adj u₁ y ∧ ¬ B.Adj u₁ z) ∨
        ∃ o : W, o ≠ u₁ ∧ o ≠ x ∧ o ≠ y ∧ o ≠ z ∧ B.Adj u₁ o ∧ (B.Adj o x ∨ B.Adj o y ∨ B.Adj o z) := by
      by_contra hbad; push Not at hbad
      rcases hbad with ⟨⟨_, _, _, hnu1x, hnu1y, hnu1z⟩, hno_comm1⟩
      -- Every vertex `v ∈ {u₁, u₂}` has NO edge to `{x, y, z}`, AND NO common neighbor with `{x, y, z}`!
      -- In `B - w`, `{u₁, u₂}` is connected to `x` (`h2c.2.2 w`). Take a shortest path from `{u₁, u₂}` to `{x, y, z}`!
      -- Actually, ANY neighbor of `{u₁, u₂}` outside `{w, u₁, u₂}` is in `{o₁, o₂}`, and if `o ∈ {o₁, o₂}` has an edge to `{u₁, u₂}`,
      -- it has NO edge to `{x, y, z}` (by `hno_comm1/2`)! And if `{o₁, o₂}` has NO edge to `{x, y, z}` at all, `{x, y, z}` is isolated from `{u₁, u₂, o₁, o₂}` in `B - w`!
      -- Wait: what if `u₁ - o₁ - o₂ - x`? Then `o₁` has NO edge to `{x, y, z}` and `o₂` has NO edge to `{u₁, u₂}` —
      -- check `B.degree u₁`! `u₁` has `N_B(u₁) ⊆ {w, u₂, o₁}` (at most 3, even => 2!), `u₂` has `N_B(u₂) ⊆ {w, u₁, o₁}`!
      -- WAIT: then `o₁` is ONLY adj to `{u₁, u₂, w, o₂}` and `o₂` is adj to `{x, y, z, w, o₁}` — wait, THAT IS 2-CONNECTED (`u₁ - o₁ - o₂ - x` and `u₁ - w - o₂ - x`)!!
      -- OH! Good catch! If `u₁` adj to `o₁` and `o₂` adj to `x` (and `o₁ - o₂`), then `B` IS 2-connected —
      -- wait: can `u₁, u₂` BOTH have NO common neighbor with `{x, y, z}` in `B`? Let's check:
      -- If `N(x, y, z) \ {x, y, z} = {o₂}` ONLY (since `w`, `u₁`, `u₂`, `o₁` have NO edges to `{x, y, z}`!),
      -- THEN **`o₂` IS A CUT-VERTEX OF `B` SEPARATING `{x, y, z}` FROM `{w, u₁, u₂, o₁}`!!**
      -- BECAUSE `w` HAS NO EDGES TO `{x, y, z}` (`hnwx, hnwy, hnwz`)!!
      -- YES!! `o₂` IS THE CUT-VERTEX!! (Not `w`!)
      have hx_ne_o1 : x ≠ o₁ := fun h => ho1_notE (h ▸ (Finset.mem_erase.mp hxyz_S5.1).2)
      have hx_ne_o2 : x ≠ o₂ := fun h => ho2_notE (h ▸ (Finset.mem_erase.mp hxyz_S5.1).2)
      -- By `h2c.2.2 o₂`, `x` reaches `w` in `B - o₂`, so `{x, y, z}` must have an edge to `o₁`!
      have hex_o1 : B.Adj o₁ x ∨ B.Adj o₁ y ∨ B.Adj o₁ z := by
        obtain ⟨p⟩ := h2c.2.2 o₂ ⟨x, hx_ne_o2⟩ ⟨w, fun h => ho2_notE (h ▸ hwE)⟩
        have hexit : ∀ {a b : {v : W // v ≠ o₂}} (q : (B.induce {v : W | v ≠ o₂}).Walk a b),
            a.val ∈ ({x, y, z} : Finset W) → b.val ∉ ({x, y, z} : Finset W) →
            ∃ u v : W, u ∈ ({x, y, z} : Finset W) ∧ v ∉ ({x, y, z} : Finset W) ∧ v ≠ o₂ ∧ B.Adj u v := by
          intro a b q; induction q with
          | nil => intro h1 h2; exact absurd h1 h2
          | @cons a1 b1 _ hadj _ ih =>
            intro ha hb; by_cases hb1 : b1.val ∈ ({x, y, z} : Finset W)
            · exact ih hb1 hb
            · exact ⟨a1.val, b1.val, ha, hb1, b1.property, hadj⟩
        have hw_not_xyz : w ∉ ({x, y, z} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(Finset.mem_erase.mp hxyz_S5.1).1.symm, (Finset.mem_erase.mp hxyz_S5.2.1).1.symm, (Finset.mem_erase.mp hxyz_S5.2.2).1.symm⟩
        obtain ⟨u, v, hu_xyz, hv_not_xyz, hv_neo2, huv⟩ := hexit p (by simp) hw_not_xyz
        have hv_o1 : v = o₁ := by
          by_contra hneo1
          have hvE : v ∈ C1OrderedEvenMatching.evenVerts B := by
            by_contra hnot
            have hm : v ∈ ({o₁, o₂} : Finset W) := hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl; exact hneo1 rfl; exact hv_neo2 rfl
          rw [hVE6] at hvE; simp only [Finset.mem_insert, Finset.mem_singleton] at hvE hu_xyz
          rcases hvE with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hu_xyz with rfl | rfl | rfl; exact hnwx huv.symm; exact hnwy huv.symm; exact hnwz huv.symm
          · rcases hu_xyz with rfl | rfl | rfl; exact hnu1x huv.symm; exact hnu1y huv.symm; exact hnu1z huv.symm
          · rcases hu_xyz with rfl | rfl | rfl; exact hnu2x huv.symm; exact hnu2y huv.symm; exact hnu2z huv.symm
          · exact hv_not_xyz (by simp)
          · exact hv_not_xyz (by simp)
          · exact hv_not_xyz (by simp)
        subst hv_o1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_xyz
        rcases hu_xyz with rfl | rfl | rfl
        · exact Or.inl huv.symm
        · exact Or.inr (Or.inl huv.symm)
        · exact Or.inr (Or.inr huv.symm)
      -- Symmetrically, by `h2c.2.2 o₁`, `{x, y, z}` has an edge to `o₂`!
      have hex_o2 : B.Adj o₂ x ∨ B.Adj o₂ y ∨ B.Adj o₂ z := by
        obtain ⟨p⟩ := h2c.2.2 o₁ ⟨x, hx_ne_o1⟩ ⟨w, fun h => ho1_notE (h ▸ hwE)⟩
        have hexit : ∀ {a b : {v : W // v ≠ o₁}} (q : (B.induce {v : W | v ≠ o₁}).Walk a b),
            a.val ∈ ({x, y, z} : Finset W) → b.val ∉ ({x, y, z} : Finset W) →
            ∃ u v : W, u ∈ ({x, y, z} : Finset W) ∧ v ∉ ({x, y, z} : Finset W) ∧ v ≠ o₁ ∧ B.Adj u v := by
          intro a b q; induction q with
          | nil => intro h1 h2; exact absurd h1 h2
          | @cons a1 b1 _ hadj _ ih =>
            intro ha hb; by_cases hb1 : b1.val ∈ ({x, y, z} : Finset W)
            · exact ih hb1 hb
            · exact ⟨a1.val, b1.val, ha, hb1, b1.property, hadj⟩
        have hw_not_xyz : w ∉ ({x, y, z} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(Finset.mem_erase.mp hxyz_S5.1).1.symm, (Finset.mem_erase.mp hxyz_S5.2.1).1.symm, (Finset.mem_erase.mp hxyz_S5.2.2).1.symm⟩
        obtain ⟨u, v, hu_xyz, hv_not_xyz, hv_neo1, huv⟩ := hexit p (by simp) hw_not_xyz
        have hv_o2 : v = o₂ := by
          by_contra hneo2
          have hvE : v ∈ C1OrderedEvenMatching.evenVerts B := by
            by_contra hnot
            have hm : v ∈ ({o₁, o₂} : Finset W) := hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl; exact hv_neo1 rfl; exact hneo2 rfl
          rw [hVE6] at hvE; simp only [Finset.mem_insert, Finset.mem_singleton] at hvE hu_xyz
          rcases hvE with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hu_xyz with rfl | rfl | rfl; exact hnwx huv.symm; exact hnwy huv.symm; exact hnwz huv.symm
          · rcases hu_xyz with rfl | rfl | rfl; exact hnu1x huv.symm; exact hnu1y huv.symm; exact hnu1z huv.symm
          · rcases hu_xyz with rfl | rfl | rfl; exact hnu2x huv.symm; exact hnu2y huv.symm; exact hnu2z huv.symm
          · exact hv_not_xyz (by simp)
          · exact hv_not_xyz (by simp)
          · exact hv_not_xyz (by simp)
        subst hv_o2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_xyz
        rcases hu_xyz with rfl | rfl | rfl
        · exact Or.inl huv.symm
        · exact Or.inr (Or.inl huv.symm)
        · exact Or.inr (Or.inr huv.symm)
      -- Therefore `u₁` and `u₂` have NO edges to `o₁` or `o₂` (by `hno_comm1/2`), nor to `{x, y, z}`,
      -- so `w` separates `{u₁, u₂}` from `x`, contradicting `h2c.2.2 w`!!
      obtain ⟨p⟩ := h2c.2.2 w ⟨u₁, hw1.ne.symm⟩ ⟨x, (Finset.mem_erase.mp hxyz_S5.1).1⟩
      have hexit : ∀ {a b : {v : W // v ≠ w}} (q : (B.induce {v : W | v ≠ w}).Walk a b),
          a.val ∈ ({u₁, u₂} : Finset W) → b.val ∉ ({u₁, u₂} : Finset W) →
          ∃ u v : W, u ∈ ({u₁, u₂} : Finset W) ∧ v ∉ ({u₁, u₂} : Finset W) ∧ v ≠ w ∧ B.Adj u v := by
        intro a b q; induction q with
        | nil => intro h1 h2; exact absurd h1 h2
        | @cons a1 b1 _ hadj _ ih =>
          intro ha hb; by_cases hb1 : b1.val ∈ ({u₁, u₂} : Finset W)
          · exact ih hb1 hb
          · exact ⟨a1.val, b1.val, ha, hb1, b1.property, hadj⟩
      obtain ⟨u, v, hu12_m, hv_not12, hv_new, huv⟩ := hexit p (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hne_all u₁ x (by simp) (by simp)).symm, (hne_all u₂ x (by simp) (by simp)).symm⟩)
      have hvo12 : v = o₁ ∨ v = o₂ ∨ v = x ∨ v = y ∨ v = z := by
        by_cases hvE : v ∈ C1OrderedEvenMatching.evenVerts B
        · rw [hVE6] at hvE; simp only [Finset.mem_insert, Finset.mem_singleton] at hvE
          rcases hvE with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hv_new
          · exact absurd (by simp) hv_not12
          · exact absurd (by simp) hv_not12
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · have hm : v ∈ ({o₁, o₂} : Finset W) := hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvE⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu12_m
      have hu1_o1 : o₁ ≠ u₁ := fun h => ho1_notE (h ▸ (Finset.mem_erase.mp (hsub2 (by simp))).2)
      have hu1_o2 : o₂ ≠ u₁ := fun h => ho2_notE (h ▸ (Finset.mem_erase.mp (hsub2 (by simp))).2)
      have hu2_o1 : o₁ ≠ u₂ := fun h => ho1_notE (h ▸ (Finset.mem_erase.mp (hsub2 (by simp))).2)
      have hu2_o2 : o₂ ≠ u₂ := fun h => ho2_notE (h ▸ (Finset.mem_erase.mp (hsub2 (by simp))).2)
      have hy_o1 : o₁ ≠ y := fun h => ho1_notE (h ▸ (Finset.mem_erase.mp hxyz_S5.2.1).2)
      have hz_o1 : o₁ ≠ z := fun h => ho1_notE (h ▸ (Finset.mem_erase.mp hxyz_S5.2.2).2)
      have hy_o2 : o₂ ≠ y := fun h => ho2_notE (h ▸ (Finset.mem_erase.mp hxyz_S5.2.1).2)
      have hz_o2 : o₂ ≠ z := fun h => ho2_notE (h ▸ (Finset.mem_erase.mp hxyz_S5.2.2).2)
      rcases hu12_m with hu | hu <;> rcases hvo12 with hv | hv | hv | hv | hv
      · have hc := hno_comm1 o₁ hu1_o1 hx_ne_o1.symm hy_o1 hz_o1 (hu ▸ hv ▸ huv)
        rcases hex_o1 with h | h | h; exact hc.1 h; exact hc.2.1 h; exact hc.2.2 h
      · have hc := hno_comm1 o₂ hu1_o2 hx_ne_o2.symm hy_o2 hz_o2 (hu ▸ hv ▸ huv)
        rcases hex_o2 with h | h | h; exact hc.1 h; exact hc.2.1 h; exact hc.2.2 h
      · exact hnu1x (hu ▸ hv ▸ huv)
      · exact hnu1y (hu ▸ hv ▸ huv)
      · exact hnu1z (hu ▸ hv ▸ huv)
      · have hc := hno_comm2 o₁ hu2_o1 hx_ne_o1.symm hy_o1 hz_o1 (hu ▸ hv ▸ huv)
        rcases hex_o1 with h | h | h; exact hc.1 h; exact hc.2.1 h; exact hc.2.2 h
      · have hc := hno_comm2 o₂ hu2_o2 hx_ne_o2.symm hy_o2 hz_o2 (hu ▸ hv ▸ huv)
        rcases hex_o2 with h | h | h; exact hc.1 h; exact hc.2.1 h; exact hc.2.2 h
      · exact hnu2x (hu ▸ hv ▸ huv)
      · exact hnu2y (hu ▸ hv ▸ huv)
      · exact hnu2z (hu ▸ hv ▸ huv)
    exact hasCleanAtTwo_of_dve2_step B hcard hnd6' hVE6' hw2 hw1 hnwx hnwy hnwz
      (by have := min_deg_ge_two h2c u₁; omega) hg1


private lemma hasCleanAtTwo_card8_g6_dve3 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (hc3 : ((B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)).card = 3) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  have hw_ev : Even (B.degree w) := (Finset.mem_filter.mp hwE).2
  set NE := (B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)
  have hNE_sub : NE ⊆ (C1OrderedEvenMatching.evenVerts B).erase w := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huN, huE⟩
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B w u).mp huN).ne.symm, huE⟩
  obtain ⟨a, b, c, hab, hac, hbc, hNE_eq⟩ := Finset.card_eq_three.mp hc3
  have hsub3 : ({a, b, c} : Finset W) ⊆ (C1OrderedEvenMatching.evenVerts B).erase w := hNE_eq ▸ hNE_sub
  have hrem2 : (((C1OrderedEvenMatching.evenVerts B).erase w) \ {a, b, c}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub3, Finset.card_erase_of_mem hwE, hg6,
      Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  obtain ⟨d, f, hdf, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hVE_eq : C1OrderedEvenMatching.evenVerts B = {w, a, b, c, d, f} := by
    rw [← Finset.insert_erase hwE, ← Finset.union_sdiff_of_subset hsub3, hrem_eq]
    ext u; simp [or_left_comm]
  have hw_abc : B.Adj w a ∧ B.Adj w b ∧ B.Adj w c :=
    ⟨(mem_neighborFinset B w a).mp (Finset.mem_inter.mp (show a ∈ NE by rw [hNE_eq]; simp)).1,
     (mem_neighborFinset B w b).mp (Finset.mem_inter.mp (show b ∈ NE by rw [hNE_eq]; simp)).1,
     (mem_neighborFinset B w c).mp (Finset.mem_inter.mp (show c ∈ NE by rw [hNE_eq]; simp)).1⟩
  have hdf_S5 : d ∈ (C1OrderedEvenMatching.evenVerts B).erase w ∧ f ∈ (C1OrderedEvenMatching.evenVerts B).erase w :=
    ⟨(Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1, (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1⟩
  have hno_df : ¬ B.Adj w d ∧ ¬ B.Adj w f := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : d ∈ ({d, f} : Finset W)))).2
        (hNE_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w d).mpr h, (Finset.mem_erase.mp hdf_S5.1).2⟩)
    · exact (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : f ∈ ({d, f} : Finset W)))).2
        (hNE_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w f).mpr h, (Finset.mem_erase.mp hdf_S5.2).2⟩)
  have hne_df : ∀ u ∈ ({a, b, c} : Finset W), u ≠ d ∧ u ≠ f := fun u hu =>
    ⟨fun h => (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : d ∈ ({d, f} : Finset W)))).2 (h ▸ hu),
     fun h => (Finset.mem_sdiff.mp (hrem_eq.symm ▸ (by simp : f ∈ ({d, f} : Finset W)))).2 (h ▸ hu)⟩
  -- Try `star3` at `w` with `f` or `d`:
  by_cases hs1 : ∃ b_exc ∈ ({a, b, c} : Finset W), ∀ x ∈ ({a, b, c} : Finset W), x ≠ b_exc →
      ∃ z ∈ (({a, b, c} : Finset W).erase x ∪ {d}), ¬ B.Adj x z
  · obtain ⟨b_exc, hbexc, hgood⟩ := hs1
    obtain ⟨L, hc, hl, hec⟩ := clean_even_g_six_of_star3_nonadj_exc1_at_a B heven
      (Finset.mem_erase.mp hdf_S5.2).1.symm (Finset.mem_erase.mp hdf_S5.1).1.symm
      hab hac (hne_df a (by simp)).2 (hne_df a (by simp)).1
      hbc (hne_df b (by simp)).2 (hne_df b (by simp)).1
      (hne_df c (by simp)).2 (hne_df c (by simp)).1 hdf.symm
      (by rw [hVE_eq]; ext u; simp [or_comm])
      hw_abc.1 hw_abc.2.1 hw_abc.2.2 hno_df.1
      (by have := min_deg_ge_two h2c f; omega) hbexc hgood
    exact ⟨L, hc, by omega, hec⟩
  by_cases hs2 : ∃ b_exc ∈ ({a, b, c} : Finset W), ∀ x ∈ ({a, b, c} : Finset W), x ≠ b_exc →
      ∃ z ∈ (({a, b, c} : Finset W).erase x ∪ {f}), ¬ B.Adj x z
  · obtain ⟨b_exc, hbexc, hgood⟩ := hs2
    obtain ⟨L, hc, hl, hec⟩ := clean_even_g_six_of_star3_nonadj_exc1_at_a B heven
      (Finset.mem_erase.mp hdf_S5.1).1.symm (Finset.mem_erase.mp hdf_S5.2).1.symm
      hab hac (hne_df a (by simp)).1 (hne_df a (by simp)).2
      hbc (hne_df b (by simp)).1 (hne_df b (by simp)).2
      (hne_df c (by simp)).1 (hne_df c (by simp)).2 hdf hVE_eq
      hw_abc.1 hw_abc.2.1 hw_abc.2.2 hno_df.2
      (by have := min_deg_ge_two h2c d; omega) hbexc hgood
    exact ⟨L, hc, by omega, hec⟩
  -- Bucket 3! Since `dve(w) = 3` and `deg(w)` is even, `w` is adjacent to EXACTLY ONE of `{o₁, o₂}`!
  have hw_odd1 : (B.Adj w o₁ ∧ ¬ B.Adj w o₂) ∨ (B.Adj w o₂ ∧ ¬ B.Adj w o₁) := by
    have hpart : B.degree w = NE.card + ((B.neighborFinset w) ∩ {o₁, o₂}).card := by
      rw [← B.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [NE, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hu
          by_cases huE : u ∈ C1OrderedEvenMatching.evenVerts B
          · exact Or.inl ⟨hu, huE⟩
          · exact Or.inr ⟨hu, hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huE⟩⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_sdiff.mp (hVO_eq.symm ▸ (Finset.mem_inter.mp h2).2)).2 (Finset.mem_inter.mp h1).2
    have hcard_o : ((B.neighborFinset w) ∩ {o₁, o₂}).card = 1 := by
      have hle2 : ((B.neighborFinset w) ∩ {o₁, o₂}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair ho12])
      rcases hw_ev with ⟨m, hm⟩; omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_o
    have hp_in : p ∈ ({o₁, o₂} : Finset W) := (Finset.mem_inter.mp (hp_eq.symm ▸ Finset.mem_singleton_self p)).2
    have hwp : B.Adj w p := (mem_neighborFinset B w p).mp (Finset.mem_inter.mp (hp_eq.symm ▸ Finset.mem_singleton_self p)).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
    rcases hp_in with rfl | rfl
    · exact Or.inl ⟨hwp, fun h => ho12.symm (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w o₂).mpr h, by simp⟩))⟩
    · exact Or.inr ⟨hwp, fun h => ho12 (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w o₁).mpr h, by simp⟩))⟩
  obtain ⟨p6, p7, hp67, h67eq, hwp6, hnwp7⟩ :
      ∃ p6 p7 : W, p6 ≠ p7 ∧ ({p6, p7} : Finset W) = {o₁, o₂} ∧ B.Adj w p6 ∧ ¬ B.Adj w p7 := by
    rcases hw_odd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨o₁, o₂, ho12, rfl, h1, h2⟩
    · exact ⟨o₂, o₁, ho12.symm, by ext u; simp [or_comm], h1, h2⟩
  have hst1 := not_star3_k3_structure hab hac hbc hs1
  have hst2 := not_star3_k3_structure hab hac hbc hs2
  obtain ⟨p0, p1, p2, hp01, hp02, hp12, hpeq, hp0d, hp1d, hp0f, hpf12⟩ :=
    order_three_two_le1_nonnbr hab hac hbc hst1.2.2.2 hst2.2.2.2
  have hp_in : p0 ∈ ({a, b, c} : Finset W) ∧ p1 ∈ ({a, b, c} : Finset W) ∧ p2 ∈ ({a, b, c} : Finset W) := by
    rw [← hpeq]; simp
  have hnd5 : ([p0, p1, p2, d, f] : List W).Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    exact ⟨⟨hp01, hp02, (hne_df p0 hp_in.1).1, (hne_df p0 hp_in.1).2⟩,
      ⟨hp12, (hne_df p1 hp_in.2.1).1, (hne_df p1 hp_in.2.1).2⟩,
      ⟨(hne_df p2 hp_in.2.2).1, (hne_df p2 hp_in.2.2).2⟩, hdf⟩
  have h5eq : ({p0, p1, p2, d, f} : Finset W) = (C1OrderedEvenMatching.evenVerts B).erase w := by
    have hL : ({p0, p1, p2, d, f} : Finset W) = {p0, p1, p2} ∪ {d, f} := by simp only [Finset.insert_union, Finset.singleton_union]
    rw [← Finset.union_sdiff_of_subset hsub3, hrem_eq, hL, hpeq]
  obtain ⟨e, he0, he1, he2, he3, he4, he5, he6, he7, hevB, ho6B, ho7B⟩ := mkFin8Equiv_card8_g6 hcard hg6 hwE hVO_eq ho1_odd ho2_odd p0 p1 p2 d f p6 p7 hnd5 h5eq h67eq hp67
  have hallK3 : ∀ u ∈ ({a, b, c} : Finset W), ∀ v ∈ ({a, b, c} : Finset W), u ≠ v → B.Adj u v := by
    intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hst1.1
    · exact hst1.2.1
    · exact hst1.1.symm
    · exact absurd rfl huv
    · exact hst1.2.2.1
    · exact hst1.2.1.symm
    · exact hst1.2.2.1.symm
    · exact absurd rfl huv
  have hall_w : ∀ u ∈ ({a, b, c} : Finset W), B.Adj u w := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl; exact hw_abc.1.symm; exact hw_abc.2.1.symm; exact hw_abc.2.2.symm
  let non3 : Bool := decide (¬ B.Adj p2 d)
  let non4 : Fin 3 := if B.Adj p1 f then (if B.Adj p2 f then 0 else 1) else 2
  have hres := clean4_of_bucket3 h2c e hevB ho6B ho7B non3 non4
    ⟨by rw [he0, he5]; exact hall_w p0 hp_in.1, by rw [he1, he5]; exact hall_w p1 hp_in.2.1,
     by rw [he2, he5]; exact hall_w p2 hp_in.2.2⟩
    (by rw [he3, he5]; exact fun h => hno_df.1 h.symm)
    (by rw [he4, he5]; exact fun h => hno_df.2 h.symm)
    (by rw [he5, he6]; exact hwp6) (by rw [he5, he7]; exact hnwp7)
    ⟨by rw [he0, he1]; exact hallK3 p0 hp_in.1 p1 hp_in.2.1 hp01,
     by rw [he0, he2]; exact hallK3 p0 hp_in.1 p2 hp_in.2.2 hp02,
     by rw [he1, he2]; exact hallK3 p1 hp_in.2.1 p2 hp_in.2.2 hp12⟩
    ⟨by rw [he0, he3]; exact hp0d, by rw [he1, he3]; exact hp1d⟩
    (by rw [he2, he3]; simp [non3])
    (by rw [he0, he4]; exact hp0f)
    (by rw [he1, he4]; by_cases h1 : B.Adj p1 f <;> by_cases h2 : B.Adj p2 f <;> simp [non4, h1, h2])
    (by rw [he2, he4]; by_cases h1 : B.Adj p1 f <;> by_cases h2 : B.Adj p2 f <;> simp [non4, h1, h2]; rcases hpf12 with h | h; exact absurd h h1; exact absurd h h2)
  rw [he5] at hres; exact hres


private lemma hasCleanAtTwo_card8_g6_dve4 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (_ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (_ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (hc4 : ((B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)).card = 4) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  have hw_ev : Even (B.degree w) := (Finset.mem_filter.mp hwE).2
  set NE := (B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)
  have hNE_sub : NE ⊆ (C1OrderedEvenMatching.evenVerts B).erase w := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huN, huE⟩
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B w u).mp huN).ne.symm, huE⟩
  have hrem1 : (((C1OrderedEvenMatching.evenVerts B).erase w) \ NE).card = 1 := by
    rw [Finset.card_sdiff_of_subset hNE_sub, Finset.card_erase_of_mem hwE, hg6, hc4]
  obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hrem1
  have hfS5 : f ∈ (C1OrderedEvenMatching.evenVerts B).erase w :=
    (Finset.mem_sdiff.mp (hf_eq.symm ▸ Finset.mem_singleton_self f)).1
  have hno_f : ¬ B.Adj w f := fun h =>
    (Finset.mem_sdiff.mp (hf_eq.symm ▸ Finset.mem_singleton_self f)).2
      (Finset.mem_inter.mpr ⟨(mem_neighborFinset B w f).mpr h, (Finset.mem_erase.mp hfS5).2⟩)
  obtain ⟨l, hl_nd, hl_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = NE :=
    ⟨NE.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
  have hl_len : l.length = 4 := by rw [← List.toFinset_card_of_nodup hl_nd, hl_eq, hc4]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hl_len
  have hNE4 : ({a, b, c, d} : Finset W) = NE := by rw [← hl_eq]; ext u; simp
  have hS5_eq : (C1OrderedEvenMatching.evenVerts B).erase w = {a, b, c, d, f} := by
    rw [← Finset.union_sdiff_of_subset hNE_sub, hf_eq, ← hNE4]
    simp only [Finset.insert_union, Finset.singleton_union]
  have hne_f : ∀ u ∈ ({a, b, c, d} : Finset W), u ≠ f := fun u hu h =>
    (Finset.mem_sdiff.mp (hf_eq.symm ▸ Finset.mem_singleton_self f)).2 (h ▸ hNE4 ▸ hu)
  have hN4 : ∀ u ∈ ({a, b, c, d} : Finset W), B.Adj w u := fun u hu =>
    (mem_neighborFinset B w u).mp (Finset.mem_inter.mp (hNE4 ▸ hu)).1
  by_cases hs : ∃ x y z : W, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset W) ⊆ {a, b, c, d} ∧
      ∃ b_exc ∈ ({x, y, z} : Finset W), ∀ u ∈ ({x, y, z} : Finset W), u ≠ b_exc →
        ∃ v ∈ (({x, y, z} : Finset W).erase u ∪ {f}), ¬ B.Adj u v
  · obtain ⟨x, y, z, hxy, hxz, hyz, hsub3, b_exc, hbexc, hgood⟩ := hs
    have hrem1' : (({a, b, c, d} : Finset W) \ {x, y, z}).card = 1 := by
      have h4c : ({a, b, c, d} : Finset W).card = 4 := by rw [hNE4, hc4]
      rw [Finset.card_sdiff_of_subset hsub3, h4c,
        Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    obtain ⟨e_v, he_eq⟩ := Finset.card_eq_one.mp hrem1'
    have he4 : e_v ∈ ({a, b, c, d} : Finset W) := (Finset.mem_sdiff.mp (he_eq.symm ▸ Finset.mem_singleton_self e_v)).1
    have he_not3 : e_v ∉ ({x, y, z} : Finset W) := (Finset.mem_sdiff.mp (he_eq.symm ▸ Finset.mem_singleton_self e_v)).2
    have h4eq : ({a, b, c, d} : Finset W) = {x, y, z, e_v} := by
      rw [← Finset.union_sdiff_of_subset hsub3, he_eq]; ext u; simp
    have hVE_eq : C1OrderedEvenMatching.evenVerts B = {w, x, y, z, e_v, f} := by
      have h5 : ({a, b, c, d, f} : Finset W) = {x, y, z, e_v, f} := by
        have hL : ({a, b, c, d, f} : Finset W) = {a, b, c, d} ∪ {f} := by simp only [Finset.insert_union, Finset.singleton_union]
        have hR : ({x, y, z, e_v, f} : Finset W) = {x, y, z, e_v} ∪ {f} := by simp only [Finset.insert_union, Finset.singleton_union]
        rw [hL, hR, h4eq]
      rw [← Finset.insert_erase hwE, hS5_eq, h5]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_not3
    obtain ⟨L, hc, hl, hec⟩ := clean_even_g_six_of_star3_nonadj_exc1_at_a B heven
      (hN4 e_v he4).ne (Finset.mem_erase.mp hfS5).1.symm
      hxy hxz (Ne.symm he_not3.1) (hne_f x (hsub3 (by simp)))
      hyz (Ne.symm he_not3.2.1) (hne_f y (hsub3 (by simp)))
      (Ne.symm he_not3.2.2) (hne_f z (hsub3 (by simp))) (hne_f e_v he4) hVE_eq
      (hN4 x (hsub3 (by simp))) (hN4 y (hsub3 (by simp))) (hN4 z (hsub3 (by simp)))
      hno_f (by have := min_deg_ge_two h2c e_v; omega) hbexc hgood
    exact ⟨L, hc, by omega, hec⟩
  · obtain ⟨hK4, p0, p1, p2, p3, hp_nd, hp_eq, hfp0, hfp1, hfp2⟩ :=
      not_star3_k4_structure hl_nd (fun x y z hxy hxz hyz hsub h => hs ⟨x, y, z, hxy, hxz, hyz, hsub, h⟩)
    have hp_in : ∀ u ∈ [p0, p1, p2, p3], u ∈ ({a, b, c, d} : Finset W) := fun u hu => by rw [← hp_eq]; simpa using hu
    have hnd5 : ([p0, p1, p2, p3, f] : List W).Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true] at hp_nd ⊢
      exact ⟨⟨hp_nd.1.1, hp_nd.1.2.1, hp_nd.1.2.2, hne_f p0 (hp_in p0 (by simp))⟩,
        ⟨hp_nd.2.1.1, hp_nd.2.1.2, hne_f p1 (hp_in p1 (by simp))⟩,
        ⟨hp_nd.2.2, hne_f p2 (hp_in p2 (by simp))⟩,
        hne_f p3 (hp_in p3 (by simp))⟩
    have h5eq : ({p0, p1, p2, p3, f} : Finset W) = (C1OrderedEvenMatching.evenVerts B).erase w := by
      have hL : ({p0, p1, p2, p3, f} : Finset W) = {p0, p1, p2, p3} ∪ {f} := by simp only [Finset.insert_union, Finset.singleton_union]
      have hR : ({a, b, c, d, f} : Finset W) = {a, b, c, d} ∪ {f} := by simp only [Finset.insert_union, Finset.singleton_union]
      rw [hS5_eq, hL, hR, hp_eq]
    obtain ⟨e, he0, he1, he2, he3, he4, he5, he6, he7, hevB, ho6B, ho7B⟩ := mkFin8Equiv_card8_g6 hcard hg6 hwE hVO_eq ho1_odd ho2_odd p0 p1 p2 p3 f o₁ o₂ hnd5 h5eq rfl ho12
    -- Since `dve(w) = 4` and `Even (B.degree w)`, `w` is adjacent to EITHER BOTH `o₁, o₂` OR NEITHER!
    have hw_o : (B.Adj w o₁ ∧ B.Adj w o₂) ∨ (¬ B.Adj w o₁ ∧ ¬ B.Adj w o₂) := by
      have hpart : B.degree w = NE.card + ((B.neighborFinset w) ∩ {o₁, o₂}).card := by
        rw [← B.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
        · congr 1; ext u; simp only [NE, Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hu
            by_cases huE : u ∈ C1OrderedEvenMatching.evenVerts B
            · exact Or.inl ⟨hu, huE⟩
            · exact Or.inr ⟨hu, hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huE⟩⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · rw [Finset.disjoint_left]; intro u h1 h2
          exact (Finset.mem_sdiff.mp (hVO_eq.symm ▸ (Finset.mem_inter.mp h2).2)).2 (Finset.mem_inter.mp h1).2
      have hle2 : ((B.neighborFinset w) ∩ {o₁, o₂}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair ho12])
      have h02 : ((B.neighborFinset w) ∩ {o₁, o₂}).card = 0 ∨ ((B.neighborFinset w) ∩ {o₁, o₂}).card = 2 := by
        rcases hw_ev with ⟨m, hm⟩; omega
      rcases h02 with h0 | h2
      · right
        have hempty := Finset.card_eq_zero.mp h0
        exact ⟨fun h => Finset.notMem_empty o₁ (hempty ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w o₁).mpr h, by simp⟩),
               fun h => Finset.notMem_empty o₂ (hempty ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w o₂).mpr h, by simp⟩)⟩
      · left
        have heq2 : (B.neighborFinset w) ∩ {o₁, o₂} = {o₁, o₂} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair ho12, h2])
        exact ⟨(mem_neighborFinset B w o₁).mp (Finset.mem_inter.mp (show o₁ ∈ B.neighborFinset w ∩ {o₁, o₂} by rw [heq2]; simp)).1,
               (mem_neighborFinset B w o₂).mp (Finset.mem_inter.mp (show o₂ ∈ B.neighborFinset w ∩ {o₁, o₂} by rw [heq2]; simp)).1⟩
    have hp_K4 : ∀ i j : Fin 8, i.val < j.val → j.val < 4 → B.Adj (e i) (e j) := by
      intro i j hlt hj4
      have hu4 : e i ∈ ({a, b, c, d} : Finset W) := by
        fin_cases i <;> dsimp only at * <;> first | omega | (erw [he0]; exact hp_in _ (by simp)) | (erw [he1]; exact hp_in _ (by simp)) | (erw [he2]; exact hp_in _ (by simp))
      have hv4 : e j ∈ ({a, b, c, d} : Finset W) := by
        fin_cases j <;> dsimp only at * <;> first | omega | (erw [he1]; exact hp_in _ (by simp)) | (erw [he2]; exact hp_in _ (by simp)) | (erw [he3]; exact hp_in _ (by simp))
      have hne : e i ≠ e j := fun h => by have := e.injective h; subst this; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 hv4
      rcases hu4 with h1 | h1 | h1 | h1 <;> rcases hv4 with h2 | h2 | h2 | h2 <;> rw [h1, h2] at hne ⊢
      · exact absurd rfl hne
      · exact hK4.1
      · exact hK4.2.1
      · exact hK4.2.2.1
      · exact hK4.1.symm
      · exact absurd rfl hne
      · exact hK4.2.2.2.1
      · exact hK4.2.2.2.2.1
      · exact hK4.2.1.symm
      · exact hK4.2.2.2.1.symm
      · exact absurd rfl hne
      · exact hK4.2.2.2.2.2
      · exact hK4.2.2.1.symm
      · exact hK4.2.2.2.2.1.symm
      · exact hK4.2.2.2.2.2.symm
      · exact absurd rfl hne
    let non4 : Bool := decide (¬ B.Adj p3 f)
    have h5_03 : ∀ i : Fin 8, i.val < 4 → B.Adj (e i) (e 5) := fun i hi => by
      rw [he5]
      fin_cases i <;> dsimp only at * <;> first | omega | (erw [he0]; exact (hN4 _ (hp_in _ (by simp))).symm) | (erw [he1]; exact (hN4 _ (hp_in _ (by simp))).symm) | (erw [he2]; exact (hN4 _ (hp_in _ (by simp))).symm) | (erw [he3]; exact (hN4 _ (hp_in _ (by simp))).symm)
    have h4_02 : ∀ i : Fin 8, i.val < 3 → B.Adj (e i) (e 4) := fun i hi => by
      rw [he4]
      fin_cases i <;> dsimp only at * <;> first | omega | (erw [he0]; exact hfp0.symm) | (erw [he1]; exact hfp1.symm) | (erw [he2]; exact hfp2.symm)
    rcases hw_o with ⟨hwo1, hwo2⟩ | ⟨hnwo1, hnwo2⟩
    · have hres := clean4_of_bucket2a h2c e hevB ho6B ho7B non4 h5_03
        (by rw [he4, he5]; exact fun h => hno_f h.symm)
        (by rw [he5, he6]; exact hwo1) (by rw [he5, he7]; exact hwo2)
        hp_K4 h4_02 (by rw [he3, he4]; simp [non4])
      rw [he5] at hres; exact hres
    · have hres := clean4_of_bucket2b h2c e hevB ho6B ho7B non4 h5_03
        (by rw [he4, he5]; exact fun h => hno_f h.symm)
        (by rw [he5, he6]; exact hnwo1) (by rw [he5, he7]; exact hnwo2)
        hp_K4 h4_02 (by rw [he3, he4]; simp [non4])
      rw [he5] at hres; exact hres


private lemma hasCleanAtTwo_card8_g6_dve5 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w o₁ o₂ : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B)
    (ho12 : o₁ ≠ o₂) (hVO_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {o₁, o₂})
    (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B)
    (ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B)
    (hc5 : ((B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)).card = 5) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  have hw_ev : Even (B.degree w) := (Finset.mem_filter.mp hwE).2
  set NE := (B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)
  have hNE_sub : NE ⊆ (C1OrderedEvenMatching.evenVerts B).erase w := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huN, huE⟩
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B w u).mp huN).ne.symm, huE⟩
  set S5 := (C1OrderedEvenMatching.evenVerts B).erase w
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem hwE, hg6]
  have hNE_eq : NE = S5 := Finset.eq_of_subset_of_card_le hNE_sub (by rw [hS5_card, hc5])
  have hw_all : ∀ x ∈ S5, B.Adj w x := fun x hx =>
    (mem_neighborFinset B w x).mp (Finset.mem_inter.mp (hNE_eq.symm ▸ hx)).1
  by_cases hf : ∃ b₀ ∈ S5, ∀ d₁ ∈ S5.erase b₀, ∀ d₂ ∈ S5.erase b₀, d₁ ≠ d₂ →
      (∃ z ∈ (S5.erase d₁).erase d₂, ¬ B.Adj d₁ z) ∨ (∃ z ∈ (S5.erase d₁).erase d₂, ¬ B.Adj d₂ z)
  · obtain ⟨b₀, hb₀, hgood⟩ := hf
    obtain ⟨L, hc, hl, hec⟩ := clean_even_g_six_of_forced_oddStar_at_a B hS5_card hw_all
      (Finset.insert_erase hwE).symm hb₀ hgood
    exact ⟨L, hc, by omega, hec⟩
  · have hle1 := not_forced_oddStar_le1_nonnbr hS5_card (fun b₀ hb₀ h => hf ⟨b₀, hb₀, h⟩)
    obtain ⟨v0, v1, v2, v3, v4, miss, hnd5, h5eq, hcore5⟩ := order_five_matching_compl hS5_card hle1
    -- Since `dve(w) = 5` and `Even (B.degree w)`, `w` is adjacent to EXACTLY ONE of `{o₁, o₂}`!
    have hw_odd1 : (B.Adj w o₁ ∧ ¬ B.Adj w o₂) ∨ (B.Adj w o₂ ∧ ¬ B.Adj w o₁) := by
      have hpart : B.degree w = NE.card + ((B.neighborFinset w) ∩ {o₁, o₂}).card := by
        rw [← B.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
        · congr 1; ext u; simp only [NE, Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hu
            by_cases huE : u ∈ C1OrderedEvenMatching.evenVerts B
            · exact Or.inl ⟨hu, huE⟩
            · exact Or.inr ⟨hu, hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huE⟩⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · rw [Finset.disjoint_left]; intro u h1 h2
          exact (Finset.mem_sdiff.mp (hVO_eq.symm ▸ (Finset.mem_inter.mp h2).2)).2 (Finset.mem_inter.mp h1).2
      have hle2 : ((B.neighborFinset w) ∩ {o₁, o₂}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair ho12])
      have h1 : ((B.neighborFinset w) ∩ {o₁, o₂}).card = 1 := by rcases hw_ev with ⟨m, hm⟩; omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_in : p ∈ ({o₁, o₂} : Finset W) := (Finset.mem_inter.mp (hp_eq.symm ▸ Finset.mem_singleton_self p)).2
      have hwp : B.Adj w p := (mem_neighborFinset B w p).mp (Finset.mem_inter.mp (hp_eq.symm ▸ Finset.mem_singleton_self p)).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · exact Or.inl ⟨hwp, fun h => ho12.symm (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w o₂).mpr h, by simp⟩))⟩
      · exact Or.inr ⟨hwp, fun h => ho12 (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset B w o₁).mpr h, by simp⟩))⟩
    obtain ⟨p6, p7, hp67, h67eq, hnwp6, hwp7⟩ :
        ∃ p6 p7 : W, p6 ≠ p7 ∧ ({p6, p7} : Finset W) = {o₁, o₂} ∧ ¬ B.Adj w p6 ∧ B.Adj w p7 := by
      rcases hw_odd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨o₂, o₁, ho12.symm, by ext u; simp [or_comm], h2, h1⟩
      · exact ⟨o₁, o₂, ho12, rfl, h2, h1⟩
    obtain ⟨e, he0, he1, he2, he3, he4, he5, he6, he7, hevB, ho6B, ho7B⟩ := mkFin8Equiv_card8_g6 hcard hg6 hwE hVO_eq ho1_odd ho2_odd v0 v1 v2 v3 v4 p6 p7 hnd5 h5eq h67eq hp67
    have hres := clean4_of_bucket1 h2c e hevB ho6B ho7B miss
      (fun i hi => by rw [he5]; exact (hw_all (e i) (by rw [← h5eq]; fin_cases i <;> dsimp only at * <;> first | omega | simp [fin8_mk2, fin8_mk3, fin8_mk4, he0, he1, he2, he3, he4])).symm)
      (by rw [he5, he6]; exact hnwp6) (by rw [he5, he7]; exact hwp7)
      (fun i j hlt hj5 => by
        have hi5 : i.val < 5 := by omega
        have heq_f : ∀ t : Fin 8, t.val < 5 → e t = ![v0, v1, v2, v3, v4, v0, v0, v0] t := by
          intro t ht; fin_cases t <;> dsimp only at * <;> first | omega | simp [fin8_mk2, fin8_mk3, fin8_mk4, he0, he1, he2, he3, he4]
        rw [heq_f i hi5, heq_f j hj5]; exact hcore5 i j hlt hj5)
    rw [he5] at hres; exact hres



/-- **Complete `|V(B)| = 8, |V_E(B)| = 6` `HasCleanAtTwo` Theorem (`hasCleanAtTwo_card8_g6`):**
For EVERY 2-connected 8-vertex graph `B` with `|V_E(B)| = 6` (ALL `Δ`!) and EVERY `w ∈ V_E(B)`,
`B` admits a clean decomposition `L` with `L.length ≤ 4` and **`endCount L w = 2`**! -/
theorem hasCleanAtTwo_card8_g6 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {w : W} (hwE : w ∈ C1OrderedEvenMatching.evenVerts B) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L w = 2 := by
  classical
  obtain ⟨o₁, o₂, ho12, hVO_eq, ho1_odd, ho2_odd⟩ := exists_two_odd_of_card8_g6 hcard hg6
  have ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B :=
    (Finset.mem_sdiff.mp (show o₁ ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B by rw [hVO_eq]; simp)).2
  have ho2_notE : o₂ ∉ C1OrderedEvenMatching.evenVerts B :=
    (Finset.mem_sdiff.mp (show o₂ ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B by rw [hVO_eq]; simp)).2
  set NE := (B.neighborFinset w) ∩ (C1OrderedEvenMatching.evenVerts B)
  have hNE_sub : NE ⊆ (C1OrderedEvenMatching.evenVerts B).erase w := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huN, huE⟩
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B w u).mp huN).ne.symm, huE⟩
  have hNE_le5 : NE.card ≤ 5 := by
    have h1 := Finset.card_le_card hNE_sub
    rw [Finset.card_erase_of_mem hwE, hg6] at h1; exact h1
  have hcases : NE.card = 0 ∨ NE.card = 1 ∨ NE.card = 2 ∨ NE.card = 3 ∨ NE.card = 4 ∨ NE.card = 5 := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3 | hc4 | hc5
  · exact hasCleanAtTwo_card8_g6_dve0 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hc0
  · exact hasCleanAtTwo_card8_g6_dve1 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hc1
  · exact hasCleanAtTwo_card8_g6_dve2 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hc2
  · exact hasCleanAtTwo_card8_g6_dve3 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hc3
  · exact hasCleanAtTwo_card8_g6_dve4 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hc4
  · exact hasCleanAtTwo_card8_g6_dve5 B hcard h2c hg6 hwE ho12 hVO_eq ho1_odd ho2_odd ho1_notE ho2_notE hc5

/- ## 5. `|B₀| = 1` and `|B₀| = 3` (`P₁`/`P₂` Path-Deletion Reduction to `T2EvenG4PTree`) -/

/-- Helper: deleting two edges `s(m, a)` and `s(m, b)` incident to `m` (`a ≠ b`). -/
private lemma degree_delStar2 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {m a b : W} (hab : a ≠ b) (hma : B.Adj m a) (hmb : B.Adj m b)
    [DecidableRel (delEdges B {s(m, a), s(m, b)}).Adj] :
    (delEdges B {s(m, a), s(m, b)}).degree m + 2 = B.degree m ∧
    (delEdges B {s(m, a), s(m, b)}).degree a + 1 = B.degree a ∧
    (delEdges B {s(m, a), s(m, b)}).degree b + 1 = B.degree b ∧
    ∀ v : W, v ≠ m → v ≠ a → v ≠ b → (delEdges B {s(m, a), s(m, b)}).degree v = B.degree v := by
  classical
  let G1 := delEdges B {s(m, a)}
  have hmb1 : G1.Adj m b := ⟨hmb, fun hm => by
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hab.symm rfl
    · exact hma.ne rfl⟩
  have h1 := degree_delSingle B hma
  have h2 := degree_delSingle G1 hmb1
  have heq_adj : ∀ u v : W, (delEdges B {s(m, a), s(m, b)}).Adj u v ↔ (delEdges G1 {s(m, b)}).Adj u v := fun u v => by
    change (B.Adj u v ∧ s(u, v) ∉ ({s(m, a), s(m, b)} : Set (Sym2 W))) ↔
      ((B.Adj u v ∧ s(u, v) ∉ ({s(m, a)} : Set (Sym2 W))) ∧ s(u, v) ∉ ({s(m, b)} : Set (Sym2 W)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; tauto
  have hdeg_eq : ∀ v : W, (delEdges B {s(m, a), s(m, b)}).degree v = (delEdges G1 {s(m, b)}).degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp only [mem_neighborFinset]; exact heq_adj v w
  have h1m : G1.degree m + 1 = B.degree m := h1.1
  have h1a : G1.degree a + 1 = B.degree a := h1.2.1
  have h1b : G1.degree b = B.degree b := h1.2.2 b hmb.ne.symm hab.symm
  have h2m : (delEdges G1 {s(m, b)}).degree m + 1 = G1.degree m := h2.1
  have h2b : (delEdges G1 {s(m, b)}).degree b + 1 = G1.degree b := h2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdeg_eq m]; omega
  · rw [hdeg_eq a, h2.2.2 a hma.ne.symm hab]; exact h1a
  · rw [hdeg_eq b]; omega
  · intro v hvm hva hvb; rw [hdeg_eq v, h2.2.2 v hvm hvb, h1.2.2 v hvm hva]

/-- Helper: prepend a 1-edge path `a - b` (`a, b ∈ V_E(B) \ B₀`) to a clean decomposition of `B - {a, b}`. -/
private lemma prepend_edge_clean {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {a b : W} (hab : B.Adj a b) (ha_ev : Even (B.degree a)) (hb_ev : Even (B.degree b))
    [DecidableRel (delEdges B {s(a, b)}).Adj]
    {L_H : List (PathPiece (delEdges B {s(a, b)}))}
    (hclean_H : IsCleanDecomp (delEdges B {s(a, b)}) L_H) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧
      ∀ v : W, v ≠ a → v ≠ b → endCount L v = endCount L_H v := by
  let H := delEdges B {s(a, b)}
  obtain ⟨hda, hdb, hdo⟩ := degree_delSingle B hab
  have hle : H ≤ B := delEdges_le B {s(a, b)}
  let L₁ : List (PathPiece B) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  let Pab : PathPiece B :=
    { fst := a, snd := b, walk := Walk.cons hab Walk.nil
      isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), ne_ends := hab.ne }
  have hL₁_disj : PairwiseEdgeDisj L₁ := hclean_H.1.1.map (homLe hle) (homLe_injective hle)
  have hL₁_u : edgeUnion L₁ = B.edgeSet \ {s(a, b)} := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean_H.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u w => exact he'
    · intro he; induction e using Sym2.ind with | _ u w => exact ⟨s(u, w), he, by simp [homLe]⟩
  have hL₁_ec : ∀ v : W, endCount L₁ v = endCount L_H v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L_H v
  have hP_edges : Pab.walk.toSubgraph.edgeSet = {s(a, b)} := by ext e; simp [Pab]
  have hpd : PairwiseEdgeDisj (Pab :: L₁) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e heP heQ => ?_), hL₁_disj⟩
    rw [hP_edges, Set.mem_singleton_iff] at heP
    have heU : e ∈ edgeUnion L₁ := Set.mem_biUnion hQ heQ
    rw [hL₁_u, Set.mem_sdiff, Set.mem_singleton_iff] at heU; exact heU.2 heP
  have hu : edgeUnion (Pab :: L₁) = B.edgeSet := by
    rw [edgeUnion_cons, hP_edges, hL₁_u]; ext e
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro (rfl | ⟨he, _⟩); exact hab; exact he
    · intro he; by_cases h : e = s(a, b); exact Or.inl h; exact Or.inr ⟨he, h⟩
  have hec : ∀ v : W, endCount (Pab :: L₁) v = (if v = a ∨ v = b then 1 else 0) + endCount L_H v := fun v => by
    rw [endCount_cons, hL₁_ec]
  refine ⟨Pab :: L₁, ⟨⟨hpd, hu⟩, ?_, ?_⟩, ?_⟩
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
    rw [hec v, if_neg (not_or.mpr ⟨hva, hvb⟩), zero_add]
    exact hclean_H.2.1 v (by rwa [hdo v hva hvb])
  · intro v hv_ev
    rw [hec v]
    by_cases hva : v = a
    · subst v; rw [if_pos (Or.inl rfl), hclean_H.2.1 a (by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)]; exact Or.inr rfl
    · by_cases hvb : v = b
      · subst v; rw [if_pos (Or.inr rfl), hclean_H.2.1 b (by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)]; exact Or.inr rfl
      · rw [if_neg (not_or.mpr ⟨hva, hvb⟩), zero_add]
        exact hclean_H.2.2 v (by rwa [hdo v hva hvb])
  · intro v hva hvb; rw [hec v, if_neg (not_or.mpr ⟨hva, hvb⟩), zero_add]

/-- Helper: prepend a 2-edge path `a - m - b` (`a ≠ b`, `a, b ∈ V_E(B)`) to a clean decomposition
of `B - {s(a, m), s(m, b)}`! -/
private lemma prepend_path2_clean {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {a m b : W} (hab : a ≠ b) (ham : B.Adj a m) (hmb : B.Adj m b)
    (ha_ev : Even (B.degree a)) (hb_ev : Even (B.degree b))
    [DecidableRel (delEdges B {s(m, a), s(m, b)}).Adj]
    {L_H : List (PathPiece (delEdges B {s(m, a), s(m, b)}))}
    (hclean_H : IsCleanDecomp (delEdges B {s(m, a), s(m, b)}) L_H) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧
      ∀ v : W, v ≠ a → v ≠ b → endCount L v = endCount L_H v := by
  let S : Set (Sym2 W) := {s(m, a), s(m, b)}
  let H := delEdges B S
  obtain ⟨hdm, hda, hdb, hdo⟩ := degree_delStar2 B hab ham.symm hmb
  have hle : H ≤ B := delEdges_le B S
  let L₁ : List (PathPiece B) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  let P2 : PathPiece B :=
    { fst := a, snd := b, walk := Walk.cons ham (Walk.cons hmb Walk.nil)
      isPath := Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hmb.ne])) (by simp [ham.ne, hab])
      ne_ends := hab }
  have hL₁_disj : PairwiseEdgeDisj L₁ := hclean_H.1.1.map (homLe hle) (homLe_injective hle)
  have hL₁_u : edgeUnion L₁ = B.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean_H.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u w => exact he'
    · intro he; induction e using Sym2.ind with | _ u w => exact ⟨s(u, w), he, by simp [homLe]⟩
  have hL₁_ec : ∀ v : W, endCount L₁ v = endCount L_H v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L_H v
  have hP_edges : P2.walk.toSubgraph.edgeSet = S := by
    ext e; simp only [P2, S, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Sym2.eq_swap (a := a) (b := m)]
  have hpd : PairwiseEdgeDisj (P2 :: L₁) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e heP heQ => ?_), hL₁_disj⟩
    rw [hP_edges] at heP
    have heU : e ∈ edgeUnion L₁ := Set.mem_biUnion hQ heQ
    rw [hL₁_u, Set.mem_sdiff] at heU; exact heU.2 heP
  have hu : edgeUnion (P2 :: L₁) = B.edgeSet := by
    rw [edgeUnion_cons, hP_edges, hL₁_u]; ext e
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (heS | ⟨he, _⟩)
      · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at heS
        rcases heS with rfl | rfl; exact ham.symm; exact hmb
      · exact he
    · intro he; by_cases h : e ∈ S; exact Or.inl h; exact Or.inr ⟨he, h⟩
  have hec : ∀ v : W, endCount (P2 :: L₁) v = (if v = a ∨ v = b then 1 else 0) + endCount L_H v := fun v => by
    rw [endCount_cons, hL₁_ec]
  refine ⟨P2 :: L₁, ⟨⟨hpd, hu⟩, ?_, ?_⟩, ?_⟩
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
    rw [hec v, if_neg (not_or.mpr ⟨hva, hvb⟩), zero_add]
    by_cases hvm : v = m
    · subst v; exact hclean_H.2.1 m (by rcases hv_odd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
    · exact hclean_H.2.1 v (by rwa [hdo v hvm hva hvb])
  · intro v hv_ev
    rw [hec v]
    by_cases hva : v = a
    · subst v; rw [if_pos (Or.inl rfl), hclean_H.2.1 a (by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)]; exact Or.inr rfl
    · by_cases hvb : v = b
      · subst v; rw [if_pos (Or.inr rfl), hclean_H.2.1 b (by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)]; exact Or.inr rfl
      · rw [if_neg (not_or.mpr ⟨hva, hvb⟩), zero_add]
        by_cases hvm : v = m
        · subst v; exact hclean_H.2.2 m (by rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
        · exact hclean_H.2.2 v (by rwa [hdo v hvm hva hvb])
  · intro v hva hvb; rw [hec v, if_neg (not_or.mpr ⟨hva, hvb⟩), zero_add]

/-- Helper: `HalfCleanAt H {x, y, z}` when `evenVerts H = {v, x, y, z}`, `0 < H.degree v`,
and EITHER `H[{v, x, y, z}] ≠ K₃ ⊔ {v}` OR `v` and `{x, y, z}` share a common neighbor in `H`! -/
private lemma halfCleanAt_g4_card3_of_good {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (heven : Even (Fintype.card W))
    {v x y z : W}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hVE : C1OrderedEvenMatching.evenVerts H = {v, x, y, z})
    (hv_pos : 0 < H.degree v)
    (hgood : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬ H.Adj v x ∧ ¬ H.Adj v y ∧ ¬ H.Adj v z) ∨
      ∃ o : W, H.Adj v o ∧ (H.Adj o x ∨ H.Adj o y ∨ H.Adj o z)) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧ 2 * (({x, y, z} : Finset W) ∩ evenSupport H L).card ≤ 3 := by
  have hg4 : (C1OrderedEvenMatching.evenVerts H).card = 4 := by
    rw [hVE, Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]),
      Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have hL : ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ Fintype.card W / 2 ∧ endCount L v = 2 := by
    by_cases hnotk3 : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬ H.Adj v x ∧ ¬ H.Adj v y ∧ ¬ H.Adj v z)
    · exact clean_even_g_four_choose_two H heven hvx hvy hvz hxy hxz hyz hVE hv_pos hnotk3
    · rcases hgood with h | ⟨o, hvo, hoK3⟩
      · exact absurd hnotk3 (not_not.mpr h)
      · push Not at hnotk3
        exact clean_even_g4_K3K1_of_common_nbr H heven hvx hvy hvz hxy hxz hyz hVE
          hnotk3.2.2.2.1 hnotk3.2.2.2.2.1 hnotk3.2.2.2.2.2 hvo hoK3
  obtain ⟨L, hclean, hlen, hecv⟩ := hL
  have hS_le2 : 2 * (evenSupport H L).card ≤ 4 :=
    hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
  have hv_ev : Even (H.degree v) := (Finset.mem_filter.mp (show v ∈ C1OrderedEvenMatching.evenVerts H by rw [hVE]; simp)).2
  have hvS : v ∈ evenSupport H L := mem_evenSupport.mpr ⟨hv_ev, hecv⟩
  have hsub : ({x, y, z} : Finset W) ∩ evenSupport H L ⊆ (evenSupport H L).erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => by
      have hm := (Finset.mem_inter.mp hu).1; rw [h] at hm; simp [hvx, hvy, hvz] at hm,
      (Finset.mem_inter.mp hu).2⟩
  have hcard_le : (({x, y, z} : Finset W) ∩ evenSupport H L).card ≤ (evenSupport H L).card - 1 := by
    have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hvS] at h1; exact h1
  exact ⟨L, hclean, by omega⟩

/-- **`|B₀| = 3` Theorem (`halfCleanAt_card8_g6_card3`):**
Every 2-connected 8-vertex graph `B` with `|V_E(B)| = 6`, `Δ(B) ≥ 6`, and `B₀ ⊆ V_E(B)` of size `3`
satisfies `HalfCleanAt B B₀` via a single `P₁` or `P₂` path deletion between two vertices of `V_E \ B₀`! -/
theorem halfCleanAt_card8_g6_card3 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    (hΔ6 : ∃ u : W, 6 ≤ B.degree u)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B) (hB₀_card : B₀.card = 3) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ 3 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  obtain ⟨o₁, o₂, ho12, hVO_eq, ho1_odd, ho2_odd⟩ := exists_two_odd_of_card8_g6 hcard hg6
  obtain ⟨x, y, z, hxy, hxz, hyz, hB₀_eq⟩ := Finset.card_eq_three.mp hB₀_card
  have hcomp_card : (C1OrderedEvenMatching.evenVerts B \ B₀).card = 3 := by
    rw [Finset.card_sdiff_of_subset hB₀_sub, hg6, hB₀_card]
  obtain ⟨c₁, c₂, c₃, hc12, hc13, hc23, hcomp_eq⟩ := Finset.card_eq_three.mp hcomp_card
  have hVE_eq : C1OrderedEvenMatching.evenVerts B = {c₁, c₂, c₃, x, y, z} := by
    rw [← Finset.union_sdiff_of_subset hB₀_sub, hcomp_eq, hB₀_eq]; ext u; simp [or_comm, or_left_comm]
  have hcomp_notB : ∀ c ∈ ({c₁, c₂, c₃} : Finset W), c ∉ B₀ := fun c hc =>
    (Finset.mem_sdiff.mp (hcomp_eq.symm ▸ hc)).2
  have hcomp_ev : ∀ c ∈ ({c₁, c₂, c₃} : Finset W), Even (B.degree c) := fun c hc => by
    have hmem : c ∈ C1OrderedEvenMatching.evenVerts B := (Finset.mem_sdiff.mp (hcomp_eq.symm ▸ hc)).1
    exact (Finset.mem_filter.mp hmem).2
  have hne_cB : ∀ c ∈ ({c₁, c₂, c₃} : Finset W), c ≠ x ∧ c ≠ y ∧ c ≠ z := fun c hc => by
    have h := hcomp_notB c hc; rw [hB₀_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  -- Helper: finish from `P₁ = a - b` (edge in `comp`) whenever `H = B - {a, b}` satisfies `hgood`!
  have htry_P1 : ∀ (a b v : W), a ≠ b → a ≠ v → b ≠ v → ({a, b, v} : Finset W) = {c₁, c₂, c₃} →
      B.Adj a b →
      (¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬ B.Adj v x ∧ ¬ B.Adj v y ∧ ¬ B.Adj v z) ∨
        ∃ o : W, B.Adj v o ∧ (B.Adj o x ∨ B.Adj o y ∨ B.Adj o z)) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ 3 := by
    intro a b v hab hav hbv hpeq hab_adj hgood
    have ha_in : a ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have hb_in : b ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have hv_in : v ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have ha_ev := hcomp_ev a ha_in; have hb_ev := hcomp_ev b hb_in
    set H := delEdges B {s(a, b)}
    obtain ⟨hda, hdb, hdo⟩ := degree_delSingle B hab_adj
    change H.degree a + 1 = B.degree a at hda; change H.degree b + 1 = B.degree b at hdb
    change ∀ w : W, w ≠ a → w ≠ b → H.degree w = B.degree w at hdo
    have hVE_H : C1OrderedEvenMatching.evenVerts H = {v, x, y, z} := by
      ext w; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases hwa : w = a
      · subst w; have : ¬ Even (H.degree a) := by rcases ha_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
        simp [this, hav, (hne_cB a ha_in).1, (hne_cB a ha_in).2.1, (hne_cB a ha_in).2.2]
      · by_cases hwb : w = b
        · subst w; have : ¬ Even (H.degree b) := by rcases hb_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
          simp [this, hbv, (hne_cB b hb_in).1, (hne_cB b hb_in).2.1, (hne_cB b hb_in).2.2]
        · rw [hdo w hwa hwb]
          have hm : Even (B.degree w) ↔ w ∈ ({a, b, v, x, y, z} : Finset W) := by
            have hEv : Even (B.degree w) ↔ w ∈ C1OrderedEvenMatching.evenVerts B := by simp [C1OrderedEvenMatching.evenVerts]
            have h6 : ({c₁, c₂, c₃, x, y, z} : Finset W) = {a, b, v, x, y, z} := by
              have hL : ({c₁, c₂, c₃, x, y, z} : Finset W) = {c₁, c₂, c₃} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
              have hR : ({a, b, v, x, y, z} : Finset W) = {a, b, v} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
              rw [hL, hR, hpeq]
            rw [hEv, hVE_eq, h6]
          rw [hm]; simp [hwa, hwb]
    have hadj_H : ∀ p q : W, (p ≠ a ∧ p ≠ b) ∨ (q ≠ a ∧ q ≠ b) → (H.Adj p q ↔ B.Adj p q) := by
      intro p q hpq; change (B.Adj p q ∧ s(p, q) ≠ s(a, b)) ↔ B.Adj p q
      refine ⟨fun h => h.1, fun h => ⟨h, fun heq => ?_⟩⟩
      rw [Sym2.eq_iff] at heq; rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction
    have hv_posH : 0 < H.degree v := by rw [hdo v hav.symm hbv.symm]; have := min_deg_ge_two h2c v; omega
    have hgoodH : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬ H.Adj v x ∧ ¬ H.Adj v y ∧ ¬ H.Adj v z) ∨
        ∃ o : W, H.Adj v o ∧ (H.Adj o x ∨ H.Adj o y ∨ H.Adj o z) := by
      rcases hgood with hnk3 | ⟨o, hvo, hoK3⟩
      · left; intro h; apply hnk3
        refine ⟨(hadj_H x y (Or.inl ⟨(hne_cB a ha_in).1.symm, (hne_cB b hb_in).1.symm⟩)).mp h.1,
          (hadj_H y z (Or.inl ⟨(hne_cB a ha_in).2.1.symm, (hne_cB b hb_in).2.1.symm⟩)).mp h.2.1,
          (hadj_H x z (Or.inl ⟨(hne_cB a ha_in).1.symm, (hne_cB b hb_in).1.symm⟩)).mp h.2.2.1,
          fun h' => h.2.2.2.1 ((hadj_H v x (Or.inl ⟨hav.symm, hbv.symm⟩)).mpr h'),
          fun h' => h.2.2.2.2.1 ((hadj_H v y (Or.inl ⟨hav.symm, hbv.symm⟩)).mpr h'),
          fun h' => h.2.2.2.2.2 ((hadj_H v z (Or.inl ⟨hav.symm, hbv.symm⟩)).mpr h')⟩
      · right; refine ⟨o, (hadj_H v o (Or.inl ⟨hav.symm, hbv.symm⟩)).mpr hvo, ?_⟩
        rcases hoK3 with h | h | h
        · exact Or.inl ((hadj_H o x (Or.inr ⟨(hne_cB a ha_in).1.symm, (hne_cB b hb_in).1.symm⟩)).mpr h)
        · exact Or.inr (Or.inl ((hadj_H o y (Or.inr ⟨(hne_cB a ha_in).2.1.symm, (hne_cB b hb_in).2.1.symm⟩)).mpr h))
        · exact Or.inr (Or.inr ((hadj_H o z (Or.inr ⟨(hne_cB a ha_in).2.2.symm, (hne_cB b hb_in).2.2.symm⟩)).mpr h))
    obtain ⟨L_H, hclean_H, hhalf_H⟩ := halfCleanAt_g4_card3_of_good heven
      (hne_cB v hv_in).1 (hne_cB v hv_in).2.1 (hne_cB v hv_in).2.2 hxy hxz hyz hVE_H hv_posH hgoodH
    obtain ⟨L, hclean, hec_eq⟩ := prepend_edge_clean hab_adj ha_ev hb_ev hclean_H
    refine ⟨L, hclean, ?_⟩
    have hinter_eq : B₀ ∩ evenSupport B L = ({x, y, z} : Finset W) ∩ evenSupport H L_H := by
      rw [hB₀_eq]; ext w; simp only [Finset.mem_inter, mem_evenSupport]
      constructor
      · rintro ⟨hwB, hw_evB, hec2⟩
        have hwa : w ≠ a := fun h => hcomp_notB a ha_in (h ▸ hB₀_eq.symm ▸ hwB)
        have hwb : w ≠ b := fun h => hcomp_notB b hb_in (h ▸ hB₀_eq.symm ▸ hwB)
        exact ⟨hwB, by rwa [hdo w hwa hwb], by rwa [← hec_eq w hwa hwb]⟩
      · rintro ⟨hwB, hw_evH, hec2⟩
        have hwa : w ≠ a := fun h => hcomp_notB a ha_in (h ▸ hB₀_eq.symm ▸ hwB)
        have hwb : w ≠ b := fun h => hcomp_notB b hb_in (h ▸ hB₀_eq.symm ▸ hwB)
        exact ⟨hwB, by rwa [← hdo w hwa hwb], by rwa [hec_eq w hwa hwb]⟩
    rw [hinter_eq]; exact hhalf_H
  -- Helper: finish from `P₂ = a - m - b` (`a, b ∈ comp`, `m ≠ a, b, v`) whenever `H = B - {m-a, m-b}` satisfies `hgood`!
  have htry_P2 : ∀ (a b v m : W), a ≠ b → a ≠ v → b ≠ v → m ≠ v → ({a, b, v} : Finset W) = {c₁, c₂, c₃} →
      B.Adj a m → B.Adj m b →
      (¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬ B.Adj v x ∧ ¬ B.Adj v y ∧ ¬ B.Adj v z) ∨
        ∃ o : W, o ≠ a ∧ o ≠ b ∧ B.Adj v o ∧ (B.Adj o x ∨ B.Adj o y ∨ B.Adj o z)) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ 3 := by
    intro a b v m hab hav hbv hmv hpeq ham hmb hgood
    have ha_in : a ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have hb_in : b ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have hv_in : v ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have ha_ev := hcomp_ev a ha_in; have hb_ev := hcomp_ev b hb_in
    set S : Set (Sym2 W) := {s(m, a), s(m, b)}
    set H := delEdges B S
    obtain ⟨hdm, hda, hdb, hdo⟩ := degree_delStar2 B hab ham.symm hmb
    change H.degree m + 2 = B.degree m at hdm; change H.degree a + 1 = B.degree a at hda
    change H.degree b + 1 = B.degree b at hdb
    change ∀ w : W, w ≠ m → w ≠ a → w ≠ b → H.degree w = B.degree w at hdo
    have hVE_H : C1OrderedEvenMatching.evenVerts H = {v, x, y, z} := by
      ext w; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases hwa : w = a
      · subst w; have : ¬ Even (H.degree a) := by rcases ha_ev with ⟨k, hk⟩; intro ⟨t, ht⟩; omega
        simp [this, hav, (hne_cB a ha_in).1, (hne_cB a ha_in).2.1, (hne_cB a ha_in).2.2]
      · by_cases hwb : w = b
        · subst w; have : ¬ Even (H.degree b) := by rcases hb_ev with ⟨k, hk⟩; intro ⟨t, ht⟩; omega
          simp [this, hbv, (hne_cB b hb_in).1, (hne_cB b hb_in).2.1, (hne_cB b hb_in).2.2]
        · have hev_iff : Even (H.degree w) ↔ Even (B.degree w) := by
            by_cases hwm : w = m
            · subst w; constructor <;> rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩; exact ⟨k - 1, by omega⟩
            · rw [hdo w hwm hwa hwb]
          rw [hev_iff]
          have hm : Even (B.degree w) ↔ w ∈ ({a, b, v, x, y, z} : Finset W) := by
            have hEv : Even (B.degree w) ↔ w ∈ C1OrderedEvenMatching.evenVerts B := by simp [C1OrderedEvenMatching.evenVerts]
            have h6 : ({c₁, c₂, c₃, x, y, z} : Finset W) = {a, b, v, x, y, z} := by
              have hL : ({c₁, c₂, c₃, x, y, z} : Finset W) = {c₁, c₂, c₃} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
              have hR : ({a, b, v, x, y, z} : Finset W) = {a, b, v} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
              rw [hL, hR, hpeq]
            rw [hEv, hVE_eq, h6]
          rw [hm]; simp [hwa, hwb]
    have hadj_H : ∀ p q : W, p ≠ a → p ≠ b → q ≠ a → q ≠ b → (H.Adj p q ↔ B.Adj p q) := by
      intro p q hpa hpb hqa hqb
      change (B.Adj p q ∧ s(p, q) ∉ S) ↔ B.Adj p q
      refine ⟨fun h => h.1, fun h => ⟨h, fun hm => ?_⟩⟩
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
      rcases hm with (⟨_, rfl⟩ | ⟨rfl, _⟩) | (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction
    have hv_posH : 0 < H.degree v := by rw [hdo v hmv.symm hav.symm hbv.symm]; have := min_deg_ge_two h2c v; omega
    have hgoodH : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬ H.Adj v x ∧ ¬ H.Adj v y ∧ ¬ H.Adj v z) ∨
        ∃ o : W, H.Adj v o ∧ (H.Adj o x ∨ H.Adj o y ∨ H.Adj o z) := by
      rcases hgood with hnk3 | ⟨o, hoa, hob, hvo, hoK3⟩
      · left; intro h; apply hnk3
        refine ⟨(hadj_H x y (hne_cB a ha_in).1.symm (hne_cB b hb_in).1.symm (hne_cB a ha_in).2.1.symm (hne_cB b hb_in).2.1.symm).mp h.1,
          (hadj_H y z (hne_cB a ha_in).2.1.symm (hne_cB b hb_in).2.1.symm (hne_cB a ha_in).2.2.symm (hne_cB b hb_in).2.2.symm).mp h.2.1,
          (hadj_H x z (hne_cB a ha_in).1.symm (hne_cB b hb_in).1.symm (hne_cB a ha_in).2.2.symm (hne_cB b hb_in).2.2.symm).mp h.2.2.1,
          fun h' => h.2.2.2.1 ((hadj_H v x hav.symm hbv.symm (hne_cB a ha_in).1.symm (hne_cB b hb_in).1.symm).mpr h'),
          fun h' => h.2.2.2.2.1 ((hadj_H v y hav.symm hbv.symm (hne_cB a ha_in).2.1.symm (hne_cB b hb_in).2.1.symm).mpr h'),
          fun h' => h.2.2.2.2.2 ((hadj_H v z hav.symm hbv.symm (hne_cB a ha_in).2.2.symm (hne_cB b hb_in).2.2.symm).mpr h')⟩
      · right; refine ⟨o, (hadj_H v o hav.symm hbv.symm hoa hob).mpr hvo, ?_⟩
        rcases hoK3 with h | h | h
        · exact Or.inl ((hadj_H o x hoa hob (hne_cB a ha_in).1.symm (hne_cB b hb_in).1.symm).mpr h)
        · exact Or.inr (Or.inl ((hadj_H o y hoa hob (hne_cB a ha_in).2.1.symm (hne_cB b hb_in).2.1.symm).mpr h))
        · exact Or.inr (Or.inr ((hadj_H o z hoa hob (hne_cB a ha_in).2.2.symm (hne_cB b hb_in).2.2.symm).mpr h))
    obtain ⟨L_H, hclean_H, hhalf_H⟩ := halfCleanAt_g4_card3_of_good heven
      (hne_cB v hv_in).1 (hne_cB v hv_in).2.1 (hne_cB v hv_in).2.2 hxy hxz hyz hVE_H hv_posH hgoodH
    obtain ⟨L, hclean, hec_eq⟩ := prepend_path2_clean hab ham hmb ha_ev hb_ev hclean_H
    refine ⟨L, hclean, ?_⟩
    have hinter_eq : B₀ ∩ evenSupport B L = ({x, y, z} : Finset W) ∩ evenSupport H L_H := by
      rw [hB₀_eq]; ext w; simp only [Finset.mem_inter, mem_evenSupport]
      have hev_iff : ∀ w : W, w ≠ a → w ≠ b → (Even (B.degree w) ↔ Even (H.degree w)) := fun w hwa hwb => by
        by_cases hwm : w = m
        · subst w; constructor <;> rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩; exact ⟨k + 1, by omega⟩
        · rw [hdo w hwm hwa hwb]
      constructor
      · rintro ⟨hwB, hw_evB, hec2⟩
        have hwa : w ≠ a := fun h => hcomp_notB a ha_in (h ▸ hB₀_eq.symm ▸ hwB)
        have hwb : w ≠ b := fun h => hcomp_notB b hb_in (h ▸ hB₀_eq.symm ▸ hwB)
        exact ⟨hwB, (hev_iff w hwa hwb).mp hw_evB, by rwa [← hec_eq w hwa hwb]⟩
      · rintro ⟨hwB, hw_evH, hec2⟩
        have hwa : w ≠ a := fun h => hcomp_notB a ha_in (h ▸ hB₀_eq.symm ▸ hwB)
        have hwb : w ≠ b := fun h => hcomp_notB b hb_in (h ▸ hB₀_eq.symm ▸ hwB)
        exact ⟨hwB, (hev_iff w hwa hwb).mpr hw_evH, by rwa [hec_eq w hwa hwb]⟩
    rw [hinter_eq]; exact hhalf_H
  -- Now split on whether `comp = {c₁, c₂, c₃}` has an edge!
  obtain ⟨u, hdu⟩ := hΔ6
  have hdu_le7 : B.degree u ≤ 7 := by have := B.degree_lt_card_verts u; omega
  have hdeg6_univ : ∀ a b : W, B.degree a = 6 → a ≠ b → ¬ B.Adj a b →
      ∀ t : W, t ≠ a → t ≠ b → B.Adj a t := by
    intro a b hda hab hnab t hta htb
    have hsub : B.neighborFinset a ⊆ (Finset.univ.erase a).erase b := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hnab (h ▸ (mem_neighborFinset B a w).mp hw),
        Finset.mem_erase.mpr ⟨((mem_neighborFinset B a w).mp hw).ne.symm, Finset.mem_univ w⟩⟩
    have hcard_er : ((Finset.univ.erase a).erase b).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, B.card_neighborFinset_eq_degree, hda])
    exact (mem_neighborFinset B a t).mp (by rw [heq]; exact Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨hta, Finset.mem_univ t⟩⟩)
  have hdeg7_univ : ∀ a t : W, B.degree a = 7 → t ≠ a → B.Adj a t := by
    intro a t hda hta
    have heq : B.neighborFinset a = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le
        (fun w hw => Finset.mem_erase.mpr ⟨((mem_neighborFinset B a w).mp hw).ne.symm, Finset.mem_univ w⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard, B.card_neighborFinset_eq_degree, hda])
    exact (mem_neighborFinset B a t).mp (by rw [heq]; exact Finset.mem_erase.mpr ⟨hta, Finset.mem_univ t⟩)
  by_cases hedge : B.Adj c₁ c₂ ∨ B.Adj c₁ c₃ ∨ B.Adj c₂ c₃
  · -- **CASE 1**: `comp` has an edge `a - b` (third vertex `v`)!
    obtain ⟨a, b, v, hab, hav, hbv, hpeq, hab_adj⟩ :
        ∃ a b v : W, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ ({a, b, v} : Finset W) = {c₁, c₂, c₃} ∧ B.Adj a b := by
      rcases hedge with h | h | h
      · exact ⟨c₁, c₂, c₃, hc12, hc13, hc23, rfl, h⟩
      · exact ⟨c₁, c₃, c₂, hc13, hc12, hc23.symm, by ext t; simp [or_comm], h⟩
      · exact ⟨c₂, c₃, c₁, hc23, hc12.symm, hc13.symm, by ext t; simp [or_comm, or_left_comm], h⟩
    by_cases hgood : ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬ B.Adj v x ∧ ¬ B.Adj v y ∧ ¬ B.Adj v z) ∨
        ∃ o : W, B.Adj v o ∧ (B.Adj o x ∨ B.Adj o y ∨ B.Adj o z)
    · exact htry_P1 a b v hab hav hbv hpeq hab_adj hgood
    · -- `B[{v, x, y, z}] = K₃ ⊔ {v}` AND `v` and `{x, y, z}` have NO common neighbor in `B`!
      push Not at hgood
      rcases hgood with ⟨⟨hxy_a, hyz_a, hxz_a, hnvx, hnvy, hnvz⟩, hno_comm⟩
      have hv_in : v ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
      have ha_in : a ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
      have hb_in : b ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
      have hv_le4 : B.degree v ≤ 4 := by
        have hsub : B.neighborFinset v ⊆ Finset.univ \ {v, x, y, z} := by
          intro t ht; have hvt := (mem_neighborFinset B v t).mp ht
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hvt.ne.symm, fun h => hnvx (h ▸ hvt), fun h => hnvy (h ▸ hvt), fun h => hnvz (h ▸ hvt)⟩
        have h4 : ({v, x, y, z} : Finset W).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [(hne_cB v hv_in).1, (hne_cB v hv_in).2.1, (hne_cB v hv_in).2.2]),
            Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
        have hle := Finset.card_le_card hsub
        rw [B.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, h4] at hle
        exact hle
      -- Pick a neighbor `m` of `v` (`B.degree v ≥ 2`):
      have hv_ge2 := min_deg_ge_two h2c v
      rw [← B.card_neighborFinset_eq_degree] at hv_ge2
      obtain ⟨m, hmN⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
      have hvm : B.Adj v m := (mem_neighborFinset B v m).mp hmN
      -- `u` (with `6 ≤ B.degree u`) CANNOT be `v`, `{x, y, z}`, or `{o₁, o₂}`! It MUST be `a` or `b`!
      have hu_not_odd : ¬ Odd (B.degree u) := by
        intro hu_odd
        have hdu7 : B.degree u = 7 := by rcases hu_odd with ⟨k, hk⟩; omega
        have huv : u ≠ v := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hcomp_ev v hv_in)
        have hux : u ≠ x := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ (Finset.mem_filter.mp (hB₀_sub (hB₀_eq.symm ▸ by simp))).2)
        exact (hno_comm u (hdeg7_univ u v hdu7 huv.symm).symm).1 (hdeg7_univ u x hdu7 hux.symm)
      have hu_ev : Even (B.degree u) := Nat.even_or_odd (B.degree u) |>.resolve_right hu_not_odd
      have hdu6 : B.degree u = 6 := by rcases hu_ev with ⟨k, hk⟩; omega
      have hu_in_VE : u ∈ ({a, b, v, x, y, z} : Finset W) := by
        have hm : u ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ev⟩
        rw [show C1OrderedEvenMatching.evenVerts B = {a, b, v, x, y, z} by
          have hL : ({c₁, c₂, c₃, x, y, z} : Finset W) = {c₁, c₂, c₃} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
          have hR : ({a, b, v, x, y, z} : Finset W) = {a, b, v} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
          rw [hVE_eq, hL, hR, hpeq]] at hm
        exact hm
      have hu_ab : u = a ∨ u = b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_VE
        rcases hu_in_VE with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · subst h; omega
        · exfalso
          have hxm : x ≠ m := fun heq => hnvx (heq ▸ hvm)
          exact (hno_comm m hvm).1 (hdeg6_univ x v (h ▸ hdu6) (hne_cB v hv_in).1.symm (fun h' => hnvx h'.symm) m hxm.symm hvm.ne.symm).symm
        · exfalso
          have hym : y ≠ m := fun heq => hnvy (heq ▸ hvm)
          exact (hno_comm m hvm).2.1 (hdeg6_univ y v (h ▸ hdu6) (hne_cB v hv_in).2.1.symm (fun h' => hnvy h'.symm) m hym.symm hvm.ne.symm).symm
        · exfalso
          have hzm : z ≠ m := fun heq => hnvz (heq ▸ hvm)
          exact (hno_comm m hvm).2.2 (hdeg6_univ z v (h ▸ hdu6) (hne_cB v hv_in).2.2.symm (fun h' => hnvz h'.symm) m hzm.symm hvm.ne.symm).symm
      -- WLOG `u = a` (if `u = b`, swap `a, b`!): `deg(a) = 6`, `¬B.Adj a v` (else `a` is common nbr of `v` and `{x, y, z}`!)
      obtain ⟨p, q, hpq, hpv, hqv, hpeq', hdp6⟩ :
          ∃ p q : W, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧ ({p, q, v} : Finset W) = {c₁, c₂, c₃} ∧ B.degree p = 6 := by
        rcases hu_ab with h | h
        · exact ⟨a, b, hab, hav, hbv, hpeq, h ▸ hdu6⟩
        · exact ⟨b, a, hab.symm, hbv, hav, by rw [← hpeq]; ext t; simp [or_left_comm], h ▸ hdu6⟩
      have hp_in : p ∈ ({c₁, c₂, c₃} : Finset W) := hpeq' ▸ by simp
      have hq_in : q ∈ ({c₁, c₂, c₃} : Finset W) := hpeq' ▸ by simp
      have hnpv : ¬ B.Adj p v := by
        intro hpv_a
        -- `p` has deg 6, so `p` is adjacent to at least 2 of `{x, y, z}` (since at most 1 non-nbr)!
        have hpx_or : B.Adj p x ∨ B.Adj p y := by
          by_contra h; push Not at h
          have hsub : B.neighborFinset p ⊆ ((Finset.univ.erase p).erase x).erase y := fun t ht =>
            Finset.mem_erase.mpr ⟨fun heq => h.2 (heq ▸ (mem_neighborFinset B p t).mp ht),
              Finset.mem_erase.mpr ⟨fun heq => h.1 (heq ▸ (mem_neighborFinset B p t).mp ht),
                Finset.mem_erase.mpr ⟨((mem_neighborFinset B p t).mp ht).ne.symm, Finset.mem_univ t⟩⟩⟩
          have hc5 : (((Finset.univ.erase p).erase x).erase y).card = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_erase.mpr ⟨(hne_cB p hp_in).2.1.symm, Finset.mem_univ y⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(hne_cB p hp_in).1.symm, Finset.mem_univ x⟩),
              Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hcard]
          have hle := Finset.card_le_card hsub; rw [B.card_neighborFinset_eq_degree, hdp6, hc5] at hle; omega
        rcases hpx_or with hpx | hpy
        · exact (hno_comm p hpv_a.symm).1 hpx
        · exact (hno_comm p hpv_a.symm).2.1 hpy
      -- Since `B.degree p = 6` and `¬B.Adj p v`, `p` is adjacent to ALL other 6 vertices (including `q, x, y, z, o₁, o₂`)!
      -- In particular, `p` is adjacent to `m` (since `m ≠ v`, and `m ≠ p` since `¬B.Adj p v` while `B.Adj v m`)!
      have hmp : m ≠ p := fun h => hnpv (h ▸ hvm.symm)
      have hpm : B.Adj p m := hdeg6_univ p v hdp6 hpv hnpv m hmp hvm.ne.symm
      by_cases hmq : m = q
      · -- `B.Adj v q`! Use `P₁ = v - q` leaving `p` (and `B.Adj p x` holds!)
        have hpx : B.Adj p x := hdeg6_univ p v hdp6 hpv hnpv x (hne_cB p hp_in).1.symm (hne_cB v hv_in).1.symm
        exact htry_P1 v q p hqv.symm hpv.symm hpq.symm
          (by rw [← hpeq']; ext t; simp [or_comm, or_left_comm]) (hmq ▸ hvm)
          (Or.inl (fun h => h.2.2.2.1 hpx))
      · -- `m ≠ q`! Use `P₂ = v - m - p` leaving `q`!
        by_cases hq_adj : B.Adj q x ∨ B.Adj q y ∨ B.Adj q z
        · exact htry_P2 v p q m hpv.symm hqv.symm hpq hmq
            (by rw [← hpeq']; ext t; simp [or_comm, or_left_comm]) hvm hpm.symm
            (Or.inl (fun h => by rcases hq_adj with h1 | h1 | h1; exact h.2.2.2.1 h1; exact h.2.2.2.2.1 h1; exact h.2.2.2.2.2 h1))
        · -- `q` is isolated from `{x, y, z}`! Then `B.Adj p q` and `B.Adj p x` (both untouched by deleting `{s(m, v), s(m, p)}`)!
          push Not at hq_adj
          have hpq_a : B.Adj p q := hdeg6_univ p v hdp6 hpv hnpv q hpq.symm hqv
          have hpx_a : B.Adj p x := hdeg6_univ p v hdp6 hpv hnpv x (hne_cB p hp_in).1.symm (hne_cB v hv_in).1.symm
          have hmx : m ≠ x := fun h => hnvx (h ▸ hvm)
          -- Construct `H = delEdges B {s(m, v), s(m, p)}` directly and apply `clean_even_g4_K3K1_of_common_nbr` with `o = p`!
          set S : Set (Sym2 W) := {s(m, v), s(m, p)}
          set H := delEdges B S
          obtain ⟨hdm, hdvH, hdpH, hdoH⟩ := degree_delStar2 B hpv.symm hvm.symm hpm.symm
          change H.degree m + 2 = B.degree m at hdm; change H.degree v + 1 = B.degree v at hdvH
          change H.degree p + 1 = B.degree p at hdpH
          change ∀ t : W, t ≠ m → t ≠ v → t ≠ p → H.degree t = B.degree t at hdoH
          have hv_ev := hcomp_ev v hv_in; have hp_ev := hcomp_ev p hp_in
          have hVE_H : C1OrderedEvenMatching.evenVerts H = {q, x, y, z} := by
            ext t; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            by_cases htv : t = v
            · subst t; have : ¬ Even (H.degree v) := by rcases hv_ev with ⟨k, hk⟩; intro ⟨r, hr⟩; omega
              simp [this, hqv.symm, (hne_cB v hv_in).1, (hne_cB v hv_in).2.1, (hne_cB v hv_in).2.2]
            · by_cases htp : t = p
              · subst t; have : ¬ Even (H.degree p) := by rcases hp_ev with ⟨k, hk⟩; intro ⟨r, hr⟩; omega
                simp [this, hpq, (hne_cB p hp_in).1, (hne_cB p hp_in).2.1, (hne_cB p hp_in).2.2]
              · have hev_iff : Even (H.degree t) ↔ Even (B.degree t) := by
                  by_cases htm : t = m
                  · subst t; constructor <;> rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩; exact ⟨k - 1, by omega⟩
                  · rw [hdoH t htm htv htp]
                rw [hev_iff]
                have hm : Even (B.degree t) ↔ t ∈ ({p, q, v, x, y, z} : Finset W) := by
                  have hEv : Even (B.degree t) ↔ t ∈ C1OrderedEvenMatching.evenVerts B := by simp [C1OrderedEvenMatching.evenVerts]
                  have h6 : ({c₁, c₂, c₃, x, y, z} : Finset W) = {p, q, v, x, y, z} := by
                    have hL : ({c₁, c₂, c₃, x, y, z} : Finset W) = {c₁, c₂, c₃} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
                    have hR : ({p, q, v, x, y, z} : Finset W) = {p, q, v} ∪ {x, y, z} := by simp only [Finset.insert_union, Finset.singleton_union]
                    rw [hL, hR, hpeq']
                  rw [hEv, hVE_eq, h6]
                rw [hm]; simp [htv, htp]
          have hqp_H : H.Adj q p := ⟨hpq_a.symm, by
            intro hm; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
            rcases hm with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hmq h1.symm
            · exact hmp h2.symm
            · exact hmq h1.symm
            · exact hpq.symm h1⟩
          have hpx_H : H.Adj p x := ⟨hpx_a, by
            intro hm; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
            rcases hm with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact hmp h1.symm
            · exact hmx h2.symm
            · exact hmp h1.symm
            · exact hmx h2.symm⟩
          have hq_posH : 0 < H.degree q := by rw [hdoH q (Ne.symm hmq) hqv hpq.symm]; have := min_deg_ge_two h2c q; omega
          obtain ⟨L_H, hclean_H, hhalf_H⟩ := halfCleanAt_g4_card3_of_good heven
            (hne_cB q hq_in).1 (hne_cB q hq_in).2.1 (hne_cB q hq_in).2.2 hxy hxz hyz hVE_H hq_posH
            (Or.inr ⟨p, hqp_H, Or.inl hpx_H⟩)
          obtain ⟨L, hclean, hec_eq⟩ := prepend_path2_clean hpv.symm hvm hpm.symm hv_ev hp_ev hclean_H
          refine ⟨L, hclean, ?_⟩
          have hinter_eq : B₀ ∩ evenSupport B L = ({x, y, z} : Finset W) ∩ evenSupport H L_H := by
            rw [hB₀_eq]; ext t; simp only [Finset.mem_inter, mem_evenSupport]
            have hev_iff : ∀ t : W, t ≠ v → t ≠ p → (Even (B.degree t) ↔ Even (H.degree t)) := fun t htv htp => by
              by_cases htm : t = m
              · subst t; constructor <;> rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩; exact ⟨k + 1, by omega⟩
              · rw [hdoH t htm htv htp]
            constructor
            · rintro ⟨htB, ht_evB, hec2⟩
              have htv : t ≠ v := fun h => hcomp_notB v hv_in (h ▸ hB₀_eq.symm ▸ htB)
              have htp : t ≠ p := fun h => hcomp_notB p hp_in (h ▸ hB₀_eq.symm ▸ htB)
              exact ⟨htB, (hev_iff t htv htp).mp ht_evB, by rwa [← hec_eq t htv htp]⟩
            · rintro ⟨htB, ht_evH, hec2⟩
              have htv : t ≠ v := fun h => hcomp_notB v hv_in (h ▸ hB₀_eq.symm ▸ htB)
              have htp : t ≠ p := fun h => hcomp_notB p hp_in (h ▸ hB₀_eq.symm ▸ htB)
              exact ⟨htB, (hev_iff t htv htp).mpr ht_evH, by rwa [hec_eq t htv htp]⟩
          rw [hinter_eq]; exact hhalf_H
  · -- **CASE 2**: `comp = {c₁, c₂, c₃}` is an INDEPENDENT SET!
    push Not at hedge
    rcases hedge with ⟨hnc12, hnc13, hnc23⟩
    have hcomp_indep : ∀ p ∈ ({c₁, c₂, c₃} : Finset W), ∀ q ∈ ({c₁, c₂, c₃} : Finset W), ¬ B.Adj p q := by
      intro p hp q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact B.loopless.irrefl _
      · exact hnc12
      · exact hnc13
      · exact fun h => hnc12 h.symm
      · exact B.loopless.irrefl _
      · exact hnc23
      · exact fun h => hnc13 h.symm
      · exact fun h => hnc23 h.symm
      · exact B.loopless.irrefl _
    -- By pigeonhole: `N(c₁), N(c₂), N(c₃) ⊆ {x, y, z, o₁, o₂}` (size 5), each has card ≥ 2, `2 + 2 + 2 = 6 > 5` ⇒ two share a neighbor `m`!
    have hN_sub5 : ∀ c ∈ ({c₁, c₂, c₃} : Finset W), B.neighborFinset c ⊆ Finset.univ \ {c₁, c₂, c₃} := by
      intro c hc t ht
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun ht_c => hcomp_indep c hc t ht_c ((mem_neighborFinset B c t).mp ht)⟩
    have hcard5 : (Finset.univ \ ({c₁, c₂, c₃} : Finset W)).card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem (by simp [hc12, hc13]), Finset.card_pair hc23]
    have hex_m : ∃ a b v m : W, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ m ∉ ({c₁, c₂, c₃} : Finset W) ∧
        ({a, b, v} : Finset W) = {c₁, c₂, c₃} ∧ B.Adj a m ∧ B.Adj m b := by
      by_contra hnone; push Not at hnone
      have hdisj12 : Disjoint (B.neighborFinset c₁) (B.neighborFinset c₂) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        have hm_not : m ∉ ({c₁, c₂, c₃} : Finset W) := (Finset.mem_sdiff.mp (hN_sub5 c₁ (by simp) hm1)).2
        exact hnone c₁ c₂ c₃ m hc12 hc13 hc23 hm_not rfl ((mem_neighborFinset B c₁ m).mp hm1) ((mem_neighborFinset B c₂ m).mp hm2).symm
      have hdisj13 : Disjoint (B.neighborFinset c₁) (B.neighborFinset c₃) := by
        rw [Finset.disjoint_left]; intro m hm1 hm3
        have hm_not : m ∉ ({c₁, c₂, c₃} : Finset W) := (Finset.mem_sdiff.mp (hN_sub5 c₁ (by simp) hm1)).2
        exact hnone c₁ c₃ c₂ m hc13 hc12 hc23.symm hm_not (by ext t; simp [or_comm])
          ((mem_neighborFinset B c₁ m).mp hm1) ((mem_neighborFinset B c₃ m).mp hm3).symm
      have hdisj23 : Disjoint (B.neighborFinset c₂) (B.neighborFinset c₃) := by
        rw [Finset.disjoint_left]; intro m hm2 hm3
        have hm_not : m ∉ ({c₁, c₂, c₃} : Finset W) := (Finset.mem_sdiff.mp (hN_sub5 c₂ (by simp) hm2)).2
        exact hnone c₂ c₃ c₁ m hc23 hc12.symm hc13.symm hm_not (by ext t; simp [or_comm, or_left_comm])
          ((mem_neighborFinset B c₂ m).mp hm2) ((mem_neighborFinset B c₃ m).mp hm3).symm
      have hunion_sub : B.neighborFinset c₁ ∪ B.neighborFinset c₂ ∪ B.neighborFinset c₃ ⊆ Finset.univ \ {c₁, c₂, c₃} :=
        Finset.union_subset (Finset.union_subset (hN_sub5 c₁ (by simp)) (hN_sub5 c₂ (by simp))) (hN_sub5 c₃ (by simp))
      have hle := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12, hcard5,
        B.card_neighborFinset_eq_degree, B.card_neighborFinset_eq_degree, B.card_neighborFinset_eq_degree] at hle
      have h1 := min_deg_ge_two h2c c₁; have h2 := min_deg_ge_two h2c c₂; have h3 := min_deg_ge_two h2c c₃
      omega
    obtain ⟨a, b, v, m, hab, hav, hbv, hm_not, hpeq, ham, hmb⟩ := hex_m
    have ha_in : a ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have hb_in : b ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have hv_in : v ∈ ({c₁, c₂, c₃} : Finset W) := hpeq ▸ by simp
    have hmv : m ≠ v := fun h => hm_not (h ▸ hv_in)
    have hgood : ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬ B.Adj v x ∧ ¬ B.Adj v y ∧ ¬ B.Adj v z) ∨
        ∃ o : W, o ≠ a ∧ o ≠ b ∧ B.Adj v o ∧ (B.Adj o x ∨ B.Adj o y ∨ B.Adj o z) := by
      by_cases hnk3 : ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬ B.Adj v x ∧ ¬ B.Adj v y ∧ ¬ B.Adj v z)
      · exact Or.inl hnk3
      · push Not at hnk3; right
        -- Since `comp` is independent, EVERY `c ∈ comp` has `deg(c) ≤ 4` (even and `≤ 5`), so `u` (with `6 ≤ deg(u)`) is NOT in `comp`!
        have hu_not_comp : u ∉ ({c₁, c₂, c₃} : Finset W) := fun hu_c => by
          have hle := Finset.card_le_card (hN_sub5 u hu_c)
          rw [B.card_neighborFinset_eq_degree, hcard5] at hle; omega
        -- `v` has `N(v) ⊆ {o₁, o₂}`, so `B.Adj v o₁` (since `B.degree v ≥ 2`)!
        have hv_sub_o : B.neighborFinset v ⊆ {o₁, o₂} := by
          intro t ht; have hvt := (mem_neighborFinset B v t).mp ht
          by_contra hnot
          have htE : t ∈ C1OrderedEvenMatching.evenVerts B := by
            by_contra hne; exact hnot (hVO_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hne⟩)
          rw [hVE_eq] at htE; simp only [Finset.mem_insert, Finset.mem_singleton] at htE
          rcases htE with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hcomp_indep v hv_in t (by simp) hvt
          · exact hcomp_indep v hv_in t (by simp) hvt
          · exact hcomp_indep v hv_in t (by simp) hvt
          · exact hnk3.2.2.2.1 hvt
          · exact hnk3.2.2.2.2.1 hvt
          · exact hnk3.2.2.2.2.2 hvt
        have hv_eq_o : B.neighborFinset v = {o₁, o₂} :=
          Finset.eq_of_subset_of_card_le hv_sub_o
            (by rw [Finset.card_pair ho12, B.card_neighborFinset_eq_degree]; exact min_deg_ge_two h2c v)
        have hvo1 : B.Adj v o₁ := (mem_neighborFinset B v o₁).mp (hv_eq_o.symm ▸ by simp)
        have ho1_ne_a : o₁ ≠ a := fun h => hcomp_indep v hv_in a ha_in (h ▸ hvo1)
        have ho1_ne_b : o₁ ≠ b := fun h => hcomp_indep v hv_in b hb_in (h ▸ hvo1)
        rcases Nat.even_or_odd (B.degree u) with hu_ev | hu_odd
        · have hdu6 : B.degree u = 6 := by rcases hu_ev with ⟨k, hk⟩; omega
          have huB : u ∈ ({x, y, z} : Finset W) := by
            have hm : u ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ev⟩
            rw [hVE_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (by simp) hu_not_comp
            · exact absurd (by simp) hu_not_comp
            · exact absurd (by simp) hu_not_comp
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have ho1_notE : o₁ ∉ C1OrderedEvenMatching.evenVerts B :=
            (Finset.mem_sdiff.mp (show o₁ ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B by rw [hVO_eq]; simp)).2
          have hu_ne_o1 : o₁ ≠ u := fun h => ho1_notE (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ev⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at huB
          rcases huB with h | h | h
          · exact ⟨o₁, ho1_ne_a, ho1_ne_b, hvo1, Or.inl (hdeg6_univ x v (h ▸ hdu6) (hne_cB v hv_in).1.symm (fun h' => hnk3.2.2.2.1 h'.symm) o₁ (h ▸ hu_ne_o1) hvo1.ne.symm).symm⟩
          · exact ⟨o₁, ho1_ne_a, ho1_ne_b, hvo1, Or.inr (Or.inl (hdeg6_univ y v (h ▸ hdu6) (hne_cB v hv_in).2.1.symm (fun h' => hnk3.2.2.2.2.1 h'.symm) o₁ (h ▸ hu_ne_o1) hvo1.ne.symm).symm)⟩
          · exact ⟨o₁, ho1_ne_a, ho1_ne_b, hvo1, Or.inr (Or.inr (hdeg6_univ z v (h ▸ hdu6) (hne_cB v hv_in).2.2.symm (fun h' => hnk3.2.2.2.2.2 h'.symm) o₁ (h ▸ hu_ne_o1) hvo1.ne.symm).symm)⟩
        · have hdu7 : B.degree u = 7 := by rcases hu_odd with ⟨k, hk⟩; omega
          have huv : v ≠ u := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hcomp_ev v hv_in)
          have hux : x ≠ u := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ (Finset.mem_filter.mp (hB₀_sub (hB₀_eq.symm ▸ by simp))).2)
          have hua : u ≠ a := fun h => hu_not_comp (h ▸ ha_in)
          have hub : u ≠ b := fun h => hu_not_comp (h ▸ hb_in)
          exact ⟨u, hua, hub, (hdeg7_univ u v hdu7 huv).symm, Or.inl (hdeg7_univ u x hdu7 hux)⟩
    exact htry_P2 a b v m hab hav hbv hmv hpeq ham hmb hgood

/-- Helper: `|B₀| = 1` for `|V(B)| = 8, |V_E(B)| = 6`! -/
private lemma halfCleanAt_card8_g6_card1 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B) (hB₀_card : B₀.card = 1) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ 1 := by
  classical
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  obtain ⟨a, hB₀_eq⟩ := Finset.card_eq_one.mp hB₀_card
  have haE : a ∈ C1OrderedEvenMatching.evenVerts B := hB₀_sub (hB₀_eq.symm ▸ Finset.mem_singleton_self a)
  set S5 := (C1OrderedEvenMatching.evenVerts B).erase a
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem haE, hg6]
  -- If `S5` has an edge `x - y`: delete `s(x, y)` → `|V_E(H)| = 4`, solve `|B₀| = 1` on `H`, prepend `[x, y]`!
  by_cases hedge : ∃ x ∈ S5, ∃ y ∈ S5, B.Adj x y
  · obtain ⟨x, hxS, y, hyS, hxy⟩ := hedge
    have hxE : x ∈ C1OrderedEvenMatching.evenVerts B := (Finset.mem_erase.mp hxS).2
    have hyE : y ∈ C1OrderedEvenMatching.evenVerts B := (Finset.mem_erase.mp hyS).2
    have hxa : x ≠ a := (Finset.mem_erase.mp hxS).1
    have hya : y ≠ a := (Finset.mem_erase.mp hyS).1
    have hx_ev : Even (B.degree x) := (Finset.mem_filter.mp hxE).2
    have hy_ev : Even (B.degree y) := (Finset.mem_filter.mp hyE).2
    set H := delEdges B {s(x, y)}
    obtain ⟨hdx, hdy, hdo⟩ := degree_delSingle B hxy
    change H.degree x + 1 = B.degree x at hdx; change H.degree y + 1 = B.degree y at hdy
    change ∀ w : W, w ≠ x → w ≠ y → H.degree w = B.degree w at hdo
    have hVE_H : C1OrderedEvenMatching.evenVerts H = C1OrderedEvenMatching.evenVerts B \ {x, y} := by
      ext w; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases hwx : w = x
      · subst w; have : ¬ Even (H.degree x) := by rcases hx_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
        simp [this]
      · by_cases hwy : w = y
        · subst w; have : ¬ Even (H.degree y) := by rcases hy_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
          simp [this]
        · rw [hdo w hwx hwy]; simp [hwx, hwy]
    have hVE_H_card : (C1OrderedEvenMatching.evenVerts H).card = 4 := by
      rw [hVE_H, Finset.card_sdiff_of_subset (by intro w hw; simp at hw; rcases hw with rfl | rfl; exact hxE; exact hyE),
        hg6, Finset.card_pair hxy.ne]
    have ha_H : a ∈ C1OrderedEvenMatching.evenVerts H := by
      rw [hVE_H]; exact Finset.mem_sdiff.mpr ⟨haE, by simp [hxa.symm, hya.symm]⟩
    -- Now solve `|B₀| = 1` on `H` (`evenVerts H = {a, b, c, d}`)!
    set R3 := (C1OrderedEvenMatching.evenVerts H).erase a
    have hR3_card : R3.card = 3 := by rw [Finset.card_erase_of_mem ha_H, hVE_H_card]
    obtain ⟨b, c, d, hbc, hbd, hcd, hR3_eq⟩ := Finset.card_eq_three.mp hR3_card
    have hVE_H4 : C1OrderedEvenMatching.evenVerts H = {a, b, c, d} := by
      rw [← Finset.insert_erase ha_H]; exact congrArg (insert a) hR3_eq
    have hL_H : ∃ L_H : List (PathPiece H), IsCleanDecomp H L_H ∧ endCount L_H a = 0 := by
      by_cases h2 : H.Adj b c ∨ H.Adj b d ∨ H.Adj c d
      · have hab_ne : a ≠ b := (Finset.mem_erase.mp (hR3_eq.symm ▸ (by simp : b ∈ ({b, c, d} : Finset W)))).1.symm
        have hac_ne : a ≠ c := (Finset.mem_erase.mp (hR3_eq.symm ▸ (by simp : c ∈ ({b, c, d} : Finset W)))).1.symm
        have had_ne : a ≠ d := (Finset.mem_erase.mp (hR3_eq.symm ▸ (by simp : d ∈ ({b, c, d} : Finset W)))).1.symm
        obtain ⟨p, q, r, hpq, hpa, hqa, hra, hpr, hqr, hperm⟩ :
            ∃ p q r : W, H.Adj p q ∧ p ≠ a ∧ q ≠ a ∧ r ≠ a ∧ p ≠ r ∧ q ≠ r ∧
              C1OrderedEvenMatching.evenVerts H = {a, p, q, r} := by
          rcases h2 with h | h | h
          · exact ⟨b, c, d, h, hab_ne.symm, hac_ne.symm, had_ne.symm, hbd, hcd, hVE_H4⟩
          · exact ⟨b, d, c, h, hab_ne.symm, had_ne.symm, hac_ne.symm, hbc, hcd.symm, by rw [hVE_H4]; ext u; simp [or_comm]⟩
          · exact ⟨c, d, b, h, hac_ne.symm, had_ne.symm, hab_ne.symm, hbc.symm, hbd.symm, by rw [hVE_H4]; ext u; simp [or_comm, or_left_comm]⟩
        have hp_ev : Even (H.degree p) := (Finset.mem_filter.mp (show p ∈ C1OrderedEvenMatching.evenVerts H by rw [hperm]; simp)).2
        have hq_ev : Even (H.degree q) := (Finset.mem_filter.mp (show q ∈ C1OrderedEvenMatching.evenVerts H by rw [hperm]; simp)).2
        set H2 := delEdges H {s(p, q)}
        obtain ⟨hdp, hdq, hdo2⟩ := degree_delSingle H hpq
        change H2.degree p + 1 = H.degree p at hdp; change H2.degree q + 1 = H.degree q at hdq
        change ∀ w : W, w ≠ p → w ≠ q → H2.degree w = H.degree w at hdo2
        have hVE_H2 : C1OrderedEvenMatching.evenVerts H2 = {r, a} := by
          ext w; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          by_cases hwp : w = p
          · subst w; have : ¬ Even (H2.degree p) := by rcases hp_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
            simp [this, hpr, hpa]
          · by_cases hwq : w = q
            · subst w; have : ¬ Even (H2.degree q) := by rcases hq_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
              simp [this, hqr, hqa]
            · rw [hdo2 w hwp hwq]
              have hm : Even (H.degree w) ↔ w ∈ ({a, p, q, r} : Finset W) := by
                rw [← hperm]; simp [C1OrderedEvenMatching.evenVerts]
              rw [hm]; simp [hwp, hwq, or_comm]
        have hr_pos : 0 < H2.degree r := by
          rw [hdo2 r hpr.symm hqr.symm]
          have hr_notxy : r ≠ x ∧ r ≠ y := by
            have hm : r ∈ C1OrderedEvenMatching.evenVerts B \ {x, y} := hVE_H ▸ (show r ∈ C1OrderedEvenMatching.evenVerts H by rw [hperm]; simp)
            have h := (Finset.mem_sdiff.mp hm).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
          rw [hdo r hr_notxy.1 hr_notxy.2]; have := min_deg_ge_two h2c r; omega
        obtain ⟨L2, hclean2, _, _, heca2⟩ := clean_even_g_two_choose_two H2 heven hra hVE_H2 hr_pos
        obtain ⟨L1, hclean1, hec1⟩ := prepend_edge_clean hpq hp_ev hq_ev hclean2
        exact ⟨L1, hclean1, by rw [hec1 a hpa.symm hqa.symm, heca2]⟩
      · -- `{b, c, d}` independent in `H` ⇒ `H[V_E(H)]` is a star centered at `a` ⇒ `IsEvenForest H`!
        push Not at h2
        have hfor : IsEvenForest H := by
          have hedge_a : ∀ u v : W, (evenSubgraph H).Adj u v → u = a ∨ v = a := by
            intro u v huv
            have hu : u ∈ ({a, b, c, d} : Finset W) := hVE_H4 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩
            have hv : v ∈ ({a, b, c, d} : Finset W) := hVE_H4 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · rcases hv with rfl | rfl | rfl | rfl
              · exact Or.inr rfl
              · exact absurd huv.1 (H.loopless.irrefl _)
              · exact absurd huv.1 h2.1
              · exact absurd huv.1 h2.2.1
            · rcases hv with rfl | rfl | rfl | rfl
              · exact Or.inr rfl
              · exact absurd huv.1.symm h2.1
              · exact absurd huv.1 (H.loopless.irrefl _)
              · exact absurd huv.1 h2.2.2
            · rcases hv with rfl | rfl | rfl | rfl
              · exact Or.inr rfl
              · exact absurd huv.1.symm h2.2.1
              · exact absurd huv.1.symm h2.2.2
              · exact absurd huv.1 (H.loopless.irrefl _)
          intro v p hp
          have hge3 : 3 ≤ p.length := hp.three_le_length
          have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
          have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
          have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
          have hnd := hp.support_nodup
          have htail_get : ∀ i : ℕ, (hi : i < p.length) →
              p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
            intro i hi; rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
          have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j → p.getVert (i + 1) ≠ p.getVert (j + 1) := by
            intro i j hi hj hij heqv
            have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
            have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
            exact hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
              (by simpa only [htail_get i hi, htail_get j hj] using heqv)))
          have hget0 : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
          rcases hedge_a _ _ hadj01 with h0 | h1
          · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0.trans h.symm)
            rcases hedge_a _ _ hadj12 with h1' | h2'
            · exact h1ne h1'
            · exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
                (by simpa [show p.length - 1 + 1 = p.length by omega] using h2'.trans (h0.symm.trans hget0))
          · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1.trans h.symm)
            rcases hedge_a _ _ hadj23 with h2' | h3
            · exact h2ne h2'
            · by_cases hlen3 : p.length = 3
              · exact hadj01.1.ne ((hlen3 ▸ hget0).trans (h1.trans h3.symm).symm)
              · exact hne_get 0 2 (by omega) (by omega) (by omega) (h1.trans h3.symm)
        obtain ⟨L_H, hclean_H, hhalf_H⟩ := Erdos583.C5TriFreeCactusPTree.halfClean_of_evenForest H hfor {a} (fun w hw => by
          rw [Finset.mem_singleton] at hw; subst hw; exact (Finset.mem_filter.mp ha_H).2)
        have ha_notS : a ∉ evenSupport H L_H := fun hm => by
          have : ({a} ∩ evenSupport H L_H) = {a} := by ext u; simp only [Finset.mem_inter, Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hm⟩⟩
          rw [this, Finset.card_singleton] at hhalf_H; omega
        have heca : endCount L_H a = 0 := by
          rcases hclean_H.2.2 a (Finset.mem_filter.mp ha_H).2 with h0 | h2
          · exact h0
          · exfalso; exact ha_notS (mem_evenSupport.mpr ⟨(Finset.mem_filter.mp ha_H).2, h2⟩)
        exact ⟨L_H, hclean_H, heca⟩
    obtain ⟨L_H, hclean_H, heca⟩ := hL_H
    obtain ⟨L, hclean, hec_eq⟩ := prepend_edge_clean hxy hx_ev hy_ev hclean_H
    refine ⟨L, hclean, ?_⟩
    have hempty : B₀ ∩ evenSupport B L = ∅ := by
      rw [hB₀_eq, Finset.eq_empty_iff_forall_notMem]; intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwa, hwS⟩
      rw [Finset.mem_singleton] at hwa; subst w
      have h2 := (mem_evenSupport.mp hwS).2; rw [hec_eq a hxa.symm hya.symm, heca] at h2; omega
    rw [hempty, Finset.card_empty]; omega
  · -- `S5` is an independent set ⇒ `B[V_E]` is a star centered at `a` ⇒ `IsEvenForest B`!
    push Not at hedge
    have hfor : IsEvenForest B := by
      have hedge_a : ∀ u v : W, (evenSubgraph B).Adj u v → u = a ∨ v = a := by
        intro u v huv
        by_cases hua : u = a
        · exact Or.inl hua
        · by_cases hva : v = a
          · exact Or.inr hva
          · exfalso
            exact hedge u (Finset.mem_erase.mpr ⟨hua, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩⟩)
              v (Finset.mem_erase.mpr ⟨hva, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩⟩) huv.1
      intro v p hp
      have hge3 : 3 ≤ p.length := hp.three_le_length
      have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
      have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
      have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
      have hnd := hp.support_nodup
      have htail_get : ∀ i : ℕ, (hi : i < p.length) →
          p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
        intro i hi; rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
      have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j → p.getVert (i + 1) ≠ p.getVert (j + 1) := by
        intro i j hi hj hij heqv
        have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
        have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
        exact hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
          (by simpa only [htail_get i hi, htail_get j hj] using heqv)))
      have hget0 : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
      rcases hedge_a _ _ hadj01 with h0 | h1
      · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0.trans h.symm)
        rcases hedge_a _ _ hadj12 with h1' | h2'
        · exact h1ne h1'
        · exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
            (by simpa [show p.length - 1 + 1 = p.length by omega] using h2'.trans (h0.symm.trans hget0))
      · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1.trans h.symm)
        rcases hedge_a _ _ hadj23 with h2' | h3
        · exact h2ne h2'
        · by_cases hlen3 : p.length = 3
          · exact hadj01.1.ne ((hlen3 ▸ hget0).trans (h1.trans h3.symm).symm)
          · exact hne_get 0 2 (by omega) (by omega) (by omega) (h1.trans h3.symm)
    obtain ⟨L, hclean, hhalf⟩ := Erdos583.C5TriFreeCactusPTree.halfClean_of_evenForest B hfor B₀ (fun w hw => (Finset.mem_filter.mp (hB₀_sub hw)).2)
    rw [hB₀_card] at hhalf; exact ⟨L, hclean, hhalf⟩

/- ## 6. Main Assembly: Unconditional `pTree_of_card_eight_six_even` -/

/-- **UNCONDITIONAL `HalfClean` for `|V(B)| = 8, |V_E(B)| = 6` (`T2Card8G6`):**
Every 2-connected graph `B` with `|V(B)| = 8` and `|V_E(B)| = 6` (ALL `Δ`, ZERO hypotheses!)
satisfies `HalfClean B`. -/
theorem halfClean_of_card_eight_six_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6) :
    Erdos583.C5TriFreeCactusPTree.HalfClean B := by
  classical
  by_cases hΔ5 : ∀ u : W, B.degree u ≤ 5
  · exact Erdos583.T2Card7PTree.halfClean_of_connected_card_ge_six_deg_le_five B h2c.2.1 (by omega) hΔ5
  push Not at hΔ5
  have hΔ6 : ∃ u : W, 6 ≤ B.degree u := by rcases hΔ5 with ⟨u, hu⟩; exact ⟨u, hu⟩
  have heven : Even (Fintype.card W) := ⟨4, by omega⟩
  have hodd_HC : ∀ B₀ : Finset W, B₀ ⊆ C1OrderedEvenMatching.evenVerts B → Odd B₀.card →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
    intro B₀ hB₀_sub hB₀_odd
    have hle6 : B₀.card ≤ 6 := hg6 ▸ Finset.card_le_card hB₀_sub
    have h135 : B₀.card = 1 ∨ B₀.card = 3 ∨ B₀.card = 5 := by rcases hB₀_odd with ⟨k, hk⟩; omega
    rcases h135 with h1 | h3 | h5
    · rw [h1]; exact halfCleanAt_card8_g6_card1 hcard h2c hg6 hB₀_sub h1
    · rw [h3]; exact halfCleanAt_card8_g6_card3 hcard h2c hg6 hΔ6 hB₀_sub h3
    · have hcomp1 : (C1OrderedEvenMatching.evenVerts B \ B₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset hB₀_sub, hg6, h5]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcomp1
      have hwE : w ∈ C1OrderedEvenMatching.evenVerts B :=
        (Finset.mem_sdiff.mp (hw_eq.symm ▸ Finset.mem_singleton_self w)).1
      have hwNot : w ∉ B₀ :=
        (Finset.mem_sdiff.mp (hw_eq.symm ▸ Finset.mem_singleton_self w)).2
      obtain ⟨L, hclean, hlen, hecw⟩ := hasCleanAtTwo_card8_g6 B hcard h2c hg6 hwE
      have hS_le3 : 2 * (evenSupport B L).card ≤ 6 :=
        hg6 ▸ two_mul_evenSupport_le_of_clean_len heven hclean (by omega)
      have hwS : w ∈ evenSupport B L := mem_evenSupport.mpr ⟨(Finset.mem_filter.mp hwE).2, hecw⟩
      have hsub : B₀ ∩ evenSupport B L ⊆ (evenSupport B L).erase w := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => hwNot (h ▸ (Finset.mem_inter.mp hu).1), (Finset.mem_inter.mp hu).2⟩
      have hcard_le : (B₀ ∩ evenSupport B L).card ≤ (evenSupport B L).card - 1 := by
        have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hwS] at h1; exact h1
      exact ⟨L, hclean, by omega⟩
  intro B₀ hB₀_ev
  have hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hB₀_ev u hu⟩
  rcases Nat.even_or_odd B₀.card with hB₀_even | hB₀_odd
  · by_cases h0 : B₀.card = 0
    · obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by omega : 0 < (C1OrderedEvenMatching.evenVerts B).card)
      obtain ⟨L, hclean, _, _⟩ := hasCleanAtTwo_card8_g6 B hcard h2c hg6 hwE
      have hBe : B₀ = ∅ := Finset.card_eq_zero.mp h0
      exact ⟨L, hclean, by simp [hBe]⟩
    · obtain ⟨a, haB⟩ := Finset.card_pos.mp (by omega : 0 < B₀.card)
      have hsub' : B₀.erase a ⊆ C1OrderedEvenMatching.evenVerts B := (Finset.erase_subset a B₀).trans hB₀_sub
      have hcard' : (B₀.erase a).card + 1 = B₀.card := Finset.card_erase_add_one haB
      have hodd' : Odd (B₀.erase a).card := by rcases hB₀_even with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      obtain ⟨L, hclean, hhalf'⟩ := hodd_HC (B₀.erase a) hsub' hodd'
      have hsub_inter : B₀ ∩ evenSupport B L ⊆ insert a ((B₀.erase a) ∩ evenSupport B L) := by
        intro u hu; rcases Finset.mem_inter.mp hu with ⟨huB, huS⟩
        by_cases hua : u = a
        · rw [hua]; exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hua, huB⟩, huS⟩)
      have hle := (Finset.card_le_card hsub_inter).trans (Finset.card_insert_le _ _)
      rcases hB₀_even with ⟨k, hk⟩
      exact ⟨L, hclean, by omega⟩
  · exact hodd_HC B₀ hB₀_sub hB₀_odd

/-- **UNCONDITIONAL `|V(B)| = 8, |V_E(B)| = 6` THEOREM (`T2Card8G6`):**
Every 2-connected graph `B` with `|V(B)| = 8` and `|V_E(B)| = 6` (ALL `Δ`, ZERO hypotheses!)
satisfies `PTree B`. -/
theorem pTree_of_card_eight_six_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hg6 : (C1OrderedEvenMatching.evenVerts B).card = 6) :
    PTree B :=
  pTree_of_halfClean_twoConnected B h2c (halfClean_of_card_eight_six_even B hcard h2c hg6)

end Erdos583.T2Card8G6
