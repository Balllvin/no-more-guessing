import T2Card8PTree
import T2AllG4PTree
import T2Card9G5
import T2Card9G7
import T2Card9AllEven

/-!
# Extended H2/Small-Block Reduction FINAL (`T2Card9PTree`): Unconditional `PTree B` for ALL 2-Connected `|V(B)| ≤ 9`

Combines:
- Milestone 4A (`T2AllG4PTree`: ALL `n`, ALL `Δ`, `|V_E(B)| ≤ 4`),
- Milestone 4B modules (`T2Card9G5`, `T2Card9G7`, `T2Card9AllEven` for `|V(B)| = 9, |V_E(B)| ∈ {5, 7, 9}`),
- Milestone 3 (`T2Card8PTree`: ALL `|V(B)| ≤ 8`), and
- Delta<=5 stage (`Erdos583R2H1Final`: ALL `Δ(B) ≤ 5`),

to prove **with ZERO hypotheses** (strictly `[propext, Classical.choice, Quot.sound]`):
- `pTree_of_card_nine`: EVERY 2-connected `9`-vertex graph `B` (ALL `Δ`, ALL `|V_E(B)| ∈ {1, 3, 5, 7, 9}`)
  satisfies `PTree B`.
- `pTree_of_card_le_nine`: EVERY 2-connected finite simple graph `B` with `|V(B)| ≤ 9` (ALL `Δ`)
  satisfies `PTree B`.
- `pTree_of_twoConnected_of_card_ge_ten_deg_ge_six_g_ge_five`: Reduces ALL 2-connected `PTree B`
  (and hence full `Erdos583.erdos_583` via `Erdos583R2H1Final` + `OMA.R_Erdos583_erdos_583_R2.main`)
  SOLELY to 2-connected blocks with **`|V(B)| ≥ 10 ∧ Δ(B) ≥ 6 ∧ |V_E(B)| ≥ 5`**!
-/

namespace Erdos583.T2Card9PTree

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C1OrderedEvenMatching

/-- Handshaking parity: on a graph with an odd number of vertices, `|V_E(B)|` is odd. -/
private lemma odd_card_evenVerts_of_odd_card {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (hodd : Odd (Fintype.card W)) :
    Odd (C1OrderedEvenMatching.evenVerts B).card := by
  classical
  have hsum : Even (∑ v : W, B.degree v) := by
    rw [B.sum_degrees_eq_twice_card_edges]; exact ⟨B.edgeFinset.card, by omega⟩
  have hodd_card : Even (Finset.univ.filter (fun v : W => Odd (B.degree v))).card := by
    have hmod : (∑ v : W, B.degree v) % 2 =
        (Finset.univ.filter (fun v : W => Odd (B.degree v))).card % 2 := by
      have h1 : ∀ S : Finset W, (∑ v ∈ S, B.degree v) % 2 =
          (S.filter (fun v => Odd (B.degree v))).card % 2 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.filter_insert]
          by_cases hxo : Odd (B.degree x)
          · rw [if_pos hxo, Finset.card_insert_of_notMem (by simp [hx])]
            rcases hxo with ⟨k, hk⟩; omega
          · rw [if_neg hxo]
            have hxe : Even (B.degree x) := Nat.not_odd_iff_even.mp hxo
            rcases hxe with ⟨k, hk⟩; omega
      exact h1 Finset.univ
    rcases hsum with ⟨k, hk⟩
    exact Nat.even_iff.mpr (by omega)
  have hpart : (C1OrderedEvenMatching.evenVerts B).card +
      (Finset.univ.filter (fun v : W => Odd (B.degree v))).card = Fintype.card W := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun v : W => Even (B.degree v))
    rw [Finset.card_univ] at h1
    have heq_f : Finset.univ.filter (fun v : W => ¬Even (B.degree v)) =
        Finset.univ.filter (fun v : W => Odd (B.degree v)) := by
      ext v; simp [Nat.not_even_iff_odd]
    rw [heq_f] at h1; exact h1
  rcases hodd with ⟨a, ha⟩
  rcases hodd_card with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

/-- **UNCONDITIONAL `|V(B)| = 9` THEOREM (`pTree_of_card_nine`):**
EVERY 2-connected finite simple graph `B` with `|V(B)| = 9` (ALL `Δ`, ZERO hypotheses!)
satisfies **FULL `PTree B`**! -/
theorem pTree_of_card_nine {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9) :
    PTree B := by
  have hodd_g : Odd (C1OrderedEvenMatching.evenVerts B).card :=
    odd_card_evenVerts_of_odd_card B ⟨4, by omega⟩
  have hle9 : (C1OrderedEvenMatching.evenVerts B).card ≤ 9 :=
    hcard ▸ Finset.card_le_univ _
  have hcases : (C1OrderedEvenMatching.evenVerts B).card ≤ 4 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 5 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 7 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 9 := by
    rcases hodd_g with ⟨k, hk⟩; omega
  rcases hcases with hle4 | hg5 | hg7 | hg9
  · exact Erdos583.T2AllG4PTree.pTree_of_evenVerts_card_le_four B h2c hle4
  · exact Erdos583.T2Card9G5.pTree_of_card_nine_g5 B h2c hcard hg5
  · exact Erdos583.T2Card9G7.pTree_of_card_nine_g7 B h2c hcard hg7
  · have huniv : C1OrderedEvenMatching.evenVerts B = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hg9, hcard])
    have hall_ev : ∀ v : W, Even (B.degree v) := fun v => by
      have hv : v ∈ C1OrderedEvenMatching.evenVerts B := huniv.symm ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    exact Erdos583.T2Card9AllEven.pTree_of_allEven_card_nine B h2c hcard hall_ev

/-- **MAIN MILESTONE 4B THEOREM (`pTree_of_card_le_nine`):**
EVERY 2-connected finite simple graph `B` with `|V(B)| ≤ 9` (ALL `Δ`, ZERO hypotheses!)
satisfies **FULL `PTree B`**! -/
theorem pTree_of_card_le_nine {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W ≤ 9) :
    PTree B := by
  by_cases h9 : Fintype.card W = 9
  · exact pTree_of_card_nine B h2c h9
  · exact Erdos583.T2Card8PTree.pTree_of_card_le_eight B h2c (by omega)

/-- **NEW `R2.H2` FRONTIER (`|V(B)| ≥ 10 ∧ Δ(B) ≥ 6 ∧ |V_E(B)| ≥ 5`):**
Given any `PTree` proof for 2-connected blocks with `|V(B)| ≥ 10`, `Δ(B) ≥ 6`, and `|V_E(B)| ≥ 5`,
EVERY 2-connected block `B` satisfies `PTree B`! -/
theorem pTree_of_twoConnected_of_card_ge_ten_deg_ge_six_g_ge_five
    (hH2_ge10 : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (B : SimpleGraph W) [DecidableRel B.Adj],
      IsTwoConnected B →
      10 ≤ Fintype.card W →
      (∃ v : W, 6 ≤ B.degree v) →
      5 ≤ (C1OrderedEvenMatching.evenVerts B).card →
      PTree B)
    {W : Type} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) :
    PTree B := by
  by_cases hle9 : Fintype.card W ≤ 9
  · exact pTree_of_card_le_nine B h2c hle9
  · by_cases hg4 : (C1OrderedEvenMatching.evenVerts B).card ≤ 4
    · exact Erdos583.T2AllG4PTree.pTree_of_evenVerts_card_le_four B h2c hg4
    · by_cases hΔ5 : ∀ v : W, B.degree v ≤ 5
      · exact Erdos583.R2H1Final.erdos_583_R2_H1 B h2c hΔ5
      · push Not at hΔ5
        exact hH2_ge10 B h2c (by omega) hΔ5 (by omega)

end Erdos583.T2Card9PTree
