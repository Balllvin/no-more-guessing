import T2Card7PTree
import T2EvenG4PTree
import T2Card8G6
import T2Card8AllEven

/-!
# Extended H2/Small-Block Reduction FINAL (`T2Card8PTree`): Unconditional `PTree B` for ALL 2-Connected `|V(B)| ≤ 8`

Combines the four unconditional Milestone 3 modules with Milestone 2 (`T2Card7PTree`) and Delta<=5 stage
(`Erdos583R2H1Final`) to prove **with ZERO hypotheses** (`[propext, Classical.choice, Quot.sound]`):
- `pTree_of_card_eight`: EVERY 2-connected 8-vertex graph `B` (ALL `Δ`, ALL `|V_E(B)| ∈ {0,2,4,6,8}`)
  satisfies `PTree B`.
- `pTree_of_card_le_eight`: EVERY 2-connected finite simple graph `B` with `|V(B)| ≤ 8` (ALL `Δ`)
  satisfies `PTree B`.
- `pTree_of_twoConnected_of_card_ge_nine_deg_ge_six`: Reduces ALL 2-connected `PTree B` (and hence
  full `Erdos583.erdos_583` via `Erdos583R2H1Final`) SOLELY to 2-connected blocks with
  **`|V(B)| ≥ 9` AND `Δ(B) ≥ 6`**!
-/

namespace Erdos583.T2Card8PTree

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C1OrderedEvenMatching

/-- Handshaking parity: on a graph with an even number of vertices, `|V_E(B)|` is even. -/
private lemma even_card_evenVerts_of_even_card {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (heven : Even (Fintype.card W)) :
    Even (C1OrderedEvenMatching.evenVerts B).card := by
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
  rcases heven with ⟨a, ha⟩
  rcases hodd_card with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

/-- **UNCONDITIONAL `|V(B)| = 8` THEOREM (`pTree_of_card_eight`):**
EVERY 2-connected finite simple graph `B` with `|V(B)| = 8` (ALL `Δ`, ZERO hypotheses!)
satisfies **FULL `PTree B`**! -/
theorem pTree_of_card_eight {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 8) :
    PTree B := by
  have hev_g : Even (C1OrderedEvenMatching.evenVerts B).card :=
    even_card_evenVerts_of_even_card B ⟨4, by omega⟩
  have hle8 : (C1OrderedEvenMatching.evenVerts B).card ≤ 8 :=
    hcard ▸ Finset.card_le_univ _
  have hcases : (C1OrderedEvenMatching.evenVerts B).card ≤ 2 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 4 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 6 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 8 := by
    rcases hev_g with ⟨k, hk⟩; omega
  rcases hcases with hle2 | hg4 | hg6 | hg8
  · exact Erdos583.T2EvenG4PTree.pTree_of_evenVerts_card_le_two B h2c hle2
  · exact Erdos583.T2EvenG4PTree.pTree_of_card_eight_four_even B hcard h2c hg4
  · exact Erdos583.T2Card8G6.pTree_of_card_eight_six_even B hcard h2c hg6
  · have huniv : C1OrderedEvenMatching.evenVerts B = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hg8, hcard])
    have hall_ev : ∀ v : W, Even (B.degree v) := fun v => by
      have hv : v ∈ C1OrderedEvenMatching.evenVerts B := huniv.symm ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    exact Erdos583.T2Card8AllEven.pTree_of_allEven_card_eight B hcard h2c hall_ev

/-- **MAIN MILESTONE 3 THEOREM (`pTree_of_card_le_eight`):**
EVERY 2-connected finite simple graph `B` with `|V(B)| ≤ 8` (ALL `Δ`, ZERO hypotheses!)
satisfies **FULL `PTree B`**! -/
theorem pTree_of_card_le_eight {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W ≤ 8) :
    PTree B := by
  by_cases h8 : Fintype.card W = 8
  · exact pTree_of_card_eight B h2c h8
  · exact Erdos583.T2Card7PTree.pTree_of_card_le_seven B h2c (by omega)

/-- **NEW `R2.H2` FRONTIER (`|V(B)| ≥ 9` AND `Δ(B) ≥ 6`):**
Given any `PTree` proof for 2-connected blocks with `|V(B)| ≥ 9` and `∃ v, 6 ≤ B.degree v`,
EVERY 2-connected block `B` satisfies `PTree B`! -/
theorem pTree_of_twoConnected_of_card_ge_nine_deg_ge_six
    (hH2_ge9 : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (B : SimpleGraph W) [DecidableRel B.Adj],
      IsTwoConnected B → 9 ≤ Fintype.card W → (∃ v : W, 6 ≤ B.degree v) → PTree B)
    {W : Type} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) :
    PTree B := by
  by_cases hle8 : Fintype.card W ≤ 8
  · exact pTree_of_card_le_eight B h2c hle8
  · by_cases hΔ5 : ∀ v : W, B.degree v ≤ 5
    · exact Erdos583.R2H1Final.erdos_583_R2_H1 B h2c hΔ5
    · push Not at hΔ5
      exact hH2_ge9 B h2c (by omega) hΔ5

end Erdos583.T2Card8PTree
