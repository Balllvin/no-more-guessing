import C5K4

/-!
# Erdős Problem 583 — `PTree` for 2-Even-Vertex Blocks & Unconditional `n_even ∉ {0, 2}` Reduction (Coworker 5)

Compact, zero-sorry, zero-warning glue module built on `C5K4` (`C5BlockReduction` + `C5BlockExt`):
1. `pTree_of_two_even_decomp`: Given path decompositions `L₁` (`e_a = 2, e_b = 0`, others `1`)
   and `L₂` (`e_b = 2, e_a = 0`, others `1`) of a connected graph `B` (`|V| ≥ 3`) with `a ≠ b`,
   proves `PTree B` in full (using `exists_split_at_internal` at `b` when `y ∉ {a, b}` and
   `t a = t b = 2`).
2. `erdos_583_of_pTree_twoConnected_ge_five_no_g0_g2`:
   Plugs directly into Coworker 4 & Coworker 6's unconditional `g = 0` (`AllOdd`) and `g = 2`
   (`TwoEven`) path decomposition theorems — eliminating `Lovasz1968` completely and reducing
   ALL of `Erdos583.erdos_583` to `PTree B` ONLY for 2-connected `B : SimpleGraph (Fin k)`
   with `5 ≤ k` and `n_even B = 1 ∨ 3 ≤ n_even B`!
3. `erdos_583_of_pTree_twoConnected_ge_five_g_ge_three`:
   Same reduction when `g = 1` (`OneEven`) is also supplied, reducing ALL of `Erdos583.erdos_583`
   to `PTree B` ONLY for 2-connected `B : SimpleGraph (Fin k)` with `5 ≤ k` and **`3 ≤ n_even B`**!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction Erdos583.C5BlockExt Erdos583.C5K4

namespace Erdos583.C5G2PTree

/-! ## 1. `PTree` for Graphs with Exactly Two Even-Degree Vertices (`g = 2`) -/

/-- Helper for the root-at-even-vertex case (`y = a`) of `pTree_of_two_even_decomp`. -/
private lemma pTree_at_even_root {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} (hcard : 3 ≤ Fintype.card W)
    {a b : W} (hab : a ≠ b)
    {L₁ L₂ : List (PathPiece B)}
    (hL₁ : IsPathListDecomp B L₁)
    (hL₁a : endCount L₁ a = 2) (hL₁b : endCount L₁ b = 0)
    (hL₁o : ∀ v, v ≠ a → v ≠ b → endCount L₁ v = 1)
    (hL₂ : IsPathListDecomp B L₂)
    (hL₂a : endCount L₂ a = 0) (hL₂b : endCount L₂ b = 2)
    (hL₂o : ∀ v, v ≠ a → v ≠ b → endCount L₂ v = 1)
    (t : W → ℕ) (ht : ∀ v, v ≠ a → t v ≤ 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase a, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L a + (∑ v ∈ Finset.univ.erase a, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card W + 1 := by
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hrest_card : ((Finset.univ.erase a).erase b).card = Fintype.card W - 2 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ]
    omega
  have hrest_le : ∀ (L : List (PathPiece B)),
      (∀ v, v ≠ a → v ≠ b → endCount L v = 1) →
      ∑ v ∈ (Finset.univ.erase a).erase b, Nat.dist (endCount L v) (t v) ≤ Fintype.card W - 2 := by
    intro L hLo
    calc ∑ v ∈ (Finset.univ.erase a).erase b, Nat.dist (endCount L v) (t v)
        ≤ ∑ _v ∈ (Finset.univ.erase a).erase b, 1 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
            have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
            have htv : t v ≤ 2 := ht v hva
            rw [hLo v hva hvb]; unfold Nat.dist; omega
      _ = ((Finset.univ.erase a).erase b).card := by simp
      _ = Fintype.card W - 2 := hrest_card
  have htb : t b ≤ 2 := ht b hab.symm
  by_cases htb2 : t b = 2
  · refine ⟨L₂, hL₂, ?_, ?_⟩ <;>
    · rw [← Finset.add_sum_erase (Finset.univ.erase a)
        (fun v => Nat.dist (endCount L₂ v) (t v)) hb_mem]
      have h1 := hrest_le L₂ hL₂o
      rw [hL₂b, htb2]
      simp only [Nat.dist_self, zero_add]
      try rw [hL₂a]
      omega
  · refine ⟨L₁, hL₁, ?_, ?_⟩ <;>
    · rw [← Finset.add_sum_erase (Finset.univ.erase a)
        (fun v => Nat.dist (endCount L₁ v) (t v)) hb_mem]
      have h1 := hrest_le L₁ hL₁o
      have hdb : Nat.dist (endCount L₁ b) (t b) ≤ 1 := by rw [hL₁b]; unfold Nat.dist; omega
      try rw [hL₁a]
      omega

/-- **`PTree` for Connected Graphs with Two Even-Degree Vertices (`g = 2`):**
Given path decompositions `L₁` (`e_a = 2, e_b = 0`, others `1`) and `L₂` (`e_b = 2, e_a = 0`,
others `1`) of a connected graph `B` on `≥ 3` vertices (`a ≠ b`), `PTree B` holds unconditionally! -/
theorem pTree_of_two_even_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) (hB : B.Connected) (hcard : 3 ≤ Fintype.card W)
    {a b : W} (hab : a ≠ b)
    (hL₁_ex : ∃ L₁ : List (PathPiece B), IsPathListDecomp B L₁ ∧
      endCount L₁ a = 2 ∧ endCount L₁ b = 0 ∧ ∀ v, v ≠ a → v ≠ b → endCount L₁ v = 1)
    (hL₂_ex : ∃ L₂ : List (PathPiece B), IsPathListDecomp B L₂ ∧
      endCount L₂ b = 2 ∧ endCount L₂ a = 0 ∧ ∀ v, v ≠ a → v ≠ b → endCount L₂ v = 1) :
    PTree B := by
  rcases hL₁_ex with ⟨L₁, hL₁, hL₁a, hL₁b, hL₁o⟩
  rcases hL₂_ex with ⟨L₂, hL₂, hL₂b, hL₂a, hL₂o⟩
  intro y t ht
  by_cases hya : y = a
  · subst hya
    exact pTree_at_even_root hcard hab hL₁ hL₁a hL₁b hL₁o hL₂ hL₂a hL₂b hL₂o t ht
  · by_cases hyb : y = b
    · subst hyb
      exact pTree_at_even_root hcard hab.symm hL₂ hL₂b hL₂a
        (fun v h1 h2 => hL₂o v h2 h1) hL₁ hL₁b hL₁a (fun v h1 h2 => hL₁o v h2 h1) t ht
    · -- Case y ∉ {a, b}: split sum at a and b; remaining n - 3 vertices contribute ≤ n - 3!
      have ha_mem : a ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨Ne.symm hya, Finset.mem_univ a⟩
      have hb_mem : b ∈ (Finset.univ.erase y).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨Ne.symm hyb, Finset.mem_univ b⟩⟩
      have hrest_card : (((Finset.univ.erase y).erase a).erase b).card = Fintype.card W - 3 := by
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
          Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        omega
      have hsum_split : ∀ (L : List (PathPiece B)),
          (∀ v, v ≠ a → v ≠ b → endCount L v = 1) →
          ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
            Nat.dist (endCount L a) (t a) + Nat.dist (endCount L b) (t b) +
              (Fintype.card W - 3) := by
        intro L hLo
        rw [← Finset.add_sum_erase (Finset.univ.erase y)
          (fun v => Nat.dist (endCount L v) (t v)) ha_mem]
        rw [← Finset.add_sum_erase ((Finset.univ.erase y).erase a)
          (fun v => Nat.dist (endCount L v) (t v)) hb_mem]
        have hrest : ∑ v ∈ ((Finset.univ.erase y).erase a).erase b,
            Nat.dist (endCount L v) (t v) ≤ Fintype.card W - 3 := by
          calc ∑ v ∈ ((Finset.univ.erase y).erase a).erase b, Nat.dist (endCount L v) (t v)
              ≤ ∑ _v ∈ ((Finset.univ.erase y).erase a).erase b, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
                  have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
                  have hvy : v ≠ y :=
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))).1
                  have htv : t v ≤ 2 := ht v hvy
                  rw [hLo v hva hvb]; unfold Nat.dist; omega
            _ = (((Finset.univ.erase y).erase a).erase b).card := by simp
            _ = Fintype.card W - 3 := hrest_card
        omega
      have hta : t a ≤ 2 := ht a (Ne.symm hya)
      have htb : t b ≤ 2 := ht b (Ne.symm hyb)
      by_cases hboth2 : t a = 2 ∧ t b = 2
      · -- Split L₁ at internal vertex b (since B is connected and b ≠ a, b has a neighbor u)!
        have hex_nbr : ∃ u : W, B.Adj b u := by
          obtain ⟨q⟩ := hB b a
          cases q with
          | nil => exact absurd rfl hab.symm
          | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
        rcases hex_nbr with ⟨u, hbu⟩
        obtain ⟨L₃, hL₃, hL₃b, hL₃v⟩ := exists_split_at_internal hL₁ hbu hL₁b
        have hL₃a : endCount L₃ a = 2 := by rw [hL₃v a hab, hL₁a]
        have hL₃o : ∀ v, v ≠ a → v ≠ b → endCount L₃ v = 1 := fun v h1 h2 => by
          rw [hL₃v v h2, hL₁o v h1 h2]
        have hL₃y : endCount L₃ y = 1 := hL₃o y hya hyb
        have hle := hsum_split L₃ hL₃o
        rw [hL₃a, hL₃b, hboth2.1, hboth2.2] at hle
        simp only [Nat.dist_self, zero_add] at hle
        refine ⟨L₃, hL₃, ?_, ?_⟩ <;> omega
      · by_cases hle_ab : t a ≤ t b
        · have hle := hsum_split L₂ hL₂o
          have hL₂y : endCount L₂ y = 1 := hL₂o y hya hyb
          have hpair : Nat.dist (endCount L₂ a) (t a) + Nat.dist (endCount L₂ b) (t b) ≤ 2 := by
            rw [hL₂a, hL₂b]; unfold Nat.dist; omega
          refine ⟨L₂, hL₂, ?_, ?_⟩ <;> omega
        · have hle := hsum_split L₁ hL₁o
          have hL₁y : endCount L₁ y = 1 := hL₁o y hya hyb
          have hpair : Nat.dist (endCount L₁ a) (t a) + Nat.dist (endCount L₁ b) (t b) ≤ 2 := by
            rw [hL₁a, hL₁b]; unfold Nat.dist; omega
          refine ⟨L₁, hL₁, ?_, ?_⟩ <;> omega

/-! ## 2. Clean Hypotheses & Grand Unconditional-Style Reductions -/

/-- The `g = 0` (all-odd-degree) path decomposition theorem on `SimpleGraph (Fin k)`
(matches Coworker 4 & Coworker 6's unconditional `lovasz_all_odd`). -/
def AllOddDecompProp : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
    (∀ v : Fin k, Odd (B.degree v)) →
    ∃ D : Finset B.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition B D ∧
      D.card ≤ k / 2

/-- The `g = 1` (single even-degree vertex) path decomposition theorem on `SimpleGraph (Fin k)`. -/
def OneEvenDecompProp : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
    B.Connected → 3 ≤ k →
    (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card = 1 →
    ∃ D : Finset B.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition B D ∧
      D.card ≤ k / 2

/-- The `g = 2` (two even-degree vertices) exact-endpoint path decomposition theorem on
`SimpleGraph (Fin k)` (matches Coworker 4 & Coworker 6's unconditional `path_decomp_two_even`). -/
def TwoEvenDecompProp : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
    B.Connected →
    ∀ (a b : Fin k), a ≠ b →
    Even (B.degree a) → Even (B.degree b) →
    (∀ v : Fin k, v ≠ a → v ≠ b → Odd (B.degree v)) →
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L a = 2 ∧
      endCount L b = 0 ∧
      ∀ v : Fin k, v ≠ a → v ≠ b → endCount L v = 1

/-- Helper: given `AllOddDecompProp`, every all-odd `B : SimpleGraph (Fin k)` satisfies `PTree B`. -/
lemma pTree_of_allOddProp (hAllOdd : AllOddDecompProp) {k : ℕ}
    (B : SimpleGraph (Fin k)) [DecidableRel B.Adj]
    (hodd : ∀ v : Fin k, Odd (B.degree v)) : PTree B := by
  obtain ⟨D, hP, hD, hCard⟩ := hAllOdd k B hodd
  obtain ⟨L, hL, hlen⟩ := pathListDecomp_of_finset hP hD
  exact pTree_of_all_odd_decomp B hodd hL (le_trans hlen (by simpa using hCard))

/-- Helper: given `TwoEvenDecompProp`, every connected `B : SimpleGraph (Fin k)` (`k ≥ 3`)
with exactly 2 even-degree vertices satisfies `PTree B`. -/
lemma pTree_of_twoEvenProp (hTwoEven : TwoEvenDecompProp) {k : ℕ}
    (B : SimpleGraph (Fin k)) [DecidableRel B.Adj]
    (hB : B.Connected) (hk : 3 ≤ k)
    (h2 : (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card = 2) : PTree B := by
  obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
  have ha_mem : a ∈ Finset.univ.filter (fun v : Fin k => Even (B.degree v)) := by
    rw [hab_eq]; simp
  have hb_mem : b ∈ Finset.univ.filter (fun v : Fin k => Even (B.degree v)) := by
    rw [hab_eq]; simp
  have ha_ev : Even (B.degree a) := (Finset.mem_filter.mp ha_mem).2
  have hb_ev : Even (B.degree b) := (Finset.mem_filter.mp hb_mem).2
  have ho : ∀ v : Fin k, v ≠ a → v ≠ b → Odd (B.degree v) := by
    intro v hva hvb
    rw [← Nat.not_even_iff_odd]
    intro hev
    have hm : v ∈ Finset.univ.filter (fun u : Fin k => Even (B.degree u)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩
    rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> [exact hva rfl; exact hvb rfl]
  have hL₂ : ∃ L₂ : List (PathPiece B), IsPathListDecomp B L₂ ∧
      endCount L₂ b = 2 ∧ endCount L₂ a = 0 ∧
      ∀ v : Fin k, v ≠ a → v ≠ b → endCount L₂ v = 1 := by
    obtain ⟨L₂, h1, h2, h3, h4⟩ :=
      hTwoEven k B hB b a hab.symm hb_ev ha_ev (fun v h1 h2 => ho v h2 h1)
    exact ⟨L₂, h1, h2, h3, fun v hva hvb => h4 v hvb hva⟩
  exact pTree_of_two_even_decomp B hB (by rw [Fintype.card_fin]; exact hk) hab
    (hTwoEven k B hB a b hab ha_ev hb_ev ho) hL₂

/-- **Reduction eliminating `Lovasz1968`, `k ≤ 4`, `n_even = 0`, and `n_even = 2`:**
Using ONLY `AllOddDecompProp` (`g = 0`) and `TwoEvenDecompProp` (`g = 2`), ALL of
`Erdos583.erdos_583` reduces to `PTree B` for 2-connected `B : SimpleGraph (Fin k)` with
`5 ≤ k` and `n_even B = 1 ∨ 3 ≤ n_even B`! -/
theorem erdos_583_of_pTree_twoConnected_ge_five_no_g0_g2
    (hAllOdd : AllOddDecompProp)
    (hTwoEven : TwoEvenDecompProp)
    (hRem : ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      5 ≤ k → IsTwoConnected B →
      ((Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card = 1 ∨
       3 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card) →
      PTree B) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_pTree_twoConnected ?_
  intro k B h2c
  classical
  have hk3 : 3 ≤ k := by simpa using h2c.1
  by_cases hk_eq3 : k = 3
  · exact pTree_of_card_three B (by rw [Fintype.card_fin, hk_eq3]) h2c
  by_cases hk_eq4 : k = 4
  · subst hk_eq4; exact pTree_of_card_four B h2c
  have hk5 : 5 ≤ k := by omega
  let evCnt := (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card
  by_cases h0 : evCnt = 0
  · have hodd : ∀ v : Fin k, Odd (B.degree v) := by
      intro v
      rw [← Nat.not_even_iff_odd]
      intro hev
      have hpos : 0 < evCnt := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩⟩
      omega
    exact pTree_of_allOddProp hAllOdd B hodd
  by_cases h2 : evCnt = 2
  · exact pTree_of_twoEvenProp hTwoEven B h2c.2.1 hk3 h2
  · exact hRem k B hk5 h2c (by omega)

/-- **Full Reduction to `5 ≤ k` and `3 ≤ n_even B` (when `g = 0, 1, 2` are supplied):**
Reduces ALL of `Erdos583.erdos_583` to `PTree B` ONLY for 2-connected `B : SimpleGraph (Fin k)`
with **`5 ≤ k`** and **`3 ≤ n_even B`**! -/
theorem erdos_583_of_pTree_twoConnected_ge_five_g_ge_three
    (hAllOdd : AllOddDecompProp)
    (hOneEven : OneEvenDecompProp)
    (hTwoEven : TwoEvenDecompProp)
    (hGe3 : ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      5 ≤ k → IsTwoConnected B →
      3 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
      PTree B) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_pTree_twoConnected_ge_five_no_g0_g2 hAllOdd hTwoEven ?_
  intro k B _ hk5 h2c hcase
  rcases hcase with h1 | h3
  · have hodd_many : Fintype.card (Fin k) - 1 ≤ (oddVerts B).card := by
      have hpart : (oddVerts B).card +
          (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card = k := by
        have hcompl : Finset.univ.filter (fun v : Fin k => Even (B.degree v)) =
            Finset.univ \ oddVerts B := by
          ext v
          simp only [oddVerts, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Nat.not_odd_iff_even]
        rw [hcompl, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [Fintype.card_fin]; omega
    obtain ⟨D, hP, hD, hCard⟩ := hOneEven k B h2c.2.1 (by omega) h1
    obtain ⟨L, hL, hlen⟩ := pathListDecomp_of_finset hP hD
    exact pTree_of_at_most_one_even_decomp B h2c.2.1 (by rw [Fintype.card_fin]; omega)
      hodd_many hL (le_trans hlen (by simpa using hCard))
  · exact hGe3 k B hk5 h2c h3

end Erdos583.C5G2PTree
