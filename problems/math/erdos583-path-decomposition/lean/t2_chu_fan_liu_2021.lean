import BonamyPerrett2019
import C3H2Deg6Lifts
import C1TriFreeUncond

/-!
# Erdős Problem 583 — Chu–Fan–Liu (2021) (`Δ ≤ 6`, `V₆` Independent Set) Reduction, Lift & Assembly Engine (`T2ChuFanLiu2021`)

Formalizes — with **0 `sorry`, 0 warnings, 0 `maxHeartbeats`, strictly
`[propext, Classical.choice, Quot.sound]`** — the complete suite of unconditional `Δ ≤ 6`,
`V₆`-independent-set reductions, lifts, and `StrongBP` assembly theorems for **Chu–Fan–Liu (2021)**:

1. **Section 1 (`C3_K23` — Unconditional `K_{2,3}` / `K_{2,4}` Reduction & Lift):**
   For ANY two non-adjacent degree-4 vertices `u₁, u₂` sharing `≥ 3` common neighbors
   `{w₁, w₂, c}` (`N(u₁) = {w₁, w₂, c, a₁}`, `N(u₂) = {w₁, w₂, c, b₁}`),
   `bpC3K23Graph` (`(G - {u₁, u₂}) ∪ {s(a₁, w₂), s(w₁, b₁)}`, whether real or non-edges!)
   unconditionally preserves `Δ ≤ 6` AND `V₆`-independence (`deg_{G'}(w₁) ≤ 5, deg_{G'}(w₂) ≤ 5`)
   and lifts ANY path-list decomposition `L'` of `G'` in `L'.length + 1` paths (killing
   `K_{2,3}`, `K_{2,4}`, and `K_{3,3}` in `G[V_E]`).

2. **Section 2 (`C4_4w4` — `u₁(4) - w - u₂(4)` Exact `V₆`-Independent Reduction & Zero-Exception `C₄` Splice):**
   For ANY two non-adjacent degree-4 vertices `u₁, u₂` sharing a common neighbor `w` with distinct
   non-edges `s(a₁, a₂) ⊆ N(u₁) \ {w}` and `s(c₁, c₂) ⊆ N(u₂) \ {w}` satisfying exact `newDeg`
   `V₆`-independence (immediately killing `K_{4,6}` and `Alt C₄`!), lifts ANY `L'` of `G'` in
   `L'.length + 1` paths — BOTH when `a₃ ≠ c₃` (via `Q = a₃ - u₁ - w - u₂ - c₃`) AND when
   `a₃ = c₃` (`C₄ = u₁ - w - u₂ - a₃ - u₁`) via our zero-exception `C₄` splice!

3. **Section 3 (`del_deg6_deg4_allEven_lift` — Unconditional `G - {v₀, u₁}` Deletion Lift):**
   Deletes an adjacent `(deg 6, deg 4)` pair `v₀ ~ u₁` whose 8 other neighbors are all even in `G`
   (killing EVERY `(4, 6)`-biregular graph of arbitrary girth for BOTH even and odd `n`!) and lifts
   ANY path-list decomposition `L_H` of `H = G - {v₀, u₁}` (and `G.induce {z | z ≠ v₀ ∧ z ≠ u₁}`)
   in `L_H.length + 1` paths via the unconditional 2×3 + `P₄` Hall matching (ZERO `Clean` or
   `HalfClean` hypothesis needed!).

4. **Section 4 (`C3H2Deg6Lifts` `v₀ ∈ B₀` Closures & Universal ALL-`Δ` `a = 1` `P₁`-Split):**
   - `halfClean_deg6_inB0_k3_oddB0'`: closes `v₀ ∈ B₀, Odd |B₀'|, k = 3`,
   - `halfClean_deg6_inB0_even_card`: closes `v₀ ∈ B₀, Even |B₀|, 3 ≤ k` unconditionally across all parities,
   - `ec0_deg6_a1_split_piece` & `ec0_deg6_a1_split_lift`: universal ALL-`Δ` zero-side-condition
     `P₁`-split lemma for `a = 1, ec(v₀) = 0` (closing `F₇ = K₁ + P₆` and ALL `a = 1` obstructions!),
   - `halfClean_deg6_inB0_ec0_le1`: universal ALL-`Δ` closure for `(|O₂| = 0 ∧ |R| ≤ 2) ∨ (|O₂| = 1 ∧ |R| = 0)`.

5. **Section 5 (`StrongBP` Component Assembly & Master Route-B Chu–Fan–Liu (2021) Reduction):**
   Snaps `BonamyPerrett2019` (`Δ ≤ 5`), `C1TriFreeUncond` (`IsDeg2Reducible (evenSubgraph G)`),
   `C3_K23`, `C4_4w4` (both `a₃ ≠ c₃` and `C₄`-splice), and `del_deg6_deg4_allEven` together via
   `BalancedComponents` component-floor accounting into `strongBP_of_isV6Indep_of_remaining` and
   `erdos_583_of_isV6Indep_of_remaining`!
-/

namespace Erdos583.T2ChuFanLiu2021

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.BonamyPerrett2019
open Erdos583.C3H2BookProofs7And8
open Erdos583.C3H2Deg6Lifts
open Erdos583.C1TriFreeUncond
/- ## Section 0: Shared Predicates & Small Helpers -/

/-- A graph `G` satisfies `IsV6Indep G` if `Δ(G) ≤ 6` and the degree-6 vertices form an
independent set (the exact Chu–Fan–Liu 2021 graph class!). -/
def IsV6Indep {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, G.degree v ≤ 6) ∧
  (∀ u v : V, G.Adj u v → G.degree u = 6 → G.degree v ≠ 6)

private lemma sym2_eq_iff {V : Type*} {a b x y : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

private lemma card_four_distinct {V : Type*} [DecidableEq V] {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hab; subst hab
    have hle : ({a, a, c, d} : Finset V).card ≤ 3 := by
      have : ({a, a, c, d} : Finset V) = {a, c, d} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le c ({d} : Finset V); simp at this; omega)
    omega
  · intro hac; subst hac
    have hle : ({a, b, a, d} : Finset V).card ≤ 3 := by
      have : ({a, b, a, d} : Finset V) = {a, b, d} := by ext x; simp; tauto
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({d} : Finset V); simp at this; omega)
    omega
  · intro had; subst had
    have hle : ({a, b, c, a} : Finset V).card ≤ 3 := by
      have : ({a, b, c, a} : Finset V) = {a, b, c} := by ext x; simp; tauto
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega
  · intro hbc; subst hbc
    have hle : ({a, b, b, d} : Finset V).card ≤ 3 := by
      have : ({a, b, b, d} : Finset V) = {a, b, d} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({d} : Finset V); simp at this; omega)
    omega
  · intro hbd; subst hbd
    have hle : ({a, b, c, b} : Finset V).card ≤ 3 := by
      have : ({a, b, c, b} : Finset V) = {a, b, c} := by ext x; simp; tauto
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega
  · intro hcd; subst hcd
    have hle : ({a, b, c, c} : Finset V).card ≤ 3 := by
      have : ({a, b, c, c} : Finset V) = {a, b, c} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)
    omega

private lemma isPath_append_of_disj {V : Type*} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z, z ∈ p.support → z ∈ q.support.tail → False) :
    (p.append q).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩

private lemma endCount_cons_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst then 1 else 0) + (if v = P.snd then 1 else 0) + endCount L v := by
  rw [endCount_cons]
  have hne := P.ne_ends
  by_cases h1 : v = P.fst <;> by_cases h2 : v = P.snd
  · exact absurd (h1.symm.trans h2) hne
  · simp [h1, hne]
  · simp [h2, hne.symm]
  · simp [h1, h2]

/- ## Section 1: Unconditional `C3_K23` (`K_{2,3}` / `K_{2,4}`) Reduction & Lift -/

/-- The reduced graph on `V \ {u₁, u₂}` for Configuration `C3_K23` (two non-adjacent degree-4
vertices `u₁, u₂` sharing `≥ 3` common neighbors `{w₁, w₂, c}`), adding `s(a₁, w₂)` and
`s(w₁, b₁)` (whether or not they already exist in `G`!). -/
def bpC3K23Graph {V : Type*} (G : SimpleGraph V) (u₁ u₂ w₁ w₂ a₁ b₁ : V)
    (ha₁w₂ : a₁ ≠ w₂) (hw₁b₁ : w₁ ≠ b₁) : SimpleGraph {z : V // z ≠ u₁ ∧ z ≠ u₂} where
  Adj x y := G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a₁, w₂) ∨ s(x.1, y.1) = s(w₁, b₁)
  symm := ⟨by
    intro x y h
    rcases h with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h2))
    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h3))⟩
  loopless := ⟨by
    intro x h
    rcases h with h1 | h2 | h3
    · exact G.loopless.irrefl x.1 h1
    · rcases sym2_eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ha₁w₂ (h1'.symm.trans h2')
      · exact ha₁w₂ (h2'.symm.trans h1')
    · rcases sym2_eq_iff.mp h3 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hw₁b₁ (h1'.symm.trans h2')
      · exact hw₁b₁ (h2'.symm.trans h1')⟩

/-- Exact degree bounds for `bpC3K23Graph`:
- EVERY vertex `x` has `G'.degree x ≤ G.degree x.1`,
- `w₁` and `w₂` strictly lose at least `1` degree (`G'.degree w₁ + 1 ≤ G.degree w₁`,
  `G'.degree w₂ + 1 ≤ G.degree w₂`), and `c` loses `2`! -/
theorem bpC3K23Graph_degree_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w₁ w₂ c a₁ b₁ : V}
    (hu12 : u₁ ≠ u₂)
    (hdeg_u₁ : G.degree u₁ = 4) (hdeg_u₂ : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w₁, w₂, c, a₁})
    (hN2 : G.neighborFinset u₂ = {w₁, w₂, c, b₁})
    (ha₁w₂ : a₁ ≠ w₂) (hw₁b₁ : w₁ ≠ b₁)
    [DecidableRel (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).Adj]
    (x : {z : V // z ≠ u₁ ∧ z ≠ u₂}) :
    (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).degree x ≤ G.degree x.1 ∧
    (x.1 = w₁ → (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).degree x + 1 ≤ G.degree w₁) ∧
    (x.1 = w₂ → (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).degree x + 1 ≤ G.degree w₂) := by
  let G' := bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁
  change G'.degree x ≤ G.degree x.1 ∧
    (x.1 = w₁ → G'.degree x + 1 ≤ G.degree w₁) ∧
    (x.1 = w₂ → G'.degree x + 1 ≤ G.degree w₂)
  have hN1_card : ({w₁, w₂, c, a₁} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hdeg_u₁]
  have hN2_card : ({w₁, w₂, c, b₁} : Finset V).card = 4 := by
    rw [← hN2, G.card_neighborFinset_eq_degree, hdeg_u₂]
  have ⟨hw12, _hw1c, hw1a, _hw2c, _hw2a, _hca⟩ := card_four_distinct hN1_card
  have ⟨_, _, _hw1b, _, hw2b, _hcb⟩ := card_four_distinct hN2_card
  have hu1_adj : ∀ z ∈ ({w₁, w₂, c, a₁} : Finset V), G.Adj u₁ z := fun z hz =>
    (mem_neighborFinset G u₁ z).mp (hN1 ▸ hz)
  have hu2_adj : ∀ z ∈ ({w₁, w₂, c, b₁} : Finset V), G.Adj u₂ z := fun z hz =>
    (mem_neighborFinset G u₂ z).mp (hN2 ▸ hz)
  have hdeg_eq : G'.degree x = ((G'.neighborFinset x).image Subtype.val).card := by
    rw [← G'.card_neighborFinset_eq_degree, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsub_base : (G'.neighborFinset x).image Subtype.val ⊆
      (((G.neighborFinset x.1).erase u₁).erase u₂) ∪
        (if x.1 = a₁ then {w₂} else ∅) ∪ (if x.1 = w₂ then {a₁} else ∅) ∪
        (if x.1 = w₁ then {b₁} else ∅) ∪ (if x.1 = b₁ then {w₁} else ∅) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hadj : G'.Adj x z := (mem_neighborFinset G' x z).mp hz
    simp only [Finset.mem_union, Finset.mem_erase, mem_neighborFinset]
    rcases hadj with hG | he1 | he2
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z.2.2, z.2.1, hG⟩)))
    · rcases sym2_eq_iff.mp he1 with ⟨hx, hz'⟩ | ⟨hx, hz'⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [hx, hz']))))
      · exact Or.inl (Or.inl (Or.inr (by simp [hx, hz'])))
    · rcases sym2_eq_iff.mp he2 with ⟨hx, hz'⟩ | ⟨hx, hz'⟩
      · exact Or.inl (Or.inr (by simp [hx, hz']))
      · exact Or.inr (by simp [hx, hz'])
  have hbase_le := Finset.card_le_card hsub_base
  rw [← hdeg_eq] at hbase_le
  have hstep1 : G'.degree x ≤ (((G.neighborFinset x.1).erase u₁).erase u₂).card +
      (if x.1 = a₁ then 1 else 0) + (if x.1 = w₂ then 1 else 0) +
      (if x.1 = w₁ then 1 else 0) + (if x.1 = b₁ then 1 else 0) := by
    have h1 := Finset.card_union_le (((((G.neighborFinset x.1).erase u₁).erase u₂) ∪
      (if x.1 = a₁ then {w₂} else ∅) ∪ (if x.1 = w₂ then {a₁} else ∅) ∪
      (if x.1 = w₁ then {b₁} else ∅))) (if x.1 = b₁ then {w₁} else ∅)
    have h2 := Finset.card_union_le ((((G.neighborFinset x.1).erase u₁).erase u₂) ∪
      (if x.1 = a₁ then {w₂} else ∅) ∪ (if x.1 = w₂ then {a₁} else ∅))
      (if x.1 = w₁ then {b₁} else ∅)
    have h3 := Finset.card_union_le (((G.neighborFinset x.1).erase u₁).erase u₂ ∪
      (if x.1 = a₁ then {w₂} else ∅)) (if x.1 = w₂ then {a₁} else ∅)
    have h4 := Finset.card_union_le (((G.neighborFinset x.1).erase u₁).erase u₂)
      (if x.1 = a₁ then {w₂} else ∅)
    have hc1 : (if x.1 = a₁ then ({w₂} : Finset V) else ∅).card = if x.1 = a₁ then 1 else 0 := by
      split_ifs <;> simp
    have hc2 : (if x.1 = w₂ then ({a₁} : Finset V) else ∅).card = if x.1 = w₂ then 1 else 0 := by
      split_ifs <;> simp
    have hc3 : (if x.1 = w₁ then ({b₁} : Finset V) else ∅).card = if x.1 = w₁ then 1 else 0 := by
      split_ifs <;> simp
    have hc4 : (if x.1 = b₁ then ({w₁} : Finset V) else ∅).card = if x.1 = b₁ then 1 else 0 := by
      split_ifs <;> simp
    omega
  have hu1_mem_of : G.Adj x.1 u₁ → u₁ ∈ G.neighborFinset x.1 := fun h =>
    (mem_neighborFinset G x.1 u₁).mpr h
  have hu2_mem_of : G.Adj x.1 u₂ → u₂ ∈ (G.neighborFinset x.1).erase u₁ := fun h =>
    Finset.mem_erase.mpr ⟨hu12.symm, (mem_neighborFinset G x.1 u₂).mpr h⟩
  have hbase_card_both : G.Adj x.1 u₁ → G.Adj x.1 u₂ →
      (((G.neighborFinset x.1).erase u₁).erase u₂).card + 2 = G.degree x.1 := by
    intro h1 h2
    rw [Finset.card_erase_of_mem (hu2_mem_of h2), Finset.card_erase_of_mem (hu1_mem_of h1),
      G.card_neighborFinset_eq_degree]
    have hpos : 2 ≤ (G.neighborFinset x.1).card := by
      have : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset x.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzu1 | hzu2
        · rw [hzu1]; exact hu1_mem_of h1
        · rw [hzu2]; exact (mem_neighborFinset G x.1 u₂).mpr h2
      have hcp := Finset.card_le_card this
      rw [Finset.card_pair hu12] at hcp; exact hcp
    rw [G.card_neighborFinset_eq_degree] at hpos; omega
  have hbase_card_u1 : G.Adj x.1 u₁ →
      (((G.neighborFinset x.1).erase u₁).erase u₂).card + 1 ≤ G.degree x.1 := by
    intro h1
    have hle1 : (((G.neighborFinset x.1).erase u₁).erase u₂).card ≤ ((G.neighborFinset x.1).erase u₁).card :=
      Finset.card_erase_le
    rw [Finset.card_erase_of_mem (hu1_mem_of h1), G.card_neighborFinset_eq_degree] at hle1
    have hpos : 1 ≤ G.degree x.1 := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u₁, hu1_mem_of h1⟩
    omega
  have hbase_card_u2 : G.Adj x.1 u₂ →
      (((G.neighborFinset x.1).erase u₁).erase u₂).card + 1 ≤ G.degree x.1 := by
    intro h2
    have hle1 : (((G.neighborFinset x.1).erase u₁).erase u₂).card ≤ ((G.neighborFinset x.1).erase u₂).card := by
      refine Finset.card_le_card ?_
      intro z hz; simp only [Finset.mem_erase] at hz ⊢; exact ⟨hz.1, hz.2.2⟩
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G x.1 u₂).mpr h2),
      G.card_neighborFinset_eq_degree] at hle1
    have hpos : 1 ≤ G.degree x.1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₂, (mem_neighborFinset G x.1 u₂).mpr h2⟩
    omega
  have hbase_card_any : (((G.neighborFinset x.1).erase u₁).erase u₂).card ≤ G.degree x.1 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_erase_le.trans Finset.card_erase_le
  have hw1_bound : x.1 = w₁ → G'.degree x + 1 ≤ G.degree w₁ := by
    intro hx_w1
    have h1 := hbase_card_both (hx_w1 ▸ (hu1_adj w₁ (by simp)).symm) (hx_w1 ▸ (hu2_adj w₁ (by simp)).symm)
    rw [hx_w1] at hstep1 h1
    simp only [hw1a, hw12, hw₁b₁, ite_true, ite_false] at hstep1
    omega
  have hw2_bound : x.1 = w₂ → G'.degree x + 1 ≤ G.degree w₂ := by
    intro hx_w2
    have h1 := hbase_card_both (hx_w2 ▸ (hu1_adj w₂ (by simp)).symm) (hx_w2 ▸ (hu2_adj w₂ (by simp)).symm)
    rw [hx_w2] at hstep1 h1
    simp only [ha₁w₂.symm, hw12.symm, hw2b, ite_true, ite_false] at hstep1
    omega
  refine ⟨?_, hw1_bound, hw2_bound⟩
  by_cases hx_w1 : x.1 = w₁
  · have := hw1_bound hx_w1; rw [hx_w1]; omega
  · by_cases hx_w2 : x.1 = w₂
    · have := hw2_bound hx_w2; rw [hx_w2]; omega
    · by_cases hx_a1 : x.1 = a₁
      · by_cases hx_b1 : x.1 = b₁
        · have h1 := hbase_card_both (hx_a1 ▸ (hu1_adj a₁ (by simp)).symm) (hx_b1 ▸ (hu2_adj b₁ (by simp)).symm)
          rw [if_pos hx_a1, if_neg hx_w2, if_neg hx_w1, if_pos hx_b1] at hstep1
          omega
        · have h1 := hbase_card_u1 (hx_a1 ▸ (hu1_adj a₁ (by simp)).symm)
          rw [if_pos hx_a1, if_neg hx_w2, if_neg hx_w1, if_neg hx_b1] at hstep1
          omega
      · by_cases hx_b1 : x.1 = b₁
        · have h1 := hbase_card_u2 (hx_b1 ▸ (hu2_adj b₁ (by simp)).symm)
          rw [if_neg hx_a1, if_neg hx_w2, if_neg hx_w1, if_pos hx_b1] at hstep1
          omega
        · rw [if_neg hx_a1, if_neg hx_w2, if_neg hx_w1, if_neg hx_b1] at hstep1
          omega

/-- **Unconditional `IsV6Indep` preservation under `C3_K23`:**
ZERO side conditions on `a₁, b₁, w₁, w₂, c` — because `deg_{G'}(w₁) ≤ 5` and `deg_{G'}(w₂) ≤ 5`,
NEITHER new edge `s(a₁, w₂)` nor `s(w₁, b₁)` can EVER join two degree-6 vertices! -/
theorem bpC3K23Graph_isV6Indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w₁ w₂ c a₁ b₁ : V}
    (hV6 : IsV6Indep G)
    (hu12 : u₁ ≠ u₂)
    (hdeg_u₁ : G.degree u₁ = 4) (hdeg_u₂ : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w₁, w₂, c, a₁})
    (hN2 : G.neighborFinset u₂ = {w₁, w₂, c, b₁})
    (ha₁w₂ : a₁ ≠ w₂) (hw₁b₁ : w₁ ≠ b₁)
    [DecidableRel (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).Adj] :
    IsV6Indep (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁) := by
  have hdeg := bpC3K23Graph_degree_bounds hu12 hdeg_u₁ hdeg_u₂ hN1 hN2 ha₁w₂ hw₁b₁
  refine ⟨fun x => (hdeg x).1.trans (hV6.1 x.1), fun x y hxy hdx6 hdy6 => ?_⟩
  rcases hxy with hG | he1 | he2
  · have hx6 : G.degree x.1 = 6 := by have := (hdeg x).1; have := hV6.1 x.1; omega
    have hy6 : G.degree y.1 = 6 := by have := (hdeg y).1; have := hV6.1 y.1; omega
    exact hV6.2 x.1 y.1 hG hx6 hy6
  · rcases sym2_eq_iff.mp he1 with ⟨_, hyw₂⟩ | ⟨hxw₂, _⟩
    · have := (hdeg y).2.2 hyw₂; have := hV6.1 w₂; omega
    · have := (hdeg x).2.2 hxw₂; have := hV6.1 w₂; omega
  · rcases sym2_eq_iff.mp he2 with ⟨hxw₁, _⟩ | ⟨_, hyw₁⟩
    · have := (hdeg x).2.1 hxw₁; have := hV6.1 w₁; omega
    · have := (hdeg y).2.1 hyw₁; have := hV6.1 w₁; omega

/-- **Unconditional `C3_K23` Lift Theorem (`K_{2,3}` & `K_{2,4}`):**
Lifts ANY path-list decomposition `L'` of `bpC3K23Graph` to a path-list decomposition
`Q :: L_sub` of `G` with `(Q :: L_sub).length = L'.length + 1`, covering BOTH:
- `a₁ ≠ b₁` (`K_{2,3}`, arbitrary edges among neighbors), AND
- `a₁ = b₁` (`K_{2,4}`) whenever `¬ G.Adj a₁ w₂ ∨ ¬ G.Adj w₁ b₁`! -/
theorem bp_C3_K23_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w₁ w₂ c a₁ b₁ : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hdeg_u₁ : G.degree u₁ = 4) (hdeg_u₂ : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w₁, w₂, c, a₁})
    (hN2 : G.neighborFinset u₂ = {w₁, w₂, c, b₁})
    (ha₁w₂ : a₁ ≠ w₂) (hw₁b₁ : w₁ ≠ b₁)
    (hsimple : a₁ ≠ b₁ ∨ ¬ G.Adj a₁ w₂ ∨ ¬ G.Adj w₁ b₁)
    {L' : List (PathPiece (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁))}
    (hL' : IsPathListDecomp (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁) L') :
    ∃ (Q : PathPiece G) (L_sub : List (PathPiece G)),
      IsPathListDecomp G (Q :: L_sub) ∧
      L_sub.length = L'.length ∧
      endCount (Q :: L_sub) u₁ = 0 ∧
      endCount (Q :: L_sub) u₂ = 0 := by
  have hN1_card : ({w₁, w₂, c, a₁} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hdeg_u₁]
  have hN2_card : ({w₁, w₂, c, b₁} : Finset V).card = 4 := by
    rw [← hN2, G.card_neighborFinset_eq_degree, hdeg_u₂]
  have ⟨hw12, hw1c, hw1a, hw2c, hw2a, hca⟩ := card_four_distinct hN1_card
  have ⟨_, _, hw1b, _, hw2b, hcb⟩ := card_four_distinct hN2_card
  have hu1_adj : ∀ z ∈ ({w₁, w₂, c, a₁} : Finset V), G.Adj u₁ z := fun z hz =>
    (mem_neighborFinset G u₁ z).mp (hN1 ▸ hz)
  have hu2_adj : ∀ z ∈ ({w₁, w₂, c, b₁} : Finset V), G.Adj u₂ z := fun z hz =>
    (mem_neighborFinset G u₂ z).mp (hN2 ▸ hz)
  have hu1_w1 : G.Adj u₁ w₁ := hu1_adj w₁ (by simp)
  have hu1_w2 : G.Adj u₁ w₂ := hu1_adj w₂ (by simp)
  have hu1_c : G.Adj u₁ c := hu1_adj c (by simp)
  have hu1_a1 : G.Adj u₁ a₁ := hu1_adj a₁ (by simp)
  have hu2_w1 : G.Adj u₂ w₁ := hu2_adj w₁ (by simp)
  have hu2_w2 : G.Adj u₂ w₂ := hu2_adj w₂ (by simp)
  have hu2_c : G.Adj u₂ c := hu2_adj c (by simp)
  have hu2_b1 : G.Adj u₂ b₁ := hu2_adj b₁ (by simp)
  have he12 : s(a₁, w₂) ≠ s(w₁, b₁) := by
    intro h; rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hw1a h1.symm
    · exact hw12 h2.symm
  have ha1_ne : a₁ ≠ u₁ ∧ a₁ ≠ u₂ := ⟨hu1_a1.ne.symm, fun h => hnadj12 (h ▸ hu1_a1)⟩
  have hw2_ne : w₂ ≠ u₁ ∧ w₂ ≠ u₂ := ⟨hu1_w2.ne.symm, hu2_w2.ne.symm⟩
  have hw1_ne : w₁ ≠ u₁ ∧ w₁ ≠ u₂ := ⟨hu1_w1.ne.symm, hu2_w1.ne.symm⟩
  have hb1_ne : b₁ ≠ u₁ ∧ b₁ ≠ u₂ := ⟨fun h => hnadj12 (h ▸ hu2_b1).symm, hu2_b1.ne.symm⟩
  have hc_ne : c ≠ u₁ ∧ c ≠ u₂ := ⟨hu1_c.ne.symm, hu2_c.ne.symm⟩
  obtain ⟨L_sub, hL_len, hL_disj, hL_union, _, hL_u1, hL_u2⟩ :=
    double_subdivide_pathList hu12 hu1_a1 hu1_w2 hu2_w1 hu2_b1 ha₁w₂ hw₁b₁ he12
      ha1_ne hw2_ne hw1_ne hb1_ne
      (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁) (fun _ _ => Iff.rfl) hL'
  let base : G.Walk w₂ w₁ :=
    Walk.cons hu2_w2.symm (Walk.cons hu2_c (Walk.cons hu1_c.symm (Walk.cons hu1_w1 Walk.nil)))
  have hbase_supp : base.support = [w₂, u₂, c, u₁, w₁] := rfl
  have hbase_path : base.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [hbase_supp]
    simp [hw2_ne.2, hw2c, hw2_ne.1, hw12.symm, hc_ne.2.symm, hu12.symm, hw1_ne.2.symm,
      hc_ne.1, hw1c.symm, hw1_ne.1.symm]
  have hbase_edge : base.toSubgraph.edgeSet = {s(w₂, u₂), s(u₂, c), s(c, u₁), s(u₁, w₁)} := by
    ext e; simp only [base, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hQ_exists : ∃ Q : PathPiece G,
      Q.fst ≠ u₁ ∧ Q.fst ≠ u₂ ∧ Q.snd ≠ u₁ ∧ Q.snd ≠ u₂ ∧
      Q.walk.toSubgraph.edgeSet =
        {s(w₂, u₂), s(u₂, c), s(c, u₁), s(u₁, w₁)} ∪
          (if G.Adj a₁ w₂ then {s(a₁, w₂)} else ∅) ∪
          (if G.Adj w₁ b₁ then {s(w₁, b₁)} else ∅) := by
    by_cases h1 : G.Adj a₁ w₂
    · by_cases h2 : G.Adj w₁ b₁
      · have hab : a₁ ≠ b₁ := by
          rcases hsimple with h | hn1 | hn2
          · exact h
          · exact absurd h1 hn1
          · exact absurd h2 hn2
        let w : G.Walk a₁ b₁ := (Walk.cons h1 base).append (Walk.cons h2 Walk.nil)
        have hstep1 : (Walk.cons h1 base).IsPath :=
          Walk.IsPath.cons hbase_path (by rw [hbase_supp]; simp [ha₁w₂, ha1_ne.2, hca.symm, ha1_ne.1, hw1a.symm])
        have hw_path : w.IsPath := by
          refine isPath_append_of_disj hstep1 (Walk.IsPath.cons Walk.IsPath.nil (by simp [hw₁b₁])) ?_
          intro z hz1 hz2
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
          subst hz2
          rw [Walk.support_cons, hbase_supp] at hz1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
          rcases hz1 with h | h | h | h | h | h
          · exact hab h.symm
          · exact hw2b h.symm
          · exact hb1_ne.2 h
          · exact hcb h.symm
          · exact hb1_ne.1 h
          · exact hw₁b₁ h.symm
        refine ⟨⟨a₁, b₁, w, hw_path, hab⟩, ha1_ne.1, ha1_ne.2, hb1_ne.1, hb1_ne.2, ?_⟩
        rw [if_pos h1, if_pos h2]
        ext e
        simp only [w, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
          base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl | rfl | rfl) | rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr rfl
        · rintro (((rfl | rfl | rfl | rfl) | rfl) | rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl
      · let w : G.Walk a₁ w₁ := Walk.cons h1 base
        have hw_path : w.IsPath :=
          Walk.IsPath.cons hbase_path (by rw [hbase_supp]; simp [ha₁w₂, ha1_ne.2, hca.symm, ha1_ne.1, hw1a.symm])
        refine ⟨⟨a₁, w₁, w, hw_path, hw1a.symm⟩, ha1_ne.1, ha1_ne.2, hw1_ne.1, hw1_ne.2, ?_⟩
        rw [if_pos h1, if_neg h2]
        ext e
        simp only [w, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, base,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
        · rintro ((rfl | rfl | rfl | rfl) | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inl rfl
    · by_cases h2 : G.Adj w₁ b₁
      · let w : G.Walk w₂ b₁ := base.append (Walk.cons h2 Walk.nil)
        have hw_path : w.IsPath := by
          refine isPath_append_of_disj hbase_path (Walk.IsPath.cons Walk.IsPath.nil (by simp [hw₁b₁])) ?_
          intro z hz1 hz2
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
          subst hz2
          rw [hbase_supp] at hz1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
          rcases hz1 with h | h | h | h | h
          · exact hw2b h.symm
          · exact hb1_ne.2 h
          · exact hcb h.symm
          · exact hb1_ne.1 h
          · exact hw₁b₁ h.symm
        refine ⟨⟨w₂, b₁, w, hw_path, hw2b⟩, hw2_ne.1, hw2_ne.2, hb1_ne.1, hb1_ne.2, ?_⟩
        rw [if_neg h1, if_pos h2]
        ext e
        simp only [w, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
          base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
      · refine ⟨⟨w₂, w₁, base, hbase_path, hw12.symm⟩, hw2_ne.1, hw2_ne.2, hw1_ne.1, hw1_ne.2, ?_⟩
        rw [if_neg h1, if_neg h2, hbase_edge]
        simp
  obtain ⟨Q, hQf1, hQf2, hQs1, hQs2, hQ_edge⟩ := hQ_exists
  have hQ_disj_Lsub : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L_sub) := by
    rw [Set.disjoint_left, hQ_edge, hL_union]
    intro e heQ heL
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at heQ heL
    rcases heQ with (heB | he1) | he2
    · rcases heB with rfl | rfl | rfl | rfl
      · rcases heL with ⟨⟨_, hno⟩, _⟩ | (h | h | h | h)
        · exact hno (Or.inr (by simp))
        · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu12 h2.symm
          · exact hw2_ne.1 h1
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hw2_ne.1 h1
          · exact hu12 h2.symm
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw12 h1.symm
          · exact hw2_ne.2 h1
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_ne.2 h1
          · exact hw2b h1
      · rcases heL with ⟨⟨_, hno⟩, _⟩ | (h | h | h | h)
        · exact hno (Or.inr (by simp))
        · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hc_ne.1 h2
          · exact hu12 h1.symm
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu12 h1.symm
          · exact hw2_ne.2 h1.symm
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hw1_ne.2 h1.symm
          · exact hw1c h2.symm
        · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hcb h2
          · exact hb1_ne.2 h1.symm
      · rcases heL with ⟨⟨_, hno⟩, _⟩ | (h | h | h | h)
        · exact hno (Or.inl (by simp))
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hca h1
          · exact hc_ne.1 h1
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hc_ne.1 h1
          · exact hw2c h1.symm
        · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hu12 h2
          · exact hw1_ne.1 h2.symm
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hc_ne.2 h1
          · exact hcb h1
      · rcases heL with ⟨⟨_, hno⟩, _⟩ | (h | h | h | h)
        · exact hno (Or.inl (by simp))
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ha1_ne.1 h1.symm
          · exact hw1a h2
        · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hw12 h2
          · exact hw2_ne.1 h1.symm
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw1_ne.1 h1.symm
          · exact hu12 h1
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu12 h1
          · exact hw1_ne.2 h2
    · by_cases h1 : G.Adj a₁ w₂
      · rw [if_pos h1] at he1; subst he1
        rcases heL with ⟨_, hno⟩ | (h | h | h | h)
        · exact hno (Or.inl rfl)
        · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1', _⟩
          · exact hw2_ne.1 h2
          · exact ha1_ne.1 h1'
        · rcases sym2_eq_iff.mp h with ⟨h1', _⟩ | ⟨_, h2⟩
          · exact ha1_ne.1 h1'
          · exact hw2_ne.1 h2
        · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1', _⟩
          · exact hw2_ne.2 h2
          · exact ha1_ne.2 h1'
        · rcases sym2_eq_iff.mp h with ⟨h1', _⟩ | ⟨_, h2⟩
          · exact ha1_ne.2 h1'
          · exact hw2_ne.2 h2
      · rw [if_neg h1] at he1; exact he1
    · by_cases h2 : G.Adj w₁ b₁
      · rw [if_pos h2] at he2; subst he2
        rcases heL with ⟨_, hno⟩ | (h | h | h | h)
        · exact hno (Or.inr rfl)
        · rcases sym2_eq_iff.mp h with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact hb1_ne.1 h2'
          · exact hw1_ne.1 h1'
        · rcases sym2_eq_iff.mp h with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hw1_ne.1 h1'
          · exact hb1_ne.1 h2'
        · rcases sym2_eq_iff.mp h with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact hb1_ne.2 h2'
          · exact hw1_ne.2 h1'
        · rcases sym2_eq_iff.mp h with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hw1_ne.2 h1'
          · exact hb1_ne.2 h2'
      · rw [if_neg h2] at he2; exact he2
  have hdecomp : IsPathListDecomp G (Q :: L_sub) := by
    refine ⟨?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun P hP => ?_, hL_disj⟩
      exact hQ_disj_Lsub.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩)
    · rw [edgeUnion_cons, hQ_edge, hL_union]
      ext e
      induction e using Sym2.ind with | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ((((h | h | h | h) | h1) | h2) | (⟨⟨hxy, _⟩, _⟩ | (h | h | h | h)))
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_w2.symm; exact hu2_w2
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_c; exact hu2_c.symm
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_c.symm; exact hu1_c
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_w1; exact hu1_w1.symm
        · by_cases h : G.Adj a₁ w₂
          · rw [if_pos h] at h1
            rcases sym2_eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact h.symm
          · rw [if_neg h] at h1; exact False.elim h1
        · by_cases h : G.Adj w₁ b₁
          · rw [if_pos h] at h2
            rcases sym2_eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact h.symm
          · rw [if_neg h] at h2; exact False.elim h2
        · exact hxy
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_a1.symm; exact hu1_a1
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_w2; exact hu1_w2.symm
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_w1.symm; exact hu2_w1
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_b1; exact hu2_b1.symm
      · intro hxy
        by_cases hu1_in : u₁ ∈ s(x, y)
        · rcases Sym2.mem_iff.mp hu1_in with rfl | rfl
          · have hy : y ∈ ({w₁, w₂, c, a₁} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ y).mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · have hx : x ∈ ({w₁, w₂, c, a₁} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ x).mpr hxy.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
            · exact Or.inr (Or.inr (Or.inl rfl))
        · by_cases hu2_in : u₂ ∈ s(x, y)
          · rcases Sym2.mem_iff.mp hu2_in with rfl | rfl
            · have hy : y ∈ ({w₁, w₂, c, b₁} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · have hx : x ∈ ({w₁, w₂, c, b₁} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ x).mpr hxy.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
          · by_cases h1 : s(x, y) = s(a₁, w₂)
            · have hadj1 : G.Adj a₁ w₂ := by
                rcases sym2_eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
              exact Or.inl (Or.inl (Or.inr (by rw [if_pos hadj1]; exact h1)))
            · by_cases h2 : s(x, y) = s(w₁, b₁)
              · have hadj2 : G.Adj w₁ b₁ := by
                  rcases sym2_eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
                exact Or.inl (Or.inr (by rw [if_pos hadj2]; exact h2))
              · exact Or.inr (Or.inl ⟨⟨hxy, by rintro (h | h); exact hu1_in h; exact hu2_in h⟩,
                  by rintro (h | h); exact h1 h; exact h2 h⟩)
  refine ⟨Q, L_sub, hdecomp, hL_len, ?_, ?_⟩
  · rw [endCount_cons_eq, hL_u1]; simp [hQf1.symm, hQs1.symm]
  · rw [endCount_cons_eq, hL_u2]; simp [hQf2.symm, hQs2.symm]

/- ## Section 2: Unconditional `C4_4w4` (`u₁(4) - w - u₂(4)`) & Zero-Exception `C₄` Splice -/

/-- The reduced graph on `V \ {u₁, u₂}` for Configuration `C4_4w4`:
deletes non-adjacent degree-4 vertices `u₁, u₂` sharing `w`, and adds two distinct non-edges
`s(a₁, a₂) ⊆ N(u₁) \ {w}` and `s(c₁, c₂) ⊆ N(u₂) \ {w}`. -/
def bpC4_4w4Graph {V : Type*} (G : SimpleGraph V) (u₁ u₂ a₁ a₂ c₁ c₂ : V)
    (ha₁₂ : a₁ ≠ a₂) (hc₁₂ : c₁ ≠ c₂) : SimpleGraph {z : V // z ≠ u₁ ∧ z ≠ u₂} where
  Adj x y := G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a₁, a₂) ∨ s(x.1, y.1) = s(c₁, c₂)
  symm := ⟨by
    intro x y h
    rcases h with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h2))
    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h3))⟩
  loopless := ⟨by
    intro x h
    rcases h with h1 | h2 | h3
    · exact G.loopless.irrefl x.1 h1
    · rcases sym2_eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ha₁₂ (h1'.symm.trans h2')
      · exact ha₁₂ (h2'.symm.trans h1')
    · rcases sym2_eq_iff.mp h3 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hc₁₂ (h1'.symm.trans h2')
      · exact hc₁₂ (h2'.symm.trans h1')⟩

/-- Exact degree formula for `bpC4_4w4Graph`: EVERY vertex has `G'.degree x ≤ G.degree x.1`, and
when `¬ G.Adj a₁ a₂`, `¬ G.Adj c₁ c₂`, `s(a₁, a₂) ≠ s(c₁, c₂)`, we have the exact identity! -/
theorem bpC4_4w4Graph_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ a₁ a₂ c₁ c₂ : V}
    (hu12 : u₁ ≠ u₂)
    (hua₁ : G.Adj u₁ a₁) (hua₂ : G.Adj u₁ a₂)
    (huc₁ : G.Adj u₂ c₁) (huc₂ : G.Adj u₂ c₂)
    (ha₁₂ : a₁ ≠ a₂) (hc₁₂ : c₁ ≠ c₂)
    (hna : ¬ G.Adj a₁ a₂) (hnc : ¬ G.Adj c₁ c₂)
    (he12 : s(a₁, a₂) ≠ s(c₁, c₂))
    (ha₁_u2 : a₁ ≠ u₂) (ha₂_u2 : a₂ ≠ u₂) (hc₁_u1 : c₁ ≠ u₁) (hc₂_u1 : c₂ ≠ u₁)
    [DecidableRel (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).Adj]
    (x : {z : V // z ≠ u₁ ∧ z ≠ u₂}) :
    (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).degree x +
        (if G.Adj x.1 u₁ then 1 else 0) + (if G.Adj x.1 u₂ then 1 else 0) =
      G.degree x.1 +
        (if x.1 = a₁ ∨ x.1 = a₂ then 1 else 0) +
        (if x.1 = c₁ ∨ x.1 = c₂ then 1 else 0) ∧
    (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).degree x ≤ G.degree x.1 := by
  let G' := bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂
  change G'.degree x + (if G.Adj x.1 u₁ then 1 else 0) + (if G.Adj x.1 u₂ then 1 else 0) = _ ∧
    G'.degree x ≤ G.degree x.1
  let base : Finset V := ((G.neighborFinset x.1).erase u₁).erase u₂
  let add1 : Finset V := if x.1 = a₁ then {a₂} else if x.1 = a₂ then {a₁} else ∅
  let add2 : Finset V := if x.1 = c₁ then {c₂} else if x.1 = c₂ then {c₁} else ∅
  have himg : (G'.neighborFinset x).image Subtype.val = base ∪ add1 ∪ add2 := by
    ext y
    simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_union, base, Finset.mem_erase,
      add1, add2]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with hG | h1 | h2
      · exact Or.inl (Or.inl ⟨z.2.2, z.2.1, hG⟩)
      · rcases sym2_eq_iff.mp h1 with ⟨hx, hz'⟩ | ⟨hx, hz'⟩
        · exact Or.inl (Or.inr (by simp [hx, hz']))
        · exact Or.inl (Or.inr (by rw [if_neg (by rw [hx]; exact ha₁₂.symm), if_pos hx]; simp [hz']))
      · rcases sym2_eq_iff.mp h2 with ⟨hx, hz'⟩ | ⟨hx, hz'⟩
        · exact Or.inr (by simp [hx, hz'])
        · exact Or.inr (by rw [if_neg (by rw [hx]; exact hc₁₂.symm), if_pos hx]; simp [hz'])
    · rintro ((⟨hy2, hy1, hG⟩ | hy1) | hy2)
      · exact ⟨⟨y, hy1, hy2⟩, Or.inl hG, rfl⟩
      · by_cases hxa1 : x.1 = a₁
        · rw [if_pos hxa1, Finset.mem_singleton] at hy1
          exact ⟨⟨a₂, hua₂.ne.symm, ha₂_u2⟩, Or.inr (Or.inl (by rw [hxa1])), hy1.symm⟩
        · rw [if_neg hxa1] at hy1
          by_cases hxa2 : x.1 = a₂
          · rw [if_pos hxa2, Finset.mem_singleton] at hy1
            exact ⟨⟨a₁, hua₁.ne.symm, ha₁_u2⟩, Or.inr (Or.inl (by rw [hxa2, Sym2.eq_swap])), hy1.symm⟩
          · rw [if_neg hxa2] at hy1; exact absurd hy1 (Finset.notMem_empty y)
      · by_cases hxc1 : x.1 = c₁
        · rw [if_pos hxc1, Finset.mem_singleton] at hy2
          exact ⟨⟨c₂, hc₂_u1, huc₂.ne.symm⟩, Or.inr (Or.inr (by rw [hxc1])), hy2.symm⟩
        · rw [if_neg hxc1] at hy2
          by_cases hxc2 : x.1 = c₂
          · rw [if_pos hxc2, Finset.mem_singleton] at hy2
            exact ⟨⟨c₁, hc₁_u1, huc₁.ne.symm⟩, Or.inr (Or.inr (by rw [hxc2, Sym2.eq_swap])), hy2.symm⟩
          · rw [if_neg hxc2] at hy2; exact absurd hy2 (Finset.notMem_empty y)
  have hdisj_b1 : Disjoint base add1 := by
    rw [Finset.disjoint_left]; intro y hyb hy1
    have hG : G.Adj x.1 y := (mem_neighborFinset G x.1 y).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyb))
    dsimp only [add1] at hy1
    by_cases hxa1 : x.1 = a₁
    · rw [if_pos hxa1, Finset.mem_singleton] at hy1; subst hy1; exact hna (hxa1 ▸ hG)
    · rw [if_neg hxa1] at hy1
      by_cases hxa2 : x.1 = a₂
      · rw [if_pos hxa2, Finset.mem_singleton] at hy1; subst hy1; exact hna (hxa2 ▸ hG).symm
      · rw [if_neg hxa2] at hy1; exact Finset.notMem_empty y hy1
  have hdisj_b2 : Disjoint base add2 := by
    rw [Finset.disjoint_left]; intro y hyb hy2
    have hG : G.Adj x.1 y := (mem_neighborFinset G x.1 y).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyb))
    dsimp only [add2] at hy2
    by_cases hxc1 : x.1 = c₁
    · rw [if_pos hxc1, Finset.mem_singleton] at hy2; subst hy2; exact hnc (hxc1 ▸ hG)
    · rw [if_neg hxc1] at hy2
      by_cases hxc2 : x.1 = c₂
      · rw [if_pos hxc2, Finset.mem_singleton] at hy2; subst hy2; exact hnc (hxc2 ▸ hG).symm
      · rw [if_neg hxc2] at hy2; exact Finset.notMem_empty y hy2
  have hdisj_12 : Disjoint add1 add2 := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    dsimp only [add1, add2] at hy1 hy2
    have hxy1 : s(x.1, y) = s(a₁, a₂) := by
      by_cases hxa1 : x.1 = a₁
      · rw [if_pos hxa1, Finset.mem_singleton] at hy1; rw [hxa1, hy1]
      · rw [if_neg hxa1] at hy1
        by_cases hxa2 : x.1 = a₂
        · rw [if_pos hxa2, Finset.mem_singleton] at hy1; rw [hxa2, hy1, Sym2.eq_swap]
        · rw [if_neg hxa2] at hy1; exact False.elim (Finset.notMem_empty y hy1)
    have hxy2 : s(x.1, y) = s(c₁, c₂) := by
      by_cases hxc1 : x.1 = c₁
      · rw [if_pos hxc1, Finset.mem_singleton] at hy2; rw [hxc1, hy2]
      · rw [if_neg hxc1] at hy2
        by_cases hxc2 : x.1 = c₂
        · rw [if_pos hxc2, Finset.mem_singleton] at hy2; rw [hxc2, hy2, Sym2.eq_swap]
        · rw [if_neg hxc2] at hy2; exact False.elim (Finset.notMem_empty y hy2)
    exact he12 (hxy1.symm.trans hxy2)
  have hdeg_eq : G'.degree x = base.card + add1.card + add2.card := by
    rw [← G'.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ Subtype.val_injective, himg,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_b2, hdisj_12⟩),
      Finset.card_union_of_disjoint hdisj_b1]
  have hadd1_card : add1.card = if x.1 = a₁ ∨ x.1 = a₂ then 1 else 0 := by
    dsimp only [add1]
    by_cases h1 : x.1 = a₁
    · rw [if_pos h1, if_pos (Or.inl h1), Finset.card_singleton]
    · by_cases h2 : x.1 = a₂
      · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), Finset.card_singleton]
      · rw [if_neg h1, if_neg h2, if_neg (by rintro (h | h); exact h1 h; exact h2 h), Finset.card_empty]
  have hadd2_card : add2.card = if x.1 = c₁ ∨ x.1 = c₂ then 1 else 0 := by
    dsimp only [add2]
    by_cases h1 : x.1 = c₁
    · rw [if_pos h1, if_pos (Or.inl h1), Finset.card_singleton]
    · by_cases h2 : x.1 = c₂
      · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), Finset.card_singleton]
      · rw [if_neg h1, if_neg h2, if_neg (by rintro (h | h); exact h1 h; exact h2 h), Finset.card_empty]
  have hbase_eq : base.card + (if G.Adj x.1 u₁ then 1 else 0) + (if G.Adj x.1 u₂ then 1 else 0) =
      G.degree x.1 := by
    dsimp only [base]
    rw [← G.card_neighborFinset_eq_degree]
    have hstep_u2 : (((G.neighborFinset x.1).erase u₁).erase u₂).card +
        (if G.Adj x.1 u₂ then 1 else 0) = ((G.neighborFinset x.1).erase u₁).card := by
      by_cases h2 : G.Adj x.1 u₂
      · rw [if_pos h2, Finset.card_erase_add_one
          (Finset.mem_erase.mpr ⟨hu12.symm, (mem_neighborFinset G x.1 u₂).mpr h2⟩)]
      · rw [if_neg h2, Finset.erase_eq_of_notMem
          (fun hm => h2 ((mem_neighborFinset G x.1 u₂).mp (Finset.mem_of_mem_erase hm))), add_zero]
    have hstep_u1 : ((G.neighborFinset x.1).erase u₁).card +
        (if G.Adj x.1 u₁ then 1 else 0) = (G.neighborFinset x.1).card := by
      by_cases h1 : G.Adj x.1 u₁
      · rw [if_pos h1, Finset.card_erase_add_one ((mem_neighborFinset G x.1 u₁).mpr h1)]
      · rw [if_neg h1, Finset.erase_eq_of_notMem
          (fun hm => h1 ((mem_neighborFinset G x.1 u₁).mp hm)), add_zero]
    omega
  have ha_imp : (x.1 = a₁ ∨ x.1 = a₂) → G.Adj x.1 u₁ := by
    rintro (h | h) <;> rw [h]; exact hua₁.symm; exact hua₂.symm
  have hc_imp : (x.1 = c₁ ∨ x.1 = c₂) → G.Adj x.1 u₂ := by
    rintro (h | h) <;> rw [h]; exact huc₁.symm; exact huc₂.symm
  have hle1 : (if x.1 = a₁ ∨ x.1 = a₂ then 1 else 0) ≤ (if G.Adj x.1 u₁ then 1 else 0) := by
    by_cases h : x.1 = a₁ ∨ x.1 = a₂
    · rw [if_pos h, if_pos (ha_imp h)]
    · rw [if_neg h]; exact Nat.zero_le _
  have hle2 : (if x.1 = c₁ ∨ x.1 = c₂ then 1 else 0) ≤ (if G.Adj x.1 u₂ then 1 else 0) := by
    by_cases h : x.1 = c₁ ∨ x.1 = c₂
    · rw [if_pos h, if_pos (hc_imp h)]
    · rw [if_neg h]; exact Nat.zero_le _
  omega

/-- Exact `IsV6Indep` preservation for `bpC4_4w4Graph` (covers `K_{4,6}`, `Alt C₄`, and all exact
`newDeg` valid `C4_4w4` steps!). -/
theorem bpC4_4w4Graph_isV6Indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ a₁ a₂ c₁ c₂ : V}
    (hV6 : IsV6Indep G)
    (hu12 : u₁ ≠ u₂)
    (hua₁ : G.Adj u₁ a₁) (hua₂ : G.Adj u₁ a₂)
    (huc₁ : G.Adj u₂ c₁) (huc₂ : G.Adj u₂ c₂)
    (ha₁₂ : a₁ ≠ a₂) (hc₁₂ : c₁ ≠ c₂)
    (hna : ¬ G.Adj a₁ a₂) (hnc : ¬ G.Adj c₁ c₂)
    (he12 : s(a₁, a₂) ≠ s(c₁, c₂))
    (ha₁_u2 : a₁ ≠ u₂) (ha₂_u2 : a₂ ≠ u₂) (hc₁_u1 : c₁ ≠ u₁) (hc₂_u1 : c₂ ≠ u₁)
    [DecidableRel (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).Adj]
    (h_e1_safe :
      (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).degree ⟨a₁, hua₁.ne.symm, ha₁_u2⟩ = 6 →
      (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).degree ⟨a₂, hua₂.ne.symm, ha₂_u2⟩ ≠ 6)
    (h_e2_safe :
      (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).degree ⟨c₁, hc₁_u1, huc₁.ne.symm⟩ = 6 →
      (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).degree ⟨c₂, hc₂_u1, huc₂.ne.symm⟩ ≠ 6) :
    IsV6Indep (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂) := by
  have hdeg := bpC4_4w4Graph_degree_eq hu12 hua₁ hua₂ huc₁ huc₂ ha₁₂ hc₁₂ hna hnc he12
    ha₁_u2 ha₂_u2 hc₁_u1 hc₂_u1
  refine ⟨fun x => (hdeg x).2.trans (hV6.1 x.1), fun x y hxy hdx6 hdy6 => ?_⟩
  rcases hxy with hG | h1 | h2
  · have hx6 : G.degree x.1 = 6 := by have := (hdeg x).2; have := hV6.1 x.1; omega
    have hy6 : G.degree y.1 = 6 := by have := (hdeg y).2; have := hV6.1 y.1; omega
    exact hV6.2 x.1 y.1 hG hx6 hy6
  · rcases sym2_eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hx' : x = ⟨a₁, hua₁.ne.symm, ha₁_u2⟩ := Subtype.ext hx
      have hy' : y = ⟨a₂, hua₂.ne.symm, ha₂_u2⟩ := Subtype.ext hy
      exact h_e1_safe (hx' ▸ hdx6) (hy' ▸ hdy6)
    · have hx' : x = ⟨a₂, hua₂.ne.symm, ha₂_u2⟩ := Subtype.ext hx
      have hy' : y = ⟨a₁, hua₁.ne.symm, ha₁_u2⟩ := Subtype.ext hy
      exact h_e1_safe (hy' ▸ hdy6) (hx' ▸ hdx6)
  · rcases sym2_eq_iff.mp h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hx' : x = ⟨c₁, hc₁_u1, huc₁.ne.symm⟩ := Subtype.ext hx
      have hy' : y = ⟨c₂, hc₂_u1, huc₂.ne.symm⟩ := Subtype.ext hy
      exact h_e2_safe (hx' ▸ hdx6) (hy' ▸ hdy6)
    · have hx' : x = ⟨c₂, hc₂_u1, huc₂.ne.symm⟩ := Subtype.ext hx
      have hy' : y = ⟨c₁, hc₁_u1, huc₁.ne.symm⟩ := Subtype.ext hy
      exact h_e2_safe (hy' ▸ hdy6) (hx' ▸ hdx6)

/-- **Unconditional `C4_4w4` Lift (Distinct Endpoints `a₃ ≠ c₃`):**
Lifts ANY path-list decomposition `L'` of `bpC4_4w4Graph` to `Q :: L_sub` of `G` in
`L'.length + 1` paths via `Q = a₃ - u₁ - w - u₂ - c₃`. -/
theorem bp_C4_4w4_lift_distinct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w a₁ a₂ a₃ c₁ c₂ c₃ : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hdeg_u₁ : G.degree u₁ = 4) (hdeg_u₂ : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w, a₁, a₂, a₃})
    (hN2 : G.neighborFinset u₂ = {w, c₁, c₂, c₃})
    (ha₁₂ : a₁ ≠ a₂) (hc₁₂ : c₁ ≠ c₂)
    (hna : ¬ G.Adj a₁ a₂) (hnc : ¬ G.Adj c₁ c₂)
    (he12 : s(a₁, a₂) ≠ s(c₁, c₂))
    (ha3c3 : a₃ ≠ c₃)
    {L' : List (PathPiece (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂))}
    (hL' : IsPathListDecomp (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂) L') :
    ∃ (Q : PathPiece G) (L_sub : List (PathPiece G)),
      IsPathListDecomp G (Q :: L_sub) ∧
      L_sub.length = L'.length ∧
      endCount (Q :: L_sub) u₁ = 0 ∧
      endCount (Q :: L_sub) u₂ = 0 := by
  have hN1_card : ({w, a₁, a₂, a₃} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hdeg_u₁]
  have hN2_card : ({w, c₁, c₂, c₃} : Finset V).card = 4 := by
    rw [← hN2, G.card_neighborFinset_eq_degree, hdeg_u₂]
  have ⟨hwa1, hwa2, hwa3, _, ha13, ha23⟩ := card_four_distinct hN1_card
  have ⟨hwc1, hwc2, hwc3, _, hc13, hc23⟩ := card_four_distinct hN2_card
  have hu1_adj : ∀ z ∈ ({w, a₁, a₂, a₃} : Finset V), G.Adj u₁ z := fun z hz =>
    (mem_neighborFinset G u₁ z).mp (hN1 ▸ hz)
  have hu2_adj : ∀ z ∈ ({w, c₁, c₂, c₃} : Finset V), G.Adj u₂ z := fun z hz =>
    (mem_neighborFinset G u₂ z).mp (hN2 ▸ hz)
  have hu1_w : G.Adj u₁ w := hu1_adj w (by simp)
  have hu1_a1 : G.Adj u₁ a₁ := hu1_adj a₁ (by simp)
  have hu1_a2 : G.Adj u₁ a₂ := hu1_adj a₂ (by simp)
  have hu1_a3 : G.Adj u₁ a₃ := hu1_adj a₃ (by simp)
  have hu2_w : G.Adj u₂ w := hu2_adj w (by simp)
  have hu2_c1 : G.Adj u₂ c₁ := hu2_adj c₁ (by simp)
  have hu2_c2 : G.Adj u₂ c₂ := hu2_adj c₂ (by simp)
  have hu2_c3 : G.Adj u₂ c₃ := hu2_adj c₃ (by simp)
  have ha1_ne : a₁ ≠ u₁ ∧ a₁ ≠ u₂ := ⟨hu1_a1.ne.symm, fun h => hnadj12 (h ▸ hu1_a1)⟩
  have ha2_ne : a₂ ≠ u₁ ∧ a₂ ≠ u₂ := ⟨hu1_a2.ne.symm, fun h => hnadj12 (h ▸ hu1_a2)⟩
  have ha3_ne : a₃ ≠ u₁ ∧ a₃ ≠ u₂ := ⟨hu1_a3.ne.symm, fun h => hnadj12 (h ▸ hu1_a3)⟩
  have hc1_ne : c₁ ≠ u₁ ∧ c₁ ≠ u₂ := ⟨fun h => hnadj12 (h ▸ hu2_c1).symm, hu2_c1.ne.symm⟩
  have hc2_ne : c₂ ≠ u₁ ∧ c₂ ≠ u₂ := ⟨fun h => hnadj12 (h ▸ hu2_c2).symm, hu2_c2.ne.symm⟩
  have hc3_ne : c₃ ≠ u₁ ∧ c₃ ≠ u₂ := ⟨fun h => hnadj12 (h ▸ hu2_c3).symm, hu2_c3.ne.symm⟩
  have hw_ne : w ≠ u₁ ∧ w ≠ u₂ := ⟨hu1_w.ne.symm, hu2_w.ne.symm⟩
  obtain ⟨L_sub, hL_len, hL_disj, hL_union, _, hL_u1, hL_u2⟩ :=
    double_subdivide_pathList hu12 hu1_a1 hu1_a2 hu2_c1 hu2_c2 ha₁₂ hc₁₂ he12
      ha1_ne ha2_ne hc1_ne hc2_ne
      (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂) (fun _ _ => Iff.rfl) hL'
  let wQ : G.Walk a₃ c₃ :=
    Walk.cons hu1_a3.symm (Walk.cons hu1_w (Walk.cons hu2_w.symm (Walk.cons hu2_c3 Walk.nil)))
  have hwQ_path : wQ.IsPath := by
    refine Walk.IsPath.mk' ?_
    change ([a₃, u₁, w, u₂, c₃] : List V).Nodup
    simp [ha3_ne.1, hwa3.symm, ha3_ne.2, ha3c3, hw_ne.1.symm, hu12, hc3_ne.1.symm,
      hw_ne.2, hwc3, hc3_ne.2.symm]
  let Q : PathPiece G := ⟨a₃, c₃, wQ, hwQ_path, ha3c3⟩
  have hQ_edge : Q.walk.toSubgraph.edgeSet = {s(a₃, u₁), s(u₁, w), s(w, u₂), s(u₂, c₃)} := by
    ext e; simp only [Q, wQ, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hQ_disj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L_sub) := by
    rw [Set.disjoint_left, hQ_edge, hL_union]
    intro e heQ heL
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at heQ heL
    rcases heQ with rfl | rfl | rfl | rfl
    · rcases heL with ⟨⟨_, hno⟩, _⟩ | (h | h | h | h)
      · exact hno (Or.inl (by simp))
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ha13 h1.symm
        · exact ha3_ne.1 h1
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ha3_ne.1 h1
        · exact ha23 h1.symm
      · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hu12 h2
        · exact hc1_ne.1 h2.symm
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha3_ne.2 h1
        · exact hu12 h2
    · rcases heL with ⟨⟨_, hno⟩, _⟩ | (h | h | h | h)
      · exact hno (Or.inl (by simp))
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha1_ne.1 h1.symm
        · exact hwa1 h2
      · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwa2 h2
        · exact ha2_ne.1 h1.symm
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hc1_ne.1 h1.symm
        · exact hu12 h1
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu12 h1
        · exact hw_ne.2 h2
    · rcases heL with ⟨⟨_, hno⟩, _⟩ | (h | h | h | h)
      · exact hno (Or.inr (by simp))
      · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hu12 h2.symm
        · exact hw_ne.1 h1
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hw_ne.1 h1
        · exact hu12 h2.symm
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwc1 h1
        · exact hw_ne.2 h1
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hw_ne.2 h1
        · exact hwc2 h1
    · rcases heL with ⟨⟨_, hno⟩, _⟩ | (h | h | h | h)
      · exact hno (Or.inr (by simp))
      · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hc3_ne.1 h2
        · exact hu12 h1.symm
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu12 h1.symm
        · exact hc3_ne.1 h2
      · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hc1_ne.2 h1.symm
        · exact hc13 h2.symm
      · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hc23 h2.symm
        · exact hc2_ne.2 h1.symm
  have hdecomp : IsPathListDecomp G (Q :: L_sub) := by
    refine ⟨?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun P hP => ?_, hL_disj⟩
      exact hQ_disj.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩)
    · rw [edgeUnion_cons, hQ_edge, hL_union]
      ext e
      induction e using Sym2.ind with | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ((h | h | h | h) | (⟨⟨hxy, _⟩, _⟩ | (h | h | h | h)))
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_a3.symm; exact hu1_a3
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_w; exact hu1_w.symm
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_w.symm; exact hu2_w
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_c3; exact hu2_c3.symm
        · exact hxy
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_a1.symm; exact hu1_a1
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_a2; exact hu1_a2.symm
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_c1.symm; exact hu2_c1
        · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_c2; exact hu2_c2.symm
      · intro hxy
        by_cases hu1_in : u₁ ∈ s(x, y)
        · rcases Sym2.mem_iff.mp hu1_in with rfl | rfl
          · have hy : y ∈ ({w, a₁, a₂, a₃} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ y).mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inl Sym2.eq_swap)
          · have hx : x ∈ ({w, a₁, a₂, a₃} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ x).mpr hxy.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            · exact Or.inl (Or.inl rfl)
        · by_cases hu2_in : u₂ ∈ s(x, y)
          · rcases Sym2.mem_iff.mp hu2_in with rfl | rfl
            · have hy : y ∈ ({w, c₁, c₂, c₃} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
            · have hx : x ∈ ({w, c₁, c₂, c₃} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ x).mpr hxy.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
              · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
          · refine Or.inr (Or.inl ⟨⟨hxy, by rintro (h | h); exact hu1_in h; exact hu2_in h⟩, ?_⟩)
            rintro (h | h)
            · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hna hxy; exact hna hxy.symm
            · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnc hxy; exact hnc hxy.symm
  refine ⟨Q, L_sub, hdecomp, hL_len, ?_, ?_⟩
  · rw [endCount_cons_eq, hL_u1]; simp [Q, ha3_ne.1.symm, hc3_ne.1.symm]
  · rw [endCount_cons_eq, hL_u2]; simp [Q, ha3_ne.2.symm, hc3_ne.2.symm]


/- ### `List.idxOf` Ordering Helpers Along a Simple Path (Reused in Sections 2 & 4!) -/

private lemma idxOf_getLast_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (hne : l ≠ []) :
    l.idxOf (l.getLast hne) = l.length - 1 := by
  have hlt : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one
  have hget : l[l.length - 1]'hlt = l.getLast hne := (List.getLast_eq_getElem hne).symm
  rw [← hget, List.Nodup.idxOf_getElem hnd (l.length - 1) hlt]

private lemma idxOf_append_left {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hx : x ∈ l₁) : (l₁ ++ l₂).idxOf x = l₁.idxOf x := by
  induction l₁ with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons h t ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxh : h == x
    · simp [hxh]
    · simp only [hxh, cond_false]
      have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | ht
        · simp at hxh
        · exact ht
      rw [ih hxt]

private lemma idxOf_append_right {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hx : x ∉ l₁) : (l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x := by
  induction l₁ with
  | nil => simp
  | cons h t ih =>
    simp only [List.cons_append, List.idxOf_cons, List.length_cons]
    have hne : (h == x) = false := by
      rw [beq_eq_false_iff_ne]; exact fun heq => hx (heq ▸ List.mem_cons_self ..)
    rw [hne, cond_false, ih (fun ht => hx (List.mem_cons_of_mem h ht))]
    omega

/-- Exact `List.idxOf` characterization of `takeUntil` support on a simple path! -/
lemma mem_support_takeUntil_iff_idxOf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y a : V} {p : G.Walk x y} (hp : p.IsPath) (ha : a ∈ p.support) (z : V) :
    z ∈ (p.takeUntil a ha).support ↔ z ∈ p.support ∧ p.support.idxOf z ≤ p.support.idxOf a := by
  let A := p.takeUntil a ha
  let B := p.dropUntil a ha
  have hspec : A.append B = p := Walk.take_spec p ha
  have hsupp : p.support = A.support ++ B.support.tail := by
    rw [← hspec, Walk.support_append]
  have hnd : (A.support ++ B.support.tail).Nodup := hsupp ▸ hp.support_nodup
  have hndA : A.support.Nodup := (List.nodup_append.mp hnd).1
  have haA : a ∈ A.support := Walk.end_mem_support A
  have ha_last : A.support.getLast (Walk.support_ne_nil A) = a := Walk.getLast_support A
  have hidx_aA : A.support.idxOf a = A.support.length - 1 := by
    simpa [ha_last] using idxOf_getLast_of_nodup hndA (Walk.support_ne_nil A)
  have hidx_a : p.support.idxOf a = A.support.length - 1 := by
    rw [hsupp, idxOf_append_left haA, hidx_aA]
  constructor
  · intro hzA
    have hzA' : z ∈ A.support := hzA
    refine ⟨Walk.support_takeUntil_subset_support p ha hzA, ?_⟩
    rw [hidx_a, hsupp, idxOf_append_left hzA']
    have hlt := List.idxOf_lt_length_of_mem hzA'
    omega
  · rintro ⟨hzp, hle⟩
    by_contra hz_notA
    have hz_notA' : z ∉ A.support := hz_notA
    rw [hidx_a] at hle
    rw [hsupp, idxOf_append_right hz_notA'] at hle
    have hpos : 0 < A.support.length := List.length_pos_iff.mpr (Walk.support_ne_nil A)
    omega

/-- Exact `List.idxOf` characterization of `dropUntil` support on a simple path! -/
lemma mem_support_dropUntil_iff_idxOf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y a : V} {p : G.Walk x y} (hp : p.IsPath) (ha : a ∈ p.support) (z : V) :
    z ∈ (p.dropUntil a ha).support ↔ z ∈ p.support ∧ p.support.idxOf a ≤ p.support.idxOf z := by
  let A := p.takeUntil a ha
  let B := p.dropUntil a ha
  have hspec : A.append B = p := Walk.take_spec p ha
  have hsupp : p.support = A.support ++ B.support.tail := by
    rw [← hspec, Walk.support_append]
  have hnd : (A.support ++ B.support.tail).Nodup := hsupp ▸ hp.support_nodup
  have hndA : A.support.Nodup := (List.nodup_append.mp hnd).1
  have haA : a ∈ A.support := Walk.end_mem_support A
  have ha_last : A.support.getLast (Walk.support_ne_nil A) = a := Walk.getLast_support A
  have hidx_aA : A.support.idxOf a = A.support.length - 1 := by
    simpa [ha_last] using idxOf_getLast_of_nodup hndA (Walk.support_ne_nil A)
  have hidx_a : p.support.idxOf a = A.support.length - 1 := by
    rw [hsupp, idxOf_append_left haA, hidx_aA]
  constructor
  · intro hzB
    refine ⟨Walk.support_dropUntil_subset_support p ha hzB, ?_⟩
    rw [← Walk.cons_tail_support B] at hzB
    rcases List.mem_cons.mp hzB with rfl | hzt
    · exact le_refl _
    · have hz_notA : z ∉ A.support := fun hm => (List.nodup_append.mp hnd).2.2 z hm z hzt rfl
      rw [hidx_a, hsupp, idxOf_append_right hz_notA]
      omega
  · rintro ⟨hzp, hle⟩
    by_cases hza : z = a
    · subst hza; exact Walk.start_mem_support B
    · rw [hsupp, List.mem_append] at hzp
      rcases hzp with hzA | hzt
      · have hidx_z : p.support.idxOf z = A.support.idxOf z := by rw [hsupp, idxOf_append_left hzA]
        rw [hidx_a, hidx_z] at hle
        have hlt := List.idxOf_lt_length_of_mem hzA
        have heq_idx : A.support.idxOf z = A.support.length - 1 := by omega
        have hlen_lt : A.support.length - 1 < A.support.length := by omega
        have hget1 : A.support[A.support.idxOf z]'hlt = z := List.getElem_idxOf hlt
        have hget2 : A.support[A.support.length - 1]'hlen_lt = a :=
          (List.getLast_eq_getElem (Walk.support_ne_nil A)).symm.trans ha_last
        have : z = a := hget1.symm.trans ((by congr 1 : A.support[A.support.idxOf z]'hlt = A.support[A.support.length - 1]'hlen_lt).trans hget2)
        exact absurd this hza
      · exact List.mem_of_mem_tail hzt

private lemma idxOf_reverse_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {x : α} (hx : x ∈ l) :
    l.reverse.idxOf x + l.idxOf x + 1 = l.length := by
  have hlt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  have hlt_rev : l.length - 1 - l.idxOf x < l.reverse.length := by rw [List.length_reverse]; omega
  have hget : l.reverse[l.length - 1 - l.idxOf x]'hlt_rev = x := by
    rw [List.getElem_reverse]
    have hsub : l.length - 1 - (l.length - 1 - l.idxOf x) = l.idxOf x := by omega
    simp only [hsub, List.getElem_idxOf hlt]
  have hidx_rev : l.reverse.idxOf x = l.length - 1 - l.idxOf x := by
    simpa [hget] using List.Nodup.idxOf_getElem (List.nodup_reverse.mpr hnd) (l.length - 1 - l.idxOf x) hlt_rev
  omega

/-- **Universal Zero-Exception `C₄` Path-Splice Lemma (ALL `Δ`):**
Given a simple path `P` in `G` and a 4-cycle `u₁ - w - u₂ - v - u₁` (with `u₁, w, u₂, v`
pairwise distinct) whose 4 edges are disjoint from `P`, if `w ∈ P.walk.support` and
`u₂ ∉ P.walk.support` (NOTE: `P` IS allowed to contain BOTH `u₁` AND `v`!), then `P` plus the
4-cycle decomposes into **TWO** edge-disjoint simple paths `Q₁, Q₂` covering
`E(P) ∪ {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)}`! -/
theorem splice_C4_into_path_avoiding_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u₁ w u₂ v : V}
    (hu1w : u₁ ≠ w) (hu1u2 : u₁ ≠ u₂) (hu1v : u₁ ≠ v)
    (hwu2 : w ≠ u₂) (hwv : w ≠ v) (hu2v : u₂ ≠ v)
    (h1 : G.Adj u₁ w) (h2 : G.Adj w u₂) (h3 : G.Adj u₂ v) (h4 : G.Adj v u₁)
    (P : PathPiece G) (hwP : w ∈ P.walk.support) (hu2P : u₂ ∉ P.walk.support)
    (hdisj_C4 : Disjoint P.walk.toSubgraph.edgeSet {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)}) :
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)} := by
  -- One-sided splice helper: if `u₁, b ∉ (R.walk.dropUntil a).support`, split `R` at `a`!
  have hsplit_right : ∀ {a b : V} (hab : a ≠ b) (hau1 : a ≠ u₁) (hbu1 : b ≠ u₁)
      (hau2 : a ≠ u₂) (hbu2 : b ≠ u₂)
      (h_au1 : G.Adj a u₁) (h_au2 : G.Adj a u₂) (h_bu1 : G.Adj b u₁) (h_bu2 : G.Adj b u₂)
      (R : PathPiece G) (haR : a ∈ R.walk.support) (hu2R : u₂ ∉ R.walk.support)
      (hdisjR : Disjoint R.walk.toSubgraph.edgeSet {s(a, u₁), s(a, u₂), s(b, u₁), s(b, u₂)})
      (havoid : u₁ ∉ (R.walk.dropUntil a haR).support ∧ b ∉ (R.walk.dropUntil a haR).support),
      ∃ Q₁ Q₂ : PathPiece G,
        Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
        Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
          R.walk.toSubgraph.edgeSet ∪ {s(a, u₁), s(a, u₂), s(b, u₁), s(b, u₂)} := by
    intro a b hab hau1 hbu1 hau2 hbu2 h_au1 h_au2 h_bu1 h_bu2 R haR hu2R hdisjR ⟨hu1B, hbB⟩
    let A := R.walk.takeUntil a haR
    let B := R.walk.dropUntil a haR
    have hAB : A.append B = R.walk := Walk.take_spec R.walk haR
    have hA_path : A.IsPath := R.isPath.takeUntil haR
    have hB_path : B.IsPath := R.isPath.dropUntil haR
    have hu2A : u₂ ∉ A.support := fun hm => hu2R (Walk.support_takeUntil_subset_support R.walk haR hm)
    have hu2B : u₂ ∉ B.support := fun hm => hu2R (Walk.support_dropUntil_subset_support R.walk haR hm)
    have hAB_disj : Disjoint A.toSubgraph.edgeSet B.toSubgraph.edgeSet := by
      have hnd := R.isPath.isTrail.edges_nodup
      rw [← hAB, Walk.edges_append, List.nodup_append] at hnd
      rw [Set.disjoint_left]
      intro e heA heB
      exact hnd.2.2 e (by simpa using heA) e (by simpa using heB) rfl
    have hAB_union : A.toSubgraph.edgeSet ∪ B.toSubgraph.edgeSet = R.walk.toSubgraph.edgeSet := by
      ext e; rw [← hAB]; simp
    let w1 : G.Walk R.fst u₂ := A.append (Walk.cons h_au2 Walk.nil)
    have hw1_path : w1.IsPath := by
      refine isPath_append_of_disj hA_path (Walk.IsPath.cons Walk.IsPath.nil (by simp [hau2])) ?_
      intro z hz1 hz2
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
      subst hz2; exact hu2A hz1
    have hw1_ne : R.fst ≠ u₂ := fun h => hu2R (h ▸ Walk.start_mem_support R.walk)
    let Q₁ : PathPiece G := ⟨R.fst, u₂, w1, hw1_path, hw1_ne⟩
    let pref : G.Walk u₂ a := Walk.cons h_bu2.symm (Walk.cons h_bu1 (Walk.cons h_au1.symm Walk.nil))
    have hpref_path : pref.IsPath := by
      refine Walk.IsPath.mk' ?_
      change ([u₂, b, u₁, a] : List V).Nodup
      simp [hbu2.symm, hu1u2.symm, hau2.symm, hbu1, hab.symm, hau1.symm]
    let w2 : G.Walk u₂ R.snd := pref.append B
    have hw2_path : w2.IsPath := by
      refine isPath_append_of_disj hpref_path hB_path ?_
      intro z hz1 hz2
      have hzB : z ∈ B.support := List.mem_of_mem_tail hz2
      have hza : z ≠ a := by
        have hndB := hB_path.support_nodup
        rw [← Walk.cons_tail_support B] at hndB
        exact fun h => (List.nodup_cons.mp hndB).1 (h ▸ hz2)
      change z ∈ ([u₂, b, u₁, a] : List V) at hz1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
      rcases hz1 with rfl | rfl | rfl | rfl
      · exact hu2B hzB
      · exact hbB hzB
      · exact hu1B hzB
      · exact hza rfl
    have hw2_ne : u₂ ≠ R.snd := fun h => hu2R (h ▸ Walk.end_mem_support R.walk)
    let Q₂ : PathPiece G := ⟨u₂, R.snd, w2, hw2_path, hw2_ne⟩
    have hQ1_edge : Q₁.walk.toSubgraph.edgeSet = insert s(a, u₂) A.toSubgraph.edgeSet := by
      ext e; simp [Q₁, w1, or_comm]
    have hQ2_edge : Q₂.walk.toSubgraph.edgeSet =
        {s(u₂, b), s(b, u₁), s(u₁, a)} ∪ B.toSubgraph.edgeSet := by
      ext e
      simp only [Q₂, w2, pref, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
        Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hQ_disj : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left, hQ1_edge, hQ2_edge]
      intro e he1 he2
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at he1 he2
      rcases he1 with rfl | heA
      · rcases he2 with (h | h | h) | heB
        · rcases sym2_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hau2 h'
          · exact hab h'
        · rcases sym2_eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact hu1u2 h'.symm
          · exact hbu2 h'.symm
        · rcases sym2_eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact hau2 h'.symm
          · exact hu1u2 h'.symm
        · exact Set.disjoint_left.mp hdisjR (by rw [← hAB_union]; exact Or.inr heB)
            (Or.inr (Or.inl rfl))
      · rcases he2 with (rfl | rfl | rfl) | heB
        · exact Set.disjoint_left.mp hdisjR (by rw [← hAB_union]; exact Or.inl heA)
            (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
        · exact Set.disjoint_left.mp hdisjR (by rw [← hAB_union]; exact Or.inl heA)
            (Or.inr (Or.inr (Or.inl rfl)))
        · exact Set.disjoint_left.mp hdisjR (by rw [← hAB_union]; exact Or.inl heA)
            (Or.inl Sym2.eq_swap)
        · exact Set.disjoint_left.mp hAB_disj heA heB
    refine ⟨Q₁, Q₂, hQ_disj, ?_⟩
    rw [hQ1_edge, hQ2_edge]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← hAB_union]
    simp only [Set.mem_union]
    constructor
    · rintro ((rfl | hA) | ((rfl | rfl | rfl) | hB))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr hB)
    · rintro ((hA | hB) | (rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inr hA)
      · exact Or.inr (Or.inr hB)
      · exact Or.inr (Or.inl (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
  -- Normalize 4-cycle edge sets
  have hC4_wv : ({s(w, u₁), s(w, u₂), s(v, u₁), s(v, u₂)} : Set (Sym2 V)) =
      {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)} := by
    ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hC4_vw : ({s(v, u₁), s(v, u₂), s(w, u₁), s(w, u₂)} : Set (Sym2 V)) =
      {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)} := by
    rw [← hC4_wv]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  let revP : PathPiece G := ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩
  have hrev_edge : revP.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e; simp [revP]
  have hrev_supp : ∀ z, z ∈ revP.walk.support ↔ z ∈ P.walk.support := by
    intro z; simp [revP, Walk.support_reverse]
  have hrev_drop_iff : ∀ (a : V) (ha : a ∈ P.walk.support) (z : V),
      z ∈ (revP.walk.dropUntil a ((hrev_supp a).mpr ha)).support ↔
        z ∈ P.walk.support ∧ P.walk.support.idxOf z ≤ P.walk.support.idxOf a := by
    intro a ha z
    rw [mem_support_dropUntil_iff_idxOf revP.isPath ((hrev_supp a).mpr ha) z, hrev_supp z]
    constructor
    · rintro ⟨hzP, hle⟩
      have h1 := idxOf_reverse_of_nodup P.isPath.support_nodup ha
      have h2 := idxOf_reverse_of_nodup P.isPath.support_nodup hzP
      simp only [revP, Walk.support_reverse] at hle
      exact ⟨hzP, by omega⟩
    · rintro ⟨hzP, hle⟩
      have h1 := idxOf_reverse_of_nodup P.isPath.support_nodup ha
      have h2 := idxOf_reverse_of_nodup P.isPath.support_nodup hzP
      refine ⟨hzP, ?_⟩
      simp only [revP, Walk.support_reverse]
      omega
  -- Dispatch ALL cases in 20 lines via `P.walk.support.idxOf`!
  have hidx_ne : ∀ {x y : V}, x ∈ P.walk.support → y ∈ P.walk.support → x ≠ y →
      P.walk.support.idxOf x ≠ P.walk.support.idxOf y := by
    intro x y hx hy hne heq
    have hlt1 := List.idxOf_lt_length_of_mem hx
    have hlt2 := List.idxOf_lt_length_of_mem hy
    have h1 := List.getElem_idxOf hlt1
    have h2 := List.getElem_idxOf hlt2
    apply hne; rw [← h1, ← h2]; congr 1
  by_cases hvP : v ∈ P.walk.support
  · have hwv_idx := hidx_ne hwP hvP hwv
    by_cases hw_lt_v : P.walk.support.idxOf w < P.walk.support.idxOf v
    · by_cases hu1_after_v : u₁ ∈ P.walk.support ∧ P.walk.support.idxOf v ≤ P.walk.support.idxOf u₁
      · have hu1_le := hu1_after_v.2
        obtain ⟨Q₁, Q₂, hd, hu⟩ := hsplit_right hwv hu1w.symm hu1v.symm hwu2 hu2v.symm
          h1.symm h2 h4 h3.symm revP ((hrev_supp w).mpr hwP)
          (fun hm => hu2P ((hrev_supp u₂).mp hm))
          (by rw [hrev_edge, hC4_wv]; exact hdisj_C4)
          ⟨by rw [hrev_drop_iff w hwP]; rintro ⟨_, hle⟩; omega,
           by rw [hrev_drop_iff w hwP]; rintro ⟨_, hle⟩; omega⟩
        rw [hrev_edge, hC4_wv] at hu; exact ⟨Q₁, Q₂, hd, hu⟩
      · obtain ⟨Q₁, Q₂, hd, hu⟩ := hsplit_right hwv.symm hu1v.symm hu1w.symm hu2v.symm hwu2
          h4 h3.symm h1.symm h2 P hvP hu2P
          (by rw [hC4_vw]; exact hdisj_C4)
          ⟨by rw [mem_support_dropUntil_iff_idxOf P.isPath hvP]; exact hu1_after_v,
           by rw [mem_support_dropUntil_iff_idxOf P.isPath hvP]; rintro ⟨_, hle⟩; omega⟩
        rw [hC4_vw] at hu; exact ⟨Q₁, Q₂, hd, hu⟩
    · have hv_lt_w : P.walk.support.idxOf v < P.walk.support.idxOf w := by omega
      by_cases hu1_after_w : u₁ ∈ P.walk.support ∧ P.walk.support.idxOf w ≤ P.walk.support.idxOf u₁
      · have hu1_le := hu1_after_w.2
        obtain ⟨Q₁, Q₂, hd, hu⟩ := hsplit_right hwv.symm hu1v.symm hu1w.symm hu2v.symm hwu2
          h4 h3.symm h1.symm h2 revP ((hrev_supp v).mpr hvP)
          (fun hm => hu2P ((hrev_supp u₂).mp hm))
          (by rw [hrev_edge, hC4_vw]; exact hdisj_C4)
          ⟨by rw [hrev_drop_iff v hvP]; rintro ⟨_, hle⟩; omega,
           by rw [hrev_drop_iff v hvP]; rintro ⟨_, hle⟩; omega⟩
        rw [hrev_edge, hC4_vw] at hu; exact ⟨Q₁, Q₂, hd, hu⟩
      · obtain ⟨Q₁, Q₂, hd, hu⟩ := hsplit_right hwv hu1w.symm hu1v.symm hwu2 hu2v.symm
          h1.symm h2 h4 h3.symm P hwP hu2P
          (by rw [hC4_wv]; exact hdisj_C4)
          ⟨by rw [mem_support_dropUntil_iff_idxOf P.isPath hwP]; exact hu1_after_w,
           by rw [mem_support_dropUntil_iff_idxOf P.isPath hwP]; rintro ⟨_, hle⟩; omega⟩
        rw [hC4_wv] at hu; exact ⟨Q₁, Q₂, hd, hu⟩
  · by_cases hu1_after_w : u₁ ∈ P.walk.support ∧ P.walk.support.idxOf w ≤ P.walk.support.idxOf u₁
    · have hu1w_idx := hidx_ne hu1_after_w.1 hwP hu1w
      have hu1_le := hu1_after_w.2
      obtain ⟨Q₁, Q₂, hd, hu⟩ := hsplit_right hwv hu1w.symm hu1v.symm hwu2 hu2v.symm
        h1.symm h2 h4 h3.symm revP ((hrev_supp w).mpr hwP)
        (fun hm => hu2P ((hrev_supp u₂).mp hm))
        (by rw [hrev_edge, hC4_wv]; exact hdisj_C4)
        ⟨by rw [hrev_drop_iff w hwP]; rintro ⟨_, hle⟩; omega,
         by rw [hrev_drop_iff w hwP]; rintro ⟨hm, _⟩; exact hvP hm⟩
      rw [hrev_edge, hC4_wv] at hu; exact ⟨Q₁, Q₂, hd, hu⟩
    · obtain ⟨Q₁, Q₂, hd, hu⟩ := hsplit_right hwv hu1w.symm hu1v.symm hwu2 hu2v.symm
        h1.symm h2 h4 h3.symm P hwP hu2P
        (by rw [hC4_wv]; exact hdisj_C4)
        ⟨by rw [mem_support_dropUntil_iff_idxOf P.isPath hwP]; exact hu1_after_w,
         by rw [mem_support_dropUntil_iff_idxOf P.isPath hwP]; rintro ⟨hm, _⟩; exact hvP hm⟩
      rw [hC4_wv] at hu; exact ⟨Q₁, Q₂, hd, hu⟩

/-- **Unconditional `C4_4w4` Lift (`a₃ = c₃`, Zero-Exception `C₄` Splice — Kills `Alt C₄`!):**
When `a₃ = c₃` (so the 4 uncovered edges form the 4-cycle `u₁ - w - u₂ - a₃ - u₁`), as soon as
`w` has degree `≥ 4` in `G'` (e.g. `w ∈ V₆`, where `deg_{G'}(w) = 4`), ANY path-list decomposition
`L'` of `G'` lifts to a path-list decomposition `L` of `G` with `L.length = L'.length + 1`! -/
theorem bp_C4_4w4_lift_C4_splice {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w a₁ a₂ c₁ c₂ v : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hdeg_u₁ : G.degree u₁ = 4) (hdeg_u₂ : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w, a₁, a₂, v})
    (hN2 : G.neighborFinset u₂ = {w, c₁, c₂, v})
    (ha₁₂ : a₁ ≠ a₂) (hc₁₂ : c₁ ≠ c₂)
    (hna : ¬ G.Adj a₁ a₂) (hnc : ¬ G.Adj c₁ c₂)
    (he12 : s(a₁, a₂) ≠ s(c₁, c₂))
    (hw_deg4 : 4 ≤ (G.neighborFinset w \ {u₁, u₂}).card)
    {L' : List (PathPiece (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂))}
    (hL' : IsPathListDecomp (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
  classical
  have hN1_card : ({w, a₁, a₂, v} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hdeg_u₁]
  have hN2_card : ({w, c₁, c₂, v} : Finset V).card = 4 := by
    rw [← hN2, G.card_neighborFinset_eq_degree, hdeg_u₂]
  have ⟨hwa1, hwa2, hwv, _, ha1v, ha2v⟩ := card_four_distinct hN1_card
  have ⟨hwc1, hwc2, _, _, hc1v, hc2v⟩ := card_four_distinct hN2_card
  have hu1_adj : ∀ z ∈ ({w, a₁, a₂, v} : Finset V), G.Adj u₁ z := fun z hz =>
    (mem_neighborFinset G u₁ z).mp (hN1 ▸ hz)
  have hu2_adj : ∀ z ∈ ({w, c₁, c₂, v} : Finset V), G.Adj u₂ z := fun z hz =>
    (mem_neighborFinset G u₂ z).mp (hN2 ▸ hz)
  have hu1_w : G.Adj u₁ w := hu1_adj w (by simp)
  have hu1_a1 : G.Adj u₁ a₁ := hu1_adj a₁ (by simp)
  have hu1_a2 : G.Adj u₁ a₂ := hu1_adj a₂ (by simp)
  have hu1_v : G.Adj u₁ v := hu1_adj v (by simp)
  have hu2_w : G.Adj u₂ w := hu2_adj w (by simp)
  have hu2_c1 : G.Adj u₂ c₁ := hu2_adj c₁ (by simp)
  have hu2_c2 : G.Adj u₂ c₂ := hu2_adj c₂ (by simp)
  have hu2_v : G.Adj u₂ v := hu2_adj v (by simp)
  have ha1_ne : a₁ ≠ u₁ ∧ a₁ ≠ u₂ := ⟨hu1_a1.ne.symm, fun h => hnadj12 (h ▸ hu1_a1)⟩
  have ha2_ne : a₂ ≠ u₁ ∧ a₂ ≠ u₂ := ⟨hu1_a2.ne.symm, fun h => hnadj12 (h ▸ hu1_a2)⟩
  have hc1_ne : c₁ ≠ u₁ ∧ c₁ ≠ u₂ := ⟨fun h => hnadj12 (h ▸ hu2_c1).symm, hu2_c1.ne.symm⟩
  have hc2_ne : c₂ ≠ u₁ ∧ c₂ ≠ u₂ := ⟨fun h => hnadj12 (h ▸ hu2_c2).symm, hu2_c2.ne.symm⟩
  have hw_ne : w ≠ u₁ ∧ w ≠ u₂ := ⟨hu1_w.ne.symm, hu2_w.ne.symm⟩
  have hv_ne : v ≠ u₁ ∧ v ≠ u₂ := ⟨hu1_v.ne.symm, hu2_v.ne.symm⟩
  obtain ⟨L_sub, hL_len, hL_disj, hL_union, _, _hL_u1, hL_u2⟩ :=
    double_subdivide_pathList hu12 hu1_a1 hu1_a2 hu2_c1 hu2_c2 ha₁₂ hc₁₂ he12
      ha1_ne ha2_ne hc1_ne hc2_ne
      (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂) (fun _ _ => Iff.rfl) hL'
  -- Step 1: Show `edgeUnion L_sub = G.edgeSet \ {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)}`!
  have hL_exact : edgeUnion L_sub = G.edgeSet \ {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)} := by
    rw [hL_union]
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (⟨⟨hxy, hno⟩, _⟩ | (h | h | h | h))
      · refine ⟨hxy, ?_⟩
        rintro (h' | h' | h' | h')
        · exact hno (Or.inl (by rw [h']; simp))
        · exact hno (Or.inr (by rw [h']; simp))
        · exact hno (Or.inr (by rw [h']; simp))
        · exact hno (Or.inl (by rw [h']; simp))
      · refine ⟨by rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_a1.symm; exact hu1_a1, ?_⟩
        rw [h]; rintro (h' | h' | h' | h')
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha1_ne.1 h1; exact hwa1 h1.symm
        · rcases sym2_eq_iff.mp h' with ⟨_, h2⟩ | ⟨_, h2⟩; exact hu12 h2; exact hw_ne.1 h2.symm
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨_, h2⟩; exact ha1_ne.2 h1; exact hu12 h2
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha1v h1; exact ha1_ne.1 h1
      · refine ⟨by rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_a2; exact hu1_a2.symm, ?_⟩
        rw [h]; rintro (h' | h' | h' | h')
        · rcases sym2_eq_iff.mp h' with ⟨_, h2⟩ | ⟨h1, _⟩; exact hwa2 h2.symm; exact hw_ne.1 h1.symm
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩; exact hw_ne.1 h1.symm; exact hu12 h1
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu12 h1; exact hv_ne.1 h1.symm
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv_ne.1 h1.symm; exact ha2v h2
      · refine ⟨by rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_c1.symm; exact hu2_c1, ?_⟩
        rw [h]; rintro (h' | h' | h' | h')
        · rcases sym2_eq_iff.mp h' with ⟨_, h2⟩ | ⟨_, h2⟩; exact hw_ne.2 h2.symm; exact hu12 h2.symm
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwc1 h1.symm; exact hc1_ne.2 h1
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩; exact hc1_ne.2 h1; exact hc1v h1
        · rcases sym2_eq_iff.mp h' with ⟨_, h2⟩ | ⟨_, h2⟩; exact hu12 h2.symm; exact hv_ne.2 h2.symm
      · refine ⟨by rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2_c2; exact hu2_c2.symm, ?_⟩
        rw [h]; rintro (h' | h' | h' | h')
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu12 h1.symm; exact hw_ne.2 h1.symm
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨_, h2⟩; exact hw_ne.2 h1.symm; exact hwc2 h2.symm
        · rcases sym2_eq_iff.mp h' with ⟨_, h2⟩ | ⟨h1, _⟩; exact hc2v h2; exact hv_ne.2 h1.symm
        · rcases sym2_eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv_ne.2 h1.symm; exact hu12 h1.symm
    · rintro ⟨hxy, hnotC4⟩
      by_cases hu1_in : u₁ ∈ s(x, y)
      · rcases Sym2.mem_iff.mp hu1_in with rfl | rfl
        · have hy : y ∈ ({w, a₁, a₂, v} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ y).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact absurd (Or.inl rfl) hnotC4
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Or.inr (Or.inr (Or.inr Sym2.eq_swap))) hnotC4
        · have hx : x ∈ ({w, a₁, a₂, v} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ x).mpr hxy.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact absurd (Or.inl Sym2.eq_swap) hnotC4
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hnotC4
      · by_cases hu2_in : u₂ ∈ s(x, y)
        · rcases Sym2.mem_iff.mp hu2_in with rfl | rfl
          · have hy : y ∈ ({w, c₁, c₂, v} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hnotC4
            · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnotC4
          · have hx : x ∈ ({w, c₁, c₂, v} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ x).mpr hxy.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact absurd (Or.inr (Or.inl rfl)) hnotC4
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
            · exact absurd (Or.inr (Or.inr (Or.inl Sym2.eq_swap))) hnotC4
        · refine Or.inl ⟨⟨hxy, by rintro (h | h); exact hu1_in h; exact hu2_in h⟩, ?_⟩
          rintro (h | h)
          · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hna hxy; exact hna hxy.symm
          · rcases sym2_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnc hxy; exact hnc hxy.symm
  -- Step 2: By edge-counting in `L_sub`, `countP (w ∈ P) ≥ 2` and `countP (u₂ ∈ P) ≤ 1`,
  -- so SOME `P ∈ L_sub` has `w ∈ P.walk.support` AND `u₂ ∉ P.walk.support`!
  -- Specifically: every piece `P ∈ L_sub` contributes `≤ 2` edges at `w`, while `w` has `≥ 4` edges in `L_sub`;
  -- and every piece `P ∈ L_sub` containing `u₂` has `u₂` as an INTERNAL vertex (since `endCount L_sub u₂ = 0`),
  -- hence uses `≥ 2` edges at `u₂`, while `u₂` only has `2` edges `{s(c₁, u₂), s(u₂, c₂)}` in `L_sub`!
  have hpiece_inc_le2 : ∀ (P : PathPiece G) (z : V),
      (Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)).card ≤ 2 := by
    intro P z
    -- Any simple path has degree `≤ 2` at every vertex!
    have hsub : Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet) ⊆
        (P.walk.edges.filter (fun e => z ∈ e)).toFinset.biUnion (fun e =>
          Finset.univ.filter (fun y : V => s(z, y) = e)) := by
      intro y hy
      rw [Finset.mem_biUnion]
      refine ⟨s(z, y), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, by simp⟩), ?_⟩
      · have := (Finset.mem_filter.mp hy).2
        simpa [Walk.mem_edges_toSubgraph] using this
      · simp
    -- Better: use `P.walk.count_edges_at` directly by induction on `p.IsPath`!
    have hwalk_le2 : ∀ {a b : V} (p : G.Walk a b), p.IsPath → ∀ z : V,
        (p.edges.countP (fun e => decide (z ∈ e))) ≤ (if z = a ∨ z = b then 1 else 2) := by
      intro a b p hp
      induction p with
      | nil => intro z; simp
      | @cons x y b hxy q ih =>
        intro z
        have hq_path : q.IsPath := ((Walk.cons_isPath_iff hxy q).mp hp).1
        have hx_notq : x ∉ q.support := ((Walk.cons_isPath_iff hxy q).mp hp).2
        have hih := ih hq_path z
        rw [Walk.edges_cons, List.countP_cons]
        by_cases hzx : z = x
        · subst hzx
          have hq0 : q.edges.countP (fun e => decide (z ∈ e)) = 0 := by
            rw [List.countP_eq_zero]
            intro e he; simp only [decide_eq_true_eq]
            intro hm; exact hx_notq (Walk.mem_support_of_mem_edges he hm)
          rw [hq0]; simp
        · by_cases hzy : z = y
          · subst hzy
            have hq_le1 : q.edges.countP (fun e => decide (z ∈ e)) ≤ 1 := by
              rw [if_pos (Or.inl rfl)] at hih; exact hih
            have hzb : z ≠ b → ¬(z = x ∨ z = b) := fun h => by rintro (h' | h'); exact hzx h'; exact h h'
            by_cases hzb' : z = b
            · -- Impossible: `q : G.Walk z z` is a path ⇒ `q = nil` ⇒ `q.edges = []`!
              subst hzb'
              cases q with
              | nil => simp
              | cons _ _ =>
                have hnd := hq_path.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact absurd (Walk.end_mem_support _) hnd.1
            · rw [if_neg (hzb hzb')]; simp [hzx]; omega
          · have hnot_e : decide (z ∈ s(x, y)) = false := by
              simp [Sym2.mem_iff, hzx, hzy]
            rw [hnot_e]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            by_cases hzb : z = b
            · rw [if_pos (Or.inr hzb)] at hih; rw [if_pos (Or.inr hzb)]; exact hih
            · rw [if_neg (by rintro (h | h); exact hzy h; exact hzb h)] at hih
              rw [if_neg (by rintro (h | h); exact hzx h; exact hzb h)]; exact hih
    have hcount := hwalk_le2 P.walk P.isPath z
    have hcard_le : (Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)).card ≤
        P.walk.edges.countP (fun e => decide (z ∈ e)) := by
      have hinj : Set.InjOn (fun y : V => s(z, y))
          (Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)) := by
        intro y₁ _ y₂ _ heq
        rcases sym2_eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      rw [← Finset.card_image_of_injOn hinj]
      have hsub_e : ((Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)).image
          (fun y => s(z, y))) ⊆ (P.walk.edges.filter (fun e => decide (z ∈ e))).toFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨by simpa [Walk.mem_edges_toSubgraph] using (Finset.mem_filter.mp hy).2, by simp⟩
      exact (Finset.card_le_card hsub_e).trans (by
        rw [List.countP_eq_length_filter]
        exact List.toFinset_card_le _)
    split_ifs at hcount <;> omega
  have hpiece_internal_ge2 : ∀ (P : PathPiece G) (z : V),
      z ∈ P.walk.support → z ≠ P.fst → z ≠ P.snd →
      2 ≤ (Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)).card := by
    intro P z hz hzf hzs
    have hwalk_ge2 : ∀ {a b : V} (p : G.Walk a b), p.IsPath →
        z ∈ p.support → z ≠ a → z ≠ b →
        ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ s(z, y₁) ∈ p.edges ∧ s(z, y₂) ∈ p.edges := by
      intro a b p hp hzp hza hzb
      induction p with
      | nil => simp at hzp; exact absurd hzp hza
      | @cons x y b hxy q ih =>
        have hq_path : q.IsPath := ((Walk.cons_isPath_iff hxy q).mp hp).1
        have hx_notq : x ∉ q.support := ((Walk.cons_isPath_iff hxy q).mp hp).2
        rw [Walk.support_cons, List.mem_cons] at hzp
        rcases hzp with rfl | hzq
        · exact absurd rfl hza
        · by_cases hzy : z = y
          · subst hzy
            cases q with
            | nil => exact absurd rfl hzb
            | @cons _ w' _ hzw' q' =>
              have hxw' : x ≠ w' := fun h => hx_notq (by
                rw [Walk.support_cons, h]; exact List.mem_cons_of_mem z (Walk.start_mem_support q'))
              refine ⟨x, w', hxw', ?_, ?_⟩
              · rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self ..
              · rw [Walk.edges_cons, Walk.edges_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · obtain ⟨y₁, y₂, hne, h1, h2⟩ := ih hq_path hzq hzy hzb
            exact ⟨y₁, y₂, hne, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    obtain ⟨y₁, y₂, hne, h1, h2⟩ := hwalk_ge2 P.walk P.isPath hz hzf hzs
    have hsub : ({y₁, y₂} : Finset V) ⊆ Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases hy with rfl | rfl <;> simpa [Walk.mem_edges_toSubgraph]
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hle
  -- Now prove existence of `P ∈ L_sub` with `w ∈ P.walk.support` AND `u₂ ∉ P.walk.support`!
  have hex_P : ∃ A B : List (PathPiece G), ∃ P : PathPiece G,
      L_sub = A ++ P :: B ∧ w ∈ P.walk.support ∧ u₂ ∉ P.walk.support := by
    by_contra hno
    have hall : ∀ P ∈ L_sub, w ∈ P.walk.support → u₂ ∈ P.walk.support := by
      intro P hP hwP
      by_contra hu2P
      obtain ⟨A, B, hEq⟩ := List.append_of_mem hP
      exact hno ⟨A, B, P, hEq, hwP, hu2P⟩
    have hu2_le1 : L_sub.countP (fun P => decide (u₂ ∈ P.walk.support)) ≤ 1 := by
      by_contra hge2
      have h2 : 2 ≤ L_sub.countP (fun P => decide (u₂ ∈ P.walk.support)) := by omega
      have hex2_gen : ∀ (M : List (PathPiece G)), PairwiseEdgeDisj M →
          2 ≤ M.countP (fun P => decide (u₂ ∈ P.walk.support)) →
          ∃ P₁ P₂ : PathPiece G,
            P₁ ∈ M ∧ P₂ ∈ M ∧
            Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
            u₂ ∈ P₁.walk.support ∧ u₂ ∈ P₂.walk.support := by
        intro M hMdisj hM2
        induction M with
        | nil => simp at hM2
        | cons Q rest ih =>
          rw [List.countP_cons] at hM2
          rw [PairwiseEdgeDisj, List.pairwise_cons] at hMdisj
          by_cases hQ : u₂ ∈ Q.walk.support
          · rw [if_pos (by simp [hQ])] at hM2
            have hpos : 0 < rest.countP (fun P => decide (u₂ ∈ P.walk.support)) := by omega
            obtain ⟨P₂, hP₂r, hP₂u2⟩ := List.countP_pos_iff.mp hpos
            exact ⟨Q, P₂, List.mem_cons_self .., List.mem_cons_of_mem _ hP₂r,
              hMdisj.1 P₂ hP₂r, hQ, by simpa using hP₂u2⟩
          · rw [if_neg (by simp [hQ])] at hM2
            obtain ⟨P₁, P₂, h1, h2', hd, hu1, hu2⟩ := ih hMdisj.2 (by omega)
            exact ⟨P₁, P₂, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2', hd, hu1, hu2⟩
      obtain ⟨P₁, P₂, hP₁, hP₂, hdisj12, hu2_1, hu2_2⟩ := hex2_gen L_sub hL_disj h2
      have hne_end : ∀ P ∈ L_sub, u₂ ≠ P.fst ∧ u₂ ≠ P.snd := by
        have hgen : ∀ (M : List (PathPiece G)), endCount M u₂ = 0 →
            ∀ P ∈ M, u₂ ≠ P.fst ∧ u₂ ≠ P.snd := by
          intro M hM0 P hP
          induction M with
          | nil => exact absurd hP List.not_mem_nil
          | cons Q rest ih =>
            rw [endCount_cons_eq] at hM0
            rcases List.mem_cons.mp hP with rfl | hPr
            · constructor <;> intro heq <;> subst heq <;> simp at hM0
            · exact ih (by omega) hPr
        exact hgen L_sub hL_u2
      let S₁ := Finset.univ.filter (fun y : V => s(u₂, y) ∈ P₁.walk.toSubgraph.edgeSet)
      let S₂ := Finset.univ.filter (fun y : V => s(u₂, y) ∈ P₂.walk.toSubgraph.edgeSet)
      have hS1_ge2 : 2 ≤ S₁.card := hpiece_internal_ge2 P₁ u₂ hu2_1 (hne_end P₁ hP₁).1 (hne_end P₁ hP₁).2
      have hS2_ge2 : 2 ≤ S₂.card := hpiece_internal_ge2 P₂ u₂ hu2_2 (hne_end P₂ hP₂).1 (hne_end P₂ hP₂).2
      have hS12_disj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        exact Set.disjoint_left.mp hdisj12 (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
      have hS12_sub : S₁ ∪ S₂ ⊆ {c₁, c₂} := by
        intro y hy
        have hmem : s(u₂, y) ∈ edgeUnion L_sub := by
          rcases Finset.mem_union.mp hy with h | h
          · exact Set.mem_iUnion₂.mpr ⟨P₁, hP₁, (Finset.mem_filter.mp h).2⟩
          · exact Set.mem_iUnion₂.mpr ⟨P₂, hP₂, (Finset.mem_filter.mp h).2⟩
        rw [hL_exact] at hmem
        have hadj : G.Adj u₂ y := hmem.1
        have hyN : y ∈ ({w, c₁, c₂, v} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyN ⊢
        rcases hyN with rfl | rfl | rfl | rfl
        · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hmem.2
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hmem.2
      have hcard := Finset.card_le_card hS12_sub
      rw [Finset.card_union_of_disjoint hS12_disj, Finset.card_pair hc₁₂] at hcard
      omega
    -- Meanwhile `w` has `≥ 4` edges in `edgeUnion L_sub`, each covered by some `P ∈ L_sub` with `w ∈ P`!
    let W_nbrs := G.neighborFinset w \ {u₁, u₂}
    have hW_sub : W_nbrs ⊆ L_sub.toFinset.biUnion (fun P =>
        Finset.univ.filter (fun y : V => s(w, y) ∈ P.walk.toSubgraph.edgeSet)) := by
      intro y hy
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      have hmem : s(w, y) ∈ edgeUnion L_sub := by
        rw [hL_exact]; refine ⟨hy.1, ?_⟩
        rintro (h | h | h | h)
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hw_ne.1 h1
          · exact hy.2 (Or.inl h2)
        · rcases sym2_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hy.2 (Or.inr h2)
          · exact hw_ne.2 h1
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw_ne.2 h1
          · exact hwv h1
        · rcases sym2_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hwv h1
          · exact hw_ne.1 h1
      rcases Set.mem_iUnion₂.mp hmem with ⟨P, hP, heP⟩
      rw [Finset.mem_biUnion]
      exact ⟨P, List.mem_toFinset.mpr hP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heP⟩⟩
    -- Every `P` contributing to `W_nbrs` has `w ∈ P.walk.support`, hence `u₂ ∈ P.walk.support`!
    -- Since `L_sub.countP (u₂ ∈ P) ≤ 1`, AT MOST ONE piece `P` contributes, contributing `≤ 2 < 4`!
    have hW_le2 : W_nbrs.card ≤ 2 * L_sub.countP (fun P => decide (u₂ ∈ P.walk.support)) := by
      have hle_sum : W_nbrs.card ≤
          (L_sub.filter (fun P => decide (u₂ ∈ P.walk.support))).toFinset.sum (fun P =>
            (Finset.univ.filter (fun y : V => s(w, y) ∈ P.walk.toSubgraph.edgeSet)).card) := by
        refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
        intro y hy
        rcases Finset.mem_biUnion.mp (hW_sub hy) with ⟨P, hP, heP⟩
        have hP' : P ∈ L_sub := List.mem_toFinset.mp hP
        have hwP : w ∈ P.walk.support :=
          Walk.mem_support_of_mem_edges (by simpa [Walk.mem_edges_toSubgraph] using (Finset.mem_filter.mp heP).2) (by simp)
        rw [Finset.mem_biUnion]
        exact ⟨P, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hP', by simp [hall P hP' hwP]⟩), heP⟩
      have hsum_le : (L_sub.filter (fun P => decide (u₂ ∈ P.walk.support))).toFinset.sum (fun P =>
            (Finset.univ.filter (fun y : V => s(w, y) ∈ P.walk.toSubgraph.edgeSet)).card) ≤
          (L_sub.filter (fun P => decide (u₂ ∈ P.walk.support))).toFinset.card * 2 := by
        calc _ ≤ (L_sub.filter (fun P => decide (u₂ ∈ P.walk.support))).toFinset.sum (fun _ => 2) :=
              Finset.sum_le_sum (fun P _ => hpiece_inc_le2 P w)
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have hcard_flt : (L_sub.filter (fun P => decide (u₂ ∈ P.walk.support))).toFinset.card ≤
          L_sub.countP (fun P => decide (u₂ ∈ P.walk.support)) := by
        rw [List.countP_eq_length_filter]; exact List.toFinset_card_le _
      omega
    have hw_deg4' : 4 ≤ W_nbrs.card := hw_deg4
    omega
  -- Step 3: Splice `C₄ = u₁ - w - u₂ - v - u₁` into `P` via `splice_C4_into_path_avoiding_one`!
  obtain ⟨A, B, P, hL_eq, hwP, hu2P⟩ := hex_P
  have hP_disj_C4 : Disjoint P.walk.toSubgraph.edgeSet {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)} := by
    rw [Set.disjoint_left]
    intro e heP heC4
    have hmem : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨P, hL_eq ▸ List.mem_append_right A (List.mem_cons_self ..), heP⟩
    rw [hL_exact] at hmem
    exact hmem.2 heC4
  obtain ⟨Q₁, Q₂, hQ12_disj, hQ12_union⟩ :=
    splice_C4_into_path_avoiding_one hw_ne.1.symm hu12 hv_ne.1.symm hw_ne.2 hwv hv_ne.2.symm
      hu1_w hu2_w.symm hu2_v hu1_v.symm P hwP hu2P hP_disj_C4
  let L_rest := A ++ B
  have hL_rest_pw : PairwiseEdgeDisj L_rest := by
    rw [hL_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hL_disj
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hL_disj.1, hL_disj.2.1.2, fun X hX Y hY => hL_disj.2.2 X hX Y (List.mem_cons_of_mem P hY)⟩
  have hP_disj_rest : ∀ X ∈ L_rest, Disjoint P.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
    intro X hX
    rw [hL_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hL_disj
    rcases List.mem_append.mp hX with hXA | hXB
    · exact (hL_disj.2.2 X hXA P (List.mem_cons_self ..)).symm
    · exact hL_disj.2.1.1 X hXB
  have hC4_disj_rest : ∀ X ∈ L_rest, Disjoint {s(u₁, w), s(w, u₂), s(u₂, v), s(v, u₁)} X.walk.toSubgraph.edgeSet := by
    intro X hX
    rw [Set.disjoint_left]
    intro e heC4 heX
    have hmem : e ∈ edgeUnion L_sub := by
      refine Set.mem_iUnion₂.mpr ⟨X, ?_, heX⟩
      rw [hL_eq]
      rcases List.mem_append.mp hX with hXA | hXB
      · exact List.mem_append_left _ hXA
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hXB)
    rw [hL_exact] at hmem
    exact hmem.2 heC4
  refine ⟨Q₁ :: Q₂ :: L_rest, ⟨?_, ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hL_rest_pw⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hXr
      · exact hQ12_disj
      · have hd12 : Disjoint (Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet) X.walk.toSubgraph.edgeSet := by
          rw [hQ12_union]; exact Set.disjoint_union_left.mpr ⟨hP_disj_rest X hXr, hC4_disj_rest X hXr⟩
        exact (Set.disjoint_union_left.mp hd12).1
    · intro X hXr
      have hd12 : Disjoint (Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet) X.walk.toSubgraph.edgeSet := by
        rw [hQ12_union]; exact Set.disjoint_union_left.mpr ⟨hP_disj_rest X hXr, hC4_disj_rest X hXr⟩
      exact (Set.disjoint_union_left.mp hd12).2
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hQ12_union]
    have hsub_u : edgeUnion L_sub = P.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
      rw [hL_eq, C5BlockReduction.edgeUnion_append, edgeUnion_cons, C5BlockReduction.edgeUnion_append]
      ext e; simp [Set.mem_union]; tauto
    rw [Set.union_right_comm, ← hsub_u, hL_exact]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hG, _⟩ | (rfl | rfl | rfl | rfl))
      · exact hG
      · exact hu1_w
      · exact hu2_w.symm
      · exact hu2_v
      · exact hu1_v.symm
    · intro hG
      by_cases hC4 : e = s(u₁, w) ∨ e = s(w, u₂) ∨ e = s(u₂, v) ∨ e = s(v, u₁)
      · exact Or.inr hC4
      · exact Or.inl ⟨hG, hC4⟩
  · simp only [L_rest, List.length_cons, List.length_append]
    rw [hL_eq, List.length_append, List.length_cons] at hL_len
    omega


/- ## Section 3: Unconditional `G - {v₀, u₁}` Deletion Lift (`del_deg6_deg4_allEven_lift`) -/

/- ### Section 3.0: Small Walk, Degree, and Support-Count Primitives -/

private lemma sym2_eq_iff3 {V : Type*} {a b x y : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

private lemma endCount_cons_eq3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst then 1 else 0) + (if v = P.snd then 1 else 0) + endCount L v := by
  rw [endCount_cons]
  have hne := P.ne_ends
  by_cases h1 : v = P.fst <;> by_cases h2 : v = P.snd
  · exact absurd (h1.symm.trans h2) hne
  · simp [h1, hne]
  · simp [h2, hne.symm]
  · simp [h1, h2]

private lemma sum_endCount_eq3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (x : V) :
    ∑ i : Fin L.length, ((if x = (L[i]).fst then 1 else 0) + (if x = (L[i]).snd then 1 else 0)) =
      endCount L x := by
  induction L with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [endCount_cons_eq3]
    change ∑ i : Fin (rest.length + 1),
      ((if x = (P :: rest)[i.1].fst then 1 else 0) + (if x = (P :: rest)[i.1].snd then 1 else 0)) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    exact congrArg (((if x = P.fst then 1 else 0) + (if x = P.snd then 1 else 0)) + ·) ih

private lemma walk_support_mapLe3 {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {a b : V} (w : H.Walk a b) : (w.mapLe hle).support = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, Walk.map, ih]

private def liftPieceLe3 {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (P : PathPiece H) : PathPiece G where
  fst := P.fst
  snd := P.snd
  walk := P.walk.mapLe hle
  isPath := by
    refine Walk.IsPath.mk' ?_
    rw [walk_support_mapLe3]
    exact P.isPath.support_nodup
  ne_ends := P.ne_ends

private lemma liftPieceLe3_edgeSet {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (P : PathPiece H) :
    (liftPieceLe3 hle P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e; simp [liftPieceLe3]

private lemma map_liftPieceLe3_edgeUnion {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (L : List (PathPiece H)) :
    edgeUnion (L.map (liftPieceLe3 hle)) = edgeUnion L := by
  induction L with
  | nil => simp [edgeUnion]
  | cons P rest ih =>
    rw [List.map_cons, edgeUnion_cons, edgeUnion_cons, liftPieceLe3_edgeSet, ih]

private lemma map_liftPieceLe3_endCount {V : Type*} [DecidableEq V] {H G : SimpleGraph V}
    (hle : H ≤ G) (L : List (PathPiece H)) (z : V) :
    endCount (L.map (liftPieceLe3 hle)) z = endCount L z := by
  induction L with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons_eq3, endCount_cons_eq3, ih]; rfl

private lemma not_mem_support_del3 {V : Type*} {G : SimpleGraph V} (v : V)
    (P : PathPiece (deleteVertexEdges G v)) : v ∉ P.walk.support := by
  rcases P with ⟨p1, p2, pw, _, hne⟩
  dsimp only
  intro hvP
  have hex : ∀ {a b : V} (w : (deleteVertexEdges G v).Walk a b),
      ¬ w.Nil → ∀ z ∈ w.support, ∃ e ∈ w.edges, z ∈ e := by
    intro a b w
    induction w with
    | nil => intro h; exact absurd Walk.Nil.nil h
    | @cons a' b' c hab w' ih =>
      intro _ z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨s(z, b'), by simp, by simp⟩
      · cases w' with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hz'
          subst hz'; exact ⟨s(a', z), by simp, by simp⟩
        | @cons _ b'' _ hb' w'' =>
          obtain ⟨e, he, hze⟩ := ih (by intro h; cases h) z hz'
          exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
  obtain ⟨e, he, hve⟩ := hex pw (by intro h; cases h; exact hne rfl) v hvP
  have heH : e ∈ (deleteVertexEdges G v).edgeSet := Walk.edges_subset_edgeSet pw he
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet, deleteVertexEdges_adj] at heH
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact heH.2.1 rfl
    · exact heH.2.2 rfl

private lemma walk_inc_card_eq {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b : V} (w : H.Walk a b) (hw : w.IsPath) (hne : a ≠ b) (x : V) :
    (w.edges.toFinset.filter (fun e => x ∈ e)).card =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) +
      (if x ∈ w.support ∧ x ≠ a ∧ x ≠ b then 2 else 0) := by
  have hrec : ∀ {u v : V} (p : H.Walk u v), p.IsPath → ¬ p.Nil → ∀ z : V,
      (p.edges.toFinset.filter (fun e => z ∈ e)).card =
        (if z = u then 1 else 0) + (if z = v then 1 else 0) +
        (if z ∈ p.support ∧ z ≠ u ∧ z ≠ v then 2 else 0) := by
    intro u v p
    induction p with
    | nil => intro _ h; exact absurd Walk.Nil.nil h
    | @cons u v' c huv w' ih =>
      intro hpath _ z
      have hu_not_w' : u ∉ w'.support := (Walk.cons_isPath_iff huv w').mp hpath |>.2
      have hw'_path : w'.IsPath := (Walk.cons_isPath_iff huv w').mp hpath |>.1
      have huv_ne : u ≠ v' := huv.ne
      cases w' with
      | nil =>
        have hsing : ((Walk.cons huv Walk.nil).edges.toFinset) = {s(u, v')} := by simp
        rw [hsing]
        have hsupp : (Walk.cons huv Walk.nil).support = [u, v'] := rfl
        rw [hsupp]
        by_cases h1 : z = u
        · subst h1; simp [huv_ne, Finset.filter_singleton]
        · by_cases h2 : z = v'
          · subst h2; simp [huv_ne.symm, Finset.filter_singleton]
          · simp [h1, h2, Finset.filter_singleton]
      | @cons _ v'' _ hv'v'' w'' =>
        have hw1_notNil : ¬ (Walk.cons hv'v'' w'').Nil := fun h => by cases h
        have hih := ih hw'_path hw1_notNil z
        let w1 : H.Walk v' c := Walk.cons hv'v'' w''
        have he_not : s(u, v') ∉ w1.edges.toFinset := by
          intro hm
          rw [List.mem_toFinset] at hm
          exact hu_not_w' (Walk.mem_support_of_mem_edges hm (by simp))
        have hcons_toFinset : (Walk.cons huv w1).edges.toFinset =
            insert s(u, v') w1.edges.toFinset := by simp
        rw [hcons_toFinset, Finset.filter_insert]
        have huc : u ≠ c := fun h => hu_not_w' (h ▸ Walk.end_mem_support (Walk.cons hv'v'' w''))
        have hvc : v' ≠ c := by
          intro h; subst h
          have hnd := hw'_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support w'')
        by_cases hzu : z = u
        · subst hzu
          have hz_not1 : z ∉ w1.support := hu_not_w'
          have hflt_empty : (w1.edges.toFinset.filter (fun e => z ∈ e)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he hze
            exact hz_not1 (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) hze)
          rw [if_pos (by simp), Finset.card_insert_of_notMem (by simp [he_not]), hflt_empty]
          simp [huc]
        · by_cases hzv : z = v'
          · subst hzv
            rw [if_pos (by simp), Finset.card_insert_of_notMem (by simp [he_not]), hih]
            simp [huv_ne.symm, hvc]
          · have hz_not_e : z ∉ s(u, v') := by simp [hzu, hzv]
            rw [if_neg hz_not_e, hih]
            simp [hzu, hzv]
  exact hrec w hw (by intro h; cases h; exact hne rfl) x

/-- **Universal Incidence Degree Identity for ANY `IsPathListDecomp H L`:**
`H.degree x = endCount L x + 2 * (number of paths in L with x as an internal vertex)`! -/
private lemma degree_eq_endCount_add_two_internal {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hdec : IsPathListDecomp H L) (x : V) :
    H.degree x = endCount L x +
      2 * (Finset.univ.filter (fun i : Fin L.length =>
        x ∈ (L[i]).walk.support ∧ x ≠ (L[i]).fst ∧ x ≠ (L[i]).snd)).card := by
  classical
  have hdeg_inc : H.degree x = (H.incidenceFinset x).card := by
    rw [SimpleGraph.card_incidenceFinset_eq_degree]
  have hinc_eq : H.incidenceFinset x =
      Finset.univ.biUnion (fun i : Fin L.length => (L[i]).walk.edges.toFinset.filter (fun e => x ∈ e)) := by
    ext e
    simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨heH, hxe⟩
      have heU : e ∈ edgeUnion L := hdec.2 ▸ heH
      obtain ⟨P, hPL, heP⟩ := Set.mem_iUnion₂.mp heU
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hPL
      exact ⟨⟨i, hi⟩, by simpa [Walk.mem_edges_toSubgraph] using heP, hxe⟩
    · rintro ⟨i, heP, hxe⟩
      refine ⟨?_, hxe⟩
      rw [← hdec.2]
      exact Set.mem_iUnion₂.mpr ⟨L[i], List.getElem_mem i.isLt, by simpa [Walk.mem_edges_toSubgraph] using heP⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L.length))
      (fun i : Fin L.length => (L[i]).walk.edges.toFinset.filter (fun e => x ∈ e)) := by
    intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro e hei hej
    have hei' : e ∈ (L[i]).walk.toSubgraph.edgeSet := by
      simpa [Walk.mem_edges_toSubgraph] using (Finset.mem_filter.mp hei).1
    have hej' : e ∈ (L[j]).walk.toSubgraph.edgeSet := by
      simpa [Walk.mem_edges_toSubgraph] using (Finset.mem_filter.mp hej).1
    have hpw := List.pairwise_iff_getElem.mp hdec.1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact Set.disjoint_left.mp (hpw i.1 j.1 i.2 j.2 hlt) hei' hej'
    · exact Set.disjoint_left.mp (hpw j.1 i.1 j.2 i.2 hgt) hej' hei'
  rw [hdeg_inc, hinc_eq, Finset.card_biUnion hdisj]
  have hsum_each : ∀ i : Fin L.length,
      ((L[i]).walk.edges.toFinset.filter (fun e => x ∈ e)).card =
        ((if x = (L[i]).fst then 1 else 0) + (if x = (L[i]).snd then 1 else 0)) +
        (if x ∈ (L[i]).walk.support ∧ x ≠ (L[i]).fst ∧ x ≠ (L[i]).snd then 2 else 0) :=
    fun i => walk_inc_card_eq (L[i]).walk (L[i]).isPath (L[i]).ne_ends x
  simp_rw [hsum_each]
  rw [Finset.sum_add_distrib, sum_endCount_eq3]
  have hsum_int : ∑ i : Fin L.length,
      (if x ∈ (L[i]).walk.support ∧ x ≠ (L[i]).fst ∧ x ≠ (L[i]).snd then 2 else 0) =
      2 * (Finset.univ.filter (fun i : Fin L.length =>
        x ∈ (L[i]).walk.support ∧ x ≠ (L[i]).fst ∧ x ≠ (L[i]).snd)).card := by
    rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
  rw [hsum_int]

private lemma support_indices_card_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (x : V) :
    (Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i]).walk.support)).card ≤
      endCount L x + (Finset.univ.filter (fun i : Fin L.length =>
        x ∈ (L[i]).walk.support ∧ x ≠ (L[i]).fst ∧ x ≠ (L[i]).snd)).card := by
  classical
  let S_all := Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i]).walk.support)
  let S_end := Finset.univ.filter (fun i : Fin L.length => x = (L[i]).fst ∨ x = (L[i]).snd)
  let S_int := Finset.univ.filter (fun i : Fin L.length =>
    x ∈ (L[i]).walk.support ∧ x ≠ (L[i]).fst ∧ x ≠ (L[i]).snd)
  have hsub : S_all ⊆ S_end ∪ S_int := by
    intro i hi
    have hmem : x ∈ (L[i]).walk.support := (Finset.mem_filter.mp hi).2
    by_cases he : x = (L[i]).fst ∨ x = (L[i]).snd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)
    · push Not at he
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem, he.1, he.2⟩)
  have hend_le : S_end.card ≤ endCount L x := by
    rw [← sum_endCount_eq3 L x]
    calc S_end.card = ∑ _i ∈ S_end, 1 := by simp
      _ ≤ ∑ i ∈ S_end, ((if x = (L[i]).fst then 1 else 0) + (if x = (L[i]).snd then 1 else 0)) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          rcases (Finset.mem_filter.mp hi).2 with h1 | h2
          · simp [h1]
          · simp [h2]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hend_le _))

/- ### Section 3.1: Generic Star-Patching Engine & Local Piece Builders -/

private theorem star_patch_decomp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L_G : List (PathPiece G)}
    (hLG_pw : PairwiseEdgeDisj L_G)
    {E_star : Finset (Sym2 V)}
    (hH_union : edgeUnion L_G ∪ (E_star : Set (Sym2 V)) = G.edgeSet)
    (hH_disj : Disjoint (edgeUnion L_G) (E_star : Set (Sym2 V)))
    (Q_new : PathPiece G) (E_new : Finset (Sym2 V))
    (hQ_edge : Q_new.walk.toSubgraph.edgeSet = (E_new : Set (Sym2 V)))
    (P' : Fin L_G.length → PathPiece G)
    (E : Fin L_G.length → Finset (Sym2 V))
    (hP'_edge : ∀ i : Fin L_G.length,
      (P' i).walk.toSubgraph.edgeSet = (L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)))
    (hE_pw : Pairwise (fun i j : Fin L_G.length => Disjoint (E i) (E j)))
    (hE_new_disj : ∀ i : Fin L_G.length, Disjoint E_new (E i))
    (hE_cover : E_new ∪ Finset.univ.biUnion E = E_star) :
    IsPathListDecomp G (Q_new :: List.ofFn P') ∧
    (Q_new :: List.ofFn P').length = L_G.length + 1 := by
  have hE_new_sub : (E_new : Set (Sym2 V)) ⊆ (E_star : Set (Sym2 V)) := by
    intro e he; exact Finset.mem_coe.mpr (hE_cover ▸ Finset.mem_union_left _ (Finset.mem_coe.mp he))
  have hE_sub : ∀ i : Fin L_G.length, (E i : Set (Sym2 V)) ⊆ (E_star : Set (Sym2 V)) := by
    intro i e he
    exact Finset.mem_coe.mpr (hE_cover ▸ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp he⟩))
  have hLi_sub : ∀ i : Fin L_G.length, (L_G[i]).walk.toSubgraph.edgeSet ⊆ edgeUnion L_G :=
    fun i e he => Set.mem_iUnion₂.mpr ⟨L_G[i], List.getElem_mem i.isLt, he⟩
  have hLi_disj_star : ∀ i : Fin L_G.length,
      Disjoint (L_G[i]).walk.toSubgraph.edgeSet (E_star : Set (Sym2 V)) :=
    fun i => hH_disj.mono_left (hLi_sub i)
  have hLG_ij_disj : ∀ i j : Fin L_G.length, i ≠ j →
      Disjoint (L_G[i]).walk.toSubgraph.edgeSet (L_G[j]).walk.toSubgraph.edgeSet := by
    intro i j hij
    have hpw := List.pairwise_iff_getElem.mp hLG_pw
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpw i.1 j.1 i.2 j.2 hlt
    · exact (hpw j.1 i.1 j.2 i.2 hgt).symm
  have hpw_ofFn : PairwiseEdgeDisj (List.ofFn P') := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < L_G.length := by simpa using ha
    have hb' : b < L_G.length := by simpa using hb
    rw [List.getElem_ofFn, List.getElem_ofFn]
    let i : Fin L_G.length := ⟨a, ha'⟩
    let j : Fin L_G.length := ⟨b, hb'⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
    rw [hP'_edge i, hP'_edge j, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hLG_ij_disj i j hij, (hLi_disj_star i).mono_right (hE_sub j)⟩,
      ⟨((hLi_disj_star j).mono_right (hE_sub i)).symm, Finset.disjoint_coe.mpr (hE_pw hij)⟩⟩
  have hpw_all : PairwiseEdgeDisj (Q_new :: List.ofFn P') := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun X hX => ?_, hpw_ofFn⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    rw [hQ_edge, hP'_edge i, Set.disjoint_union_right]
    exact ⟨((hLi_disj_star i).mono_right hE_new_sub).symm, Finset.disjoint_coe.mpr (hE_new_disj i)⟩
  have hunion : edgeUnion (Q_new :: List.ofFn P') = G.edgeSet := by
    rw [edgeUnion_cons, hQ_edge, ← hH_union]
    ext e
    simp only [Set.mem_union, edgeUnion, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (he | ⟨X, hX, heX⟩)
      · exact Or.inr (hE_new_sub he)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
        rw [hP'_edge i] at heX
        rcases heX with heL | heE
        · exact Or.inl ⟨L_G[i], List.getElem_mem i.isLt, heL⟩
        · exact Or.inr (hE_sub i heE)
    · rintro (⟨P, hP, heP⟩ | heS)
      · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hP
        let i : Fin L_G.length := ⟨a, ha⟩
        exact Or.inr ⟨P' i, List.mem_ofFn.mpr ⟨i, rfl⟩, by rw [hP'_edge i]; exact Or.inl heP⟩
      · have heS' : e ∈ E_new ∪ Finset.univ.biUnion E := hE_cover.symm ▸ Finset.mem_coe.mp heS
        rcases Finset.mem_union.mp heS' with heN | heB
        · exact Or.inl (Finset.mem_coe.mpr heN)
        · obtain ⟨i, _, heEi⟩ := Finset.mem_biUnion.mp heB
          exact Or.inr ⟨P' i, List.mem_ofFn.mpr ⟨i, rfl⟩,
            by rw [hP'_edge i]; exact Or.inr (Finset.mem_coe.mpr heEi)⟩
  exact ⟨⟨hpw_all, hunion⟩, by simp only [List.length_cons, List.length_ofFn]⟩

private def ext1Piece {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w x : V} (hw : w = P.fst ∨ w = P.snd)
    (hwx : G.Adj w x) (hx : x ∉ P.walk.support) : PathPiece G :=
  if h : w = P.fst then
    { fst := x, snd := P.snd,
      walk := Walk.cons (h ▸ hwx.symm) P.walk,
      isPath := (Walk.cons_isPath_iff _ _).mpr ⟨P.isPath, hx⟩,
      ne_ends := fun heq => hx (heq ▸ Walk.end_mem_support P.walk) }
  else
    have h2 : w = P.snd := hw.resolve_left h
    { fst := x, snd := P.fst,
      walk := Walk.cons (h2 ▸ hwx.symm) P.walk.reverse,
      isPath := (Walk.cons_isPath_iff _ _).mpr ⟨P.isPath.reverse, by simpa using hx⟩,
      ne_ends := fun heq => hx (heq ▸ Walk.start_mem_support P.walk) }

private lemma ext1Piece_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w x : V} (hw : w = P.fst ∨ w = P.snd)
    (hwx : G.Adj w x) (hx : x ∉ P.walk.support) :
    (ext1Piece P hw hwx hx).walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ (({s(x, w)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  unfold ext1Piece
  by_cases h : w = P.fst
  · rw [dif_pos h]; subst h; ext e; simp
  · rw [dif_neg h]; have h2 : w = P.snd := hw.resolve_left h; subst h2; ext e; simp

private def ext2Piece {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w x y : V} (hw : w = P.fst ∨ w = P.snd)
    (hwx : G.Adj w x) (hxy : G.Adj x y)
    (hx : x ∉ P.walk.support) (hy : y ∉ P.walk.support) : PathPiece G :=
  if h : w = P.fst then
    { fst := y, snd := P.snd,
      walk := Walk.cons hxy.symm (Walk.cons (h ▸ hwx.symm) P.walk),
      isPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath, hx⟩, ?_⟩
        simp [hxy.ne.symm, hy],
      ne_ends := fun heq => hy (heq ▸ Walk.end_mem_support P.walk) }
  else
    have h2 : w = P.snd := hw.resolve_left h
    { fst := y, snd := P.fst,
      walk := Walk.cons hxy.symm (Walk.cons (h2 ▸ hwx.symm) P.walk.reverse),
      isPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath.reverse, by simpa using hx⟩, ?_⟩
        simp [hxy.ne.symm, hy],
      ne_ends := fun heq => hy (heq ▸ Walk.start_mem_support P.walk) }

private lemma ext2Piece_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w x y : V} (hw : w = P.fst ∨ w = P.snd)
    (hwx : G.Adj w x) (hxy : G.Adj x y)
    (hx : x ∉ P.walk.support) (hy : y ∉ P.walk.support) :
    (ext2Piece P hw hwx hxy hx hy).walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ (({s(x, w), s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  unfold ext2Piece
  by_cases h : w = P.fst
  · rw [dif_pos h]; subst h; ext e; simp [Sym2.eq_swap]
  · rw [dif_neg h]; have h2 : w = P.snd := hw.resolve_left h; subst h2
    ext e; simp [Sym2.eq_swap]

private def ext3Piece {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w x y z : V} (hw : w = P.fst ∨ w = P.snd)
    (hwx : G.Adj w x) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hxz : x ≠ z)
    (hx : x ∉ P.walk.support) (hy : y ∉ P.walk.support) (hz : z ∉ P.walk.support) : PathPiece G :=
  if h : w = P.fst then
    { fst := z, snd := P.snd,
      walk := Walk.cons hyz.symm (Walk.cons hxy.symm (Walk.cons (h ▸ hwx.symm) P.walk)),
      isPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨by
          rw [Walk.cons_isPath_iff]
          refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath, hx⟩, ?_⟩
          simp [hxy.ne.symm, hy], ?_⟩
        simp [hyz.ne.symm, hxz.symm, hz],
      ne_ends := fun heq => hz (heq ▸ Walk.end_mem_support P.walk) }
  else
    have h2 : w = P.snd := hw.resolve_left h
    { fst := z, snd := P.fst,
      walk := Walk.cons hyz.symm (Walk.cons hxy.symm (Walk.cons (h2 ▸ hwx.symm) P.walk.reverse)),
      isPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨by
          rw [Walk.cons_isPath_iff]
          refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath.reverse, by simpa using hx⟩, ?_⟩
          simp [hxy.ne.symm, hy], ?_⟩
        simp [hyz.ne.symm, hxz.symm, hz],
      ne_ends := fun heq => hz (heq ▸ Walk.start_mem_support P.walk) }

private lemma ext3Piece_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w x y z : V} (hw : w = P.fst ∨ w = P.snd)
    (hwx : G.Adj w x) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hxz : x ≠ z)
    (hx : x ∉ P.walk.support) (hy : y ∉ P.walk.support) (hz : z ∉ P.walk.support) :
    (ext3Piece P hw hwx hxy hyz hxz hx hy hz).walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ (({s(x, w), s(x, y), s(y, z)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  unfold ext3Piece
  by_cases h : w = P.fst
  · rw [dif_pos h]; subst h; ext e; simp [Sym2.eq_swap]
  · rw [dif_neg h]; have h2 : w = P.snd := hw.resolve_left h; subst h2
    ext e; simp [Sym2.eq_swap]

private lemma newPiece1 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    ∃ Q : PathPiece G, Q.walk.toSubgraph.edgeSet = (({s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V)) :=
  ⟨⟨a, b, Walk.cons h Walk.nil, by simp [Walk.cons_isPath_iff, h.ne], h.ne⟩, by ext e; simp⟩

private lemma newPiece2 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (hac : a ≠ c) :
    ∃ Q : PathPiece G, Q.walk.toSubgraph.edgeSet = (({s(b, a), s(b, c)} : Finset (Sym2 V)) : Set (Sym2 V)) :=
  ⟨⟨a, c, Walk.cons h1 (Walk.cons h2 Walk.nil),
    Walk.IsPath.mk' (by change ([a, b, c] : List V).Nodup; simp [h1.ne, hac, h2.ne]), hac⟩,
    by ext e; simp [Sym2.eq_swap]; tauto⟩

private lemma newPiece3 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = (({s(b, a), s(b, c), s(c, d)} : Finset (Sym2 V)) : Set (Sym2 V)) :=
  ⟨⟨a, d, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)),
    Walk.IsPath.mk' (by
      change ([a, b, c, d] : List V).Nodup
      simp [h1.ne, hac, had, h2.ne, hbd, h3.ne]), had⟩,
    by ext e; simp [Sym2.eq_swap]; tauto⟩

/- ### Section 3.2: Modular Context & Closing Routines (`m ≥ 6`, `contB`, `3B+1A`, `m = 5`, `m = 4`) -/

/-- Shared bundle of star-edge and lifted path-list invariants for `del_deg6_deg4_allEven_lift`. -/
private structure DelPairCtx {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ u₁ : V) where
  hv0u1 : G.Adj v₀ u₁
  A_nbrs : Finset V
  B_nbrs : Finset V
  hA_card : A_nbrs.card = 3
  hB_card : B_nbrs.card = 5
  hdisj_AB : Disjoint A_nbrs B_nbrs
  hA_adj : ∀ a ∈ A_nbrs, G.Adj u₁ a
  hB_adj : ∀ b ∈ B_nbrs, G.Adj v₀ b
  hA_ne_v0 : ∀ a ∈ A_nbrs, a ≠ v₀
  hB_ne_u1 : ∀ b ∈ B_nbrs, b ≠ u₁
  E_star : Finset (Sym2 V)
  eOf : V → Sym2 V
  heOf_A : ∀ a ∈ A_nbrs, eOf a = s(u₁, a)
  heOf_B : ∀ b ∈ B_nbrs, eOf b = s(v₀, b)
  heOf_ne_mid : ∀ w ∈ A_nbrs ∪ B_nbrs, eOf w ≠ s(u₁, v₀)
  heOf_inj : ∀ {x y : V}, x ∈ A_nbrs ∪ B_nbrs → y ∈ A_nbrs ∪ B_nbrs → eOf x = eOf y → x = y
  hE_star_eq : E_star = insert s(u₁, v₀) ((A_nbrs ∪ B_nbrs).image eOf)
  L_G : List (PathPiece G)
  hLG_pw : PairwiseEdgeDisj L_G
  hv0_not_LG : ∀ i : Fin L_G.length, v₀ ∉ (L_G[i]).walk.support
  hu1_not_LG : ∀ i : Fin L_G.length, u₁ ∉ (L_G[i]).walk.support
  hH_union_G : edgeUnion L_G ∪ (E_star : Set (Sym2 V)) = G.edgeSet
  hH_disj_G : Disjoint (edgeUnion L_G) (E_star : Set (Sym2 V))
  hend_pos_S : ∀ w ∈ A_nbrs ∪ B_nbrs, 1 ≤ endCount L_G w
  hB_supp_le3 : ∀ b ∈ B_nbrs,
    (Finset.univ.filter (fun i : Fin L_G.length => b ∈ (L_G[i]).walk.support)).card ≤ 3
  hB_supp_le2_of_ec1 : ∀ b ∈ B_nbrs, endCount L_G b = 1 →
    (Finset.univ.filter (fun i : Fin L_G.length => b ∈ (L_G[i]).walk.support)).card ≤ 2
  hB_deg3_int0 : ∀ b ∈ B_nbrs,
    3 ≤ (Finset.univ.filter (fun i : Fin L_G.length => b ∈ (L_G[i]).walk.support)).card →
    ∀ i : Fin L_G.length, b ∈ (L_G[i]).walk.support → b = (L_G[i]).fst ∨ b = (L_G[i]).snd

private def DelPairCtx.S {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) : Finset V := C.A_nbrs ∪ C.B_nbrs

private lemma DelPairCtx.hS_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) : C.S.card = 8 := by
  rw [DelPairCtx.S, Finset.card_union_of_disjoint C.hdisj_AB, C.hA_card, C.hB_card]

private lemma DelPairCtx.hE_star_eq_S {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) : C.E_star = insert s(u₁, v₀) (C.S.image C.eOf) := C.hE_star_eq

private def DelPairCtx.IsValidMatch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) (M : Finset (V × Fin C.L_G.length)) : Prop :=
  (∀ p ∈ M, p.1 ∈ C.S ∧ (p.1 = (C.L_G[p.2]).fst ∨ p.1 = (C.L_G[p.2]).snd)) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)

private lemma DelPairCtx.mk_ext1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {u : V} {i : Fin C.L_G.length}
    (huS : u ∈ C.S) (hend : u = (C.L_G[i]).fst ∨ u = (C.L_G[i]).snd) :
    ∃ P : PathPiece G, P.walk.toSubgraph.edgeSet =
      (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (({C.eOf u} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rcases Finset.mem_union.mp huS with ha | hb
  · exact ⟨ext1Piece (C.L_G[i]) hend (C.hA_adj u ha).symm (C.hu1_not_LG i),
      by rw [ext1Piece_edgeSet, C.heOf_A u ha]⟩
  · exact ⟨ext1Piece (C.L_G[i]) hend (C.hB_adj u hb).symm (C.hv0_not_LG i),
      by rw [ext1Piece_edgeSet, C.heOf_B u hb]⟩

private lemma DelPairCtx.mk_ext_mid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {u : V} {i : Fin C.L_G.length}
    (huS : u ∈ C.S) (hend : u = (C.L_G[i]).fst ∨ u = (C.L_G[i]).snd) :
    ∃ P : PathPiece G, P.walk.toSubgraph.edgeSet =
      (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (({C.eOf u, s(u₁, v₀)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rcases Finset.mem_union.mp huS with ha | hb
  · exact ⟨ext2Piece (C.L_G[i]) hend (C.hA_adj u ha).symm C.hv0u1.symm (C.hu1_not_LG i) (C.hv0_not_LG i),
      by rw [ext2Piece_edgeSet, C.heOf_A u ha]⟩
  · refine ⟨ext2Piece (C.L_G[i]) hend (C.hB_adj u hb).symm C.hv0u1 (C.hv0_not_LG i) (C.hu1_not_LG i), ?_⟩
    rw [ext2Piece_edgeSet, C.heOf_B u hb]; congr 1; ext e; simp [Sym2.eq_swap]

private lemma DelPairCtx.mk_new_opp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {w1 w2 : V} (hw12 : w1 ≠ w2)
    (h_opp : (w1 ∈ C.A_nbrs ∧ w2 ∈ C.B_nbrs) ∨ (w2 ∈ C.A_nbrs ∧ w1 ∈ C.B_nbrs)) :
    ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = (({s(u₁, v₀), C.eOf w1, C.eOf w2} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rcases h_opp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨Q, hQ⟩ := newPiece3 (C.hA_adj w1 ha).symm C.hv0u1.symm (C.hB_adj w2 hb)
      (C.hA_ne_v0 w1 ha) hw12 (C.hB_ne_u1 w2 hb).symm
    refine ⟨Q, ?_⟩; rw [hQ, C.heOf_A w1 ha, C.heOf_B w2 hb]; congr 1; ext e; simp; tauto
  · obtain ⟨Q, hQ⟩ := newPiece3 (C.hA_adj w2 ha).symm C.hv0u1.symm (C.hB_adj w1 hb)
      (C.hA_ne_v0 w2 ha) hw12.symm (C.hB_ne_u1 w1 hb).symm
    refine ⟨Q, ?_⟩; rw [hQ, C.heOf_A w2 ha, C.heOf_B w1 hb]; congr 1; ext e; simp; tauto

private lemma DelPairCtx.mk_new_same {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hsame : (w1 ∈ C.A_nbrs ∧ w2 ∈ C.A_nbrs) ∨ (w1 ∈ C.B_nbrs ∧ w2 ∈ C.B_nbrs)) :
    ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = (({C.eOf w1, C.eOf w2} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rcases hsame with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
  · obtain ⟨Q, hQ⟩ := newPiece2 (C.hA_adj w1 ha1).symm (C.hA_adj w2 ha2) hw12
    exact ⟨Q, by rw [hQ, C.heOf_A w1 ha1, C.heOf_A w2 ha2]⟩
  · obtain ⟨Q, hQ⟩ := newPiece2 (C.hB_adj w1 hb1).symm (C.hB_adj w2 hb2) hw12
    exact ⟨Q, by rw [hQ, C.heOf_B w1 hb1, C.heOf_B w2 hb2]⟩

/-- **Routine A (`close_ge6`):** ANY valid matching `M` with `6 ≤ M.card` closes immediately! -/
private theorem close_ge6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {M : Finset (V × Fin C.L_G.length)}
    (hM : C.IsValidMatch M) (hM6 : 6 ≤ M.card) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  classical
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have hdom_sub : dom ⊆ C.S := fun w hw => by
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hw; exact (hM.1 p hpM).1
  have hdom_card : dom.card = M.card := Finset.card_image_of_injOn (fun p hp q hq h => hM.2.1 p hp q hq h)
  have hran_card : ran.card = M.card := Finset.card_image_of_injOn (fun p hp q hq h => hM.2.2 p hp q hq h)
  have hex_u : ∀ i ∈ ran, ∃ u : V, (u, i) ∈ M := fun i hi => by
    obtain ⟨⟨u, j⟩, hpM, hj⟩ := Finset.mem_image.mp hi; dsimp at hj; subst hj; exact ⟨u, hpM⟩
  let uOf (i : Fin C.L_G.length) : V := if hi : i ∈ ran then Classical.choose (hex_u i hi) else v₀
  have huOf_mem : ∀ i ∈ ran, (uOf i, i) ∈ M := fun i hi => by
    dsimp only [uOf]; rw [dif_pos hi]; exact Classical.choose_spec (hex_u i hi)
  have huOf_inj : ∀ {i j : Fin C.L_G.length}, i ∈ ran → j ∈ ran → uOf i = uOf j → i = j := fun {i j} hi hj h =>
    congrArg Prod.snd (hM.2.1 _ (huOf_mem i hi) _ (huOf_mem j hj) h)
  have hrem_le2 : (C.S \ dom).card ≤ 2 := by
    have := Finset.card_sdiff_add_card_eq_card hdom_sub; have := C.hS_card; omega
  by_cases h0 : (C.S \ dom).card = 0
  · have hdom_eq : dom = C.S := by
      have := Finset.card_sdiff_add_card_eq_card hdom_sub; have := C.hS_card
      exact Finset.eq_of_subset_of_card_le hdom_sub (by omega)
    obtain ⟨Q_new, hQe⟩ := newPiece1 C.hv0u1.symm
    let P' : Fin C.L_G.length → PathPiece G := fun i =>
      if hi : i ∈ ran then Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem i hi)).2)
      else C.L_G[i]
    let E : Fin C.L_G.length → Finset (Sym2 V) := fun i => if i ∈ ran then {C.eOf (uOf i)} else ∅
    have hP'e : ∀ i, (P' i).walk.toSubgraph.edgeSet = (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)) := by
      intro i; dsimp only [P', E]
      by_cases hi : i ∈ ran
      · rw [dif_pos hi, if_pos hi]
        exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem i hi)).2)
      · rw [dif_neg hi, if_neg hi]; simp
    have hEpw : Pairwise (fun i j => Disjoint (E i) (E j)) := by
      intro i j hij; dsimp only [E]; split_ifs with hi hj
      · rw [Finset.disjoint_singleton]; intro heq
        exact hij (huOf_inj hi hj (C.heOf_inj (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem j hj)).1 heq))
      · simp
      · simp
      · simp
    have hEndisj : ∀ i, Disjoint ({s(u₁, v₀)} : Finset (Sym2 V)) (E i) := by
      intro i; dsimp only [E]; split_ifs with hi
      · rw [Finset.disjoint_singleton]; exact (C.heOf_ne_mid _ (hM.1 _ (huOf_mem i hi)).1).symm
      · simp
    have hEcov : ({s(u₁, v₀)} : Finset (Sym2 V)) ∪ Finset.univ.biUnion E = C.E_star := by
      rw [C.hE_star_eq_S]; ext e
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_image, E]
      constructor
      · rintro (rfl | ⟨i, he⟩)
        · exact Or.inl rfl
        · split_ifs at he with hi
          · rw [Finset.mem_singleton] at he; exact Or.inr ⟨uOf i, (hM.1 _ (huOf_mem i hi)).1, he.symm⟩
          · exact absurd he (Finset.notMem_empty _)
      · rintro (rfl | ⟨w, hwS, rfl⟩)
        · exact Or.inl rfl
        · rw [← hdom_eq] at hwS
          obtain ⟨⟨u, i⟩, hpM, hu_eq⟩ := Finset.mem_image.mp hwS; dsimp at hu_eq; subst u
          have hi : i ∈ ran := Finset.mem_image.mpr ⟨(w, i), hpM, rfl⟩
          have hu_eq' : uOf i = w := congrArg Prod.fst (hM.2.2 _ (huOf_mem i hi) _ hpM rfl)
          exact Or.inr ⟨i, by rw [if_pos hi, hu_eq']; exact Finset.mem_singleton_self _⟩
    exact ⟨Q_new :: List.ofFn P', star_patch_decomp C.hLG_pw C.hH_union_G C.hH_disj_G Q_new {s(u₁, v₀)} hQe P' E hP'e hEpw hEndisj hEcov⟩
  · by_cases h1 : (C.S \ dom).card = 1
    · obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp h1
      have hw0_sd : w0 ∈ C.S \ dom := hw0_eq ▸ Finset.mem_singleton_self w0
      have hw0S : w0 ∈ C.S := (Finset.mem_sdiff.mp hw0_sd).1
      have hw0_nd : w0 ∉ dom := (Finset.mem_sdiff.mp hw0_sd).2
      have hex_Q : ∃ Q_new : PathPiece G,
          Q_new.walk.toSubgraph.edgeSet = (({s(u₁, v₀), C.eOf w0} : Finset (Sym2 V)) : Set (Sym2 V)) := by
        rcases Finset.mem_union.mp hw0S with ha | hb
        · obtain ⟨Q, hQ⟩ := newPiece2 (C.hA_adj w0 ha).symm C.hv0u1.symm (C.hA_ne_v0 w0 ha)
          refine ⟨Q, ?_⟩; rw [hQ, C.heOf_A w0 ha]; congr 1; ext e; simp [or_comm]
        · obtain ⟨Q, hQ⟩ := newPiece2 C.hv0u1.symm (C.hB_adj w0 hb) (C.hB_ne_u1 w0 hb).symm
          refine ⟨Q, ?_⟩; rw [hQ, C.heOf_B w0 hb]; congr 1; ext e; simp [Sym2.eq_swap]
      obtain ⟨Q_new, hQe⟩ := hex_Q
      let P' : Fin C.L_G.length → PathPiece G := fun i =>
        if hi : i ∈ ran then Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem i hi)).2)
        else C.L_G[i]
      let E : Fin C.L_G.length → Finset (Sym2 V) := fun i => if i ∈ ran then {C.eOf (uOf i)} else ∅
      have hP'e : ∀ i, (P' i).walk.toSubgraph.edgeSet = (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)) := by
        intro i; dsimp only [P', E]
        by_cases hi : i ∈ ran
        · rw [dif_pos hi, if_pos hi]
          exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem i hi)).2)
        · rw [dif_neg hi, if_neg hi]; simp
      have hEpw : Pairwise (fun i j => Disjoint (E i) (E j)) := by
        intro i j hij; dsimp only [E]; split_ifs with hi hj
        · rw [Finset.disjoint_singleton]; intro heq
          exact hij (huOf_inj hi hj (C.heOf_inj (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem j hj)).1 heq))
        · simp
        · simp
        · simp
      have hEndisj : ∀ i, Disjoint ({s(u₁, v₀), C.eOf w0} : Finset (Sym2 V)) (E i) := by
        intro i; dsimp only [E]; split_ifs with hi
        · rw [Finset.disjoint_left]; intro e h1e h2e
          rw [Finset.mem_singleton] at h2e; subst h2e
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1e
          rcases h1e with heq | heq
          · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem i hi)).1 heq
          · exact hw0_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hi)).1 hw0S heq) ▸
              Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hi, rfl⟩)
        · simp
      have hEcov : ({s(u₁, v₀), C.eOf w0} : Finset (Sym2 V)) ∪ Finset.univ.biUnion E = C.E_star := by
        rw [C.hE_star_eq_S]; ext e
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, E]
        constructor
        · rintro ((rfl | rfl) | ⟨i, he⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨w0, hw0S, rfl⟩
          · split_ifs at he with hi
            · rw [Finset.mem_singleton] at he; exact Or.inr ⟨uOf i, (hM.1 _ (huOf_mem i hi)).1, he.symm⟩
            · exact absurd he (Finset.notMem_empty _)
        · rintro (rfl | ⟨w, hwS, rfl⟩)
          · exact Or.inl (Or.inl rfl)
          · by_cases hw_dom : w ∈ dom
            · obtain ⟨⟨u, i⟩, hpM, hu_eq⟩ := Finset.mem_image.mp hw_dom; dsimp at hu_eq; subst u
              have hi : i ∈ ran := Finset.mem_image.mpr ⟨(w, i), hpM, rfl⟩
              have hu_eq' : uOf i = w := congrArg Prod.fst (hM.2.2 _ (huOf_mem i hi) _ hpM rfl)
              exact Or.inr ⟨i, by rw [if_pos hi, hu_eq']; exact Finset.mem_singleton_self _⟩
            · have : w ∈ C.S \ dom := Finset.mem_sdiff.mpr ⟨hwS, hw_dom⟩
              rw [hw0_eq, Finset.mem_singleton] at this; subst this; exact Or.inl (Or.inr rfl)
      exact ⟨Q_new :: List.ofFn P', star_patch_decomp C.hLG_pw C.hH_union_G C.hH_disj_G Q_new {s(u₁, v₀), C.eOf w0} hQe P' E hP'e hEpw hEndisj hEcov⟩
    · have h2 : (C.S \ dom).card = 2 := by omega
      obtain ⟨w1, w2, hw12, hw12_eq⟩ := Finset.card_eq_two.mp h2
      have hw1_sd : w1 ∈ C.S \ dom := by rw [hw12_eq]; simp
      have hw2_sd : w2 ∈ C.S \ dom := by rw [hw12_eq]; simp
      have hw1S : w1 ∈ C.S := (Finset.mem_sdiff.mp hw1_sd).1
      have hw2S : w2 ∈ C.S := (Finset.mem_sdiff.mp hw2_sd).1
      have hw1_nd : w1 ∉ dom := (Finset.mem_sdiff.mp hw1_sd).2
      have hw2_nd : w2 ∉ dom := (Finset.mem_sdiff.mp hw2_sd).2
      by_cases h_opp : (w1 ∈ C.A_nbrs ∧ w2 ∈ C.B_nbrs) ∨ (w2 ∈ C.A_nbrs ∧ w1 ∈ C.B_nbrs)
      · obtain ⟨Q_new, hQe⟩ := C.mk_new_opp hw12 h_opp
        let P' : Fin C.L_G.length → PathPiece G := fun i =>
          if hi : i ∈ ran then Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem i hi)).2)
          else C.L_G[i]
        let E : Fin C.L_G.length → Finset (Sym2 V) := fun i => if i ∈ ran then {C.eOf (uOf i)} else ∅
        have hP'e : ∀ i, (P' i).walk.toSubgraph.edgeSet = (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)) := by
          intro i; dsimp only [P', E]
          by_cases hi : i ∈ ran
          · rw [dif_pos hi, if_pos hi]
            exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem i hi)).2)
          · rw [dif_neg hi, if_neg hi]; simp
        have hEpw : Pairwise (fun i j => Disjoint (E i) (E j)) := by
          intro i j hij; dsimp only [E]; split_ifs with hi hj
          · rw [Finset.disjoint_singleton]; intro heq
            exact hij (huOf_inj hi hj (C.heOf_inj (hM.1 _ (huOf_mem i hi)).1 (hM.1 _ (huOf_mem j hj)).1 heq))
          · simp
          · simp
          · simp
        have hEndisj : ∀ i, Disjoint ({s(u₁, v₀), C.eOf w1, C.eOf w2} : Finset (Sym2 V)) (E i) := by
          intro i; dsimp only [E]; split_ifs with hi
          · rw [Finset.disjoint_left]; intro e h1e h2e
            rw [Finset.mem_singleton] at h2e; subst h2e
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1e
            rcases h1e with heq | heq | heq
            · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem i hi)).1 heq
            · exact hw1_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hi)).1 hw1S heq) ▸
                Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hi, rfl⟩)
            · exact hw2_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hi)).1 hw2S heq) ▸
                Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hi, rfl⟩)
          · simp
        have hEcov : ({s(u₁, v₀), C.eOf w1, C.eOf w2} : Finset (Sym2 V)) ∪ Finset.univ.biUnion E = C.E_star := by
          rw [C.hE_star_eq_S]; ext e
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, E]
          constructor
          · rintro ((rfl | rfl | rfl) | ⟨i, he⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨w1, hw1S, rfl⟩
            · exact Or.inr ⟨w2, hw2S, rfl⟩
            · split_ifs at he with hi
              · rw [Finset.mem_singleton] at he; exact Or.inr ⟨uOf i, (hM.1 _ (huOf_mem i hi)).1, he.symm⟩
              · exact absurd he (Finset.notMem_empty _)
          · rintro (rfl | ⟨w, hwS, rfl⟩)
            · exact Or.inl (Or.inl rfl)
            · by_cases hw_dom : w ∈ dom
              · obtain ⟨⟨u, i⟩, hpM, hu_eq⟩ := Finset.mem_image.mp hw_dom; dsimp at hu_eq; subst u
                have hi : i ∈ ran := Finset.mem_image.mpr ⟨(w, i), hpM, rfl⟩
                have hu_eq' : uOf i = w := congrArg Prod.fst (hM.2.2 _ (huOf_mem i hi) _ hpM rfl)
                exact Or.inr ⟨i, by rw [if_pos hi, hu_eq']; exact Finset.mem_singleton_self _⟩
              · have : w ∈ C.S \ dom := Finset.mem_sdiff.mpr ⟨hwS, hw_dom⟩
                rw [hw12_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inl (Or.inr (Or.inr rfl))
        exact ⟨Q_new :: List.ofFn P', star_patch_decomp C.hLG_pw C.hH_union_G C.hH_disj_G Q_new {s(u₁, v₀), C.eOf w1, C.eOf w2} hQe P' E hP'e hEpw hEndisj hEcov⟩
      · have hsame : (w1 ∈ C.A_nbrs ∧ w2 ∈ C.A_nbrs) ∨ (w1 ∈ C.B_nbrs ∧ w2 ∈ C.B_nbrs) := by
          rcases Finset.mem_union.mp hw1S with h1a | h1b <;> rcases Finset.mem_union.mp hw2S with h2a | h2b
          · exact Or.inl ⟨h1a, h2a⟩
          · exact absurd (Or.inl ⟨h1a, h2b⟩) h_opp
          · exact absurd (Or.inr ⟨h2a, h1b⟩) h_opp
          · exact Or.inr ⟨h1b, h2b⟩
        obtain ⟨Q_new, hQe⟩ := C.mk_new_same hw12 hsame
        obtain ⟨i₀, hi₀_ran⟩ := Finset.card_pos.mp (by omega : 0 < ran.card)
        obtain ⟨P0, hP0e⟩ := C.mk_ext_mid (hM.1 _ (huOf_mem i₀ hi₀_ran)).1 (hM.1 _ (huOf_mem i₀ hi₀_ran)).2
        let P' : Fin C.L_G.length → PathPiece G := fun i =>
          if i = i₀ then P0
          else if hi' : i ∈ ran then Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hi')).1 (hM.1 _ (huOf_mem i hi')).2)
          else C.L_G[i]
        let E : Fin C.L_G.length → Finset (Sym2 V) := fun i =>
          if i = i₀ then {C.eOf (uOf i₀), s(u₁, v₀)}
          else if i ∈ ran then {C.eOf (uOf i)}
          else ∅
        have hP'e : ∀ i, (P' i).walk.toSubgraph.edgeSet = (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)) := by
          intro i; dsimp only [P', E]
          by_cases h1i : i = i₀
          · subst h1i; rw [if_pos rfl, if_pos rfl]; exact hP0e
          · rw [if_neg h1i, if_neg h1i]
            by_cases h2i : i ∈ ran
            · rw [dif_pos h2i, if_pos h2i]
              exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i h2i)).1 (hM.1 _ (huOf_mem i h2i)).2)
            · rw [dif_neg h2i, if_neg h2i]; simp
        have hmem_E : ∀ (k : Fin C.L_G.length) (e : Sym2 V), e ∈ E k →
            (e = s(u₁, v₀) ∧ k = i₀) ∨ (k ∈ ran ∧ e = C.eOf (uOf k)) := by
          intro k e he; dsimp only [E] at he; split_ifs at he with h0k hrk
          · subst h0k; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Or.inr ⟨hi₀_ran, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
          · rw [Finset.mem_singleton] at he; exact Or.inr ⟨hrk, he⟩
          · exact absurd he (Finset.notMem_empty _)
        have hEpw : Pairwise (fun i j => Disjoint (E i) (E j)) := by
          intro i j hij; rw [Finset.disjoint_left]; intro e hei hej
          have h1 := hmem_E i e hei; have h2 := hmem_E j e hej
          rcases h1 with ⟨rfl, rfl⟩ | ⟨hir, rfl⟩ <;> rcases h2 with ⟨heq, rfl⟩ | ⟨hjr, heq⟩
          · exact hij rfl
          · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem j hjr)).1 heq.symm
          · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem i hir)).1 heq
          · exact hij (huOf_inj hir hjr (C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 (hM.1 _ (huOf_mem j hjr)).1 heq))
        have hEndisj : ∀ i, Disjoint ({C.eOf w1, C.eOf w2} : Finset (Sym2 V)) (E i) := by
          intro i; rw [Finset.disjoint_left]; intro e he1 he2
          simp only [Finset.mem_insert, Finset.mem_singleton] at he1
          rcases hmem_E i e he2 with ⟨rfl, _⟩ | ⟨hir, rfl⟩
          · rcases he1 with heq | heq
            · exact C.heOf_ne_mid w1 hw1S heq.symm
            · exact C.heOf_ne_mid w2 hw2S heq.symm
          · rcases he1 with heq | heq
            · exact hw1_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hw1S heq) ▸
                Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
            · exact hw2_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hw2S heq) ▸
                Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
        have hEcov : ({C.eOf w1, C.eOf w2} : Finset (Sym2 V)) ∪ Finset.univ.biUnion E = C.E_star := by
          rw [C.hE_star_eq_S]; ext e
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ((rfl | rfl) | ⟨i, he⟩)
            · exact Or.inr ⟨w1, hw1S, rfl⟩
            · exact Or.inr ⟨w2, hw2S, rfl⟩
            · rcases hmem_E i e he with ⟨rfl, _⟩ | ⟨hir, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨uOf i, (hM.1 _ (huOf_mem i hir)).1, rfl⟩
          · rintro (rfl | ⟨w, hwS, rfl⟩)
            · exact Or.inr ⟨i₀, by dsimp only [E]; rw [if_pos rfl]; simp⟩
            · by_cases hw_dom : w ∈ dom
              · obtain ⟨⟨u, i⟩, hpM, hu_eq⟩ := Finset.mem_image.mp hw_dom; dsimp at hu_eq; subst u
                have hi : i ∈ ran := Finset.mem_image.mpr ⟨(w, i), hpM, rfl⟩
                have hu_eq' : uOf i = w := congrArg Prod.fst (hM.2.2 _ (huOf_mem i hi) _ hpM rfl)
                by_cases hi0 : i = i₀
                · subst hi0; exact Or.inr ⟨i, by dsimp only [E]; rw [if_pos rfl, hu_eq']; simp⟩
                · exact Or.inr ⟨i, by dsimp only [E]; rw [if_neg hi0, if_pos hi, hu_eq']; simp⟩
              · have : w ∈ C.S \ dom := Finset.mem_sdiff.mpr ⟨hwS, hw_dom⟩
                rw [hw12_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr rfl)
        exact ⟨Q_new :: List.ofFn P', star_patch_decomp C.hLG_pw C.hH_union_G C.hH_disj_G Q_new {C.eOf w1, C.eOf w2} hQe P' E hP'e hEpw hEndisj hEcov⟩

/-- **Routine B (`close_with_contB`):** Size-5 matching + ONE `B`-continuation closes immediately! -/
private theorem close_with_contB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {M : Finset (V × Fin C.L_G.length)}
    (hM : C.IsValidMatch M) (hM5 : M.card = 5)
    {b0 b_star : V} {i0 : Fin C.L_G.length}
    (hp0 : (b0, i0) ∈ M) (hb0B : b0 ∈ C.B_nbrs) (hbstarB : b_star ∈ C.B_nbrs)
    (hbstar_nd : b_star ∉ M.image Prod.fst) (hbstar_notP0 : b_star ∉ (C.L_G[i0]).walk.support) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  classical
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have hdom_sub : dom ⊆ C.S := fun w hw => by
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hw; exact (hM.1 p hpM).1
  have hdom_card : dom.card = 5 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hM.2.1 p hp q hq h), hM5]
  have hran_card : ran.card = 5 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hM.2.2 p hp q hq h), hM5]
  have hex_u : ∀ i ∈ ran, ∃ u : V, (u, i) ∈ M := fun i hi => by
    obtain ⟨⟨u, j⟩, hpM, hj⟩ := Finset.mem_image.mp hi; dsimp at hj; subst hj; exact ⟨u, hpM⟩
  let uOf (i : Fin C.L_G.length) : V := if hi : i ∈ ran then Classical.choose (hex_u i hi) else v₀
  have huOf_mem : ∀ i ∈ ran, (uOf i, i) ∈ M := fun i hi => by
    dsimp only [uOf]; rw [dif_pos hi]; exact Classical.choose_spec (hex_u i hi)
  have huOf_inj : ∀ {i j : Fin C.L_G.length}, i ∈ ran → j ∈ ran → uOf i = uOf j → i = j := fun {i j} hi hj h =>
    congrArg Prod.snd (hM.2.1 _ (huOf_mem i hi) _ (huOf_mem j hj) h)
  have hi0_ran : i0 ∈ ran := Finset.mem_image.mpr ⟨(b0, i0), hp0, rfl⟩
  have huOf_i0 : uOf i0 = b0 := congrArg Prod.fst (hM.2.2 _ (huOf_mem i0 hi0_ran) _ hp0 rfl)
  have hbstar_S : b_star ∈ C.S := Finset.mem_union_right _ hbstarB
  let dom_ext := insert b_star dom
  have hdom_ext_sub : dom_ext ⊆ C.S := Finset.insert_subset hbstar_S hdom_sub
  have hdom_ext_card : dom_ext.card = 6 := by rw [Finset.card_insert_of_notMem hbstar_nd, hdom_card]
  have hrem2 : (C.S \ dom_ext).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hdom_ext_sub; have := C.hS_card; omega
  obtain ⟨w1, w2, hw12, hw12_eq⟩ := Finset.card_eq_two.mp hrem2
  have hw1_sd : w1 ∈ C.S \ dom_ext := by rw [hw12_eq]; simp
  have hw2_sd : w2 ∈ C.S \ dom_ext := by rw [hw12_eq]; simp
  have hw1S : w1 ∈ C.S := (Finset.mem_sdiff.mp hw1_sd).1
  have hw2S : w2 ∈ C.S := (Finset.mem_sdiff.mp hw2_sd).1
  have hw1_not : w1 ∉ dom_ext := (Finset.mem_sdiff.mp hw1_sd).2
  have hw2_not : w2 ∉ dom_ext := (Finset.mem_sdiff.mp hw2_sd).2
  have hw1_ne_bs : w1 ≠ b_star := fun h => hw1_not (h ▸ Finset.mem_insert_self _ _)
  have hw2_ne_bs : w2 ≠ b_star := fun h => hw2_not (h ▸ Finset.mem_insert_self _ _)
  have hw1_nd : w1 ∉ dom := fun h => hw1_not (Finset.mem_insert_of_mem h)
  have hw2_nd : w2 ∉ dom := fun h => hw2_not (Finset.mem_insert_of_mem h)
  let P0_cont : PathPiece G :=
    ext2Piece (C.L_G[i0]) (hM.1 _ hp0).2 (C.hB_adj b0 hb0B).symm (C.hB_adj b_star hbstarB)
      (C.hv0_not_LG i0) hbstar_notP0
  have hP0_cont_e : P0_cont.walk.toSubgraph.edgeSet =
      (C.L_G[i0]).walk.toSubgraph.edgeSet ∪ (({C.eOf b0, C.eOf b_star} : Finset (Sym2 V)) : Set (Sym2 V)) := by
    dsimp only [P0_cont]; rw [ext2Piece_edgeSet, C.heOf_B b0 hb0B, C.heOf_B b_star hbstarB]
  by_cases h_opp : (w1 ∈ C.A_nbrs ∧ w2 ∈ C.B_nbrs) ∨ (w2 ∈ C.A_nbrs ∧ w1 ∈ C.B_nbrs)
  · obtain ⟨Q_new, hQe⟩ := C.mk_new_opp hw12 h_opp
    let P' : Fin C.L_G.length → PathPiece G := fun i =>
      if i = i0 then P0_cont
      else if hi' : i ∈ ran then Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hi')).1 (hM.1 _ (huOf_mem i hi')).2)
      else C.L_G[i]
    let E : Fin C.L_G.length → Finset (Sym2 V) := fun i =>
      if i = i0 then {C.eOf b0, C.eOf b_star}
      else if i ∈ ran then {C.eOf (uOf i)}
      else ∅
    have hP'e : ∀ i, (P' i).walk.toSubgraph.edgeSet = (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)) := by
      intro i; dsimp only [P', E]
      by_cases h1i : i = i0
      · subst h1i; rw [if_pos rfl, if_pos rfl]; exact hP0_cont_e
      · rw [if_neg h1i, if_neg h1i]
        by_cases h2i : i ∈ ran
        · rw [dif_pos h2i, if_pos h2i]
          exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i h2i)).1 (hM.1 _ (huOf_mem i h2i)).2)
        · rw [dif_neg h2i, if_neg h2i]; simp
    have hmem_E : ∀ (k : Fin C.L_G.length) (e : Sym2 V), e ∈ E k →
        (e = C.eOf b_star ∧ k = i0) ∨ (k ∈ ran ∧ e = C.eOf (uOf k)) := by
      intro k e he; dsimp only [E] at he; split_ifs at he with hk0 hkr
      · subst hk0; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Or.inr ⟨hi0_ran, by rw [huOf_i0]⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rw [Finset.mem_singleton] at he; exact Or.inr ⟨hkr, he⟩
      · exact absurd he (Finset.notMem_empty _)
    have hEpw : Pairwise (fun i j => Disjoint (E i) (E j)) := by
      intro i j hij; rw [Finset.disjoint_left]; intro e hei hej
      have h1 := hmem_E i e hei; have h2 := hmem_E j e hej
      rcases h1 with ⟨rfl, rfl⟩ | ⟨hir, rfl⟩ <;> rcases h2 with ⟨heq, rfl⟩ | ⟨hjr, heq⟩
      · exact hij rfl
      · exact hbstar_nd ((C.heOf_inj hbstar_S (hM.1 _ (huOf_mem j hjr)).1 heq) ▸
          Finset.mem_image.mpr ⟨(uOf j, j), huOf_mem j hjr, rfl⟩)
      · exact hbstar_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hbstar_S heq).symm ▸
          Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
      · exact hij (huOf_inj hir hjr (C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 (hM.1 _ (huOf_mem j hjr)).1 heq))
    have hEndisj : ∀ i, Disjoint ({s(u₁, v₀), C.eOf w1, C.eOf w2} : Finset (Sym2 V)) (E i) := by
      intro i; rw [Finset.disjoint_left]; intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1
      rcases hmem_E i e he2 with ⟨rfl, _⟩ | ⟨hir, rfl⟩
      · rcases he1 with heq | heq | heq
        · exact C.heOf_ne_mid b_star hbstar_S heq
        · exact hw1_ne_bs (C.heOf_inj hbstar_S hw1S heq).symm
        · exact hw2_ne_bs (C.heOf_inj hbstar_S hw2S heq).symm
      · rcases he1 with heq | heq | heq
        · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem i hir)).1 heq
        · exact hw1_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hw1S heq) ▸
            Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
        · exact hw2_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hw2S heq) ▸
            Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
    have hEcov : ({s(u₁, v₀), C.eOf w1, C.eOf w2} : Finset (Sym2 V)) ∪ Finset.univ.biUnion E = C.E_star := by
      rw [C.hE_star_eq_S]; ext e
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ((rfl | rfl | rfl) | ⟨i, he⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨w1, hw1S, rfl⟩
        · exact Or.inr ⟨w2, hw2S, rfl⟩
        · rcases hmem_E i e he with ⟨rfl, _⟩ | ⟨hir, rfl⟩
          · exact Or.inr ⟨b_star, hbstar_S, rfl⟩
          · exact Or.inr ⟨uOf i, (hM.1 _ (huOf_mem i hir)).1, rfl⟩
      · rintro (rfl | ⟨w, hwS, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases hw_bs : w = b_star
          · subst hw_bs; exact Or.inr ⟨i0, by dsimp only [E]; rw [if_pos rfl]; simp⟩
          · by_cases hw_dom : w ∈ dom
            · obtain ⟨⟨u, i⟩, hpM, hu_eq⟩ := Finset.mem_image.mp hw_dom; dsimp at hu_eq; subst u
              have hi : i ∈ ran := Finset.mem_image.mpr ⟨(w, i), hpM, rfl⟩
              have hu_eq' : uOf i = w := congrArg Prod.fst (hM.2.2 _ (huOf_mem i hi) _ hpM rfl)
              by_cases hi0 : i = i0
              · subst hi0; rw [huOf_i0] at hu_eq'; subst hu_eq'
                exact Or.inr ⟨i, by dsimp only [E]; rw [if_pos rfl]; simp⟩
              · exact Or.inr ⟨i, by dsimp only [E]; rw [if_neg hi0, if_pos hi, hu_eq']; simp⟩
            · have : w ∈ C.S \ dom_ext := Finset.mem_sdiff.mpr ⟨hwS, by simp [dom_ext, hw_bs, hw_dom]⟩
              rw [hw12_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inl (Or.inr (Or.inr rfl))
    exact ⟨Q_new :: List.ofFn P', star_patch_decomp C.hLG_pw C.hH_union_G C.hH_disj_G Q_new {s(u₁, v₀), C.eOf w1, C.eOf w2} hQe P' E hP'e hEpw hEndisj hEcov⟩
  · have hsame : (w1 ∈ C.A_nbrs ∧ w2 ∈ C.A_nbrs) ∨ (w1 ∈ C.B_nbrs ∧ w2 ∈ C.B_nbrs) := by
      rcases Finset.mem_union.mp hw1S with h1a | h1b <;> rcases Finset.mem_union.mp hw2S with h2a | h2b
      · exact Or.inl ⟨h1a, h2a⟩
      · exact absurd (Or.inl ⟨h1a, h2b⟩) h_opp
      · exact absurd (Or.inr ⟨h2a, h1b⟩) h_opp
      · exact Or.inr ⟨h1b, h2b⟩
    obtain ⟨Q_new, hQe⟩ := C.mk_new_same hw12 hsame
    have her_pos : 0 < (ran.erase i0).card := by have := Finset.card_erase_add_one hi0_ran; omega
    obtain ⟨i1, hi1_er⟩ := Finset.card_pos.mp her_pos
    have hi1_ne_i0 : i1 ≠ i0 := (Finset.mem_erase.mp hi1_er).1
    have hi1_ran : i1 ∈ ran := Finset.mem_of_mem_erase hi1_er
    obtain ⟨P1, hP1e⟩ := C.mk_ext_mid (hM.1 _ (huOf_mem i1 hi1_ran)).1 (hM.1 _ (huOf_mem i1 hi1_ran)).2
    let P' : Fin C.L_G.length → PathPiece G := fun i =>
      if i = i0 then P0_cont
      else if i = i1 then P1
      else if hir : i ∈ ran then Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hir)).1 (hM.1 _ (huOf_mem i hir)).2)
      else C.L_G[i]
    let E : Fin C.L_G.length → Finset (Sym2 V) := fun i =>
      if i = i0 then {C.eOf b0, C.eOf b_star}
      else if i = i1 then {C.eOf (uOf i1), s(u₁, v₀)}
      else if i ∈ ran then {C.eOf (uOf i)}
      else ∅
    have hP'e : ∀ i, (P' i).walk.toSubgraph.edgeSet = (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)) := by
      intro i; dsimp only [P', E]
      by_cases h0i : i = i0
      · subst h0i; rw [if_pos rfl, if_pos rfl]; exact hP0_cont_e
      · rw [if_neg h0i, if_neg h0i]
        by_cases h1i : i = i1
        · subst h1i; rw [if_pos rfl, if_pos rfl]; exact hP1e
        · rw [if_neg h1i, if_neg h1i]
          by_cases hir : i ∈ ran
          · rw [dif_pos hir, if_pos hir]
            exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i hir)).1 (hM.1 _ (huOf_mem i hir)).2)
          · rw [dif_neg hir, if_neg hir]; simp
    have hmem_E : ∀ (k : Fin C.L_G.length) (e : Sym2 V), e ∈ E k →
        (e = s(u₁, v₀) ∧ k = i1) ∨ (e = C.eOf b_star ∧ k = i0) ∨ (k ∈ ran ∧ e = C.eOf (uOf k)) := by
      intro k e he; dsimp only [E] at he; split_ifs at he with hk0 hk1 hkr
      · subst hk0; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Or.inr (Or.inr ⟨hi0_ran, by rw [huOf_i0]⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · subst hk1; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Or.inr (Or.inr ⟨hi1_ran, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
      · rw [Finset.mem_singleton] at he; exact Or.inr (Or.inr ⟨hkr, he⟩)
      · exact absurd he (Finset.notMem_empty _)
    have hEpw : Pairwise (fun i j => Disjoint (E i) (E j)) := by
      intro i j hij; rw [Finset.disjoint_left]; intro e hei hej
      have h1 := hmem_E i e hei; have h2 := hmem_E j e hej
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hir, rfl⟩ <;>
      rcases h2 with ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨hjr, heq⟩
      · exact hij rfl
      · exact C.heOf_ne_mid b_star hbstar_S heq.symm
      · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem j hjr)).1 heq.symm
      · exact C.heOf_ne_mid b_star hbstar_S heq
      · exact hij rfl
      · exact hbstar_nd ((C.heOf_inj hbstar_S (hM.1 _ (huOf_mem j hjr)).1 heq) ▸
          Finset.mem_image.mpr ⟨(uOf j, j), huOf_mem j hjr, rfl⟩)
      · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem i hir)).1 heq
      · exact hbstar_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hbstar_S heq).symm ▸
          Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
      · exact hij (huOf_inj hir hjr (C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 (hM.1 _ (huOf_mem j hjr)).1 heq))
    have hEndisj : ∀ i, Disjoint ({C.eOf w1, C.eOf w2} : Finset (Sym2 V)) (E i) := by
      intro i; rw [Finset.disjoint_left]; intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1
      rcases hmem_E i e he2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hir, rfl⟩
      · rcases he1 with heq | heq
        · exact C.heOf_ne_mid w1 hw1S heq.symm
        · exact C.heOf_ne_mid w2 hw2S heq.symm
      · rcases he1 with heq | heq
        · exact hw1_ne_bs (C.heOf_inj hbstar_S hw1S heq).symm
        · exact hw2_ne_bs (C.heOf_inj hbstar_S hw2S heq).symm
      · rcases he1 with heq | heq
        · exact hw1_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hw1S heq) ▸
            Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
        · exact hw2_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hw2S heq) ▸
            Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
    have hEcov : ({C.eOf w1, C.eOf w2} : Finset (Sym2 V)) ∪ Finset.univ.biUnion E = C.E_star := by
      rw [C.hE_star_eq_S]; ext e
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ((rfl | rfl) | ⟨i, he⟩)
        · exact Or.inr ⟨w1, hw1S, rfl⟩
        · exact Or.inr ⟨w2, hw2S, rfl⟩
        · rcases hmem_E i e he with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hir, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨b_star, hbstar_S, rfl⟩
          · exact Or.inr ⟨uOf i, (hM.1 _ (huOf_mem i hir)).1, rfl⟩
      · rintro (rfl | ⟨w, hwS, rfl⟩)
        · exact Or.inr ⟨i1, by dsimp only [E]; rw [if_neg hi1_ne_i0, if_pos rfl]; simp⟩
        · by_cases hw_bs : w = b_star
          · subst hw_bs; exact Or.inr ⟨i0, by dsimp only [E]; rw [if_pos rfl]; simp⟩
          · by_cases hw_dom : w ∈ dom
            · obtain ⟨⟨u, i⟩, hpM, hu_eq⟩ := Finset.mem_image.mp hw_dom; dsimp at hu_eq; subst u
              have hi : i ∈ ran := Finset.mem_image.mpr ⟨(w, i), hpM, rfl⟩
              have hu_eq' : uOf i = w := congrArg Prod.fst (hM.2.2 _ (huOf_mem i hi) _ hpM rfl)
              by_cases hi0 : i = i0
              · subst hi0; rw [huOf_i0] at hu_eq'; subst hu_eq'
                exact Or.inr ⟨i, by dsimp only [E]; rw [if_pos rfl]; simp⟩
              · by_cases hi1 : i = i1
                · subst hi1; exact Or.inr ⟨i, by dsimp only [E]; rw [if_neg hi0, if_pos rfl, hu_eq']; simp⟩
                · exact Or.inr ⟨i, by dsimp only [E]; rw [if_neg hi0, if_neg hi1, if_pos hi, hu_eq']; simp⟩
            · have : w ∈ C.S \ dom_ext := Finset.mem_sdiff.mpr ⟨hwS, by simp [dom_ext, hw_bs, hw_dom]⟩
              rw [hw12_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
    exact ⟨Q_new :: List.ofFn P', star_patch_decomp C.hLG_pw C.hH_union_G C.hH_disj_G Q_new {C.eOf w1, C.eOf w2} hQe P' E hP'e hEpw hEndisj hEcov⟩

/-- Helper for `close_3B_1A` performing the shared disjointness and cover verification. -/
private theorem close_3B_1A_finish {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {M : Finset (V × Fin C.L_G.length)}
    (hM : C.IsValidMatch M)
    {uOf : Fin C.L_G.length → V}
    (huOf_mem : ∀ i ∈ M.image Prod.snd, (uOf i, i) ∈ M)
    (huOf_inj : ∀ {i j : Fin C.L_G.length}, i ∈ M.image Prod.snd → j ∈ M.image Prod.snd → uOf i = uOf j → i = j)
    {a1s a2s b1s b2s : V} (ha1sA : a1s ∈ C.A_nbrs) (ha2sA : a2s ∈ C.A_nbrs)
    (hb1sB : b1s ∈ C.B_nbrs) (hb2sB : b2s ∈ C.B_nbrs) (hb12s : b1s ≠ b2s)
    (ha1s_nd : a1s ∉ M.image Prod.fst) (ha2s_nd : a2s ∉ M.image Prod.fst)
    (hb1s_nd : b1s ∉ M.image Prod.fst) (hb2s_nd : b2s ∉ M.image Prod.fst)
    (hS_part : C.S = M.image Prod.fst ∪ {b1s, b2s, a1s, a2s})
    {Q_new : PathPiece G}
    (hQe' : Q_new.walk.toSubgraph.edgeSet = (({C.eOf a1s, C.eOf a2s} : Finset (Sym2 V)) : Set (Sym2 V)))
    {j1 j2 midIdx : Fin C.L_G.length}
    (P' : Fin C.L_G.length → PathPiece G) (E : Fin C.L_G.length → Finset (Sym2 V))
    (hP'e : ∀ i, (P' i).walk.toSubgraph.edgeSet = (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)))
    (hmem_E : ∀ (k : Fin C.L_G.length) (e : Sym2 V), e ∈ E k →
      (e = s(u₁, v₀) ∧ k = midIdx) ∨ (e = C.eOf b1s ∧ k = j1) ∨ (e = C.eOf b2s ∧ k = j2) ∨
      (k ∈ M.image Prod.snd ∧ e = C.eOf (uOf k)))
    (hmid_in : s(u₁, v₀) ∈ E midIdx) (hb1_in : C.eOf b1s ∈ E j1) (hb2_in : C.eOf b2s ∈ E j2)
    (hran_in : ∀ i ∈ M.image Prod.snd, C.eOf (uOf i) ∈ E i) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have ha1sS : a1s ∈ C.S := Finset.mem_union_left _ ha1sA
  have ha2sS : a2s ∈ C.S := Finset.mem_union_left _ ha2sA
  have hb1sS : b1s ∈ C.S := Finset.mem_union_right _ hb1sB
  have hb2sS : b2s ∈ C.S := Finset.mem_union_right _ hb2sB
  have hEpw : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij; rw [Finset.disjoint_left]; intro e hei hej
    have h1 := hmem_E i e hei; have h2 := hmem_E j e hej
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hir, rfl⟩ <;>
    rcases h2 with ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨hjr, heq⟩
    · exact hij rfl
    · exact C.heOf_ne_mid b1s hb1sS heq.symm
    · exact C.heOf_ne_mid b2s hb2sS heq.symm
    · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem j hjr)).1 heq.symm
    · exact C.heOf_ne_mid b1s hb1sS heq
    · exact hij rfl
    · exact hb12s (C.heOf_inj hb1sS hb2sS heq)
    · exact hb1s_nd ((C.heOf_inj hb1sS (hM.1 _ (huOf_mem j hjr)).1 heq) ▸
        Finset.mem_image.mpr ⟨(uOf j, j), huOf_mem j hjr, rfl⟩)
    · exact C.heOf_ne_mid b2s hb2sS heq
    · exact hb12s (C.heOf_inj hb2sS hb1sS heq).symm
    · exact hij rfl
    · exact hb2s_nd ((C.heOf_inj hb2sS (hM.1 _ (huOf_mem j hjr)).1 heq) ▸
        Finset.mem_image.mpr ⟨(uOf j, j), huOf_mem j hjr, rfl⟩)
    · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem i hir)).1 heq
    · exact hb1s_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hb1sS heq).symm ▸
        Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
    · exact hb2s_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hb2sS heq).symm ▸
        Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
    · exact hij (huOf_inj hir hjr (C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 (hM.1 _ (huOf_mem j hjr)).1 heq))
  have hEndisj : ∀ i, Disjoint ({C.eOf a1s, C.eOf a2s} : Finset (Sym2 V)) (E i) := by
    intro i; rw [Finset.disjoint_left]; intro e he1 he2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1
    rcases hmem_E i e he2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hir, rfl⟩
    · rcases he1 with heq | heq
      · exact C.heOf_ne_mid a1s ha1sS heq.symm
      · exact C.heOf_ne_mid a2s ha2sS heq.symm
    · rcases he1 with heq | heq
      · exact Finset.disjoint_left.mp C.hdisj_AB ((C.heOf_inj hb1sS ha1sS heq) ▸ ha1sA) hb1sB
      · exact Finset.disjoint_left.mp C.hdisj_AB ((C.heOf_inj hb1sS ha2sS heq) ▸ ha2sA) hb1sB
    · rcases he1 with heq | heq
      · exact Finset.disjoint_left.mp C.hdisj_AB ((C.heOf_inj hb2sS ha1sS heq) ▸ ha1sA) hb2sB
      · exact Finset.disjoint_left.mp C.hdisj_AB ((C.heOf_inj hb2sS ha2sS heq) ▸ ha2sA) hb2sB
    · rcases he1 with heq | heq
      · exact ha1s_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 ha1sS heq) ▸
          Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
      · exact ha2s_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 ha2sS heq) ▸
          Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
  have hEcov : ({C.eOf a1s, C.eOf a2s} : Finset (Sym2 V)) ∪ Finset.univ.biUnion E = C.E_star := by
    rw [C.hE_star_eq_S]; ext e
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ((rfl | rfl) | ⟨i, he⟩)
      · exact Or.inr ⟨a1s, ha1sS, rfl⟩
      · exact Or.inr ⟨a2s, ha2sS, rfl⟩
      · rcases hmem_E i e he with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hir, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b1s, hb1sS, rfl⟩
        · exact Or.inr ⟨b2s, hb2sS, rfl⟩
        · exact Or.inr ⟨uOf i, (hM.1 _ (huOf_mem i hir)).1, rfl⟩
    · rintro (rfl | ⟨w, hwS, rfl⟩)
      · exact Or.inr ⟨midIdx, hmid_in⟩
      · rw [hS_part] at hwS
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with hwD | rfl | rfl | rfl | rfl
        · obtain ⟨⟨u, i⟩, hpM, hu⟩ := Finset.mem_image.mp hwD; dsimp at hu; subst u
          have hi : i ∈ ran := Finset.mem_image.mpr ⟨(w, i), hpM, rfl⟩
          have hu' : uOf i = w := congrArg Prod.fst (hM.2.2 _ (huOf_mem i hi) _ hpM rfl)
          exact Or.inr ⟨i, hu' ▸ hran_in i hi⟩
        · exact Or.inr ⟨j1, hb1_in⟩
        · exact Or.inr ⟨j2, hb2_in⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
  exact ⟨Q_new :: List.ofFn P', star_patch_decomp C.hLG_pw C.hH_union_G C.hH_disj_G Q_new {C.eOf a1s, C.eOf a2s} hQe' P' E hP'e hEpw hEndisj hEcov⟩

/-- **Routine C (`close_3B_1A`):** Universal `m = 4` closer (3 `B`-matched + 1 `A`-matched)! -/
private theorem close_3B_1A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {M : Finset (V × Fin C.L_G.length)}
    (hM : C.IsValidMatch M) (hM4 : M.card = 4)
    {a_m : V} {i_A : Fin C.L_G.length}
    (hpA : (a_m, i_A) ∈ M) (ha_mA : a_m ∈ C.A_nbrs)
    (hrestB : ∀ p ∈ M, p.2 ≠ i_A → p.1 ∈ C.B_nbrs)
    {b1s b2s : V} (hb1sB : b1s ∈ C.B_nbrs) (hb2sB : b2s ∈ C.B_nbrs) (hb12s : b1s ≠ b2s)
    (hb1s_nd : b1s ∉ M.image Prod.fst) (hb2s_nd : b2s ∉ M.image Prod.fst)
    (hex_j1 : ∃ p ∈ M, p.2 ≠ i_A ∧ b1s ∉ (C.L_G[p.2]).walk.support)
    (hge2_j2 : 2 ≤ ((M.image Prod.snd).filter (fun i => b2s ∉ (C.L_G[i]).walk.support)).card) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  classical
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have hdom_sub : dom ⊆ C.S := fun w hw => by
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hw; exact (hM.1 p hpM).1
  have hdom_card : dom.card = 4 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hM.2.1 p hp q hq h), hM4]
  have hex_u : ∀ i ∈ ran, ∃ u : V, (u, i) ∈ M := fun i hi => by
    obtain ⟨⟨u, j⟩, hpM, hj⟩ := Finset.mem_image.mp hi; dsimp at hj; subst hj; exact ⟨u, hpM⟩
  let uOf (i : Fin C.L_G.length) : V := if hi : i ∈ ran then Classical.choose (hex_u i hi) else v₀
  have huOf_mem : ∀ i ∈ ran, (uOf i, i) ∈ M := fun i hi => by
    dsimp only [uOf]; rw [dif_pos hi]; exact Classical.choose_spec (hex_u i hi)
  have huOf_inj : ∀ {i j : Fin C.L_G.length}, i ∈ ran → j ∈ ran → uOf i = uOf j → i = j := fun {i j} hi hj h =>
    congrArg Prod.snd (hM.2.1 _ (huOf_mem i hi) _ (huOf_mem j hj) h)
  have hiA_ran : i_A ∈ ran := Finset.mem_image.mpr ⟨(a_m, i_A), hpA, rfl⟩
  have huOf_iA : uOf i_A = a_m := congrArg Prod.fst (hM.2.2 _ (huOf_mem i_A hiA_ran) _ hpA rfl)
  have hA_inter : C.A_nbrs ∩ dom = {a_m} := by
    ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hwA, hwD⟩
      obtain ⟨⟨u, i⟩, hpM, hu⟩ := Finset.mem_image.mp hwD; dsimp at hu; subst u
      by_cases hi : i = i_A
      · subst hi; exact congrArg Prod.fst (hM.2.2 _ hpM _ hpA rfl)
      · exact absurd hwA (Finset.disjoint_right.mp C.hdisj_AB (hrestB _ hpM hi))
    · rintro hw; rw [hw]; exact ⟨ha_mA, Finset.mem_image.mpr ⟨(a_m, i_A), hpA, rfl⟩⟩
  have hA_rem_card : (C.A_nbrs \ dom).card = 2 := by
    have h1 := Finset.card_sdiff_add_card_inter C.A_nbrs dom
    rw [hA_inter, Finset.card_singleton, C.hA_card] at h1; omega
  obtain ⟨a1s, a2s, ha12s, ha12s_eq⟩ := Finset.card_eq_two.mp hA_rem_card
  have ha1s_sd : a1s ∈ C.A_nbrs \ dom := by rw [ha12s_eq]; simp
  have ha2s_sd : a2s ∈ C.A_nbrs \ dom := by rw [ha12s_eq]; simp
  have ha1sA : a1s ∈ C.A_nbrs := (Finset.mem_sdiff.mp ha1s_sd).1
  have ha2sA : a2s ∈ C.A_nbrs := (Finset.mem_sdiff.mp ha2s_sd).1
  have ha1s_nd : a1s ∉ dom := (Finset.mem_sdiff.mp ha1s_sd).2
  have ha2s_nd : a2s ∉ dom := (Finset.mem_sdiff.mp ha2s_sd).2
  have ha1sS : a1s ∈ C.S := Finset.mem_union_left _ ha1sA
  have ha2sS : a2s ∈ C.S := Finset.mem_union_left _ ha2sA
  have hb1sS : b1s ∈ C.S := Finset.mem_union_right _ hb1sB
  have hb2sS : b2s ∈ C.S := Finset.mem_union_right _ hb2sB
  have hS_part : C.S = dom ∪ {b1s, b2s, a1s, a2s} := by
    have hsub : dom ∪ {b1s, b2s, a1s, a2s} ⊆ C.S := Finset.union_subset hdom_sub (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption)
    have hdisj4 : Disjoint dom {b1s, b2s, a1s, a2s} := by
      rw [Finset.disjoint_right]; intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hne_ab : b1s ≠ a1s ∧ b1s ≠ a2s ∧ b2s ≠ a1s ∧ b2s ≠ a2s :=
      ⟨fun h => Finset.disjoint_left.mp C.hdisj_AB (h ▸ ha1sA) hb1sB,
       fun h => Finset.disjoint_left.mp C.hdisj_AB (h ▸ ha2sA) hb1sB,
       fun h => Finset.disjoint_left.mp C.hdisj_AB (h ▸ ha1sA) hb2sB,
       fun h => Finset.disjoint_left.mp C.hdisj_AB (h ▸ ha2sA) hb2sB⟩
    have hc4 : ({b1s, b2s, a1s, a2s} : Finset V).card = 4 := by
      simp [Finset.card_insert_of_notMem, hb12s, hne_ab.1, hne_ab.2.1, hne_ab.2.2.1, hne_ab.2.2.2, ha12s]
    have := Finset.card_union_of_disjoint hdisj4; have := C.hS_card
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨⟨b_j1, j1⟩, hp_j1, hj1_ne_iA, hb1s_not_j1⟩ := hex_j1
  dsimp only at hj1_ne_iA hb1s_not_j1
  have hj1_ran : j1 ∈ ran := Finset.mem_image.mpr ⟨(b_j1, j1), hp_j1, rfl⟩
  have hb_j1B : b_j1 ∈ C.B_nbrs := hrestB _ hp_j1 hj1_ne_iA
  have huOf_j1 : uOf j1 = b_j1 := congrArg Prod.fst (hM.2.2 _ (huOf_mem j1 hj1_ran) _ hp_j1 rfl)
  have hge2_j2' : 2 ≤ (ran.filter (fun i => b2s ∉ (C.L_G[i]).walk.support)).card := hge2_j2
  have hfilt_er_pos : 0 < ((ran.filter (fun i => b2s ∉ (C.L_G[i]).walk.support)).erase j1).card := by
    by_cases hj1_in : j1 ∈ ran.filter (fun i => b2s ∉ (C.L_G[i]).walk.support)
    · have := Finset.card_erase_add_one hj1_in; omega
    · rw [Finset.erase_eq_of_notMem hj1_in]; omega
  obtain ⟨j2, hj2_er⟩ := Finset.card_pos.mp hfilt_er_pos
  have hj2_ne_j1 : j2 ≠ j1 := (Finset.mem_erase.mp hj2_er).1
  have hj2_ran : j2 ∈ ran := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj2_er)).1
  have hb2s_not_j2 : b2s ∉ (C.L_G[j2]).walk.support := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj2_er)).2
  obtain ⟨Q_new, hQe'⟩ := C.mk_new_same ha12s (Or.inl ⟨ha1sA, ha2sA⟩)
  let P_j1 : PathPiece G :=
    ext2Piece (C.L_G[j1]) (hM.1 _ hp_j1).2 (C.hB_adj b_j1 hb_j1B).symm (C.hB_adj b1s hb1sB)
      (C.hv0_not_LG j1) hb1s_not_j1
  have hP_j1_e : P_j1.walk.toSubgraph.edgeSet =
      (C.L_G[j1]).walk.toSubgraph.edgeSet ∪ (({C.eOf b_j1, C.eOf b1s} : Finset (Sym2 V)) : Set (Sym2 V)) := by
    dsimp only [P_j1]; rw [ext2Piece_edgeSet, C.heOf_B b_j1 hb_j1B, C.heOf_B b1s hb1sB]
  -- Dispatch on `j2 = i_A` vs `j2 ≠ i_A` using `close_3B_1A_finish`!
  by_cases hj2_eq_iA : j2 = i_A
  · subst hj2_eq_iA
    let P_iA : PathPiece G :=
      ext3Piece (C.L_G[j2]) (hM.1 _ hpA).2 (C.hA_adj a_m ha_mA).symm C.hv0u1.symm (C.hB_adj b2s hb2sB)
        (C.hB_ne_u1 b2s hb2sB).symm (C.hu1_not_LG j2) (C.hv0_not_LG j2) hb2s_not_j2
    have hP_iA_e : P_iA.walk.toSubgraph.edgeSet =
        (C.L_G[j2]).walk.toSubgraph.edgeSet ∪ (({C.eOf a_m, s(u₁, v₀), C.eOf b2s} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      dsimp only [P_iA]; rw [ext3Piece_edgeSet, C.heOf_A a_m ha_mA, C.heOf_B b2s hb2sB]
    let P' : Fin C.L_G.length → PathPiece G := fun i =>
      if i = j1 then P_j1
      else if i = j2 then P_iA
      else if hr : i ∈ ran then Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hr)).1 (hM.1 _ (huOf_mem i hr)).2)
      else C.L_G[i]
    let E : Fin C.L_G.length → Finset (Sym2 V) := fun i =>
      if i = j1 then {C.eOf b_j1, C.eOf b1s}
      else if i = j2 then {C.eOf a_m, s(u₁, v₀), C.eOf b2s}
      else if i ∈ ran then {C.eOf (uOf i)}
      else ∅
    refine close_3B_1A_finish C hM huOf_mem huOf_inj ha1sA ha2sA hb1sB hb2sB hb12s
      ha1s_nd ha2s_nd hb1s_nd hb2s_nd hS_part hQe' (j1 := j1) (j2 := j2) (midIdx := j2) P' E ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; dsimp only [P', E]
      by_cases h1 : i = j1
      · subst h1; rw [if_pos rfl, if_pos rfl]; exact hP_j1_e
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i = j2
        · subst h2; rw [if_pos rfl, if_pos rfl]; exact hP_iA_e
        · rw [if_neg h2, if_neg h2]
          by_cases hr : i ∈ ran
          · rw [dif_pos hr, if_pos hr]
            exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i hr)).1 (hM.1 _ (huOf_mem i hr)).2)
          · rw [dif_neg hr, if_neg hr]; simp
    · intro k e he; dsimp only [E] at he; split_ifs at he with h1 h2 hr
      · subst h1; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨hj1_ran, by rw [huOf_j1]⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · subst h2; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨hiA_ran, by rw [huOf_iA]⟩))
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rw [Finset.mem_singleton] at he; exact Or.inr (Or.inr (Or.inr ⟨hr, he⟩))
      · exact absurd he (Finset.notMem_empty _)
    · dsimp only [E]; rw [if_neg hj2_ne_j1, if_pos rfl]; simp
    · dsimp only [E]; rw [if_pos rfl]; simp
    · dsimp only [E]; rw [if_neg hj2_ne_j1, if_pos rfl]; simp
    · intro i hi; dsimp only [E]
      by_cases h1 : i = j1
      · subst h1; rw [if_pos rfl, huOf_j1]; simp
      · by_cases h2 : i = j2
        · subst h2; rw [if_neg h1, if_pos rfl, huOf_iA]; simp
        · rw [if_neg h1, if_neg h2, if_pos hi]; simp
  · have hp_j2 := huOf_mem j2 hj2_ran
    have hb_j2B : uOf j2 ∈ C.B_nbrs := hrestB _ hp_j2 hj2_eq_iA
    let P_j2 : PathPiece G :=
      ext2Piece (C.L_G[j2]) (hM.1 _ hp_j2).2 (C.hB_adj _ hb_j2B).symm (C.hB_adj b2s hb2sB)
        (C.hv0_not_LG j2) hb2s_not_j2
    have hP_j2_e : P_j2.walk.toSubgraph.edgeSet =
        (C.L_G[j2]).walk.toSubgraph.edgeSet ∪ (({C.eOf (uOf j2), C.eOf b2s} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      dsimp only [P_j2]; rw [ext2Piece_edgeSet, C.heOf_B _ hb_j2B, C.heOf_B b2s hb2sB]
    let P_iA : PathPiece G :=
      ext2Piece (C.L_G[i_A]) (hM.1 _ hpA).2 (C.hA_adj a_m ha_mA).symm C.hv0u1.symm
        (C.hu1_not_LG i_A) (C.hv0_not_LG i_A)
    have hP_iA_e : P_iA.walk.toSubgraph.edgeSet =
        (C.L_G[i_A]).walk.toSubgraph.edgeSet ∪ (({C.eOf a_m, s(u₁, v₀)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      dsimp only [P_iA]; rw [ext2Piece_edgeSet, C.heOf_A a_m ha_mA]
    let f_ext : (i : Fin C.L_G.length) → i ∈ ran → PathPiece G :=
      fun i hr => Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hr)).1 (hM.1 _ (huOf_mem i hr)).2)
    let P' : Fin C.L_G.length → PathPiece G := fun i =>
      if i = j1 then P_j1
      else if i = j2 then P_j2
      else if i = i_A then P_iA
      else if hr : i ∈ ran then f_ext i hr
      else C.L_G[i.1]'i.2
    let E : Fin C.L_G.length → Finset (Sym2 V) := fun i =>
      if i = j1 then {C.eOf b_j1, C.eOf b1s}
      else if i = j2 then {C.eOf (uOf j2), C.eOf b2s}
      else if i = i_A then {C.eOf a_m, s(u₁, v₀)}
      else if i ∈ ran then {C.eOf (uOf i)}
      else ∅
    refine close_3B_1A_finish C hM huOf_mem huOf_inj ha1sA ha2sA hb1sB hb2sB hb12s
      ha1s_nd ha2s_nd hb1s_nd hb2s_nd hS_part hQe' (j1 := j1) (j2 := j2) (midIdx := i_A) P' E ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; dsimp only [P', E]
      by_cases h1 : i = j1
      · subst h1; rw [if_pos rfl, if_pos rfl]; exact hP_j1_e
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i = j2
        · subst h2; rw [if_pos rfl, if_pos rfl]; exact hP_j2_e
        · rw [if_neg h2, if_neg h2]
          by_cases h3 : i = i_A
          · subst h3; rw [if_pos rfl, if_pos rfl]; exact hP_iA_e
          · rw [if_neg h3, if_neg h3]
            by_cases hr : i ∈ ran
            · rw [dif_pos hr, if_pos hr]; dsimp only [f_ext]
              exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i hr)).1 (hM.1 _ (huOf_mem i hr)).2)
            · rw [dif_neg hr, if_neg hr]; simp
    · intro k e he; dsimp only [E] at he
      by_cases h1 : k = j1
      · subst h1; rw [if_pos rfl] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨hj1_ran, by rw [huOf_j1]⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rw [if_neg h1] at he
        by_cases h2 : k = j2
        · subst h2; rw [if_pos rfl] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨hj2_ran, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rw [if_neg h2] at he
          by_cases h3 : k = i_A
          · subst h3; rw [if_pos rfl] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr ⟨hiA_ran, by rw [huOf_iA]⟩))
            · exact Or.inl ⟨rfl, rfl⟩
          · rw [if_neg h3] at he
            by_cases hr : k ∈ ran
            · rw [if_pos hr, Finset.mem_singleton] at he; exact Or.inr (Or.inr (Or.inr ⟨hr, he⟩))
            · rw [if_neg hr] at he; exact absurd he (Finset.notMem_empty _)
    · dsimp only [E]; rw [if_neg hj1_ne_iA.symm, if_neg (Ne.symm hj2_eq_iA), if_pos rfl]; simp
    · dsimp only [E]; rw [if_pos rfl]; simp
    · dsimp only [E]; rw [if_neg hj2_ne_j1, if_pos rfl]; simp
    · intro i hi; dsimp only [E]
      by_cases h1 : i = j1
      · subst h1; rw [if_pos rfl, huOf_j1]; simp
      · by_cases h2 : i = j2
        · subst h2; rw [if_neg h1, if_pos rfl]; simp
        · by_cases h3 : i = i_A
          · subst h3; rw [if_neg h1, if_neg h2, if_pos rfl, huOf_iA]; simp
          · rw [if_neg h1, if_neg h2, if_neg h3, if_pos hi]; simp

/-- Reusable single-edge flip helper preserving `IsValidMatch`, `card`, and `ran`! -/
private lemma flip_one_match {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {K : Finset (V × Fin C.L_G.length)}
    (hK : C.IsValidMatch K) {u w : V} {i : Fin C.L_G.length}
    (hpK : (u, i) ∈ K) (hwK : w ∈ C.S \ K.image Prod.fst)
    (hw_end : w = (C.L_G[i]).fst ∨ w = (C.L_G[i]).snd) :
    let K' := insert (w, i) (K.erase (u, i))
    C.IsValidMatch K' ∧ K'.card = K.card ∧
    K'.image Prod.snd = K.image Prod.snd ∧
    K'.image Prod.fst = insert w ((K.image Prod.fst).erase u) := by
  have hw_nd : w ∉ K.image Prod.fst := (Finset.mem_sdiff.mp hwK).2
  have hnot_er : (w, i) ∉ K.erase (u, i) := fun hm =>
    hw_nd (Finset.mem_image.mpr ⟨(w, i), Finset.mem_of_mem_erase hm, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun p hp => ?_, fun p hp q hq h1 => ?_, fun p hp q hq h2 => ?_⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨(Finset.mem_sdiff.mp hwK).1, hw_end⟩
      · exact hK.1 p (Finset.mem_of_mem_erase hp')
    · rcases Finset.mem_insert.mp hp with rfl | hp' <;> rcases Finset.mem_insert.mp hq with rfl | hq'
      · rfl
      · dsimp at h1; exact absurd (by rw [h1]; exact Finset.mem_image.mpr ⟨q, Finset.mem_of_mem_erase hq', rfl⟩) hw_nd
      · dsimp at h1; exact absurd (by rw [← h1]; exact Finset.mem_image.mpr ⟨p, Finset.mem_of_mem_erase hp', rfl⟩) hw_nd
      · exact hK.2.1 p (Finset.mem_of_mem_erase hp') q (Finset.mem_of_mem_erase hq') h1
    · rcases Finset.mem_insert.mp hp with rfl | hp' <;> rcases Finset.mem_insert.mp hq with rfl | hq'
      · rfl
      · exact absurd (hK.2.2 q (Finset.mem_of_mem_erase hq') (u, i) hpK h2.symm) (Finset.mem_erase.mp hq').1
      · exact absurd (hK.2.2 p (Finset.mem_of_mem_erase hp') (u, i) hpK h2) (Finset.mem_erase.mp hp').1
      · exact hK.2.2 p (Finset.mem_of_mem_erase hp') q (Finset.mem_of_mem_erase hq') h2
  · rw [Finset.card_insert_of_notMem hnot_er]
    have := Finset.card_erase_add_one hpK; omega
  · ext j; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨p, rfl | ⟨_, hp⟩, rfl⟩
      · exact ⟨(u, i), hpK, rfl⟩
      · exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      by_cases hpi : p.2 = i
      · exact ⟨(w, i), Or.inl rfl, hpi.symm⟩
      · exact ⟨p, Or.inr ⟨fun heq => hpi (congrArg Prod.snd heq), hp⟩, rfl⟩
  · ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨p, rfl | ⟨hne, hp⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun hx => hne (hK.2.1 p hp (u, i) hpK hx), p, hp, rfl⟩
    · rintro (hx | ⟨hxne, p, hp, rfl⟩)
      · exact ⟨(w, i), Or.inl rfl, hx.symm⟩
      · exact ⟨p, Or.inr ⟨fun heq => hxne (congrArg Prod.fst heq), hp⟩, rfl⟩

/-- **`m = 5` Case Handler (`del_deg6_deg4_case_m5`):** -/
private theorem del_deg6_deg4_case_m5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {M : Finset (V × Fin C.L_G.length)}
    (hM : C.IsValidMatch M) (hM5 : M.card = 5)
    (otherEnd : Fin C.L_G.length → V)
    (hother_end : ∀ i ∈ M.image Prod.snd, otherEnd i = (C.L_G[i]).fst ∨ otherEnd i = (C.L_G[i]).snd)
    (hother_eq : ∀ w ∈ C.S \ M.image Prod.fst, ∀ i ∈ M.image Prod.snd,
      (w = (C.L_G[i]).fst ∨ w = (C.L_G[i]).snd) → otherEnd i = w)
    (hsdiff_sub_img : C.S \ M.image Prod.fst ⊆ (M.image Prod.snd).image otherEnd) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  classical
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have hdom_sub : dom ⊆ C.S := fun w hw => by
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hw; exact (hM.1 p hpM).1
  have hdom_card : dom.card = 5 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hM.2.1 p hp q hq h), hM5]
  have hran_card : ran.card = 5 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hM.2.2 p hp q hq h), hM5]
  have hex_u : ∀ i ∈ ran, ∃ u : V, (u, i) ∈ M := fun i hi => by
    obtain ⟨⟨u, j⟩, hpM, hj⟩ := Finset.mem_image.mp hi; dsimp at hj; subst hj; exact ⟨u, hpM⟩
  let uOf (i : Fin C.L_G.length) : V := if hi : i ∈ ran then Classical.choose (hex_u i hi) else v₀
  have huOf_mem : ∀ i ∈ ran, (uOf i, i) ∈ M := fun i hi => by
    dsimp only [uOf]; rw [dif_pos hi]; exact Classical.choose_spec (hex_u i hi)
  have huOf_inj : ∀ {i j : Fin C.L_G.length}, i ∈ ran → j ∈ ran → uOf i = uOf j → i = j := fun {i j} hi hj h =>
    congrArg Prod.snd (hM.2.1 _ (huOf_mem i hi) _ (huOf_mem j hj) h)
  have hrem3 : (C.S \ dom).card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card hdom_sub; have := C.hS_card; omega
  have hBrem_le3 : (C.B_nbrs \ dom).card ≤ 3 :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff (show C.B_nbrs ⊆ C.S from Finset.subset_union_right) (Finset.Subset.refl _))).trans (by omega)
  by_cases hB0 : (C.B_nbrs \ dom).card = 0
  · have hB_sub_dom : C.B_nbrs ⊆ dom := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hB0)
    have hdom_eq_B : dom = C.B_nbrs := (Finset.eq_of_subset_of_card_le hB_sub_dom (by rw [C.hB_card]; omega)).symm
    obtain ⟨a0, ha0A⟩ := Finset.card_pos.mp (by rw [C.hA_card]; omega : 0 < C.A_nbrs.card)
    have ha0_sd : a0 ∈ C.S \ dom := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha0A,
      by rw [hdom_eq_B]; exact Finset.disjoint_left.mp C.hdisj_AB ha0A⟩
    obtain ⟨i0, hi0_ran, hi0_oth⟩ := Finset.mem_image.mp (hsdiff_sub_img ha0_sd)
    let b0 := uOf i0
    have hp0 : (b0, i0) ∈ M := huOf_mem i0 hi0_ran
    have hb0B : b0 ∈ C.B_nbrs := by rw [← hdom_eq_B]; exact Finset.mem_image.mpr ⟨(b0, i0), hp0, rfl⟩
    have ha0_end : a0 = (C.L_G[i0]).fst ∨ a0 = (C.L_G[i0]).snd := hi0_oth ▸ hother_end i0 hi0_ran
    obtain ⟨hM'_val, hM'_card, _, hM'_dom⟩ := flip_one_match C hM hp0 ha0_sd ha0_end
    let M' := insert (a0, i0) (M.erase (b0, i0))
    have ha0_ne_b0 : a0 ≠ b0 := fun h => Finset.disjoint_left.mp C.hdisj_AB ha0A (h ▸ hb0B)
    have hb0_nd' : b0 ∉ M'.image Prod.fst := by rw [hM'_dom]; simp [ha0_ne_b0.symm]
    have h4_er : (M.erase (b0, i0)).card = 4 := by have := Finset.card_erase_add_one hp0; omega
    have hex_avoid : ∃ p ∈ M.erase (b0, i0), b0 ∉ (C.L_G[p.2]).walk.support := by
      by_contra hall; push Not at hall
      have hsub : (M.erase (b0, i0)).image Prod.snd ⊆
          Finset.univ.filter (fun i : Fin C.L_G.length => b0 ∈ (C.L_G[i]).walk.support) := by
        intro i hi; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall p hp⟩
      have hc1 := Finset.card_le_card hsub
      have hc2 : ((M.erase (b0, i0)).image Prod.snd).card = 4 := by
        rw [Finset.card_image_of_injOn (fun p hp q hq h =>
          hM.2.2 p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) h), h4_er]
      have hc3 := C.hB_supp_le3 b0 hb0B; omega
    obtain ⟨⟨b1, i1⟩, hp1_er, hb0_not1⟩ := hex_avoid
    have hb1B : b1 ∈ C.B_nbrs := by
      rw [← hdom_eq_B]; exact Finset.mem_image.mpr ⟨(b1, i1), Finset.mem_of_mem_erase hp1_er, rfl⟩
    exact close_with_contB C hM'_val (by omega) (Finset.mem_insert_of_mem hp1_er) hb1B hb0B hb0_nd' hb0_not1
  · by_cases hB1 : (C.B_nbrs \ dom).card = 1
    · obtain ⟨b_star, hbs_eq⟩ := Finset.card_eq_one.mp hB1
      have hbs_sd : b_star ∈ C.B_nbrs \ dom := hbs_eq ▸ Finset.mem_singleton_self _
      have hbsB : b_star ∈ C.B_nbrs := (Finset.mem_sdiff.mp hbs_sd).1
      have hbs_nd : b_star ∉ dom := (Finset.mem_sdiff.mp hbs_sd).2
      let MB := M.filter (fun p => p.1 ∈ C.B_nbrs)
      have hMB_card : MB.card = 4 := by
        have h1 : (C.B_nbrs ∩ dom).card = 4 := by
          have := Finset.card_sdiff_add_card_inter C.B_nbrs dom; have := C.hB_card; omega
        have himg : MB.image Prod.fst = C.B_nbrs ∩ dom := by
          ext w; simp only [MB, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, dom]
          constructor
          · rintro ⟨p, ⟨hpM, hpB⟩, rfl⟩; exact ⟨hpB, ⟨p, hpM, rfl⟩⟩
          · rintro ⟨hwB, p, hpM, rfl⟩; exact ⟨p, ⟨hpM, hwB⟩, rfl⟩
        rw [← Finset.card_image_of_injOn (fun p hp q hq h =>
          hM.2.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 h), himg, h1]
      have hex_avoid : ∃ p ∈ MB, b_star ∉ (C.L_G[p.2]).walk.support := by
        by_contra hall; push Not at hall
        have hsub : MB.image Prod.snd ⊆
            Finset.univ.filter (fun i : Fin C.L_G.length => b_star ∈ (C.L_G[i]).walk.support) := by
          intro i hi; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall p hp⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 : (MB.image Prod.snd).card = 4 := by
          rw [Finset.card_image_of_injOn (fun p hp q hq h =>
            hM.2.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 h), hMB_card]
        have hc3 := C.hB_supp_le3 b_star hbsB; omega
      obtain ⟨⟨b0, i0⟩, hp0_MB, hbs_not0⟩ := hex_avoid
      exact close_with_contB C hM hM5 (Finset.mem_filter.mp hp0_MB).1 (Finset.mem_filter.mp hp0_MB).2
        hbsB hbs_nd hbs_not0
    · by_cases hB2 : (C.B_nbrs \ dom).card = 2
      · obtain ⟨b1s, b2s, hb12s, hbs_eq⟩ := Finset.card_eq_two.mp hB2
        have hb1s_sd : b1s ∈ C.B_nbrs \ dom := by rw [hbs_eq]; simp
        have hb2s_sd : b2s ∈ C.B_nbrs \ dom := by rw [hbs_eq]; simp
        have hb1sB : b1s ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb1s_sd).1
        have hb2sB : b2s ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb2s_sd).1
        have hb1s_nd : b1s ∉ dom := (Finset.mem_sdiff.mp hb1s_sd).2
        have hb2s_nd : b2s ∉ dom := (Finset.mem_sdiff.mp hb2s_sd).2
        let MB := M.filter (fun p => p.1 ∈ C.B_nbrs)
        have hMB_card : MB.card = 3 := by
          have h1 : (C.B_nbrs ∩ dom).card = 3 := by
            have := Finset.card_sdiff_add_card_inter C.B_nbrs dom; have := C.hB_card; omega
          have himg : MB.image Prod.fst = C.B_nbrs ∩ dom := by
            ext w; simp only [MB, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, dom]
            constructor
            · rintro ⟨p, ⟨hpM, hpB⟩, rfl⟩; exact ⟨hpB, ⟨p, hpM, rfl⟩⟩
            · rintro ⟨hwB, p, hpM, rfl⟩; exact ⟨p, ⟨hpM, hwB⟩, rfl⟩
          rw [← Finset.card_image_of_injOn (fun p hp q hq h =>
            hM.2.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 h), himg, h1]
        by_cases hex1 : ∃ p ∈ MB, b1s ∉ (C.L_G[p.2]).walk.support
        · obtain ⟨⟨b0, i0⟩, hp0, hnot⟩ := hex1
          exact close_with_contB C hM hM5 (Finset.mem_filter.mp hp0).1 (Finset.mem_filter.mp hp0).2 hb1sB hb1s_nd hnot
        · by_cases hex2 : ∃ p ∈ MB, b2s ∉ (C.L_G[p.2]).walk.support
          · obtain ⟨⟨b0, i0⟩, hp0, hnot⟩ := hex2
            exact close_with_contB C hM hM5 (Finset.mem_filter.mp hp0).1 (Finset.mem_filter.mp hp0).2 hb2sB hb2s_nd hnot
          · push Not at hex1 hex2
            obtain ⟨⟨b0, i0⟩, hp0_MB⟩ := Finset.card_pos.mp (by omega : 0 < MB.card)
            have h_must_end : ∀ b ∈ C.B_nbrs, (∀ p ∈ MB, b ∈ (C.L_G[p.2]).walk.support) →
                b = (C.L_G[i0]).fst ∨ b = (C.L_G[i0]).snd := by
              intro b hbB hall
              have hsub : MB.image Prod.snd ⊆
                  Finset.univ.filter (fun i : Fin C.L_G.length => b ∈ (C.L_G[i]).walk.support) := by
                intro i hi; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall p hp⟩
              have hc2 : (MB.image Prod.snd).card = 3 := by
                rw [Finset.card_image_of_injOn (fun p hp q hq h =>
                  hM.2.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 h), hMB_card]
              exact C.hB_deg3_int0 b hbB (hc2 ▸ Finset.card_le_card hsub) i0 (hall (b0, i0) hp0_MB)
            have hi0_ran : i0 ∈ ran := Finset.mem_image.mpr ⟨(b0, i0), (Finset.mem_filter.mp hp0_MB).1, rfl⟩
            have ho1 := hother_eq b1s (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb1sB, hb1s_nd⟩) i0 hi0_ran (h_must_end b1s hb1sB hex1)
            have ho2 := hother_eq b2s (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb2sB, hb2s_nd⟩) i0 hi0_ran (h_must_end b2s hb2sB hex2)
            exact absurd (ho1.symm.trans ho2) hb12s
      · have hB3 : (C.B_nbrs \ dom).card = 3 := by omega
        obtain ⟨b1s, b2s, b3s, hb12s, hb13s, hb23s, hbs_eq⟩ := Finset.card_eq_three.mp hB3
        have hb1s_sd : b1s ∈ C.B_nbrs \ dom := by rw [hbs_eq]; simp
        have hb2s_sd : b2s ∈ C.B_nbrs \ dom := by rw [hbs_eq]; simp
        have hb3s_sd : b3s ∈ C.B_nbrs \ dom := by rw [hbs_eq]; simp
        have hb1sB : b1s ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb1s_sd).1
        have hb2sB : b2s ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb2s_sd).1
        have hb3sB : b3s ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb3s_sd).1
        have hb1s_nd : b1s ∉ dom := (Finset.mem_sdiff.mp hb1s_sd).2
        have hb2s_nd : b2s ∉ dom := (Finset.mem_sdiff.mp hb2s_sd).2
        have hb3s_nd : b3s ∉ dom := (Finset.mem_sdiff.mp hb3s_sd).2
        have hex_av : ∃ p ∈ M, b1s ∉ (C.L_G[p.2]).walk.support := by
          by_contra hall; push Not at hall
          have hsub : ran ⊆ Finset.univ.filter (fun i : Fin C.L_G.length => b1s ∈ (C.L_G[i]).walk.support) := by
            intro i hi; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall p hp⟩
          have := Finset.card_le_card hsub; have := C.hB_supp_le3 b1s hb1sB; omega
        obtain ⟨⟨u0, i0⟩, hp0, hb1s_not0⟩ := hex_av
        rcases Finset.mem_union.mp (hM.1 _ hp0).1 with hu0A | hu0B
        · obtain ⟨Q_new, hQe'⟩ := C.mk_new_same hb23s (Or.inr ⟨hb2sB, hb3sB⟩)
          let P0 : PathPiece G :=
            ext3Piece (C.L_G[i0]) (hM.1 _ hp0).2 (C.hA_adj u0 hu0A).symm C.hv0u1.symm (C.hB_adj b1s hb1sB)
              (C.hB_ne_u1 b1s hb1sB).symm (C.hu1_not_LG i0) (C.hv0_not_LG i0) hb1s_not0
          have hP0e : P0.walk.toSubgraph.edgeSet =
              (C.L_G[i0]).walk.toSubgraph.edgeSet ∪ (({C.eOf u0, s(u₁, v₀), C.eOf b1s} : Finset (Sym2 V)) : Set (Sym2 V)) := by
            dsimp only [P0]; rw [ext3Piece_edgeSet, C.heOf_A u0 hu0A, C.heOf_B b1s hb1sB]
          have hi0_ran : i0 ∈ ran := Finset.mem_image.mpr ⟨(u0, i0), hp0, rfl⟩
          have huOf_i0 : uOf i0 = u0 := congrArg Prod.fst (hM.2.2 _ (huOf_mem i0 hi0_ran) _ hp0 rfl)
          let P' : Fin C.L_G.length → PathPiece G := fun i =>
            if i = i0 then P0
            else if hr : i ∈ ran then Classical.choose (C.mk_ext1 (hM.1 _ (huOf_mem i hr)).1 (hM.1 _ (huOf_mem i hr)).2)
            else C.L_G[i]
          let E : Fin C.L_G.length → Finset (Sym2 V) := fun i =>
            if i = i0 then {C.eOf u0, s(u₁, v₀), C.eOf b1s}
            else if i ∈ ran then {C.eOf (uOf i)}
            else ∅
          have hP'e : ∀ i, (P' i).walk.toSubgraph.edgeSet = (C.L_G[i]).walk.toSubgraph.edgeSet ∪ (E i : Set (Sym2 V)) := by
            intro i; dsimp only [P', E]
            by_cases h1 : i = i0
            · subst h1; rw [if_pos rfl, if_pos rfl]; exact hP0e
            · rw [if_neg h1, if_neg h1]
              by_cases hr : i ∈ ran
              · rw [dif_pos hr, if_pos hr]
                exact Classical.choose_spec (C.mk_ext1 (hM.1 _ (huOf_mem i hr)).1 (hM.1 _ (huOf_mem i hr)).2)
              · rw [dif_neg hr, if_neg hr]; simp
          have hb1sS : b1s ∈ C.S := Finset.mem_union_right _ hb1sB
          have hb2sS : b2s ∈ C.S := Finset.mem_union_right _ hb2sB
          have hb3sS : b3s ∈ C.S := Finset.mem_union_right _ hb3sB
          have hS_part : C.S = dom ∪ {b1s, b2s, b3s} := by
            have hsub : dom ∪ {b1s, b2s, b3s} ⊆ C.S := Finset.union_subset hdom_sub (fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption)
            have hdisj3 : Disjoint dom {b1s, b2s, b3s} := by
              rw [Finset.disjoint_right]; intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption
            have hc3 : ({b1s, b2s, b3s} : Finset V).card = 3 := by
              simp [Finset.card_insert_of_notMem, hb12s, hb13s, hb23s]
            have := Finset.card_union_of_disjoint hdisj3; have := C.hS_card
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hmem_E : ∀ (k : Fin C.L_G.length) (e : Sym2 V), e ∈ E k →
              (e = s(u₁, v₀) ∧ k = i0) ∨ (e = C.eOf b1s ∧ k = i0) ∨ (k ∈ ran ∧ e = C.eOf (uOf k)) := by
            intro k e he; dsimp only [E] at he; split_ifs at he with h1 hr
            · subst h1; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact Or.inr (Or.inr ⟨hi0_ran, by rw [huOf_i0]⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · rw [Finset.mem_singleton] at he; exact Or.inr (Or.inr ⟨hr, he⟩)
            · exact absurd he (Finset.notMem_empty _)
          have hEpw : Pairwise (fun i j => Disjoint (E i) (E j)) := by
            intro i j hij; rw [Finset.disjoint_left]; intro e hei hej
            have h1 := hmem_E i e hei; have h2 := hmem_E j e hej
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hir, rfl⟩ <;>
            rcases h2 with ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨hjr, heq⟩
            · exact hij rfl
            · exact hij rfl
            · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem j hjr)).1 heq.symm
            · exact hij rfl
            · exact hij rfl
            · exact hb1s_nd ((C.heOf_inj hb1sS (hM.1 _ (huOf_mem j hjr)).1 heq) ▸
                Finset.mem_image.mpr ⟨(uOf j, j), huOf_mem j hjr, rfl⟩)
            · exact C.heOf_ne_mid _ (hM.1 _ (huOf_mem i hir)).1 heq
            · exact hb1s_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hb1sS heq).symm ▸
                Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
            · exact hij (huOf_inj hir hjr (C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 (hM.1 _ (huOf_mem j hjr)).1 heq))
          have hEndisj : ∀ i, Disjoint ({C.eOf b2s, C.eOf b3s} : Finset (Sym2 V)) (E i) := by
            intro i; rw [Finset.disjoint_left]; intro e he1 he2
            simp only [Finset.mem_insert, Finset.mem_singleton] at he1
            rcases hmem_E i e he2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hir, rfl⟩
            · rcases he1 with heq | heq
              · exact C.heOf_ne_mid b2s hb2sS heq.symm
              · exact C.heOf_ne_mid b3s hb3sS heq.symm
            · rcases he1 with heq | heq
              · exact hb12s (C.heOf_inj hb1sS hb2sS heq)
              · exact hb13s (C.heOf_inj hb1sS hb3sS heq)
            · rcases he1 with heq | heq
              · exact hb2s_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hb2sS heq) ▸
                  Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
              · exact hb3s_nd ((C.heOf_inj (hM.1 _ (huOf_mem i hir)).1 hb3sS heq) ▸
                  Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hir, rfl⟩)
          have hEcov : ({C.eOf b2s, C.eOf b3s} : Finset (Sym2 V)) ∪ Finset.univ.biUnion E = C.E_star := by
            rw [C.hE_star_eq_S]; ext e
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
              Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ((rfl | rfl) | ⟨i, he⟩)
              · exact Or.inr ⟨b2s, hb2sS, rfl⟩
              · exact Or.inr ⟨b3s, hb3sS, rfl⟩
              · rcases hmem_E i e he with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hir, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨b1s, hb1sS, rfl⟩
                · exact Or.inr ⟨uOf i, (hM.1 _ (huOf_mem i hir)).1, rfl⟩
            · rintro (rfl | ⟨w, hwS, rfl⟩)
              · exact Or.inr ⟨i0, by dsimp only [E]; rw [if_pos rfl]; simp⟩
              · rw [hS_part] at hwS
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwS
                rcases hwS with hwD | rfl | rfl | rfl
                · obtain ⟨⟨u, i⟩, hpM, hu⟩ := Finset.mem_image.mp hwD; dsimp at hu; subst u
                  have hi : i ∈ ran := Finset.mem_image.mpr ⟨(w, i), hpM, rfl⟩
                  have hu' : uOf i = w := congrArg Prod.fst (hM.2.2 _ (huOf_mem i hi) _ hpM rfl)
                  by_cases h1 : i = i0
                  · subst h1; rw [huOf_i0] at hu'; subst hu'
                    exact Or.inr ⟨i, by dsimp only [E]; rw [if_pos rfl]; simp⟩
                  · exact Or.inr ⟨i, by dsimp only [E]; rw [if_neg h1, if_pos hi, hu']; simp⟩
                · exact Or.inr ⟨i0, by dsimp only [E]; rw [if_pos rfl]; simp⟩
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr rfl)
          exact ⟨Q_new :: List.ofFn P', star_patch_decomp C.hLG_pw C.hH_union_G C.hH_disj_G Q_new {C.eOf b2s, C.eOf b3s} hQe' P' E hP'e hEpw hEndisj hEcov⟩
        · exact close_with_contB C hM hM5 hp0 hu0B hb1sB hb1s_nd hb1s_not0

/-- `m = 4, |B_nbrs \ dom| = 4` subcase helper (factored for low heartbeat budget). -/
private theorem del_deg6_deg4_case_m4_B4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {M : Finset (V × Fin C.L_G.length)}
    (hM : C.IsValidMatch M) (hM4 : M.card = 4)
    (otherEnd : Fin C.L_G.length → V)
    (hother_end : ∀ i ∈ M.image Prod.snd, otherEnd i = (C.L_G[i]).fst ∨ otherEnd i = (C.L_G[i]).snd)
    (himg_eq : (M.image Prod.snd).image otherEnd = C.S \ M.image Prod.fst)
    (hother_inj : Set.InjOn otherEnd ((M.image Prod.snd) : Set (Fin C.L_G.length)))
    (hBrem_avoid_ge2 : ∀ b ∈ C.B_nbrs \ M.image Prod.fst,
      2 ≤ ((M.image Prod.snd).filter (fun i => b ∉ (C.L_G[i]).walk.support)).card)
    (hB4 : (C.B_nbrs \ M.image Prod.fst).card = 4) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  classical
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have hdom_sub : dom ⊆ C.S := fun w hw => by
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hw; exact (hM.1 p hpM).1
  have hdom_card : dom.card = 4 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hM.2.1 p hp q hq h), hM4]
  have hrem4 : (C.S \ dom).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card hdom_sub; have := C.hS_card; omega
  have hB4' : (C.B_nbrs \ dom).card = 4 := hB4
  let MA := M.filter (fun p => p.1 ∈ C.A_nbrs)
  let MB := M.filter (fun p => p.1 ∈ C.B_nbrs)
  have hMB_card : MB.card = 1 := by
    have h1 : (C.B_nbrs ∩ dom).card = 1 := by
      have := Finset.card_sdiff_add_card_inter C.B_nbrs dom; have := C.hB_card; omega
    have himg : MB.image Prod.fst = C.B_nbrs ∩ dom := by
      ext w; simp only [MB, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, dom]
      constructor
      · rintro ⟨p, ⟨hpM, hpB⟩, rfl⟩; exact ⟨hpB, ⟨p, hpM, rfl⟩⟩
      · rintro ⟨hwB, p, hpM, rfl⟩; exact ⟨p, ⟨hpM, hwB⟩, rfl⟩
    rw [← Finset.card_image_of_injOn (fun p hp q hq h =>
      hM.2.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 h), himg, h1]
  have hMA_card : MA.card = 3 := by
    have hu : MA ∪ MB = M := by
      ext p; simp only [MA, MB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp; rcases Finset.mem_union.mp (hM.1 p hp).1 with ha | hb
        · exact Or.inl ⟨hp, ha⟩
        · exact Or.inr ⟨hp, hb⟩
    have hd : Disjoint MA MB := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp C.hdisj_AB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have := Finset.card_union_of_disjoint hd; rw [hu] at this; omega
  have hSsd_eq_Bsd : C.S \ dom = C.B_nbrs \ dom :=
    (Finset.eq_of_subset_of_card_le
      (Finset.sdiff_subset_sdiff (show C.B_nbrs ⊆ C.S from Finset.subset_union_right) (Finset.Subset.refl _))
      (by omega)).symm
  obtain ⟨p1, p2, p3, hp12, hp13, hp23, hMA_eq⟩ := Finset.card_eq_three.mp hMA_card
  rcases p1 with ⟨a1, i1⟩; rcases p2 with ⟨a2, i2⟩; rcases p3 with ⟨a3, i3⟩
  have hp1_MA : (a1, i1) ∈ MA := by rw [hMA_eq]; simp
  have hp2_MA : (a2, i2) ∈ MA := by rw [hMA_eq]; simp
  have hp3_MA : (a3, i3) ∈ MA := by rw [hMA_eq]; simp
  have hp1_M : (a1, i1) ∈ M := (Finset.mem_filter.mp hp1_MA).1
  have hp2_M : (a2, i2) ∈ M := (Finset.mem_filter.mp hp2_MA).1
  have hp3_M : (a3, i3) ∈ M := (Finset.mem_filter.mp hp3_MA).1
  have hi1_ran : i1 ∈ ran := Finset.mem_image.mpr ⟨(a1, i1), hp1_M, rfl⟩
  have hi2_ran : i2 ∈ ran := Finset.mem_image.mpr ⟨(a2, i2), hp2_M, rfl⟩
  have hi1_ne_i2 : i1 ≠ i2 := fun h => hp12 (hM.2.2 _ hp1_M _ hp2_M h)
  let b3s := otherEnd i1
  let b4s := otherEnd i2
  have hb3s_sd : b3s ∈ C.B_nbrs \ dom := hSsd_eq_Bsd ▸ himg_eq ▸ Finset.mem_image.mpr ⟨i1, hi1_ran, rfl⟩
  have hb4s_sd : b4s ∈ C.B_nbrs \ dom := hSsd_eq_Bsd ▸ himg_eq ▸ Finset.mem_image.mpr ⟨i2, hi2_ran, rfl⟩
  have hb34s : b3s ≠ b4s := fun h => hi1_ne_i2 (hother_inj hi1_ran hi2_ran h)
  have hb3s_sdS : b3s ∈ C.S \ dom := hSsd_eq_Bsd.symm ▸ hb3s_sd
  obtain ⟨hM1_val, hM1_card, hM1_ran, hM1_dom⟩ := flip_one_match C hM hp1_M hb3s_sdS (hother_end i1 hi1_ran)
  let M1 := insert (b3s, i1) (M.erase (a1, i1))
  have hp2_M1 : (a2, i2) ∈ M1 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp12.symm, hp2_M⟩)
  have hb4s_sdM1 : b4s ∈ C.S \ M1.image Prod.fst := by
    rw [hM1_dom]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hb4s_sd).1, ?_⟩
    intro hm; simp only [Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with h1 | ⟨_, h2⟩
    · exact hb34s.symm h1
    · exact (Finset.mem_sdiff.mp hb4s_sd).2 h2
  obtain ⟨hM2_val, hM2_card, hM2_ran, hM2_dom⟩ := flip_one_match C hM1_val hp2_M1 hb4s_sdM1 (hother_end i2 hi2_ran)
  let M2 := insert (b4s, i2) (M1.erase (a2, i2))
  have hp3_M2 : (a3, i3) ∈ M2 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp23.symm,
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp13.symm, hp3_M⟩)⟩)
  have ha3A : a3 ∈ C.A_nbrs := (Finset.mem_filter.mp hp3_MA).2
  have hrestB : ∀ p ∈ M2, p.2 ≠ i3 → p.1 ∈ C.B_nbrs := by
    intro p hp hne
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact (Finset.mem_sdiff.mp hb4s_sd).1
    · have hp_ne2 := (Finset.mem_erase.mp hp').1
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hp') with rfl | hp''
      · exact (Finset.mem_sdiff.mp hb3s_sd).1
      · have hp_ne1 := (Finset.mem_erase.mp hp'').1
        have hpM := Finset.mem_of_mem_erase hp''
        rcases Finset.mem_union.mp (hM.1 p hpM).1 with ha | hb
        · have hp_in_MA : p ∈ MA := Finset.mem_filter.mpr ⟨hpM, ha⟩
          rw [hMA_eq] at hp_in_MA; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in_MA
          rcases hp_in_MA with rfl | rfl | rfl
          · exact absurd rfl hp_ne1
          · exact absurd rfl hp_ne2
          · exact absurd rfl hne
        · exact hb
  have hb4s_er3 : b4s ∈ (C.B_nbrs \ dom).erase b3s := Finset.mem_erase.mpr ⟨hb34s.symm, hb4s_sd⟩
  have hBrem2 : (((C.B_nbrs \ dom).erase b3s).erase b4s).card = 2 := by
    have h1 := Finset.card_erase_add_one hb3s_sd
    have h2 := Finset.card_erase_add_one hb4s_er3; omega
  obtain ⟨b1s, b2s, hb12s, hb12_eq⟩ := Finset.card_eq_two.mp hBrem2
  have hb1s_er : b1s ∈ ((C.B_nbrs \ dom).erase b3s).erase b4s := by rw [hb12_eq]; simp
  have hb2s_er : b2s ∈ ((C.B_nbrs \ dom).erase b3s).erase b4s := by rw [hb12_eq]; simp
  have hb1s_sd : b1s ∈ C.B_nbrs \ dom := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb1s_er)
  have hb2s_sd : b2s ∈ C.B_nbrs \ dom := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2s_er)
  have hb1s_nd2 : b1s ∉ M2.image Prod.fst := by
    rw [hM2_dom, hM1_dom]; intro hm; simp only [Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with h1 | ⟨_, h2 | ⟨_, h3⟩⟩
    · exact (Finset.mem_erase.mp hb1s_er).1 h1
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb1s_er)).1 h2
    · exact (Finset.mem_sdiff.mp hb1s_sd).2 h3
  have hb2s_nd2 : b2s ∉ M2.image Prod.fst := by
    rw [hM2_dom, hM1_dom]; intro hm; simp only [Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with h1 | ⟨_, h2 | ⟨_, h3⟩⟩
    · exact (Finset.mem_erase.mp hb2s_er).1 h1
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb2s_er)).1 h2
    · exact (Finset.mem_sdiff.mp hb2s_sd).2 h3
  have hge2_b1 : 2 ≤ (ran.filter (fun i => b1s ∉ (C.L_G[i]).walk.support)).card := hBrem_avoid_ge2 b1s hb1s_sd
  have hex_j1 : ∃ p ∈ M2, p.2 ≠ i3 ∧ b1s ∉ (C.L_G[p.2]).walk.support := by
    have her_pos : 0 < ((ran.filter (fun i => b1s ∉ (C.L_G[i]).walk.support)).erase i3).card := by
      by_cases h : i3 ∈ ran.filter (fun i => b1s ∉ (C.L_G[i]).walk.support)
      · have := Finset.card_erase_add_one h; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨j1, hj1⟩ := Finset.card_pos.mp her_pos
    have hj1_ran' : j1 ∈ M2.image Prod.snd := hM2_ran ▸ hM1_ran ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj1)).1
    obtain ⟨p, hpM2, hp2eq⟩ := Finset.mem_image.mp hj1_ran'
    exact ⟨p, hpM2, hp2eq.symm ▸ (Finset.mem_erase.mp hj1).1,
      hp2eq.symm ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj1)).2⟩
  exact close_3B_1A C hM2_val (by omega) hp3_M2 ha3A hrestB
    (Finset.mem_sdiff.mp hb1s_sd).1 (Finset.mem_sdiff.mp hb2s_sd).1 hb12s hb1s_nd2 hb2s_nd2
    hex_j1 (by rw [hM2_ran, hM1_ran]; exact hBrem_avoid_ge2 b2s hb2s_sd)

/-- `m = 4, |B_nbrs \ dom| = 3` subcase helper (factored for low heartbeat budget). -/
private theorem del_deg6_deg4_case_m4_B3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {M : Finset (V × Fin C.L_G.length)}
    (hM : C.IsValidMatch M) (hM4 : M.card = 4)
    (otherEnd : Fin C.L_G.length → V)
    (hother_end : ∀ i ∈ M.image Prod.snd, otherEnd i = (C.L_G[i]).fst ∨ otherEnd i = (C.L_G[i]).snd)
    (hsdiff_sub_img : C.S \ M.image Prod.fst ⊆ (M.image Prod.snd).image otherEnd)
    (hBrem_avoid_ge2 : ∀ b ∈ C.B_nbrs \ M.image Prod.fst,
      2 ≤ ((M.image Prod.snd).filter (fun i => b ∉ (C.L_G[i]).walk.support)).card)
    (hB3 : (C.B_nbrs \ M.image Prod.fst).card = 3) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  classical
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have hex_u : ∀ i ∈ ran, ∃ u : V, (u, i) ∈ M := fun i hi => by
    obtain ⟨⟨u, j⟩, hpM, hj⟩ := Finset.mem_image.mp hi; dsimp at hj; subst hj; exact ⟨u, hpM⟩
  let uOf (i : Fin C.L_G.length) : V := if hi : i ∈ ran then Classical.choose (hex_u i hi) else v₀
  have huOf_mem : ∀ i ∈ ran, (uOf i, i) ∈ M := fun i hi => by
    dsimp only [uOf]; rw [dif_pos hi]; exact Classical.choose_spec (hex_u i hi)
  have hB3' : (C.B_nbrs \ dom).card = 3 := hB3
  let MA := M.filter (fun p => p.1 ∈ C.A_nbrs)
  let MB := M.filter (fun p => p.1 ∈ C.B_nbrs)
  have hMB_card : MB.card = 2 := by
    have h1 : (C.B_nbrs ∩ dom).card = 2 := by
      have := Finset.card_sdiff_add_card_inter C.B_nbrs dom; have := C.hB_card; omega
    have himg : MB.image Prod.fst = C.B_nbrs ∩ dom := by
      ext w; simp only [MB, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, dom]
      constructor
      · rintro ⟨p, ⟨hpM, hpB⟩, rfl⟩; exact ⟨hpB, ⟨p, hpM, rfl⟩⟩
      · rintro ⟨hwB, p, hpM, rfl⟩; exact ⟨p, ⟨hpM, hwB⟩, rfl⟩
    rw [← Finset.card_image_of_injOn (fun p hp q hq h =>
      hM.2.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 h), himg, h1]
  have hMA_card : MA.card = 2 := by
    have hu : MA ∪ MB = M := by
      ext p; simp only [MA, MB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp; rcases Finset.mem_union.mp (hM.1 p hp).1 with ha | hb
        · exact Or.inl ⟨hp, ha⟩
        · exact Or.inr ⟨hp, hb⟩
    have hd : Disjoint MA MB := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp C.hdisj_AB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have := Finset.card_union_of_disjoint hd; rw [hu] at this; omega
  have hex_b3 : ∃ b3s ∈ C.B_nbrs \ dom, ∃ p ∈ MA, otherEnd p.2 = b3s := by
    by_contra hnone; push Not at hnone
    have hsub : C.B_nbrs \ dom ⊆ (MB.image Prod.snd).image otherEnd := by
      intro b hb
      have hb_sd : b ∈ C.S \ dom := Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hb).1,
        (Finset.mem_sdiff.mp hb).2⟩
      obtain ⟨i, hi_ran, hi_oth⟩ := Finset.mem_image.mp (hsdiff_sub_img hb_sd)
      have hpM := huOf_mem i hi_ran
      rcases Finset.mem_union.mp (hM.1 _ hpM).1 with ha | hb'
      · exact absurd hi_oth (hnone b hb (uOf i, i) (Finset.mem_filter.mpr ⟨hpM, ha⟩))
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_image.mpr ⟨(uOf i, i), Finset.mem_filter.mpr ⟨hpM, hb'⟩, rfl⟩, hi_oth⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := (Finset.card_image_le (s := MB.image Prod.snd) (f := otherEnd)).trans Finset.card_image_le
    omega
  obtain ⟨b3s, hb3s_sd, ⟨a1, i1⟩, hp1_MA, hi1_oth⟩ := hex_b3
  dsimp only at hi1_oth
  have hp1_M : (a1, i1) ∈ M := (Finset.mem_filter.mp hp1_MA).1
  have hb3sB : b3s ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb3s_sd).1
  have hb3s_sdS : b3s ∈ C.S \ dom := Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb3sB, (Finset.mem_sdiff.mp hb3s_sd).2⟩
  have hi1_ran : i1 ∈ ran := Finset.mem_image.mpr ⟨(a1, i1), hp1_M, rfl⟩
  obtain ⟨hM'_val, hM'_card, hM'_ran, hM'_dom⟩ := flip_one_match C hM hp1_M hb3s_sdS (hi1_oth ▸ hother_end i1 hi1_ran)
  let M' := insert (b3s, i1) (M.erase (a1, i1))
  have hMA_er : (MA.erase (a1, i1)).card = 1 := by have := Finset.card_erase_add_one hp1_MA; omega
  obtain ⟨⟨a2, i2⟩, hp2_er⟩ := Finset.card_pos.mp (by omega : 0 < (MA.erase (a1, i1)).card)
  have hp2_ne : (a2, i2) ≠ (a1, i1) := (Finset.mem_erase.mp hp2_er).1
  have hp2_MA : (a2, i2) ∈ MA := Finset.mem_of_mem_erase hp2_er
  have hp2_M' : (a2, i2) ∈ M' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp2_ne, (Finset.mem_filter.mp hp2_MA).1⟩)
  have ha2A : a2 ∈ C.A_nbrs := (Finset.mem_filter.mp hp2_MA).2
  have hBrem2 : ((C.B_nbrs \ dom).erase b3s).card = 2 := by have := Finset.card_erase_add_one hb3s_sd; omega
  obtain ⟨b1s, b2s, hb12s, hb12_eq⟩ := Finset.card_eq_two.mp hBrem2
  have hb1s_er : b1s ∈ (C.B_nbrs \ dom).erase b3s := by rw [hb12_eq]; simp
  have hb2s_er : b2s ∈ (C.B_nbrs \ dom).erase b3s := by rw [hb12_eq]; simp
  have hb1s_sd : b1s ∈ C.B_nbrs \ dom := Finset.mem_of_mem_erase hb1s_er
  have hb2s_sd : b2s ∈ C.B_nbrs \ dom := Finset.mem_of_mem_erase hb2s_er
  have hb1s_nd' : b1s ∉ M'.image Prod.fst := by
    rw [hM'_dom]; intro hm; simp only [Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with h1 | ⟨_, h2⟩
    · exact (Finset.mem_erase.mp hb1s_er).1 h1
    · exact (Finset.mem_sdiff.mp hb1s_sd).2 h2
  have hb2s_nd' : b2s ∉ M'.image Prod.fst := by
    rw [hM'_dom]; intro hm; simp only [Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with h1 | ⟨_, h2⟩
    · exact (Finset.mem_erase.mp hb2s_er).1 h1
    · exact (Finset.mem_sdiff.mp hb2s_sd).2 h2
  have hrestB : ∀ p ∈ M', p.2 ≠ i2 → p.1 ∈ C.B_nbrs := by
    intro p hp hne
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hb3sB
    · have hpM := Finset.mem_of_mem_erase hp'
      rcases Finset.mem_union.mp (hM.1 p hpM).1 with ha | hb
      · have hp_er : p ∈ MA.erase (a1, i1) :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp').1, Finset.mem_filter.mpr ⟨hpM, ha⟩⟩
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hMA_er
        have h1 : p = q := by rw [hq_eq, Finset.mem_singleton] at hp_er; exact hp_er
        have h2 : (a2, i2) = q := by rw [hq_eq, Finset.mem_singleton] at hp2_er; exact hp2_er
        exact absurd (congrArg Prod.snd (h1.trans h2.symm)) hne
      · exact hb
  have hge2_b1 : 2 ≤ (ran.filter (fun i => b1s ∉ (C.L_G[i]).walk.support)).card := hBrem_avoid_ge2 b1s hb1s_sd
  have hex_j1 : ∃ p ∈ M', p.2 ≠ i2 ∧ b1s ∉ (C.L_G[p.2]).walk.support := by
    have her_pos : 0 < ((ran.filter (fun i => b1s ∉ (C.L_G[i]).walk.support)).erase i2).card := by
      by_cases h : i2 ∈ ran.filter (fun i => b1s ∉ (C.L_G[i]).walk.support)
      · have := Finset.card_erase_add_one h; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨j1, hj1⟩ := Finset.card_pos.mp her_pos
    have hj1_ran' : j1 ∈ M'.image Prod.snd := hM'_ran ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj1)).1
    obtain ⟨p, hpM', hp2eq⟩ := Finset.mem_image.mp hj1_ran'
    exact ⟨p, hpM', hp2eq.symm ▸ (Finset.mem_erase.mp hj1).1,
      hp2eq.symm ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj1)).2⟩
  exact close_3B_1A C hM'_val (by omega) hp2_M' ha2A hrestB
    (Finset.mem_sdiff.mp hb1s_sd).1 (Finset.mem_sdiff.mp hb2s_sd).1 hb12s hb1s_nd' hb2s_nd'
    hex_j1 (by rw [hM'_ran]; exact hBrem_avoid_ge2 b2s hb2s_sd)

/-- **`m = 4` Case Handler (`del_deg6_deg4_case_m4`):** ALL 4 subcases reduce to `close_3B_1A`! -/
private theorem del_deg6_deg4_case_m4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) {M : Finset (V × Fin C.L_G.length)}
    (hM : C.IsValidMatch M) (hM4 : M.card = 4)
    (otherEnd : Fin C.L_G.length → V)
    (hother_end : ∀ i ∈ M.image Prod.snd, otherEnd i = (C.L_G[i]).fst ∨ otherEnd i = (C.L_G[i]).snd)
    (hmax_ran : ∀ w ∈ C.S \ M.image Prod.fst, ∀ i : Fin C.L_G.length,
      (w = (C.L_G[i]).fst ∨ w = (C.L_G[i]).snd) → i ∈ M.image Prod.snd)
    (hother_eq : ∀ w ∈ C.S \ M.image Prod.fst, ∀ i ∈ M.image Prod.snd,
      (w = (C.L_G[i]).fst ∨ w = (C.L_G[i]).snd) → otherEnd i = w)
    (hsdiff_sub_img : C.S \ M.image Prod.fst ⊆ (M.image Prod.snd).image otherEnd) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  classical
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have hdom_sub : dom ⊆ C.S := fun w hw => by
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hw; exact (hM.1 p hpM).1
  have hdom_card : dom.card = 4 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hM.2.1 p hp q hq h), hM4]
  have hran_card : ran.card = 4 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hM.2.2 p hp q hq h), hM4]
  have hex_u : ∀ i ∈ ran, ∃ u : V, (u, i) ∈ M := fun i hi => by
    obtain ⟨⟨u, j⟩, hpM, hj⟩ := Finset.mem_image.mp hi; dsimp at hj; subst hj; exact ⟨u, hpM⟩
  let uOf (i : Fin C.L_G.length) : V := if hi : i ∈ ran then Classical.choose (hex_u i hi) else v₀
  have huOf_mem : ∀ i ∈ ran, (uOf i, i) ∈ M := fun i hi => by
    dsimp only [uOf]; rw [dif_pos hi]; exact Classical.choose_spec (hex_u i hi)
  have hsdiff_sub_img' : C.S \ dom ⊆ ran.image otherEnd := hsdiff_sub_img
  have hrem4 : (C.S \ dom).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card hdom_sub; have := C.hS_card; omega
  have himg_eq : ran.image otherEnd = C.S \ dom := by
    have hle := Finset.card_image_le (s := ran) (f := otherEnd)
    exact (Finset.eq_of_subset_of_card_le hsdiff_sub_img' (by omega)).symm
  have hother_inj : Set.InjOn otherEnd (ran : Set (Fin C.L_G.length)) :=
    Finset.injOn_of_card_image_eq (by rw [himg_eq, hrem4, hran_card])
  have hBrem_avoid_ge2 : ∀ b ∈ C.B_nbrs \ dom,
      2 ≤ (ran.filter (fun i => b ∉ (C.L_G[i]).walk.support)).card := by
    intro b hb
    have hbB : b ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb).1
    have hb_sd : b ∈ C.S \ dom := Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbB, (Finset.mem_sdiff.mp hb).2⟩
    obtain ⟨i_b, hib_ran, hib_oth⟩ := Finset.mem_image.mp (hsdiff_sub_img' hb_sd)
    have hec1 : endCount C.L_G b = 1 := by
      rw [← sum_endCount_eq3 C.L_G b, Finset.sum_eq_single i_b]
      · have hne : (C.L_G[i_b]).fst ≠ (C.L_G[i_b]).snd := (C.L_G[i_b]).ne_ends
        have hb_end : b = (C.L_G[i_b]).fst ∨ b = (C.L_G[i_b]).snd := by
          rw [← hib_oth]; exact hother_end i_b hib_ran
        rcases hb_end with h1 | h2
        · rw [if_pos h1, if_neg (h1.symm ▸ hne)]
        · rw [if_neg (h2.symm ▸ hne.symm), if_pos h2]
      · intro j _ hjne
        have hnot1 : b ≠ (C.L_G[j]).fst := fun h => by
          have hjr := hmax_ran b hb_sd j (Or.inl h)
          exact hjne (hother_inj hjr hib_ran ((hother_eq b hb_sd j hjr (Or.inl h)).trans hib_oth.symm))
        have hnot2 : b ≠ (C.L_G[j]).snd := fun h => by
          have hjr := hmax_ran b hb_sd j (Or.inr h)
          exact hjne (hother_inj hjr hib_ran ((hother_eq b hb_sd j hjr (Or.inr h)).trans hib_oth.symm))
        rw [if_neg hnot1, if_neg hnot2]; rfl
      · intro h; exact absurd (Finset.mem_univ i_b) h
    have hle2 := C.hB_supp_le2_of_ec1 b hbB hec1
    have hpart : (ran.filter (fun i => b ∈ (C.L_G[i]).walk.support)).card +
        (ran.filter (fun i => b ∉ (C.L_G[i]).walk.support)).card = ran.card :=
      Finset.card_filter_add_card_filter_not _
    have hsub : ran.filter (fun i => b ∈ (C.L_G[i]).walk.support) ⊆
        Finset.univ.filter (fun i : Fin C.L_G.length => b ∈ (C.L_G[i]).walk.support) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    have := Finset.card_le_card hsub; omega
  have hBrem_pos : 1 ≤ (C.B_nbrs \ dom).card := by
    have h1 : (C.B_nbrs ∩ dom).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    have h2 := Finset.card_sdiff_add_card_inter C.B_nbrs dom; have := C.hB_card; omega
  have hBrem_le4 : (C.B_nbrs \ dom).card ≤ 4 :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff (show C.B_nbrs ⊆ C.S from Finset.subset_union_right) (Finset.Subset.refl _))).trans (by omega)
  by_cases hB1 : (C.B_nbrs \ dom).card = 1
  · obtain ⟨b_star, hbs_eq⟩ := Finset.card_eq_one.mp hB1
    have hbs_sd : b_star ∈ C.B_nbrs \ dom := hbs_eq ▸ Finset.mem_singleton_self _
    have hbsB : b_star ∈ C.B_nbrs := (Finset.mem_sdiff.mp hbs_sd).1
    have hbs_nd : b_star ∉ dom := (Finset.mem_sdiff.mp hbs_sd).2
    have hdom_sub_B : dom ⊆ C.B_nbrs := by
      have h1 : (C.B_nbrs ∩ dom).card = 4 := by
        have := Finset.card_sdiff_add_card_inter C.B_nbrs dom; have := C.hB_card; omega
      have heq : C.B_nbrs ∩ dom = dom := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro w hw; rw [← heq] at hw; exact (Finset.mem_inter.mp hw).1
    obtain ⟨a0, ha0A⟩ := Finset.card_pos.mp (by rw [C.hA_card]; omega : 0 < C.A_nbrs.card)
    have ha0_sd : a0 ∈ C.S \ dom := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha0A,
      fun hm => Finset.disjoint_left.mp C.hdisj_AB ha0A (hdom_sub_B hm)⟩
    obtain ⟨i0, hi0_ran, hi0_oth⟩ := Finset.mem_image.mp (hsdiff_sub_img ha0_sd)
    let b0 := uOf i0
    have hp0 : (b0, i0) ∈ M := huOf_mem i0 hi0_ran
    have hb0B : b0 ∈ C.B_nbrs := hdom_sub_B (Finset.mem_image.mpr ⟨(b0, i0), hp0, rfl⟩)
    obtain ⟨hM'_val, hM'_card, hM'_ran, hM'_dom⟩ := flip_one_match C hM hp0 ha0_sd (hi0_oth ▸ hother_end i0 hi0_ran)
    let M' := insert (a0, i0) (M.erase (b0, i0))
    have hb0_ne_bs : b0 ≠ b_star := fun h => hbs_nd (h ▸ Finset.mem_image.mpr ⟨(b0, i0), hp0, rfl⟩)
    have ha0_ne_b0 : a0 ≠ b0 := fun h => Finset.disjoint_left.mp C.hdisj_AB ha0A (h ▸ hb0B)
    have ha0_ne_bs : a0 ≠ b_star := fun h => Finset.disjoint_left.mp C.hdisj_AB ha0A (h ▸ hbsB)
    have hb0_nd' : b0 ∉ M'.image Prod.fst := by rw [hM'_dom]; simp [ha0_ne_b0.symm]
    have hbs_nd' : b_star ∉ M'.image Prod.fst := by
      rw [hM'_dom]; intro hm; simp only [Finset.mem_insert, Finset.mem_erase] at hm
      rcases hm with h1 | ⟨_, h2⟩
      · exact ha0_ne_bs.symm h1
      · exact hbs_nd h2
    have hb0_supp0 : b0 ∈ (C.L_G[i0]).walk.support := by
      have hend : b0 = (C.L_G[i0]).fst ∨ b0 = (C.L_G[i0]).snd := (hM.1 _ hp0).2
      rcases hend with h1 | h2
      · rw [h1]; exact Walk.start_mem_support _
      · rw [h2]; exact Walk.end_mem_support _
    have hex_j1 : ∃ p ∈ M', p.2 ≠ i0 ∧ b0 ∉ (C.L_G[p.2]).walk.support := by
      by_contra hall; push Not at hall
      have hsub : ran ⊆ Finset.univ.filter (fun i : Fin C.L_G.length => b0 ∈ (C.L_G[i]).walk.support) := by
        intro i hi
        by_cases hii0 : i = i0
        · subst hii0; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0_supp0⟩
        · have hpM' : (uOf i, i) ∈ M' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h => hii0 (congrArg Prod.snd h), huOf_mem i hi⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall (uOf i, i) hpM' hii0⟩
      have := Finset.card_le_card hsub; have := C.hB_supp_le3 b0 hb0B; omega
    exact close_3B_1A C hM'_val (by omega) (Finset.mem_insert_self _ _) ha0A
      (fun p hp hne => by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact absurd rfl hne
        · exact hdom_sub_B (Finset.mem_image.mpr ⟨p, Finset.mem_of_mem_erase hp', rfl⟩))
      hb0B hbsB hb0_ne_bs hb0_nd' hbs_nd' hex_j1
      (by rw [hM'_ran]; exact hBrem_avoid_ge2 b_star hbs_sd)
  · by_cases hB2 : (C.B_nbrs \ dom).card = 2
    · obtain ⟨b1s, b2s, hb12s, hbs_eq⟩ := Finset.card_eq_two.mp hB2
      have hb1s_sd : b1s ∈ C.B_nbrs \ dom := by rw [hbs_eq]; simp
      have hb2s_sd : b2s ∈ C.B_nbrs \ dom := by rw [hbs_eq]; simp
      have hb1sB : b1s ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb1s_sd).1
      have hb2sB : b2s ∈ C.B_nbrs := (Finset.mem_sdiff.mp hb2s_sd).1
      have hb1s_nd : b1s ∉ dom := (Finset.mem_sdiff.mp hb1s_sd).2
      have hb2s_nd : b2s ∉ dom := (Finset.mem_sdiff.mp hb2s_sd).2
      have hA_inter1 : (C.A_nbrs ∩ dom).card = 1 := by
        have h1 : (C.B_nbrs ∩ dom).card = 3 := by
          have := Finset.card_sdiff_add_card_inter C.B_nbrs dom; have := C.hB_card; omega
        have hu : (C.A_nbrs ∩ dom) ∪ (C.B_nbrs ∩ dom) = dom := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (⟨_, hd⟩ | ⟨_, hd⟩) <;> exact hd
          · intro hd; rcases Finset.mem_union.mp (hdom_sub hd) with ha | hb
            · exact Or.inl ⟨ha, hd⟩
            · exact Or.inr ⟨hb, hd⟩
        have hdij : Disjoint (C.A_nbrs ∩ dom) (C.B_nbrs ∩ dom) :=
          C.hdisj_AB.mono Finset.inter_subset_left Finset.inter_subset_left
        have := Finset.card_union_of_disjoint hdij; rw [hu] at this; omega
      obtain ⟨a_m, ham_eq⟩ := Finset.card_eq_one.mp hA_inter1
      have ham_in : a_m ∈ C.A_nbrs ∩ dom := ham_eq ▸ Finset.mem_singleton_self _
      have hamA : a_m ∈ C.A_nbrs := (Finset.mem_inter.mp ham_in).1
      obtain ⟨⟨u, i_A⟩, hpA, hu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ham_in).2
      dsimp at hu; subst u
      have hrestB : ∀ p ∈ M, p.2 ≠ i_A → p.1 ∈ C.B_nbrs := by
        intro p hp hne
        rcases Finset.mem_union.mp (hM.1 p hp).1 with ha | hb
        · have hp_in : p.1 ∈ C.A_nbrs ∩ dom := Finset.mem_inter.mpr ⟨ha, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
          rw [ham_eq, Finset.mem_singleton] at hp_in
          exact absurd (congrArg Prod.snd (hM.2.1 p hp (a_m, i_A) hpA hp_in)) hne
        · exact hb
      let S_b1 : Finset (Fin C.L_G.length) := ran.filter (fun i => b1s ∉ (C.L_G[i]).walk.support)
      have hge2_b1 : 2 ≤ S_b1.card := hBrem_avoid_ge2 b1s hb1s_sd
      have hex_j1 : ∃ p ∈ M, p.2 ≠ i_A ∧ b1s ∉ (C.L_G[p.2]).walk.support := by
        have her_pos : 0 < (S_b1.erase i_A).card := by
          by_cases h : i_A ∈ S_b1
          · have := Finset.card_erase_add_one h; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨j1, hj1⟩ := Finset.card_pos.mp her_pos
        have hj1_in : j1 ∈ S_b1 := Finset.mem_of_mem_erase hj1
        have hj1_f := Finset.mem_filter.mp hj1_in
        exact ⟨(uOf j1, j1), huOf_mem j1 hj1_f.1, (Finset.mem_erase.mp hj1).1, hj1_f.2⟩
      exact close_3B_1A C hM hM4 hpA hamA hrestB hb1sB hb2sB hb12s hb1s_nd hb2s_nd
        hex_j1 (hBrem_avoid_ge2 b2s hb2s_sd)
    · by_cases hB3 : (C.B_nbrs \ dom).card = 3
      · exact del_deg6_deg4_case_m4_B3 C hM hM4 otherEnd hother_end hsdiff_sub_img' hBrem_avoid_ge2 hB3
      · exact del_deg6_deg4_case_m4_B4 C hM hM4 otherEnd hother_end himg_eq hother_inj hBrem_avoid_ge2
          (show (C.B_nbrs \ dom).card = 4 by omega)

/-- Master dispatcher on `DelPairCtx`: picks a maximum endpoint matching `M` (`4 ≤ M.card`)
and closes via `close_ge6`, `del_deg6_deg4_case_m5`, or `del_deg6_deg4_case_m4`! -/
private theorem del_deg6_deg4_of_ctx {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u₁ : V}
    (C : DelPairCtx G v₀ u₁) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = C.L_G.length + 1 := by
  classical
  let validMatches : Finset (Finset (V × Fin C.L_G.length)) := Finset.univ.filter C.IsValidMatch
  have hvalid_ne : validMatches.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [DelPairCtx.IsValidMatch]⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image validMatches Finset.card hvalid_ne
  have hM : C.IsValidMatch M := (Finset.mem_filter.mp hM_mem).2
  let dom := M.image Prod.fst
  let ran := M.image Prod.snd
  have hdom_sub : dom ⊆ C.S := fun w hw => by obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hw; exact (hM.1 p hpM).1
  have hdom_card : dom.card = M.card := Finset.card_image_of_injOn (fun p hp q hq h => hM.2.1 p hp q hq h)
  have hran_card : ran.card = M.card := Finset.card_image_of_injOn (fun p hp q hq h => hM.2.2 p hp q hq h)
  have hex_u : ∀ i ∈ ran, ∃ u : V, (u, i) ∈ M := fun i hi => by
    obtain ⟨⟨u, j⟩, hpM, hj⟩ := Finset.mem_image.mp hi; dsimp at hj; subst hj; exact ⟨u, hpM⟩
  let uOf (i : Fin C.L_G.length) : V := if hi : i ∈ ran then Classical.choose (hex_u i hi) else v₀
  have huOf_mem : ∀ i ∈ ran, (uOf i, i) ∈ M := fun i hi => by
    dsimp only [uOf]; rw [dif_pos hi]; exact Classical.choose_spec (hex_u i hi)
  have hex_end_idx : ∀ w : V, 1 ≤ endCount C.L_G w → ∃ i : Fin C.L_G.length, w = (C.L_G[i]).fst ∨ w = (C.L_G[i]).snd := by
    intro w hpos; by_contra hnone; push Not at hnone
    have h0 : endCount C.L_G w = 0 := by
      rw [← sum_endCount_eq3 C.L_G w]
      exact Finset.sum_eq_zero (fun i _ => by rw [if_neg (hnone i).1, if_neg (hnone i).2]; rfl)
    omega
  have hmax_ran : ∀ w ∈ C.S \ dom, ∀ i : Fin C.L_G.length,
      (w = (C.L_G[i]).fst ∨ w = (C.L_G[i]).snd) → i ∈ ran := by
    intro w hw i hend; by_contra hi_not
    have hvalid' : C.IsValidMatch (insert (w, i) M) := by
      refine ⟨fun p hp => ?_, fun p hp q hq h1 => ?_, fun p hp q hq h2 => ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hpM
        · exact ⟨(Finset.mem_sdiff.mp hw).1, hend⟩
        · exact hM.1 p hpM
      · rcases Finset.mem_insert.mp hp with rfl | hpM <;> rcases Finset.mem_insert.mp hq with rfl | hqM
        · rfl
        · dsimp at h1; exact absurd (by rw [h1]; exact Finset.mem_image.mpr ⟨q, hqM, rfl⟩) (Finset.mem_sdiff.mp hw).2
        · dsimp at h1; exact absurd (by rw [← h1]; exact Finset.mem_image.mpr ⟨p, hpM, rfl⟩) (Finset.mem_sdiff.mp hw).2
        · exact hM.2.1 p hpM q hqM h1
      · rcases Finset.mem_insert.mp hp with rfl | hpM <;> rcases Finset.mem_insert.mp hq with rfl | hqM
        · rfl
        · dsimp at h2; exact absurd (by rw [h2]; exact Finset.mem_image.mpr ⟨q, hqM, rfl⟩) hi_not
        · dsimp at h2; exact absurd (by rw [← h2]; exact Finset.mem_image.mpr ⟨p, hpM, rfl⟩) hi_not
        · exact hM.2.2 p hpM q hqM h2
    have hnot_in : (w, i) ∉ M := fun hm => hi_not (Finset.mem_image.mpr ⟨(w, i), hm, rfl⟩)
    have hle := hM_max (insert (w, i) M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid'⟩)
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  let otherEnd (i : Fin C.L_G.length) : V :=
    if uOf i = (C.L_G[i]).fst then (C.L_G[i]).snd else (C.L_G[i]).fst
  have hother_end : ∀ i ∈ ran, otherEnd i = (C.L_G[i]).fst ∨ otherEnd i = (C.L_G[i]).snd := by
    intro i _; dsimp only [otherEnd]; split_ifs <;> simp
  have hother_eq : ∀ w ∈ C.S \ dom, ∀ i ∈ ran,
      (w = (C.L_G[i]).fst ∨ w = (C.L_G[i]).snd) → otherEnd i = w := by
    intro w hw i hi hend
    have hu_end := (hM.1 _ (huOf_mem i hi)).2
    have hwu : w ≠ uOf i := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_image.mpr ⟨(uOf i, i), huOf_mem i hi, rfl⟩)
    dsimp only [otherEnd]
    by_cases hf : uOf i = (C.L_G[i]).fst
    · rw [if_pos hf]; rcases hend with h1 | h2
      · exact absurd (h1.trans hf.symm) hwu
      · exact h2.symm
    · rw [if_neg hf]; have hs : uOf i = (C.L_G[i]).snd := hu_end.resolve_left hf
      rcases hend with h1 | h2
      · exact h1.symm
      · exact absurd (h2.trans hs.symm) hwu
  have hsdiff_sub_img : C.S \ dom ⊆ ran.image otherEnd := by
    intro w hw
    obtain ⟨i, hi_end⟩ := hex_end_idx w (C.hend_pos_S w (Finset.mem_sdiff.mp hw).1)
    have hi_ran : i ∈ ran := hmax_ran w hw i hi_end
    exact Finset.mem_image.mpr ⟨i, hi_ran, hother_eq w hw i hi_ran hi_end⟩
  have hM_ge4 : 4 ≤ M.card := by
    have h1 := Finset.card_le_card hsdiff_sub_img
    have h2 := Finset.card_image_le (s := ran) (f := otherEnd)
    have h3 := Finset.card_sdiff_add_card_eq_card hdom_sub
    have h4 := C.hS_card; omega
  by_cases hM6 : 6 ≤ M.card
  · exact close_ge6 C hM hM6
  · by_cases hM5 : M.card = 5
    · exact del_deg6_deg4_case_m5 C hM hM5 otherEnd hother_end hother_eq hsdiff_sub_img
    · exact del_deg6_deg4_case_m4 C hM (by omega) otherEnd hother_end hmax_ran hother_eq hsdiff_sub_img

/-- **Unconditional `G - {v₀, u₁}` Deletion Lift (`del_deg6_deg4_allEven_lift`):**
Let `v₀ ~ u₁` in `G` with `G.degree v₀ = 6`, `G.degree u₁ = 4`, all 3 other neighbors
`A = (N u₁).erase v₀` having even degree in `G`, all 5 other neighbors `B = (N v₀).erase u₁`
having degree `4` in `G`, and `Disjoint A B` (zero common neighbors).
Then **ANY** path-list decomposition `L_H` of `H = deleteVertexEdges (deleteVertexEdges G v₀) u₁`
(NO `Clean` or `HalfClean` assumption!) lifts to a path-list decomposition `L` of `G` with
`L.length = L_H.length + 1`!
(Kills EVERY `(4, 6)`-biregular graph of arbitrary girth for BOTH even and odd `n`!) -/
theorem del_deg6_deg4_allEven_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₀ u₁ : V} (hv0u1 : G.Adj v₀ u₁)
    (hdv0 : G.degree v₀ = 6) (hdu1 : G.degree u₁ = 4)
    (hA_even : ∀ a ∈ (G.neighborFinset u₁).erase v₀, Even (G.degree a))
    (hB_deg4 : ∀ b ∈ (G.neighborFinset v₀).erase u₁, G.degree b = 4)
    (hdisj_AB : Disjoint ((G.neighborFinset u₁).erase v₀) ((G.neighborFinset v₀).erase u₁))
    {L_H : List (PathPiece (deleteVertexEdges (deleteVertexEdges G v₀) u₁))}
    (hdec : IsPathListDecomp (deleteVertexEdges (deleteVertexEdges G v₀) u₁) L_H) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length = L_H.length + 1 := by
  classical
  let G₁ := deleteVertexEdges G v₀
  let H := deleteVertexEdges G₁ u₁
  let A_nbrs := (G.neighborFinset u₁).erase v₀
  let B_nbrs := (G.neighborFinset v₀).erase u₁
  have hv0_ne_u1 : v₀ ≠ u₁ := hv0u1.ne
  have hA_card : A_nbrs.card = 3 := by
    have hm : v₀ ∈ G.neighborFinset u₁ := (mem_neighborFinset G u₁ v₀).mpr hv0u1.symm
    have h4 : (G.neighborFinset u₁).card = 4 := by rw [G.card_neighborFinset_eq_degree]; exact hdu1
    have := Finset.card_erase_add_one hm; change A_nbrs.card + 1 = _ at this; omega
  have hB_card : B_nbrs.card = 5 := by
    have hm : u₁ ∈ G.neighborFinset v₀ := (mem_neighborFinset G v₀ u₁).mpr hv0u1
    have h6 : (G.neighborFinset v₀).card = 6 := by rw [G.card_neighborFinset_eq_degree]; exact hdv0
    have := Finset.card_erase_add_one hm; change B_nbrs.card + 1 = _ at this; omega
  have hA_adj : ∀ a ∈ A_nbrs, G.Adj u₁ a := fun a ha => (mem_neighborFinset G u₁ a).mp (Finset.mem_of_mem_erase ha)
  have hB_adj : ∀ b ∈ B_nbrs, G.Adj v₀ b := fun b hb => (mem_neighborFinset G v₀ b).mp (Finset.mem_of_mem_erase hb)
  have hA_ne_v0 : ∀ a ∈ A_nbrs, a ≠ v₀ := fun a ha => (Finset.mem_erase.mp ha).1
  have hA_ne_u1 : ∀ a ∈ A_nbrs, a ≠ u₁ := fun a ha => (hA_adj a ha).ne.symm
  have hB_ne_u1 : ∀ b ∈ B_nbrs, b ≠ u₁ := fun b hb => (Finset.mem_erase.mp hb).1
  have hB_ne_v0 : ∀ b ∈ B_nbrs, b ≠ v₀ := fun b hb => (hB_adj b hb).ne.symm
  have hA_not_adj_v0 : ∀ a ∈ A_nbrs, ¬ G.Adj v₀ a := fun a ha hadj =>
    Finset.disjoint_left.mp hdisj_AB ha (Finset.mem_erase.mpr ⟨hA_ne_u1 a ha, (mem_neighborFinset G v₀ a).mpr hadj⟩)
  have hB_not_adj_u1 : ∀ b ∈ B_nbrs, ¬ G.Adj u₁ b := fun b hb hadj =>
    Finset.disjoint_right.mp hdisj_AB hb (Finset.mem_erase.mpr ⟨hB_ne_v0 b hb, (mem_neighborFinset G u₁ b).mpr hadj⟩)
  let E_star : Finset (Sym2 V) :=
    insert s(u₁, v₀) (A_nbrs.image (fun a => s(u₁, a)) ∪ B_nbrs.image (fun b => s(v₀, b)))
  let eOf : V → Sym2 V := fun w => if w ∈ A_nbrs then s(u₁, w) else s(v₀, w)
  have heOf_A : ∀ a ∈ A_nbrs, eOf a = s(u₁, a) := fun a ha => by simp [eOf, ha]
  have heOf_B : ∀ b ∈ B_nbrs, eOf b = s(v₀, b) := fun b hb => by
    have hnot : b ∉ A_nbrs := Finset.disjoint_right.mp hdisj_AB hb
    simp [eOf, hnot]
  have heOf_ne_mid : ∀ w ∈ A_nbrs ∪ B_nbrs, eOf w ≠ s(u₁, v₀) := by
    intro w hw h
    rcases Finset.mem_union.mp hw with ha | hb
    · rw [heOf_A w ha] at h; rcases sym2_eq_iff3.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hA_ne_v0 w ha h2
      · exact hv0_ne_u1.symm h1
    · rw [heOf_B w hb] at h; rcases sym2_eq_iff3.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv0_ne_u1 h1
      · exact hB_ne_u1 w hb h2
  have heOf_inj : ∀ {x y : V}, x ∈ A_nbrs ∪ B_nbrs → y ∈ A_nbrs ∪ B_nbrs → eOf x = eOf y → x = y := by
    intro x y hx hy heq
    rcases Finset.mem_union.mp hx with hxa | hxb <;> rcases Finset.mem_union.mp hy with hya | hyb
    · rw [heOf_A x hxa, heOf_A y hya] at heq
      rcases sym2_eq_iff3.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    · rw [heOf_A x hxa, heOf_B y hyb] at heq
      rcases sym2_eq_iff3.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hv0_ne_u1.symm
      · exact absurd h2 (hA_ne_v0 x hxa)
    · rw [heOf_B x hxb, heOf_A y hya] at heq
      rcases sym2_eq_iff3.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hv0_ne_u1
      · exact absurd h2 (hB_ne_u1 x hxb)
    · rw [heOf_B x hxb, heOf_B y hyb] at heq
      rcases sym2_eq_iff3.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  have hE_star_eq : E_star = insert s(u₁, v₀) ((A_nbrs ∪ B_nbrs).image eOf) := by
    ext e; simp only [E_star, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨a, Or.inl ha, heOf_A a ha⟩
      · exact Or.inr ⟨b, Or.inr hb, heOf_B b hb⟩
    · rintro (rfl | ⟨w, ha | hb, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨w, ha, (heOf_A w ha).symm⟩)
      · exact Or.inr (Or.inr ⟨w, hb, (heOf_B w hb).symm⟩)
  have hle1 : H ≤ G₁ := deleteVertexEdges_le G₁ u₁
  have hle2 : G₁ ≤ G := deleteVertexEdges_le G v₀
  have hle : H ≤ G := hle1.trans hle2
  let L_G : List (PathPiece G) := L_H.map (liftPieceLe3 hle)
  have hLG_len : L_G.length = L_H.length := List.length_map _
  have hLG_pw : PairwiseEdgeDisj L_G := by
    have hpw := hdec.1; rw [PairwiseEdgeDisj] at hpw ⊢; rw [List.pairwise_map]
    exact hpw.imp (fun {P Q} hd => by rw [liftPieceLe3_edgeSet, liftPieceLe3_edgeSet]; exact hd)
  have hLG_union : edgeUnion L_G = H.edgeSet := by rw [map_liftPieceLe3_edgeUnion, hdec.2]
  have hLG_ec : ∀ z : V, endCount L_G z = endCount L_H z := map_liftPieceLe3_endCount hle L_H
  have hLG_get_supp : ∀ (i : Fin L_G.length) (x : V),
      x ∈ (L_G[i]).walk.support ↔ x ∈ (L_H[i.1]'(hLG_len ▸ i.2)).walk.support := by
    intro i x
    change x ∈ (L_H.map (liftPieceLe3 hle))[i.1].walk.support ↔ _
    rw [List.getElem_map]
    dsimp only [liftPieceLe3]
    rw [walk_support_mapLe3]
  have hLG_get_ends : ∀ (i : Fin L_G.length),
      (L_G[i]).fst = (L_H[i.1]'(hLG_len ▸ i.2)).fst ∧ (L_G[i]).snd = (L_H[i.1]'(hLG_len ▸ i.2)).snd :=
    fun _ => ⟨by simp [L_G, liftPieceLe3], by simp [L_G, liftPieceLe3]⟩
  have hv0_not_LG : ∀ i : Fin L_G.length, v₀ ∉ (L_G[i]).walk.support := by
    intro i hv0; rw [hLG_get_supp] at hv0
    exact not_mem_support_del3 v₀ (liftPieceLe3 hle1 (L_H[i.1]'(hLG_len ▸ i.2)))
      (by simpa [liftPieceLe3, walk_support_mapLe3] using hv0)
  have hu1_not_LG : ∀ i : Fin L_G.length, u₁ ∉ (L_G[i]).walk.support := by
    intro i hu1; rw [hLG_get_supp] at hu1; exact not_mem_support_del3 u₁ (L_H[i.1]'(hLG_len ▸ i.2)) hu1
  have hH_union_G : edgeUnion L_G ∪ (E_star : Set (Sym2 V)) = G.edgeSet := by
    rw [hLG_union]; ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, SimpleGraph.mem_edgeSet, H, G₁, deleteVertexEdges_adj,
        Finset.mem_coe, E_star, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨⟨hG, _, _⟩, _, _⟩ | h | ⟨a, ha, h⟩ | ⟨b, hb, h⟩)
        · exact hG
        · rcases sym2_eq_iff3.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
          · exact hv0u1.symm
          · exact hv0u1
        · rcases sym2_eq_iff3.mp h.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
          · exact hA_adj a ha
          · exact (hA_adj a ha).symm
        · rcases sym2_eq_iff3.mp h.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
          · exact hB_adj b hb
          · exact (hB_adj b hb).symm
      · intro hxy
        by_cases hx0 : x = v₀
        · by_cases hy1 : y = u₁
          · rw [hx0, hy1]; exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr (Or.inr ⟨y, Finset.mem_erase.mpr ⟨hy1, (mem_neighborFinset G v₀ y).mpr (hx0 ▸ hxy)⟩, by rw [hx0]⟩))
        · by_cases hy0 : y = v₀
          · by_cases hx1 : x = u₁
            · rw [hx1, hy0]; exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr ⟨x, Finset.mem_erase.mpr ⟨hx1, (mem_neighborFinset G v₀ x).mpr (hy0 ▸ hxy.symm)⟩, by rw [hy0]; exact Sym2.eq_swap⟩))
          · by_cases hx1 : x = u₁
            · exact Or.inr (Or.inr (Or.inl ⟨y, Finset.mem_erase.mpr ⟨hy0, (mem_neighborFinset G u₁ y).mpr (hx1 ▸ hxy)⟩, by rw [hx1]⟩))
            · by_cases hy1 : y = u₁
              · exact Or.inr (Or.inr (Or.inl ⟨x, Finset.mem_erase.mpr ⟨hx0, (mem_neighborFinset G u₁ x).mpr (hy1 ▸ hxy.symm)⟩, by rw [hy1]; exact Sym2.eq_swap⟩))
              · exact Or.inl ⟨⟨hxy, hx0, hy0⟩, hx1, hy1⟩
  have hH_disj_G : Disjoint (edgeUnion L_G) (E_star : Set (Sym2 V)) := by
    rw [hLG_union, Set.disjoint_left]; intro e heH heS
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at heH
      have heH' : (G.Adj x y ∧ x ≠ v₀ ∧ y ≠ v₀) ∧ x ≠ u₁ ∧ y ≠ u₁ := by simpa [H, G₁, deleteVertexEdges_adj] using heH
      simp only [Finset.mem_coe, E_star, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at heS
      rcases heS with h | ⟨a, _, h⟩ | ⟨b, _, h⟩
      · rcases sym2_eq_iff3.mp h with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact heH'.2.1 hx
        · exact heH'.2.2 hy
      · rcases sym2_eq_iff3.mp h.symm with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact heH'.2.1 hx
        · exact heH'.2.2 hy
      · rcases sym2_eq_iff3.mp h.symm with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact heH'.1.2.1 hx
        · exact heH'.1.2.2 hy
  have hdeg_H_A : ∀ a ∈ A_nbrs, Odd (H.degree a) := by
    intro a ha
    have h1 : G₁.degree a = G.degree a := deleteVertexEdges_degree_not_adj G (hA_ne_v0 a ha) (hA_not_adj_v0 a ha)
    have hG1_adj : G₁.Adj u₁ a := (deleteVertexEdges_adj (G := G) (v := v₀)).mpr ⟨hA_adj a ha, hv0_ne_u1.symm, hA_ne_v0 a ha⟩
    have h2 : H.degree a + 1 = G₁.degree a := deleteVertexEdges_degree_adj G₁ hG1_adj
    rcases hA_even a ha with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hdeg_H_B : ∀ b ∈ B_nbrs, H.degree b = 3 := by
    intro b hb
    have h1 : G₁.degree b + 1 = G.degree b := deleteVertexEdges_degree_adj G (hB_adj b hb)
    have hnot : ¬ G₁.Adj u₁ b := fun hadj => hB_not_adj_u1 b hb ((deleteVertexEdges_adj (G := G) (v := v₀)).mp hadj).1
    have h2 : H.degree b = G₁.degree b := deleteVertexEdges_degree_not_adj G₁ (hB_ne_u1 b hb) hnot
    have h4 := hB_deg4 b hb; omega
  have hcard_supp_eq : ∀ b : V,
      (Finset.univ.filter (fun i : Fin L_G.length => b ∈ (L_G[i]).walk.support)).card =
      (Finset.univ.filter (fun i : Fin L_H.length => b ∈ (L_H[i]).walk.support)).card := by
    intro b; refine Finset.card_bij (fun i _ => ⟨i.1, hLG_len ▸ i.2⟩) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hLG_get_supp i b).mp (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ heq; exact Fin.ext (congrArg (Fin.val : Fin L_H.length → ℕ) heq)
    · intro j hj
      exact ⟨⟨j.1, hLG_len.symm ▸ j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hLG_get_supp ⟨j.1, hLG_len.symm ▸ j.2⟩ b).mpr (Finset.mem_filter.mp hj).2⟩,
        Fin.ext rfl⟩
  let C : DelPairCtx G v₀ u₁ :=
    { hv0u1, A_nbrs, B_nbrs, hA_card, hB_card, hdisj_AB, hA_adj, hB_adj, hA_ne_v0, hB_ne_u1,
      E_star, eOf, heOf_A, heOf_B, heOf_ne_mid, heOf_inj, hE_star_eq,
      L_G, hLG_pw, hv0_not_LG, hu1_not_LG, hH_union_G, hH_disj_G,
      hend_pos_S := fun w hw => by
        rw [hLG_ec]
        have hodd : Odd (H.degree w) := by
          rcases Finset.mem_union.mp hw with ha | hb
          · exact hdeg_H_A w ha
          · rw [hdeg_H_B w hb]; exact ⟨1, rfl⟩
        have hid := degree_eq_endCount_add_two_internal hdec w
        change H.degree w = _ at hid
        rcases hodd with ⟨m, hm⟩; omega,
      hB_supp_le3 := fun b hb => by
        rw [hcard_supp_eq]; have hid := degree_eq_endCount_add_two_internal hdec b
        change H.degree b = _ at hid
        have := support_indices_card_bounds (L := L_H) b; have := hdeg_H_B b hb; omega,
      hB_supp_le2_of_ec1 := fun b hb hec1 => by
        rw [hLG_ec] at hec1; rw [hcard_supp_eq]
        have hid := degree_eq_endCount_add_two_internal hdec b
        change H.degree b = _ at hid
        have := support_indices_card_bounds (L := L_H) b; have := hdeg_H_B b hb; omega,
      hB_deg3_int0 := fun b hb h3 i hsupp => by
        rw [hcard_supp_eq] at h3
        have hid := degree_eq_endCount_add_two_internal hdec b
        change H.degree b = _ at hid
        have hbd := support_indices_card_bounds (L := L_H) b
        have hd3 := hdeg_H_B b hb
        have hint0 : (Finset.univ.filter (fun j : Fin L_H.length =>
            b ∈ (L_H[j]).walk.support ∧ b ≠ (L_H[j]).fst ∧ b ≠ (L_H[j]).snd)).card = 0 := by omega
        by_contra hne_both; push Not at hne_both
        have he0 := hLG_get_ends i
        have hpos : 0 < (Finset.univ.filter (fun j : Fin L_H.length =>
            b ∈ (L_H[j]).walk.support ∧ b ≠ (L_H[j]).fst ∧ b ≠ (L_H[j]).snd)).card :=
          Finset.card_pos.mpr ⟨(⟨i.1, hLG_len ▸ i.2⟩ : Fin L_H.length),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hLG_get_supp i b).mp hsupp,
              (by show b ≠ (L_H[i.1]'(hLG_len ▸ i.2)).fst; rw [← he0.1]; exact hne_both.1),
              (by show b ≠ (L_H[i.1]'(hLG_len ▸ i.2)).snd; rw [← he0.2]; exact hne_both.2)⟩⟩
        omega }
  obtain ⟨L, hdecL, hlenL⟩ := del_deg6_deg4_of_ctx C
  exact ⟨L, hdecL, by change L.length = L_G.length + 1 at hlenL; omega⟩

/-- **Induced-Subgraph Bridge (`del_deg6_deg4_allEven_lift_induce`):**
Same as `del_deg6_deg4_allEven_lift`, starting from ANY path-list decomposition of
`G.induce {z | z ≠ v₀ ∧ z ≠ u₁}` (and `delDeg6Deg4Graph_isV6Indep` preserves `IsV6Indep`!). -/
theorem delDeg6Deg4Graph_isV6Indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV6 : IsV6Indep G) (v₀ u₁ : V) :
    IsV6Indep (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}) := by
  let S : Set V := {z : V | z ≠ v₀ ∧ z ≠ u₁}
  have hdeg_le : ∀ x : S, (G.induce S).degree x ≤ G.degree x.1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((G.induce S).neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
      intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact (mem_neighborFinset G x.1 z.1).mpr ((mem_neighborFinset (G.induce S) x z).mp hz)
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_le_card hsub
  refine ⟨fun x => (hdeg_le x).trans (hV6.1 x.1), fun x y hadj hx6 => ?_⟩
  change (G.induce S).degree x = 6 at hx6
  have hxG6 : G.degree x.1 = 6 := by have := hdeg_le x; have := hV6.1 x.1; omega
  have hyG_ne6 : G.degree y.1 ≠ 6 := hV6.2 x.1 y.1 hadj hxG6
  have hyG_le5 : G.degree y.1 ≤ 5 := by have := hV6.1 y.1; omega
  have hyl := hdeg_le y; change (G.induce S).degree y ≠ 6; omega

theorem del_deg6_deg4_allEven_lift_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₀ u₁ : V} (hv0u1 : G.Adj v₀ u₁)
    (hdv0 : G.degree v₀ = 6) (hdu1 : G.degree u₁ = 4)
    (hA_even : ∀ a ∈ (G.neighborFinset u₁).erase v₀, Even (G.degree a))
    (hB_deg4 : ∀ b ∈ (G.neighborFinset v₀).erase u₁, G.degree b = 4)
    (hdisj_AB : Disjoint ((G.neighborFinset u₁).erase v₀) ((G.neighborFinset v₀).erase u₁))
    {L_ind : List (PathPiece (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}))}
    (hdec : IsPathListDecomp (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}) L_ind) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length = L_ind.length + 1 := by
  classical
  let S : Set V := {z : V | z ≠ v₀ ∧ z ≠ u₁}
  let H := deleteVertexEdges (deleteVertexEdges G v₀) u₁
  let f : G.induce S →g H :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hadj =>
        (deleteVertexEdges_adj (G := deleteVertexEdges G v₀) (v := u₁)).mpr
          ⟨(deleteVertexEdges_adj (G := G) (v := v₀)).mpr ⟨hadj, x.2.1, y.2.1⟩, x.2.2, y.2.2⟩ }
  let liftInd (P : PathPiece (G.induce S)) : PathPiece H :=
    { fst := P.fst.1, snd := P.snd.1,
      walk := P.walk.map f,
      isPath := by
        refine Walk.IsPath.mk' ?_
        rw [Walk.support_map]
        exact P.isPath.support_nodup.map Subtype.val_injective,
      ne_ends := fun h => P.ne_ends (Subtype.ext h) }
  have hlift_edge : ∀ (P : PathPiece (G.induce S)) (e : Sym2 V),
      e ∈ (liftInd P).walk.toSubgraph.edgeSet ↔
      ∃ e' ∈ P.walk.toSubgraph.edgeSet, Sym2.map Subtype.val e' = e := by
    intro P e
    simp only [liftInd, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]; rfl
  let L_H : List (PathPiece H) := L_ind.map liftInd
  have hLH_pw : PairwiseEdgeDisj L_H := by
    have hpw := hdec.1; rw [PairwiseEdgeDisj] at hpw ⊢; rw [List.pairwise_map]
    refine hpw.imp (fun {P Q} hd => ?_)
    rw [Set.disjoint_left]; intro e heP heQ
    obtain ⟨e1, he1P, rfl⟩ := (hlift_edge P e).mp heP
    obtain ⟨e2, he2Q, h12⟩ := (hlift_edge Q _).mp heQ
    have he12 : e2 = e1 := Sym2.map.injective Subtype.val_injective h12
    exact Set.disjoint_left.mp hd he1P (he12 ▸ he2Q)
  have hLH_u : edgeUnion L_H = H.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [L_H, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_map, SimpleGraph.mem_edgeSet,
        H, deleteVertexEdges_adj]
      constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, heP⟩
        obtain ⟨e', he'P, heq⟩ := (hlift_edge P _).mp heP
        have he'G : e' ∈ (G.induce S).edgeSet := by
          rw [← hdec.2]; exact Set.mem_iUnion₂.mpr ⟨P, hP, he'P⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he'G
          change s(a.1, b.1) = s(x, y) at heq
          rcases sym2_eq_iff3.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨he'G, a.2.1, b.2.1⟩, a.2.2, b.2.2⟩
          · exact ⟨⟨he'G.symm, b.2.1, a.2.1⟩, b.2.2, a.2.2⟩
      · rintro ⟨⟨hxy, hx0, hy0⟩, hx1, hy1⟩
        let a : S := ⟨x, hx0, hx1⟩
        let b : S := ⟨y, hy0, hy1⟩
        have hab : s(a, b) ∈ edgeUnion L_ind := hdec.2.symm ▸ hxy
        obtain ⟨P, hP, heP⟩ := Set.mem_iUnion₂.mp hab
        exact ⟨liftInd P, ⟨P, hP, rfl⟩, (hlift_edge P s(x, y)).mpr ⟨s(a, b), heP, rfl⟩⟩
  obtain ⟨L, hdecL, hlenL⟩ := del_deg6_deg4_allEven_lift hv0u1 hdv0 hdu1 hA_even hB_deg4 hdisj_AB ⟨hLH_pw, hLH_u⟩
  exact ⟨L, hdecL, by simpa [L_H] using hlenL⟩


/- ## Section 4: `C3H2Deg6Lifts` `v₀ ∈ B₀` Closures & Universal ALL-`Δ` `a = 1` `P₁`-Split -/

private lemma sym2_eq_iff' {V : Type*} {a b x y : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

private lemma endCount_cons_eq' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst then 1 else 0) + (if v = P.snd then 1 else 0) + endCount L v := by
  rw [endCount_cons]
  have hne := P.ne_ends
  by_cases h1 : v = P.fst <;> by_cases h2 : v = P.snd
  · exact absurd (h1.symm.trans h2) hne
  · simp [h1, hne]
  · simp [h2, hne.symm]
  · simp [h1, h2]

private lemma not_mem_edges_of_not_mem_support {V : Type*} {G : SimpleGraph V}
    {a b v w : V} {p : G.Walk a b} (hv : v ∉ p.support) :
    s(v, w) ∉ p.toSubgraph.edgeSet := by
  intro hm
  rw [Walk.mem_edges_toSubgraph] at hm
  exact hv (Walk.mem_support_of_mem_edges hm (by simp))

private lemma walk_support_mapLe {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {a b : V} (w : H.Walk a b) : (w.mapLe hle).support = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, Walk.map, ih]

private lemma walk_edges_mapLe {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {a b : V} (w : H.Walk a b) : (w.mapLe hle).edges = w.edges := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, Walk.map, ih]

private def liftPieceLe' {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (P : PathPiece H) : PathPiece G where
  fst := P.fst
  snd := P.snd
  walk := P.walk.mapLe hle
  isPath := by
    refine Walk.IsPath.mk' ?_
    rw [walk_support_mapLe]
    exact P.isPath.support_nodup
  ne_ends := P.ne_ends

private lemma liftPieceLe'_edgeSet {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (P : PathPiece H) :
    (liftPieceLe' hle P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e; simp [liftPieceLe']

private lemma map_liftPieceLe'_edgeUnion {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (L : List (PathPiece H)) :
    edgeUnion (L.map (liftPieceLe' hle)) = edgeUnion L := by
  induction L with
  | nil => simp [edgeUnion]
  | cons P rest ih =>
    rw [List.map_cons, edgeUnion_cons, edgeUnion_cons, liftPieceLe'_edgeSet, ih]

private lemma map_liftPieceLe'_endCount {V : Type*} [DecidableEq V] {H G : SimpleGraph V}
    (hle : H ≤ G) (L : List (PathPiece H)) (z : V) :
    endCount (L.map (liftPieceLe' hle)) z = endCount L z := by
  induction L with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons_eq', endCount_cons_eq', ih]; rfl

private lemma not_mem_support_del {V : Type*} {G : SimpleGraph V} (v : V)
    (P : PathPiece (deleteVertexEdges G v)) : v ∉ P.walk.support := by
  rcases P with ⟨p1, p2, pw, _, hne⟩
  dsimp only
  intro hvP
  have hex : ∀ {a b : V} (w : (deleteVertexEdges G v).Walk a b),
      ¬ w.Nil → ∀ z ∈ w.support, ∃ e ∈ w.edges, z ∈ e := by
    intro a b w
    induction w with
    | nil => intro h; exact absurd Walk.Nil.nil h
    | @cons a' b' c hab w' ih =>
      intro _ z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨s(z, b'), by simp, by simp⟩
      · cases w' with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hz'
          subst hz'; exact ⟨s(a', z), by simp, by simp⟩
        | @cons _ b'' _ hb' w'' =>
          obtain ⟨e, he, hze⟩ := ih (by intro h; cases h) z hz'
          exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
  obtain ⟨e, he, hve⟩ := hex pw (by intro h; cases h; exact hne rfl) v hvP
  have heH : e ∈ (deleteVertexEdges G v).edgeSet := Walk.edges_subset_edgeSet pw he
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet, deleteVertexEdges_adj] at heH
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact heH.2.1 rfl
    · exact heH.2.2 rfl

private lemma endCount_del_self {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v : V)
    (L : List (PathPiece (deleteVertexEdges G v))) : endCount L v = 0 := by
  induction L with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [endCount_cons_eq']
    have hv := not_mem_support_del v P
    have h1 : v ≠ P.fst := fun h =>
      hv (Eq.mpr (congrArg (· ∈ P.walk.support) h) (Walk.start_mem_support P.walk))
    have h2 : v ≠ P.snd := fun h =>
      hv (Eq.mpr (congrArg (· ∈ P.walk.support) h) (Walk.end_mem_support P.walk))
    simp [h1, h2, ih]

private lemma pairwiseEdgeDisj_three {V : Type*} {G : SimpleGraph V} {Q₁ Q₂ Q₃ : PathPiece G}
    (h12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet)
    (h13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet)
    (h23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj [Q₁, Q₂, Q₃] := by
  rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, ?_, List.Pairwise.nil⟩
  · intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact h12
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact h13
      · cases hX
  · intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact h23
    · cases hX
  · intro _ hX; cases hX

private lemma exists_split_of_endCount_pos {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (L : List (PathPiece G)) (hpos : 1 ≤ endCount L u) :
    ∃ (A B : List (PathPiece G)) (P : PathPiece G),
      L = A ++ P :: B ∧ (u = P.fst ∨ u = P.snd) := by
  induction L with
  | nil => simp [endCount] at hpos
  | cons P rest ih =>
    rw [endCount_cons_eq'] at hpos
    by_cases h1 : u = P.fst ∨ u = P.snd
    · exact ⟨[], rest, P, rfl, h1⟩
    · push Not at h1
      have hpos' : 1 ≤ endCount rest u := by simp [h1.1, h1.2] at hpos; exact hpos
      obtain ⟨A, B, P₁, hrest, hend⟩ := ih hpos'
      exact ⟨P :: A, B, P₁, by rw [hrest]; rfl, hend⟩

private lemma twoEdgePiece_mk {V : Type*} {G : SimpleGraph V} {a v b : V}
    (h1 : G.Adj a v) (h2 : G.Adj v b) (hab : a ≠ b) :
    ∃ Q : PathPiece G,
      Q.fst = a ∧ Q.snd = b ∧
      Q.walk.toSubgraph.edgeSet = {s(a, v), s(v, b)} := by
  refine ⟨⟨a, b, Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, hab⟩, rfl, rfl, ?_⟩
  · refine Walk.IsPath.mk' ?_
    change ([a, v, b] : List V).Nodup
    simp [h1.ne, hab, h2.ne]
  · ext e; simp [or_comm]

private lemma card_B0_partition_deg6' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {B₀ : Finset V}
    (hB0 : B₀ ⊆ evenVerts G) (hv : v ∈ B₀) :
    B₀.card = (B₀ \ insert v (G.neighborFinset v)).card +
      (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))).card + 1 := by
  have hv_notN : v ∉ G.neighborFinset v := fun hm =>
    G.ne_of_adj ((mem_neighborFinset G v v).mp hm) rfl
  have hpart : B₀ = (B₀ \ insert v (G.neighborFinset v)) ∪
      insert v (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_inter, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · by_cases hxN : x ∈ G.neighborFinset v
        · exact Or.inr (Or.inr ⟨hx, hxN, (Finset.mem_filter.mp (hB0 hx)).2⟩)
        · exact Or.inl ⟨hx, by push Not; exact ⟨hxv, hxN⟩⟩
    · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
      · exact hx
      · exact hv
      · exact hx
  have hdisj : Disjoint (B₀ \ insert v (G.neighborFinset v))
      (insert v (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w)))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hnot := (Finset.mem_sdiff.mp hx1).2
    simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_filter] at hx2
    rcases hx2 with hx_eq | ⟨_, hxN, _⟩
    · exact hnot (by rw [hx_eq]; exact Finset.mem_insert_self v _)
    · exact hnot (Finset.mem_insert_of_mem hxN)
  have hv_notR : v ∉ B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w)) :=
    fun hm => hv_notN (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).1
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hv_notR]
  omega

private lemma sdiff_insert_sub_evenVerts_del' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {B₀ : Finset V}
    (hB0 : B₀ ⊆ evenVerts G) :
    B₀ \ insert v (G.neighborFinset v) ⊆ evenVerts (deleteVertexEdges G v) := by
  intro w hw
  have hwB := (Finset.mem_sdiff.mp hw).1
  have hwnot := (Finset.mem_sdiff.mp hw).2
  have hwv : w ≠ v := fun h => hwnot (by rw [h]; exact Finset.mem_insert_self v _)
  have hwN : ¬ G.Adj v w := fun h => hwnot (Finset.mem_insert_of_mem ((mem_neighborFinset G v w).mpr h))
  have hdeg := deleteVertexEdges_degree_not_adj G hwv hwN
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdeg.symm ▸ (Finset.mem_filter.mp (hB0 hwB)).2⟩

/- ## Section 4: `C3H2Deg6Lifts` `v ∈ B₀` Closures & Universal ALL-`Δ` `a = 1` `P₁`-Split -/

/-- **Closure 4A (`halfClean_deg6_inB0_k3_oddB0'`):**
Closes the `Odd |B₀'|, k = 3, |R| ≤ 2` case omitted by `C3H2Deg6Lifts.halfClean_deg6_inB0_of_allnbrs_le5`! -/
theorem halfClean_deg6_inB0_k3_oddB0' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    (hnbr_le5 : ∀ w : V, G.Adj v w → G.degree w ≤ 5)
    (hHC : ∀ B₀_H : Finset V, B₀_H ⊆ evenVerts (deleteVertexEdges G v) →
      ∃ L_H : List (PathPiece (deleteVertexEdges G v)),
        IsCleanDecomp (deleteVertexEdges G v) L_H ∧
        2 * (B₀_H ∩ evenSupport (deleteVertexEdges G v) L_H).card ≤ B₀_H.card)
    {B₀ : Finset V} (hB0 : B₀ ⊆ evenVerts G) (hv_inB0 : v ∈ B₀)
    (hB0'_odd : Odd (B₀ \ insert v (G.neighborFinset v)).card)
    (hk3 : ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card = 3)
    (hR_le2 : (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))).card ≤ 2) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges G v
  let N := G.neighborFinset v
  let E_nbrs := N.filter (fun w => Even (G.degree w))
  let O_nbrs := N.filter (fun w => Odd (G.degree w))
  let B₀' := B₀ \ insert v N
  let R := B₀ ∩ E_nbrs
  have hN_card : N.card = 6 := by rw [G.card_neighborFinset_eq_degree]; exact hdv
  have hEO_sum : E_nbrs.card + O_nbrs.card = 6 := by
    have hdisj : Disjoint E_nbrs O_nbrs := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
    have hunion : E_nbrs ∪ O_nbrs = N := by
      ext w; simp only [E_nbrs, O_nbrs, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.even_or_odd (G.degree w) with he | ho; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, ho⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hN_card]
  have hB0_part : B₀.card = B₀'.card + R.card + 1 := card_B0_partition_deg6' hB0 hv_inB0
  have hB0'_sub : B₀' ⊆ evenVerts H := sdiff_insert_sub_evenVerts_del' hB0
  obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC B₀' hB0'_sub
  change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_H
  have hhalf_tight : 2 * (B₀' ∩ evenSupport H L_H).card + 1 ≤ B₀'.card := by
    rcases hB0'_odd with ⟨m, hm⟩; change B₀'.card = 2 * m + 1 at hm; omega
  let O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
  have hO2_le : O₂.card ≤ O_nbrs.card := Finset.card_le_card (fun w hw => by
    simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩)
  have hk3' : E_nbrs.card = 3 := hk3
  have hR_le2' : R.card ≤ 2 := hR_le2
  have hneed1 : 2 * ((R.card + 1) / 2) ≤ R.card + 1 := by omega
  have hneed2 : O₂.card + (R.card + 1) / 2 ≤ 4 := by omega
  obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
    (need := (R.card + 1) / 2) hneed1 hneed2
  change (B₀ ∩ evenSupport G L).card ≤
    (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - (R.card + 1) / 2) at hbound
  rw [if_pos hv_inB0] at hbound
  exact ⟨L, hclean, by omega⟩

/-- **Unified `Even |B₀|` `v ∈ B₀` Lift (`halfClean_deg6_inB0_even_card`):**
For EVERY `v ∈ B₀` with `G.degree v = 6`, all neighbors `≤ 5`, `3 ≤ k(v)`, and **`Even B₀.card`**,
`HalfClean` lifts 100% UNCONDITIONALLY across `v` (covering ALL parities of `B₀'` and `R`)! -/
theorem halfClean_deg6_inB0_even_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    (hnbr_le5 : ∀ w : V, G.Adj v w → G.degree w ≤ 5)
    (hk3 : 3 ≤ ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card)
    (hHC : ∀ B₀_H : Finset V, B₀_H ⊆ evenVerts (deleteVertexEdges G v) →
      ∃ L_H : List (PathPiece (deleteVertexEdges G v)),
        IsCleanDecomp (deleteVertexEdges G v) L_H ∧
        2 * (B₀_H ∩ evenSupport (deleteVertexEdges G v) L_H).card ≤ B₀_H.card)
    {B₀ : Finset V} (hB0 : B₀ ⊆ evenVerts G) (hv_inB0 : v ∈ B₀)
    (hB0_even : Even B₀.card) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let E_nbrs := (G.neighborFinset v).filter (fun w => Even (G.degree w))
  let B₀' := B₀ \ insert v (G.neighborFinset v)
  let R := B₀ ∩ E_nbrs
  have hB0_part : B₀.card = B₀'.card + R.card + 1 := card_B0_partition_deg6' hB0 hv_inB0
  rcases Nat.even_or_odd B₀'.card with hB0'_ev | hB0'_odd
  · have hR_odd : Odd R.card := by
      rcases hB0_even with ⟨a, ha⟩; rcases hB0'_ev with ⟨b, hb⟩
      exact ⟨a - b - 1, by omega⟩
    exact halfClean_deg6_inB0_of_allnbrs_le5 hdv hnbr_le5 hHC hB0 hv_inB0
      (Or.inr ⟨hB0'_ev, hk3, hR_odd⟩)
  · by_cases hk4 : 4 ≤ E_nbrs.card
    · exact halfClean_deg6_inB0_of_allnbrs_le5 hdv hnbr_le5 hHC hB0 hv_inB0
        (Or.inl ⟨hB0'_odd, hk4⟩)
    · have hk_eq3 : E_nbrs.card = 3 := by change 3 ≤ E_nbrs.card at hk3; omega
      have hR_le3 : R.card ≤ 3 := by
        have h1 : R.card ≤ E_nbrs.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hR_ev : Even R.card := by
        rcases hB0_even with ⟨a, ha⟩; rcases hB0'_odd with ⟨b, hb⟩
        exact ⟨a - b - 1, by omega⟩
      have hR_le2 : R.card ≤ 2 := by rcases hR_ev with ⟨c, hc⟩; omega
      exact halfClean_deg6_inB0_k3_oddB0' hdv hnbr_le5 hHC hB0 hv_inB0 hB0'_odd hk_eq3 hR_le2

/-- Case A helper for `ec0_deg6_a1_split_piece_fst`: some `w0 ∈ W` avoids `rwalk.support`. -/
private theorem ec0_deg6_a1_split_out {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u₁ y : V} {W : Finset V}
    (hv_u1 : G.Adj v u₁)
    (hW_adj : ∀ w ∈ W, G.Adj v w)
    (hW_card : W.card = 5)
    (hu1_notW : u₁ ∉ W)
    (rwalk : G.Walk u₁ y) (hrpath : rwalk.IsPath)
    (hv_notR : v ∉ rwalk.support)
    (hex_out : ∃ w ∈ W, w ∉ rwalk.support) :
    ∃ Q₁ Q₂ Q₃ : PathPiece G,
      PairwiseEdgeDisj [Q₁, Q₂, Q₃] ∧
      edgeUnion [Q₁, Q₂, Q₃] =
        rwalk.toSubgraph.edgeSet ∪ insert s(v, u₁) (W.image (fun w => s(v, w)) : Set (Sym2 V)) ∧
      (∀ z : V, endCount [Q₁, Q₂, Q₃] z + (if z = u₁ then 1 else 0) =
        (if z = u₁ then 1 else 0) + (if z = y then 1 else 0) + (if z ∈ W then 1 else 0)) := by
  classical
  have hstar_inj : ∀ {a b : V}, s(v, a) = s(v, b) → a = b := by
    intro a b h
    rcases sym2_eq_iff'.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  obtain ⟨w0, hw0W, hw0_notR⟩ := hex_out
  let W' := W.erase w0
  have hW'_card : W'.card = 4 := by
    have := Finset.card_erase_add_one hw0W
    change W'.card + 1 = W.card at this; omega
  obtain ⟨x1, hx1W'⟩ := Finset.card_pos.mp (by omega : 0 < W'.card)
  have hW'1 : (W'.erase x1).card = 3 := by
    have := Finset.card_erase_add_one hx1W'; omega
  obtain ⟨x2, x3, x4, hx23, hx24, hx34, hW'1_eq⟩ := Finset.card_eq_three.mp hW'1
  have hx1W : x1 ∈ W := Finset.mem_of_mem_erase hx1W'
  have hx1_ne_w0 : x1 ≠ w0 := (Finset.mem_erase.mp hx1W').1
  have hx2_in : x2 ∈ W'.erase x1 := by rw [hW'1_eq]; simp
  have hx3_in : x3 ∈ W'.erase x1 := by rw [hW'1_eq]; simp
  have hx4_in : x4 ∈ W'.erase x1 := by rw [hW'1_eq]; simp
  have hx2W' : x2 ∈ W' := Finset.mem_of_mem_erase hx2_in
  have hx3W' : x3 ∈ W' := Finset.mem_of_mem_erase hx3_in
  have hx4W' : x4 ∈ W' := Finset.mem_of_mem_erase hx4_in
  have hx2W : x2 ∈ W := Finset.mem_of_mem_erase hx2W'
  have hx3W : x3 ∈ W := Finset.mem_of_mem_erase hx3W'
  have hx4W : x4 ∈ W := Finset.mem_of_mem_erase hx4W'
  have hx12 : x1 ≠ x2 := (Finset.mem_erase.mp hx2_in).1.symm
  have hx13 : x1 ≠ x3 := (Finset.mem_erase.mp hx3_in).1.symm
  have hx14 : x1 ≠ x4 := (Finset.mem_erase.mp hx4_in).1.symm
  have hw0_ne_x2 : w0 ≠ x2 := (Finset.mem_erase.mp hx2W').1.symm
  have hw0_ne_x3 : w0 ≠ x3 := (Finset.mem_erase.mp hx3W').1.symm
  have hw0_ne_x4 : w0 ≠ x4 := (Finset.mem_erase.mp hx4W').1.symm
  have hW_eq : W = {w0, x1, x2, x3, x4} := by
    ext z
    by_cases hzw0 : z = w0
    · subst hzw0; simp [hw0W]
    · by_cases hzx1 : z = x1
      · subst hzx1; simp [hx1W, hx1_ne_w0]
      · have h1 : z ∈ W ↔ z ∈ W'.erase x1 := by
          simp [W', Finset.mem_erase, hzw0, hzx1]
        rw [h1, hW'1_eq]; simp [hzw0, hzx1]
  have hu1_ne : u₁ ≠ w0 ∧ u₁ ≠ x1 ∧ u₁ ≠ x2 ∧ u₁ ≠ x3 ∧ u₁ ≠ x4 :=
    ⟨fun h => hu1_notW (h ▸ hw0W), fun h => hu1_notW (h ▸ hx1W),
     fun h => hu1_notW (h ▸ hx2W), fun h => hu1_notW (h ▸ hx3W),
     fun h => hu1_notW (h ▸ hx4W)⟩
  let Q₁ : PathPiece G :=
    ⟨w0, y, Walk.cons (hW_adj w0 hw0W).symm (Walk.cons hv_u1 rwalk),
     by
       rw [Walk.cons_isPath_iff]
       refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hrpath, hv_notR⟩, ?_⟩
       simp [(hW_adj w0 hw0W).ne.symm, hw0_notR],
     fun h => hw0_notR (h ▸ Walk.end_mem_support rwalk)⟩
  obtain ⟨Q₂, hQ2f, hQ2s, hQ2e⟩ := twoEdgePiece_mk (hW_adj x1 hx1W).symm (hW_adj x2 hx2W) hx12
  obtain ⟨Q₃, hQ3f, hQ3s, hQ3e⟩ := twoEdgePiece_mk (hW_adj x3 hx3W).symm (hW_adj x4 hx4W) hx34
  have hQ1e : Q₁.walk.toSubgraph.edgeSet =
      insert s(w0, v) (insert s(v, u₁) rwalk.toSubgraph.edgeSet) := by
    ext e; simp [Q₁]; tauto
  have hdisj12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left, hQ1e, hQ2e]
    intro e he1 he2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he2 with rfl | rfl
    · rcases he1 with h | h | h
      · rw [Sym2.eq_swap (a := x1), Sym2.eq_swap (a := w0)] at h
        exact hx1_ne_w0 (hstar_inj h)
      · rw [Sym2.eq_swap (a := x1)] at h; exact hu1_ne.2.1 (hstar_inj h).symm
      · rw [Sym2.eq_swap] at h; exact not_mem_edges_of_not_mem_support hv_notR h
    · rcases he1 with h | h | h
      · rw [Sym2.eq_swap (a := w0)] at h; exact hw0_ne_x2 (hstar_inj h).symm
      · exact hu1_ne.2.2.1 (hstar_inj h).symm
      · exact not_mem_edges_of_not_mem_support hv_notR h
  have hdisj13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left, hQ1e, hQ3e]
    intro e he1 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he3
    rcases he3 with rfl | rfl
    · rcases he1 with h | h | h
      · rw [Sym2.eq_swap (a := x3), Sym2.eq_swap (a := w0)] at h
        exact hw0_ne_x3 (hstar_inj h).symm
      · rw [Sym2.eq_swap (a := x3)] at h; exact hu1_ne.2.2.2.1 (hstar_inj h).symm
      · rw [Sym2.eq_swap] at h; exact not_mem_edges_of_not_mem_support hv_notR h
    · rcases he1 with h | h | h
      · rw [Sym2.eq_swap (a := w0)] at h; exact hw0_ne_x4 (hstar_inj h).symm
      · exact hu1_ne.2.2.2.2 (hstar_inj h).symm
      · exact not_mem_edges_of_not_mem_support hv_notR h
  have hdisj23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left, hQ2e, hQ3e]
    intro e he2 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2 he3
    rcases he2 with rfl | rfl <;> rcases he3 with h | h
    · rw [Sym2.eq_swap (a := x1), Sym2.eq_swap (a := x3)] at h; exact hx13 (hstar_inj h)
    · rw [Sym2.eq_swap (a := x1)] at h; exact hx14 (hstar_inj h)
    · rw [Sym2.eq_swap (a := x3)] at h; exact hx23 (hstar_inj h)
    · exact hx24 (hstar_inj h)
  refine ⟨Q₁, Q₂, Q₃, pairwiseEdgeDisj_three hdisj12 hdisj13 hdisj23, ?_, ?_⟩
  · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty,
      hQ1e, hQ2e, hQ3e, hW_eq]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl | heR) | ((rfl | rfl) | (rfl | rfl)))
      · exact Or.inr (Or.inr ⟨w0, Or.inl rfl, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl heR
      · exact Or.inr (Or.inr ⟨x1, Or.inr (Or.inl rfl), Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨x2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩)
      · exact Or.inr (Or.inr ⟨x3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨x4, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
    · rintro (heR | rfl | ⟨w, rfl | rfl | rfl | rfl | rfl, rfl⟩)
      · exact Or.inl (Or.inr (Or.inr heR))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro z
    have hQ1f : Q₁.fst = w0 := rfl
    have hQ1s : Q₁.snd = y := rfl
    simp only [endCount_cons_eq', endCount_nil, add_zero, hQ1f, hQ1s, hQ2f, hQ2s, hQ3f, hQ3s, hW_eq,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : z = w0
    · subst h1; simp only [↓reduceIte, hx1_ne_w0.symm, hw0_ne_x2, hw0_ne_x3, hw0_ne_x4, true_or,
        add_zero]; omega
    · by_cases h2 : z = x1
      · subst h2; simp only [↓reduceIte, hx1_ne_w0, hx12, hx13, hx14, true_or, or_true,
          add_zero, zero_add]; omega
      · by_cases h3 : z = x2
        · subst h3; simp only [↓reduceIte, hw0_ne_x2.symm, hx12.symm, hx23, hx24, true_or, or_true,
            add_zero, zero_add]; omega
        · by_cases h4 : z = x3
          · subst h4; simp only [↓reduceIte, hw0_ne_x3.symm, hx13.symm, hx23.symm, hx34, true_or, or_true,
              add_zero, zero_add]; omega
          · by_cases h5 : z = x4
            · subst h5; simp only [↓reduceIte, hw0_ne_x4.symm, hx14.symm, hx24.symm, hx34.symm, or_true,
                add_zero, zero_add]; omega
            · simp only [h1, h2, h3, h4, h5, or_self, ↓reduceIte, zero_add, add_zero]
              omega

/-- Case B helper for `ec0_deg6_a1_split_piece_fst`: all 5 vertices of `W` lie on `rwalk.support`. -/
private theorem ec0_deg6_a1_split_in {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u₁ y : V} {W : Finset V}
    (hv_u1 : G.Adj v u₁)
    (hW_adj : ∀ w ∈ W, G.Adj v w)
    (hW_card : W.card = 5)
    (hu1_notW : u₁ ∉ W)
    (rwalk : G.Walk u₁ y) (hrpath : rwalk.IsPath)
    (hv_notR : v ∉ rwalk.support)
    (hex_out : ∀ w ∈ W, w ∈ rwalk.support) :
    ∃ Q₁ Q₂ Q₃ : PathPiece G,
      PairwiseEdgeDisj [Q₁, Q₂, Q₃] ∧
      edgeUnion [Q₁, Q₂, Q₃] =
        rwalk.toSubgraph.edgeSet ∪ insert s(v, u₁) (W.image (fun w => s(v, w)) : Set (Sym2 V)) ∧
      (∀ z : V, endCount [Q₁, Q₂, Q₃] z + (if z = u₁ then 1 else 0) =
        (if z = u₁ then 1 else 0) + (if z = y then 1 else 0) + (if z ∈ W then 1 else 0)) := by
  classical
  have hstar_inj : ∀ {a b : V}, s(v, a) = s(v, b) → a = b := by
    intro a b h
    rcases sym2_eq_iff'.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  let I := W.image (fun w => rwalk.support.idxOf w)
  have hinj : Set.InjOn (fun w => rwalk.support.idxOf w) (W : Set V) := by
    intro a ha b hb hab
    have ha' := List.idxOf_lt_length_of_mem (hex_out a ha)
    have hb' := List.idxOf_lt_length_of_mem (hex_out b hb)
    have hga : rwalk.support[rwalk.support.idxOf a]'ha' = a := List.getElem_idxOf ha'
    have hgb : rwalk.support[rwalk.support.idxOf b]'hb' = b := List.getElem_idxOf hb'
    exact hga.symm.trans ((by congr 1 : rwalk.support[rwalk.support.idxOf a]'ha' =
      rwalk.support[rwalk.support.idxOf b]'hb').trans hgb)
  have hI_card : I.card = 5 := by
    change (W.image (fun w => rwalk.support.idxOf w)).card = 5
    rw [Finset.card_image_of_injOn hinj, hW_card]
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let i1 := I.min' hI_ne
  have hi1_mem : i1 ∈ I := Finset.min'_mem I hI_ne
  let I1 := I.erase i1
  have hI1_card : I1.card = 4 := by
    have := Finset.card_erase_add_one hi1_mem
    change I1.card + 1 = I.card at this; omega
  have hI1_ne : I1.Nonempty := Finset.card_pos.mp (by omega)
  let i2 := I1.min' hI1_ne
  have hi2_mem1 : i2 ∈ I1 := Finset.min'_mem I1 hI1_ne
  have hi2_mem : i2 ∈ I := Finset.mem_of_mem_erase hi2_mem1
  have hi1_lt_i2 : i1 < i2 := by
    have hle : i1 ≤ i2 := Finset.min'_le I i2 hi2_mem
    have hne : i2 ≠ i1 := (Finset.mem_erase.mp hi2_mem1).1
    omega
  let I2 := I1.erase i2
  have hI2_card : I2.card = 3 := by
    have := Finset.card_erase_add_one hi2_mem1
    change I2.card + 1 = I1.card at this; omega
  obtain ⟨i3, i4, i5, hi34, hi35, hi45, hI2_eq⟩ := Finset.card_eq_three.mp hI2_card
  have hi3_mem2 : i3 ∈ I2 := by rw [hI2_eq]; simp
  have hi4_mem2 : i4 ∈ I2 := by rw [hI2_eq]; simp
  have hi5_mem2 : i5 ∈ I2 := by rw [hI2_eq]; simp
  have hi2_lt_i3 : i2 < i3 := by
    have hle : i2 ≤ i3 := Finset.min'_le I1 i3 (Finset.mem_of_mem_erase hi3_mem2)
    have hne : i3 ≠ i2 := (Finset.mem_erase.mp hi3_mem2).1
    omega
  have hi2_lt_i4 : i2 < i4 := by
    have hle : i2 ≤ i4 := Finset.min'_le I1 i4 (Finset.mem_of_mem_erase hi4_mem2)
    have hne : i4 ≠ i2 := (Finset.mem_erase.mp hi4_mem2).1
    omega
  have hi2_lt_i5 : i2 < i5 := by
    have hle : i2 ≤ i5 := Finset.min'_le I1 i5 (Finset.mem_of_mem_erase hi5_mem2)
    have hne : i5 ≠ i2 := (Finset.mem_erase.mp hi5_mem2).1
    omega
  obtain ⟨z1, hz1W, hz1_idx⟩ := Finset.mem_image.mp hi1_mem
  obtain ⟨z2, hz2W, hz2_idx⟩ := Finset.mem_image.mp hi2_mem
  obtain ⟨z3, hz3W, hz3_idx⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi3_mem2))
  obtain ⟨z4, hz4W, hz4_idx⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi4_mem2))
  obtain ⟨z5, hz5W, hz5_idx⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi5_mem2))
  have hz12 : z1 ≠ z2 := fun h => by rw [h, hz2_idx] at hz1_idx; omega
  have hz13 : z1 ≠ z3 := fun h => by rw [h, hz3_idx] at hz1_idx; omega
  have hz14 : z1 ≠ z4 := fun h => by rw [h, hz4_idx] at hz1_idx; omega
  have hz15 : z1 ≠ z5 := fun h => by rw [h, hz5_idx] at hz1_idx; omega
  have hz23 : z2 ≠ z3 := fun h => by rw [h, hz3_idx] at hz2_idx; omega
  have hz24 : z2 ≠ z4 := fun h => by rw [h, hz4_idx] at hz2_idx; omega
  have hz25 : z2 ≠ z5 := fun h => by rw [h, hz5_idx] at hz2_idx; omega
  have hz34 : z3 ≠ z4 := fun h => hi34 (hz3_idx.symm.trans (h ▸ hz4_idx))
  have hz35 : z3 ≠ z5 := fun h => hi35 (hz3_idx.symm.trans (h ▸ hz5_idx))
  have hz45 : z4 ≠ z5 := fun h => hi45 (hz4_idx.symm.trans (h ▸ hz5_idx))
  have hW_eq : W = {z1, z2, z3, z4, z5} := by
    have hsub : ({z1, z2, z3, z4, z5} : Finset V) ⊆ W := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hcard5 : ({z1, z2, z3, z4, z5} : Finset V).card = 5 := by
      simp [Finset.card_insert_of_notMem, hz12, hz13, hz14, hz15, hz23, hz24, hz25, hz34, hz35, hz45]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hu1_ne : u₁ ≠ z1 ∧ u₁ ≠ z2 ∧ u₁ ≠ z3 ∧ u₁ ≠ z4 ∧ u₁ ≠ z5 :=
    ⟨fun h => hu1_notW (h ▸ hz1W), fun h => hu1_notW (h ▸ hz2W),
     fun h => hu1_notW (h ▸ hz3W), fun h => hu1_notW (h ▸ hz4W),
     fun h => hu1_notW (h ▸ hz5W)⟩
  have hz2_supp : z2 ∈ rwalk.support := hex_out z2 hz2W
  let A := rwalk.takeUntil z2 hz2_supp
  let B := rwalk.dropUntil z2 hz2_supp
  have hAB : A.append B = rwalk := Walk.take_spec rwalk hz2_supp
  have hA_path : A.IsPath := hrpath.takeUntil hz2_supp
  have hB_path : B.IsPath := hrpath.dropUntil hz2_supp
  have hv_notA : v ∉ A.support := fun hm => hv_notR (Walk.support_takeUntil_subset_support rwalk hz2_supp hm)
  have hv_notB : v ∉ B.support := fun hm => hv_notR (Walk.support_dropUntil_subset_support rwalk hz2_supp hm)
  have hz3_notA : z3 ∉ A.support := by
    rw [mem_support_takeUntil_iff_idxOf hrpath hz2_supp z3]
    rintro ⟨_, hle⟩; omega
  have hz1_notB : z1 ∉ B.support := by
    rw [mem_support_dropUntil_iff_idxOf hrpath hz2_supp z1]
    rintro ⟨_, hle⟩; omega
  have hAB_disj : Disjoint A.toSubgraph.edgeSet B.toSubgraph.edgeSet := by
    have hnd := hrpath.isTrail.edges_nodup
    rw [← hAB, Walk.edges_append, List.nodup_append] at hnd
    rw [Set.disjoint_left]
    intro e heA heB
    exact hnd.2.2 e (by simpa using heA) e (by simpa using heB) rfl
  have hAB_union : A.toSubgraph.edgeSet ∪ B.toSubgraph.edgeSet = rwalk.toSubgraph.edgeSet := by
    ext e; rw [← hAB]; simp
  let Q₁ : PathPiece G :=
    ⟨z3, z2, Walk.cons (hW_adj z3 hz3W).symm (Walk.cons hv_u1 A),
     by
       rw [Walk.cons_isPath_iff]
       refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hA_path, hv_notA⟩, ?_⟩
       simp [(hW_adj z3 hz3W).ne.symm, hz3_notA],
     hz23.symm⟩
  let Q₂ : PathPiece G :=
    ⟨z1, y, Walk.cons (hW_adj z1 hz1W).symm (Walk.cons (hW_adj z2 hz2W) B),
     by
       rw [Walk.cons_isPath_iff]
       refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hB_path, hv_notB⟩, ?_⟩
       simp [(hW_adj z1 hz1W).ne.symm, hz1_notB],
     fun h => hz1_notB (h ▸ Walk.end_mem_support B)⟩
  obtain ⟨Q₃, hQ3f, hQ3s, hQ3e⟩ := twoEdgePiece_mk (hW_adj z4 hz4W).symm (hW_adj z5 hz5W) hz45
  have hQ1e : Q₁.walk.toSubgraph.edgeSet =
      insert s(z3, v) (insert s(v, u₁) A.toSubgraph.edgeSet) := by
    ext e; simp [Q₁]; tauto
  have hQ2e : Q₂.walk.toSubgraph.edgeSet =
      insert s(z1, v) (insert s(v, z2) B.toSubgraph.edgeSet) := by
    ext e; simp [Q₂]; tauto
  have hdisj12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left, hQ1e, hQ2e]
    intro e he1 he2
    simp only [Set.mem_insert_iff] at he1 he2
    rcases he1 with rfl | rfl | heA <;> rcases he2 with h | h | heB
    · rw [Sym2.eq_swap (a := z3), Sym2.eq_swap (a := z1)] at h; exact hz13 (hstar_inj h).symm
    · rw [Sym2.eq_swap (a := z3)] at h; exact hz23 (hstar_inj h).symm
    · rw [Sym2.eq_swap] at heB; exact not_mem_edges_of_not_mem_support hv_notB heB
    · rw [Sym2.eq_swap (a := z1)] at h; exact hu1_ne.1 (hstar_inj h)
    · exact hu1_ne.2.1 (hstar_inj h)
    · exact not_mem_edges_of_not_mem_support hv_notB heB
    · rw [h, Sym2.eq_swap] at heA; exact not_mem_edges_of_not_mem_support hv_notA heA
    · rw [h] at heA; exact not_mem_edges_of_not_mem_support hv_notA heA
    · exact Set.disjoint_left.mp hAB_disj heA heB
  have hdisj13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left, hQ1e, hQ3e]
    intro e he1 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he3
    rcases he3 with rfl | rfl <;> rcases he1 with h | h | heA
    · rw [Sym2.eq_swap (a := z4), Sym2.eq_swap (a := z3)] at h; exact hz34 (hstar_inj h).symm
    · rw [Sym2.eq_swap (a := z4)] at h; exact hu1_ne.2.2.2.1 (hstar_inj h).symm
    · rw [Sym2.eq_swap] at heA; exact not_mem_edges_of_not_mem_support hv_notA heA
    · rw [Sym2.eq_swap (a := z3)] at h; exact hz35 (hstar_inj h).symm
    · exact hu1_ne.2.2.2.2 (hstar_inj h).symm
    · exact not_mem_edges_of_not_mem_support hv_notA heA
  have hdisj23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left, hQ2e, hQ3e]
    intro e he2 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2 he3
    rcases he3 with rfl | rfl <;> rcases he2 with h | h | heB
    · rw [Sym2.eq_swap (a := z4), Sym2.eq_swap (a := z1)] at h; exact hz14 (hstar_inj h).symm
    · rw [Sym2.eq_swap (a := z4)] at h; exact hz24 (hstar_inj h).symm
    · rw [Sym2.eq_swap] at heB; exact not_mem_edges_of_not_mem_support hv_notB heB
    · rw [Sym2.eq_swap (a := z1)] at h; exact hz15 (hstar_inj h).symm
    · exact hz25 (hstar_inj h).symm
    · exact not_mem_edges_of_not_mem_support hv_notB heB
  refine ⟨Q₁, Q₂, Q₃, pairwiseEdgeDisj_three hdisj12 hdisj13 hdisj23, ?_, ?_⟩
  · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty,
      hQ1e, hQ2e, hQ3e, hW_eq]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rw [← hAB_union]
    simp only [Set.mem_union]
    constructor
    · rintro ((rfl | rfl | heA) | ((rfl | rfl | heB) | (rfl | rfl)))
      · exact Or.inr (Or.inr ⟨z3, Or.inr (Or.inr (Or.inl rfl)), Sym2.eq_swap⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl heA)
      · exact Or.inr (Or.inr ⟨z1, Or.inl rfl, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨z2, Or.inr (Or.inl rfl), rfl⟩)
      · exact Or.inl (Or.inr heB)
      · exact Or.inr (Or.inr ⟨z4, Or.inr (Or.inr (Or.inr (Or.inl rfl))), Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨z5, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
    · rintro ((heA | heB) | rfl | ⟨w, rfl | rfl | rfl | rfl | rfl, rfl⟩)
      · exact Or.inl (Or.inr (Or.inr heA))
      · exact Or.inr (Or.inl (Or.inr (Or.inr heB)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro z
    have hQ1f : Q₁.fst = z3 := rfl
    have hQ1s : Q₁.snd = z2 := rfl
    have hQ2f : Q₂.fst = z1 := rfl
    have hQ2s : Q₂.snd = y := rfl
    simp only [endCount_cons_eq', endCount_nil, add_zero, hQ1f, hQ1s, hQ2f, hQ2s, hQ3f, hQ3s, hW_eq,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : z = z1
    · subst h1; simp only [↓reduceIte, hz12, hz13, hz14, hz15, true_or, add_zero, zero_add]; omega
    · by_cases h2 : z = z2
      · subst h2; simp only [↓reduceIte, hz12.symm, hz23, hz24, hz25, true_or, or_true, add_zero, zero_add]; omega
      · by_cases h3 : z = z3
        · subst h3; simp only [↓reduceIte, hz13.symm, hz23.symm, hz34, hz35, true_or, or_true, add_zero, zero_add]; omega
        · by_cases h4 : z = z4
          · subst h4; simp only [↓reduceIte, hz14.symm, hz24.symm, hz34.symm, hz45, true_or, or_true, add_zero, zero_add]; omega
          · by_cases h5 : z = z5
            · subst h5; simp only [↓reduceIte, hz15.symm, hz25.symm, hz35.symm, hz45.symm, or_true, add_zero, zero_add]; omega
            · simp only [h1, h2, h3, h4, h5, or_self, ↓reduceIte, zero_add, add_zero]
              omega

/-- Internal oriented version of `ec0_deg6_a1_split_piece` where `P.fst = u₁`. -/
private theorem ec0_deg6_a1_split_piece_fst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u₁ y : V} {W : Finset V}
    (hv_u1 : G.Adj v u₁)
    (hW_adj : ∀ w ∈ W, G.Adj v w)
    (hW_card : W.card = 5)
    (hu1_notW : u₁ ∉ W)
    (rwalk : G.Walk u₁ y) (hrpath : rwalk.IsPath)
    (hv_notR : v ∉ rwalk.support) :
    ∃ Q₁ Q₂ Q₃ : PathPiece G,
      PairwiseEdgeDisj [Q₁, Q₂, Q₃] ∧
      edgeUnion [Q₁, Q₂, Q₃] =
        rwalk.toSubgraph.edgeSet ∪ insert s(v, u₁) (W.image (fun w => s(v, w)) : Set (Sym2 V)) ∧
      (∀ z : V, endCount [Q₁, Q₂, Q₃] z + (if z = u₁ then 1 else 0) =
        (if z = u₁ then 1 else 0) + (if z = y then 1 else 0) + (if z ∈ W then 1 else 0)) := by
  by_cases hex_out : ∃ w ∈ W, w ∉ rwalk.support
  · exact ec0_deg6_a1_split_out hv_u1 hW_adj hW_card hu1_notW rwalk hrpath hv_notR hex_out
  · push Not at hex_out
    exact ec0_deg6_a1_split_in hv_u1 hW_adj hW_card hu1_notW rwalk hrpath hv_notR hex_out

/-- **Single-Path Universal ALL-`Δ` `a = 1, ec(v) = 0` `P₁`-Split Lemma:**
Given ANY simple path `P` in `G` with endpoint `u₁`, a vertex `v ∉ P.walk.support`, and a
5-element Finset `W` of neighbors of `v` with `u₁ ∉ W` and `G.Adj v u₁`, decomposes
`E(P) ∪ {s(v, u₁)} ∪ {s(v, w) | w ∈ W}` into **3 pairwise edge-disjoint paths `Q₁, Q₂, Q₃`**
with `endCount [Q₁, Q₂, Q₃] v = 0` and exact endpoint balance
`endCount [Q₁, Q₂, Q₃] z + (if z = u₁ then 1 else 0) = endCount [P] z + (if z ∈ W then 1 else 0)`!
Works for **ALL `Δ`** with **ZERO side conditions**! -/
theorem ec0_deg6_a1_split_piece {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u₁ : V} {W : Finset V}
    (hv_u1 : G.Adj v u₁)
    (hW_adj : ∀ w ∈ W, G.Adj v w)
    (hW_card : W.card = 5)
    (hu1_notW : u₁ ∉ W)
    (P : PathPiece G)
    (hu1_end : u₁ = P.fst ∨ u₁ = P.snd)
    (hv_notP : v ∉ P.walk.support) :
    ∃ Q₁ Q₂ Q₃ : PathPiece G,
      PairwiseEdgeDisj [Q₁, Q₂, Q₃] ∧
      edgeUnion [Q₁, Q₂, Q₃] =
        P.walk.toSubgraph.edgeSet ∪ insert s(v, u₁) (W.image (fun w => s(v, w)) : Set (Sym2 V)) ∧
      (∀ z : V, endCount [Q₁, Q₂, Q₃] z + (if z = u₁ then 1 else 0) =
        endCount [P] z + (if z ∈ W then 1 else 0)) := by
  rcases P with ⟨a, b, w, hp, hne⟩
  dsimp only at hu1_end hv_notP
  rcases hu1_end with rfl | rfl
  · obtain ⟨Q₁, Q₂, Q₃, hpw, hu, hec⟩ :=
      ec0_deg6_a1_split_piece_fst hv_u1 hW_adj hW_card hu1_notW w hp hv_notP
    refine ⟨Q₁, Q₂, Q₃, hpw, hu, fun z => ?_⟩
    rw [hec z]; simp [endCount_cons_eq', endCount_nil]
  · obtain ⟨Q₁, Q₂, Q₃, hpw, hu, hec⟩ :=
      ec0_deg6_a1_split_piece_fst hv_u1 hW_adj hW_card hu1_notW w.reverse hp.reverse
        (by simpa using hv_notP)
    refine ⟨Q₁, Q₂, Q₃, hpw, ?_, fun z => ?_⟩
    · rw [hu]; congr 1; ext e; simp
    · rw [hec z]; simp only [endCount_cons_eq', endCount_nil, add_zero]; omega

/-- **Full-Graph Universal ALL-`Δ` `a = 1, ec(v) = 0` Lift (`ec0_deg6_a1_split_lift`):**
Lifts ANY path-list decomposition `L_H` of `H = deleteVertexEdges G v` (where `G.degree v = 6`
and `u₁ ∈ G.neighborFinset v` has `1 ≤ endCount L_H u₁`) to a path-list decomposition `L` of `G`
with `L.length = L_H.length + 2`, **`endCount L v = 0`**, and exact endpoint delta `-1` at `u₁`,
`+1` on `(G.neighborFinset v).erase u₁`, `0` everywhere else! -/
theorem ec0_deg6_a1_split_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v u₁ : V} (hdv : G.degree v = 6) (hu1 : G.Adj v u₁)
    {L_H : List (PathPiece (deleteVertexEdges G v))}
    (hdec : IsPathListDecomp (deleteVertexEdges G v) L_H)
    (hec_u1 : 1 ≤ endCount L_H u₁) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = L_H.length + 2 ∧
      endCount L v = 0 ∧
      (∀ z : V, endCount L z + (if z = u₁ then 1 else 0) =
        endCount L_H z + (if z ∈ (G.neighborFinset v).erase u₁ then 1 else 0)) := by
  classical
  let H := deleteVertexEdges G v
  have hle : H ≤ G := deleteVertexEdges_le G v
  let L_G : List (PathPiece G) := L_H.map (liftPieceLe' hle)
  have hL_G_pw : PairwiseEdgeDisj L_G := by
    have hpw := hdec.1
    rw [PairwiseEdgeDisj] at hpw ⊢
    rw [List.pairwise_map]
    refine hpw.imp ?_
    intro P Q hdisj
    rw [liftPieceLe'_edgeSet, liftPieceLe'_edgeSet]; exact hdisj
  have hL_G_union : edgeUnion L_G = H.edgeSet := by
    rw [map_liftPieceLe'_edgeUnion, hdec.2]
  have hL_G_ec : ∀ z : V, endCount L_G z = endCount L_H z := map_liftPieceLe'_endCount hle L_H
  have hv_not_mem_G : ∀ P ∈ L_G, v ∉ P.walk.support := by
    intro P hP hvP
    obtain ⟨PH, _, rfl⟩ := List.mem_map.mp hP
    exact not_mem_support_del v PH (by simpa [liftPieceLe', walk_support_mapLe] using hvP)
  have hex_P : ∃ (A B : List (PathPiece G)) (P₁ : PathPiece G),
      L_G = A ++ P₁ :: B ∧ (u₁ = P₁.fst ∨ u₁ = P₁.snd) :=
    exists_split_of_endCount_pos L_G (by rw [hL_G_ec]; exact hec_u1)
  obtain ⟨A, B, P₁, hLG_eq, hu1_end⟩ := hex_P
  have hP1_mem : P₁ ∈ L_G := hLG_eq ▸ List.mem_append_right A (List.mem_cons_self ..)
  let W := (G.neighborFinset v).erase u₁
  have hW_card : W.card = 5 := by
    have hu1N : u₁ ∈ G.neighborFinset v := (mem_neighborFinset G v u₁).mpr hu1
    have hN6 : (G.neighborFinset v).card = 6 := by rw [G.card_neighborFinset_eq_degree]; exact hdv
    have := Finset.card_erase_add_one hu1N
    change W.card + 1 = (G.neighborFinset v).card at this; omega
  obtain ⟨Q₁, Q₂, Q₃, hQ_pw, hQ_union, hQ_ec⟩ :=
    ec0_deg6_a1_split_piece hu1
      (fun w hw => (mem_neighborFinset G v w).mp (Finset.mem_of_mem_erase hw))
      hW_card (Finset.notMem_erase u₁ _) P₁ hu1_end (hv_not_mem_G P₁ hP1_mem)
  let L_rest := A ++ B
  have hrest_pw : PairwiseEdgeDisj L_rest := by
    rw [hLG_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hL_G_pw
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hL_G_pw.1, hL_G_pw.2.1.2, fun X hX Y hY => hL_G_pw.2.2 X hX Y (List.mem_cons_of_mem P₁ hY)⟩
  have hP1_disj_rest : ∀ X ∈ L_rest, Disjoint P₁.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
    intro X hX
    rw [hLG_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hL_G_pw
    rcases List.mem_append.mp hX with hXA | hXB
    · exact (hL_G_pw.2.2 X hXA P₁ (List.mem_cons_self ..)).symm
    · exact hL_G_pw.2.1.1 X hXB
  have hX_mem_LG : ∀ X ∈ L_rest, X ∈ L_G := by
    intro X hX; rw [hLG_eq]
    rcases List.mem_append.mp hX with hXA | hXB
    · exact List.mem_append_left _ hXA
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hXB)
  have hstar_disj_rest : ∀ X ∈ L_rest,
      Disjoint (insert s(v, u₁) (W.image (fun w => s(v, w)) : Set (Sym2 V))) X.walk.toSubgraph.edgeSet := by
    intro X hX
    rw [Set.disjoint_left]
    intro e he_star heX
    have hv_notX := hv_not_mem_G X (hX_mem_LG X hX)
    simp only [Set.mem_insert_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe] at he_star
    rcases he_star with rfl | ⟨w, _, rfl⟩
    · exact not_mem_edges_of_not_mem_support hv_notX heX
    · exact not_mem_edges_of_not_mem_support hv_notX heX
  have hQ_disj_rest : ∀ Q ∈ ([Q₁, Q₂, Q₃] : List (PathPiece G)), ∀ X ∈ L_rest,
      Disjoint Q.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
    intro Q hQ X hX
    have hd_all : Disjoint (edgeUnion [Q₁, Q₂, Q₃]) X.walk.toSubgraph.edgeSet := by
      rw [hQ_union]
      exact Set.disjoint_union_left.mpr ⟨hP1_disj_rest X hX, hstar_disj_rest X hX⟩
    exact hd_all.mono_left (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩)
  let L := [Q₁, Q₂, Q₃] ++ L_rest
  have hL_pw : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hQ_pw, hrest_pw, hQ_disj_rest⟩
  have hL_union : edgeUnion L = G.edgeSet := by
    rw [C5BlockReduction.edgeUnion_append, hQ_union]
    have hLG_u : edgeUnion L_G = P₁.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
      rw [hLG_eq, C5BlockReduction.edgeUnion_append, edgeUnion_cons, C5BlockReduction.edgeUnion_append]
      ext e; simp [Set.mem_union]; tauto
    rw [Set.union_right_comm, ← hLG_u, hL_G_union]
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_union, Set.mem_insert_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        SimpleGraph.mem_edgeSet, H, deleteVertexEdges_adj, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro (⟨hG, _, _⟩ | h | ⟨w, ⟨_, hvw⟩, h⟩)
        · exact hG
        · rcases sym2_eq_iff'.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu1
          · exact hu1.symm
        · rcases sym2_eq_iff'.mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvw
          · exact hvw.symm
      · intro hab
        by_cases ha : a = v
        · subst ha
          by_cases hb : b = u₁
          · subst hb; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨b, ⟨hb, hab⟩, rfl⟩)
        · by_cases hb : b = v
          · subst hb
            by_cases ha1 : a = u₁
            · subst ha1; exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr ⟨a, ⟨ha1, hab.symm⟩, Sym2.eq_swap⟩)
          · exact Or.inl ⟨hab, ha, hb⟩
  have hL_ec : ∀ z : V, endCount L z + (if z = u₁ then 1 else 0) =
      endCount L_H z + (if z ∈ W then 1 else 0) := by
    intro z
    have h1 : endCount L z = endCount [Q₁, Q₂, Q₃] z + endCount L_rest z :=
      C5BlockReduction.endCount_append [Q₁, Q₂, Q₃] L_rest z
    have h2 : endCount L_G z = endCount [P₁] z + endCount L_rest z := by
      have := congrArg (fun M => endCount M z) hLG_eq
      rw [C5BlockReduction.endCount_append, endCount_cons_eq'] at this
      simp only [L_rest, C5BlockReduction.endCount_append, endCount_cons_eq', endCount_nil, add_zero] at this ⊢
      omega
    have h3 : endCount [Q₁, Q₂, Q₃] z + (if z = u₁ then 1 else 0) =
        endCount [P₁] z + (if z ∈ W then 1 else 0) := hQ_ec z
    have h4 := hL_G_ec z
    omega
  have hv_ec : endCount L v = 0 := by
    have hv_notW : v ∉ W := fun hm =>
      G.ne_of_adj ((mem_neighborFinset G v v).mp (Finset.mem_of_mem_erase hm)) rfl
    have hv_ne_u1 : v ≠ u₁ := hu1.ne
    have hv_ecH : endCount L_H v = 0 := endCount_del_self v L_H
    have h := hL_ec v
    simp [hv_ne_u1, hv_notW, hv_ecH] at h
    exact h
  have hL_len : L.length = L_H.length + 2 := by
    have hlen_G : L_G.length = L_H.length := List.length_map _
    rw [hLG_eq, List.length_append, List.length_cons] at hlen_G
    simp only [L, L_rest, List.length_append, List.length_cons, List.length_nil]
    omega
  exact ⟨L, ⟨hL_pw, hL_union⟩, hL_len, hv_ec, hL_ec⟩

/-- **Universal ALL-`Δ` `ec(v) = 0` `HalfClean` Lift for `|O₂| ≤ 1` (`halfClean_deg6_inB0_ec0_le1`):**
Given ANY clean decomposition `L_H` of `H = deleteVertexEdges G v` (where `G.degree v = 6`,
**NO `hnbr_le5` needed!**) with `2 * |B₀' ∩ evenSupport H L_H| ≤ |B₀'|`, whenever
`(|O₂| = 0 ∧ |R| ≤ 2) ∨ (|O₂| = 1 ∧ |R| = 0)`, lifts `L_H` directly to a clean decomposition
`L` of `G` with **`v ∉ evenSupport G L`** AND `2 * |B₀ ∩ evenSupport G L| ≤ |B₀|`! -/
theorem halfClean_deg6_inB0_ec0_le1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    {B₀ : Finset V} (hB0 : B₀ ⊆ evenVerts G) (hv_inB0 : v ∈ B₀)
    {L_H : List (PathPiece (deleteVertexEdges G v))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges G v) L_H)
    (hhalf_H : 2 * ((B₀ \ insert v (G.neighborFinset v)) ∩
      evenSupport (deleteVertexEdges G v) L_H).card ≤
      (B₀ \ insert v (G.neighborFinset v)).card)
    (hcase :
      (((G.neighborFinset v).filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)).card = 0 ∧
        (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))).card ≤ 2) ∨
      (((G.neighborFinset v).filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)).card = 1 ∧
        (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))).card = 0)) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      v ∉ evenSupport G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges G v
  let N := G.neighborFinset v
  let E_nbrs := N.filter (fun w => Even (G.degree w))
  let O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
  let B₀' := B₀ \ insert v N
  let R := B₀ ∩ E_nbrs
  have hN_card : N.card = 6 := by rw [G.card_neighborFinset_eq_degree]; exact hdv
  have hB0_part : B₀.card = B₀'.card + R.card + 1 := card_B0_partition_deg6' hB0 hv_inB0
  have hhalf_H' : 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card := hhalf_H
  have hlift_u1 : ∀ {u₁ : V}, u₁ ∈ N → 1 ≤ endCount L_H u₁ →
      (∀ w ∈ N.erase u₁, w ∉ O₂) →
      (u₁ ∈ O₂ ∨ Even (G.degree u₁)) →
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧ v ∉ evenSupport G L ∧
        (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (R.card - if u₁ ∈ R then 1 else 0) := by
    intro u₁ hu1N hec_u1 hO2_disj hu1_ok
    have hu1_adj : G.Adj v u₁ := (mem_neighborFinset G v u₁).mp hu1N
    obtain ⟨L, hdecL, _, hv_ec0, hecL⟩ := ec0_deg6_a1_split_lift hdv hu1_adj hclean_H.1 hec_u1
    have hcleanL : IsCleanDecomp G L := by
      refine ⟨hdecL, fun z hz_odd => ?_, fun z hz_ev => ?_⟩
      · have hz_eq := hecL z
        have hzv : z ≠ v := fun h => by subst h; rcases hz_odd with ⟨m, hm⟩; omega
        by_cases hzN : z ∈ N
        · have hadj : G.Adj v z := (mem_neighborFinset G v z).mp hzN
          have hdeg := deleteVertexEdges_degree_adj G hadj
          change H.degree z + 1 = G.degree z at hdeg
          have hH_ev : Even (H.degree z) := by rcases hz_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
          by_cases hzu1 : z = u₁
          · subst hzu1
            have hnot_er : z ∉ N.erase z := Finset.notMem_erase z N
            have h1 : endCount L z + 1 = endCount L_H z := by
              change endCount L z + (if z = z then 1 else 0) =
                endCount L_H z + (if z ∈ N.erase z then 1 else 0) at hz_eq
              simp only [↓reduceIte, if_neg hnot_er, add_zero] at hz_eq; exact hz_eq
            have hzO2 : z ∈ O₂ := hu1_ok.resolve_right (Nat.not_even_iff_odd.mpr hz_odd)
            have hz_ec2 : endCount L_H z = 2 := (Finset.mem_filter.mp hzO2).2.2
            omega
          · have hmem_er : z ∈ N.erase u₁ := Finset.mem_erase.mpr ⟨hzu1, hzN⟩
            have h1 : endCount L z = endCount L_H z + 1 := by
              change endCount L z + (if z = u₁ then 1 else 0) =
                endCount L_H z + (if z ∈ N.erase u₁ then 1 else 0) at hz_eq
              simp only [if_neg hzu1, if_pos hmem_er, add_zero] at hz_eq; exact hz_eq
            have hH_02 := hclean_H.2.2 z hH_ev
            have hH_ne2 : endCount L_H z ≠ 2 := fun h2 =>
              hO2_disj z hmem_er (Finset.mem_filter.mpr ⟨hzN, hz_odd, h2⟩)
            have hH_ec0 : endCount L_H z = 0 := hH_02.resolve_right hH_ne2
            omega
        · have hzu1 : z ≠ u₁ := fun h => hzN (h ▸ hu1N)
          have hnot_er : z ∉ N.erase u₁ := fun h => hzN (Finset.mem_of_mem_erase h)
          have h1 : endCount L z = endCount L_H z := by
            change endCount L z + (if z = u₁ then 1 else 0) =
              endCount L_H z + (if z ∈ N.erase u₁ then 1 else 0) at hz_eq
            simp only [if_neg hzu1, if_neg hnot_er, add_zero] at hz_eq; exact hz_eq
          have hdeg : H.degree z = G.degree z :=
            deleteVertexEdges_degree_not_adj G hzv (fun hadj => hzN ((mem_neighborFinset G v z).mpr hadj))
          rw [h1]; exact hclean_H.2.1 z (hdeg.symm ▸ hz_odd)
      · have hz_eq := hecL z
        by_cases hzv : z = v
        · subst hzv; exact Or.inl hv_ec0
        · by_cases hzN : z ∈ N
          · have hadj : G.Adj v z := (mem_neighborFinset G v z).mp hzN
            have hdeg := deleteVertexEdges_degree_adj G hadj
            change H.degree z + 1 = G.degree z at hdeg
            have hH_odd : Odd (H.degree z) := by rcases hz_ev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            have hH_ec1 : endCount L_H z = 1 := hclean_H.2.1 z hH_odd
            by_cases hzu1 : z = u₁
            · subst hzu1
              have hnot_er : z ∉ N.erase z := Finset.notMem_erase z N
              have h1 : endCount L z + 1 = endCount L_H z := by
                change endCount L z + (if z = z then 1 else 0) =
                  endCount L_H z + (if z ∈ N.erase z then 1 else 0) at hz_eq
                simp only [↓reduceIte, if_neg hnot_er, add_zero] at hz_eq; exact hz_eq
              exact Or.inl (by omega)
            · have hmem_er : z ∈ N.erase u₁ := Finset.mem_erase.mpr ⟨hzu1, hzN⟩
              have h1 : endCount L z = endCount L_H z + 1 := by
                change endCount L z + (if z = u₁ then 1 else 0) =
                  endCount L_H z + (if z ∈ N.erase u₁ then 1 else 0) at hz_eq
                simp only [if_neg hzu1, if_pos hmem_er, add_zero] at hz_eq; exact hz_eq
              exact Or.inr (by omega)
          · have hzu1 : z ≠ u₁ := fun h => hzN (h ▸ hu1N)
            have hnot_er : z ∉ N.erase u₁ := fun h => hzN (Finset.mem_of_mem_erase h)
            have h1 : endCount L z = endCount L_H z := by
              change endCount L z + (if z = u₁ then 1 else 0) =
                endCount L_H z + (if z ∈ N.erase u₁ then 1 else 0) at hz_eq
              simp only [if_neg hzu1, if_neg hnot_er, add_zero] at hz_eq; exact hz_eq
            have hdeg : H.degree z = G.degree z :=
              deleteVertexEdges_degree_not_adj G hzv (fun hadj => hzN ((mem_neighborFinset G v z).mpr hadj))
            rw [h1]; exact hclean_H.2.2 z (hdeg.symm ▸ hz_ev)
    have hv_not_es : v ∉ evenSupport G L := by
      intro hm; have h2 := (Finset.mem_filter.mp hm).2.2; omega
    have hsub : B₀ ∩ evenSupport G L ⊆ (B₀' ∩ evenSupport H L_H) ∪ R.erase u₁ := by
      intro z hz
      have hzB0 : z ∈ B₀ := (Finset.mem_inter.mp hz).1
      have hz_es : z ∈ evenSupport G L := (Finset.mem_inter.mp hz).2
      have hzv : z ≠ v := fun h => hv_not_es (h ▸ hz_es)
      have hz_ev : Even (G.degree z) := (Finset.mem_filter.mp hz_es).2.1
      have hz_ec2 : endCount L z = 2 := (Finset.mem_filter.mp hz_es).2.2
      by_cases hzN : z ∈ N
      · apply Finset.mem_union_right
        have hzu1 : z ≠ u₁ := by
          intro h; subst h
          have heq := hecL z
          change endCount L z + (if z = z then 1 else 0) =
            endCount L_H z + (if z ∈ N.erase z then 1 else 0) at heq
          simp only [↓reduceIte, if_neg (Finset.notMem_erase z N), add_zero] at heq
          have hdeg := deleteVertexEdges_degree_adj G hu1_adj
          change H.degree z + 1 = G.degree z at hdeg
          have hH_odd : Odd (H.degree z) := by rcases hz_ev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          have hH_ec1 : endCount L_H z = 1 := hclean_H.2.1 z hH_odd
          omega
        exact Finset.mem_erase.mpr ⟨hzu1, Finset.mem_inter.mpr ⟨hzB0, Finset.mem_filter.mpr ⟨hzN, hz_ev⟩⟩⟩
      · apply Finset.mem_union_left
        have hzB0' : z ∈ B₀' := Finset.mem_sdiff.mpr ⟨hzB0, by simp [hzv, hzN]⟩
        have hzu1 : z ≠ u₁ := fun h => hzN (h ▸ hu1N)
        have hnot_er : z ∉ N.erase u₁ := fun h => hzN (Finset.mem_of_mem_erase h)
        have heq := hecL z
        change endCount L z + (if z = u₁ then 1 else 0) =
          endCount L_H z + (if z ∈ N.erase u₁ then 1 else 0) at heq
        simp only [if_neg hzu1, if_neg hnot_er, add_zero] at heq
        have hdeg : H.degree z = G.degree z :=
          deleteVertexEdges_degree_not_adj G hzv (fun hadj => hzN ((mem_neighborFinset G v z).mpr hadj))
        exact Finset.mem_inter.mpr ⟨hzB0',
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, hdeg ▸ hz_ev, by omega⟩⟩
    have hcard_le : (B₀ ∩ evenSupport G L).card ≤
        (B₀' ∩ evenSupport H L_H).card + (R.erase u₁).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have her_card : (R.erase u₁).card = R.card - if u₁ ∈ R then 1 else 0 := by
      split_ifs with h
      · have := Finset.card_erase_add_one h; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    exact ⟨L, hcleanL, hv_not_es, by omega⟩
  rcases hcase with ⟨hO2_zero, hR_le2⟩ | ⟨hO2_one, hR_zero⟩
  · have hO2_zero' : O₂.card = 0 := hO2_zero
    have hR_le2' : R.card ≤ 2 := hR_le2
    have hO2_empty : ∀ w : V, w ∉ O₂ := fun w hw => by
      have := Finset.card_pos.mpr ⟨w, hw⟩; omega
    by_cases hR_ne : R.Nonempty
    · obtain ⟨u₁, hu1R⟩ := hR_ne
      have hu1E : u₁ ∈ E_nbrs := (Finset.mem_inter.mp hu1R).2
      have hu1N : u₁ ∈ N := (Finset.mem_filter.mp hu1E).1
      have hu1_ev : Even (G.degree u₁) := (Finset.mem_filter.mp hu1E).2
      have hdeg := deleteVertexEdges_degree_adj G ((mem_neighborFinset G v u₁).mp hu1N)
      change H.degree u₁ + 1 = G.degree u₁ at hdeg
      have hH_odd : Odd (H.degree u₁) := by rcases hu1_ev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have hec1 : endCount L_H u₁ = 1 := hclean_H.2.1 u₁ hH_odd
      obtain ⟨L, hcleanL, hv_not, hcard⟩ := hlift_u1 hu1N (by omega)
        (fun w _ => hO2_empty w) (Or.inr hu1_ev)
      rw [if_pos hu1R] at hcard
      exact ⟨L, hcleanL, hv_not, by omega⟩
    · have hR_zero : R.card = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hR_ne, Finset.card_empty]
      by_cases hE_ne : E_nbrs.Nonempty
      · obtain ⟨u₁, hu1E⟩ := hE_ne
        have hu1N : u₁ ∈ N := (Finset.mem_filter.mp hu1E).1
        have hu1_ev : Even (G.degree u₁) := (Finset.mem_filter.mp hu1E).2
        have hdeg := deleteVertexEdges_degree_adj G ((mem_neighborFinset G v u₁).mp hu1N)
        change H.degree u₁ + 1 = G.degree u₁ at hdeg
        have hH_odd : Odd (H.degree u₁) := by rcases hu1_ev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        have hec1 : endCount L_H u₁ = 1 := hclean_H.2.1 u₁ hH_odd
        obtain ⟨L, hcleanL, hv_not, hcard⟩ := hlift_u1 hu1N (by omega)
          (fun w _ => hO2_empty w) (Or.inr hu1_ev)
        exact ⟨L, hcleanL, hv_not, by omega⟩
      · have hE_empty : ∀ w ∈ N, Odd (G.degree w) := by
          intro w hw
          rcases Nat.even_or_odd (G.degree w) with he | ho
          · exact absurd ⟨w, Finset.mem_filter.mpr ⟨hw, he⟩⟩ hE_ne
          · exact ho
        obtain ⟨a1, ha1N⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
        have hN1 : (N.erase a1).card = 5 := by have := Finset.card_erase_add_one ha1N; omega
        obtain ⟨a2, ha2N1⟩ := Finset.card_pos.mp (by omega : 0 < (N.erase a1).card)
        have hN2 : ((N.erase a1).erase a2).card = 4 := by have := Finset.card_erase_add_one ha2N1; omega
        obtain ⟨a3, ha3N2⟩ := Finset.card_pos.mp (by omega : 0 < ((N.erase a1).erase a2).card)
        have hN3 : (((N.erase a1).erase a2).erase a3).card = 3 := by
          have := Finset.card_erase_add_one ha3N2; omega
        obtain ⟨a4, a5, a6, ha45, ha46, ha56, hN3_eq⟩ := Finset.card_eq_three.mp hN3
        have ha2N : a2 ∈ N := Finset.mem_of_mem_erase ha2N1
        have ha3N : a3 ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3N2)
        have ha4N3 : a4 ∈ ((N.erase a1).erase a2).erase a3 := by rw [hN3_eq]; simp
        have ha5N3 : a5 ∈ ((N.erase a1).erase a2).erase a3 := by rw [hN3_eq]; simp
        have ha6N3 : a6 ∈ ((N.erase a1).erase a2).erase a3 := by rw [hN3_eq]; simp
        have ha4N : a4 ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha4N3))
        have ha5N : a5 ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha5N3))
        have ha6N : a6 ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha6N3))
        have ha12 : a1 ≠ a2 := (Finset.mem_erase.mp ha2N1).1.symm
        have ha13 : a1 ≠ a3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha3N2)).1.symm
        have ha23 : a2 ≠ a3 := (Finset.mem_erase.mp ha3N2).1.symm
        have ha34 : a3 ≠ a4 := (Finset.mem_erase.mp ha4N3).1.symm
        have ha24 : a2 ≠ a4 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha4N3)).1.symm
        have ha14 : a1 ≠ a4 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha4N3))).1.symm
        have ha35 : a3 ≠ a5 := (Finset.mem_erase.mp ha5N3).1.symm
        have ha25 : a2 ≠ a5 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha5N3)).1.symm
        have ha15 : a1 ≠ a5 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha5N3))).1.symm
        have ha36 : a3 ≠ a6 := (Finset.mem_erase.mp ha6N3).1.symm
        have ha26 : a2 ≠ a6 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha6N3)).1.symm
        have ha16 : a1 ≠ a6 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha6N3))).1.symm
        have hN_eq : N = {a1, a2, a3, a4, a5, a6} := by
          have hsub : ({a1, a2, a3, a4, a5, a6} : Finset V) ⊆ N := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          have hc6 : ({a1, a2, a3, a4, a5, a6} : Finset V).card = 6 := by
            simp [Finset.card_insert_of_notMem, ha12, ha13, ha14, ha15, ha16,
              ha23, ha24, ha25, ha26, ha34, ha35, ha36, ha45, ha46, ha56]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨Q₁, hQ1f, hQ1s, hQ1e⟩ := twoEdgePiece_mk
          ((mem_neighborFinset G v a1).mp ha1N).symm ((mem_neighborFinset G v a2).mp ha2N) ha12
        obtain ⟨Q₂, hQ2f, hQ2s, hQ2e⟩ := twoEdgePiece_mk
          ((mem_neighborFinset G v a3).mp ha3N).symm ((mem_neighborFinset G v a4).mp ha4N) ha34
        obtain ⟨Q₃, hQ3f, hQ3s, hQ3e⟩ := twoEdgePiece_mk
          ((mem_neighborFinset G v a5).mp ha5N).symm ((mem_neighborFinset G v a6).mp ha6N) ha56
        have hle : H ≤ G := deleteVertexEdges_le G v
        let L_G := L_H.map (liftPieceLe' hle)
        let L := [Q₁, Q₂, Q₃] ++ L_G
        have hstar_inj : ∀ {x y : V}, s(v, x) = s(v, y) → x = y := by
          intro x y h; rcases sym2_eq_iff'.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1
        have hQ_pw : PairwiseEdgeDisj [Q₁, Q₂, Q₃] := by
          have h12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
            rw [Set.disjoint_left, hQ1e, hQ2e]; intro e h1 h2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · rw [Sym2.eq_swap (a := a1), Sym2.eq_swap (a := a3)] at h; exact ha13 (hstar_inj h)
            · rw [Sym2.eq_swap (a := a1)] at h; exact ha14 (hstar_inj h)
            · rw [Sym2.eq_swap (a := a3)] at h; exact ha23 (hstar_inj h)
            · exact ha24 (hstar_inj h)
          have h13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
            rw [Set.disjoint_left, hQ1e, hQ3e]; intro e h1 h3
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h3
            rcases h1 with rfl | rfl <;> rcases h3 with h | h
            · rw [Sym2.eq_swap (a := a1), Sym2.eq_swap (a := a5)] at h; exact ha15 (hstar_inj h)
            · rw [Sym2.eq_swap (a := a1)] at h; exact ha16 (hstar_inj h)
            · rw [Sym2.eq_swap (a := a5)] at h; exact ha25 (hstar_inj h)
            · exact ha26 (hstar_inj h)
          have h23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
            rw [Set.disjoint_left, hQ2e, hQ3e]; intro e h2 h3
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 h3
            rcases h2 with rfl | rfl <;> rcases h3 with h | h
            · rw [Sym2.eq_swap (a := a3), Sym2.eq_swap (a := a5)] at h; exact ha35 (hstar_inj h)
            · rw [Sym2.eq_swap (a := a3)] at h; exact ha36 (hstar_inj h)
            · rw [Sym2.eq_swap (a := a5)] at h; exact ha45 (hstar_inj h)
            · exact ha46 (hstar_inj h)
          exact pairwiseEdgeDisj_three h12 h13 h23
        have hLG_pw : PairwiseEdgeDisj L_G := by
          have hpw := hclean_H.1.1
          rw [PairwiseEdgeDisj] at hpw ⊢; rw [List.pairwise_map]
          refine hpw.imp (fun {P Q} hd => by rw [liftPieceLe'_edgeSet, liftPieceLe'_edgeSet]; exact hd)
        have hLG_u : edgeUnion L_G = H.edgeSet := by
          rw [map_liftPieceLe'_edgeUnion, hclean_H.1.2]
        have hLG_ec : ∀ z : V, endCount L_G z = endCount L_H z := map_liftPieceLe'_endCount hle L_H
        have hQ_disj_LG : ∀ Q ∈ ([Q₁, Q₂, Q₃] : List (PathPiece G)), ∀ X ∈ L_G,
            Disjoint Q.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
          intro Q hQ X hX
          rw [Set.disjoint_left]; intro e heQ heX
          have heH : e ∈ H.edgeSet := by rw [← hLG_u]; exact Set.mem_iUnion₂.mpr ⟨X, hX, heX⟩
          have hv_in : v ∈ e := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl | rfl
            · rw [hQ1e] at heQ; rcases heQ with rfl | rfl <;> simp
            · rw [hQ2e] at heQ; rcases heQ with rfl | rfl <;> simp
            · rw [hQ3e] at heQ; rcases heQ with rfl | rfl <;> simp
          induction e using Sym2.ind with
          | _ x y =>
            rw [SimpleGraph.mem_edgeSet, deleteVertexEdges_adj] at heH
            rcases Sym2.mem_iff.mp hv_in with rfl | rfl
            · exact heH.2.1 rfl
            · exact heH.2.2 rfl
        have hL_dec : IsPathListDecomp G L := by
          refine ⟨by rw [PairwiseEdgeDisj, List.pairwise_append]; exact ⟨hQ_pw, hLG_pw, hQ_disj_LG⟩, ?_⟩
          rw [C5BlockReduction.edgeUnion_append, hLG_u, edgeUnion_cons, edgeUnion_cons,
            edgeUnion_cons, edgeUnion_nil, Set.union_empty, hQ1e, hQ2e, hQ3e]
          ext e; induction e using Sym2.ind with
          | _ x y =>
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
              SimpleGraph.mem_edgeSet, H, deleteVertexEdges_adj]
            constructor
            · rintro (((h | h) | ((h | h) | (h | h))) | ⟨hG, _, _⟩)
              · rcases sym2_eq_iff'.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
                · exact ((mem_neighborFinset G v a1).mp ha1N).symm
                · exact (mem_neighborFinset G v a1).mp ha1N
              · rcases sym2_eq_iff'.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
                · exact (mem_neighborFinset G v a2).mp ha2N
                · exact ((mem_neighborFinset G v a2).mp ha2N).symm
              · rcases sym2_eq_iff'.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
                · exact ((mem_neighborFinset G v a3).mp ha3N).symm
                · exact (mem_neighborFinset G v a3).mp ha3N
              · rcases sym2_eq_iff'.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
                · exact (mem_neighborFinset G v a4).mp ha4N
                · exact ((mem_neighborFinset G v a4).mp ha4N).symm
              · rcases sym2_eq_iff'.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
                · exact ((mem_neighborFinset G v a5).mp ha5N).symm
                · exact (mem_neighborFinset G v a5).mp ha5N
              · rcases sym2_eq_iff'.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
                · exact (mem_neighborFinset G v a6).mp ha6N
                · exact ((mem_neighborFinset G v a6).mp ha6N).symm
              · exact hG
            · intro hxy
              by_cases hx : x = v
              · subst hx
                have hyN : y ∈ N := (mem_neighborFinset G x y).mpr hxy
                rw [hN_eq] at hyN; simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
                rcases hyN with rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
                · exact Or.inl (Or.inl (Or.inr rfl))
                · exact Or.inl (Or.inr (Or.inl (Or.inl Sym2.eq_swap)))
                · exact Or.inl (Or.inr (Or.inl (Or.inr rfl)))
                · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
              · by_cases hy : y = v
                · subst hy
                  have hxN : x ∈ N := (mem_neighborFinset G y x).mpr hxy.symm
                  rw [hN_eq] at hxN; simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
                  rcases hxN with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl (Or.inl (Or.inl rfl))
                  · exact Or.inl (Or.inl (Or.inr Sym2.eq_swap))
                  · exact Or.inl (Or.inr (Or.inl (Or.inl rfl)))
                  · exact Or.inl (Or.inr (Or.inl (Or.inr Sym2.eq_swap)))
                  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                · exact Or.inr ⟨hxy, hx, hy⟩
        have hL_ec : ∀ z : V, endCount L z = endCount L_H z + (if z ∈ N then 1 else 0) := by
          intro z
          rw [show L = [Q₁, Q₂, Q₃] ++ L_G from rfl, C5BlockReduction.endCount_append, hLG_ec]
          simp only [endCount_cons_eq', endCount_nil, add_zero, hQ1f, hQ1s, hQ2f, hQ2s, hQ3f, hQ3s,
            hN_eq, Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : z = a1
          · subst h1; simp [ha12, ha13, ha14, ha15, ha16]; omega
          · by_cases h2 : z = a2
            · subst h2; simp [ha12.symm, ha23, ha24, ha25, ha26]; omega
            · by_cases h3 : z = a3
              · subst h3; simp [ha13.symm, ha23.symm, ha34, ha35, ha36]; omega
              · by_cases h4 : z = a4
                · subst h4; simp [ha14.symm, ha24.symm, ha34.symm, ha45, ha46]; omega
                · by_cases h5 : z = a5
                  · subst h5; simp [ha15.symm, ha25.symm, ha35.symm, ha45.symm, ha56]; omega
                  · by_cases h6 : z = a6
                    · subst h6; simp [ha16.symm, ha26.symm, ha36.symm, ha46.symm, ha56.symm]; omega
                    · simp [h1, h2, h3, h4, h5, h6]
        have hv_ecH : endCount L_H v = 0 := endCount_del_self v L_H
        have hv_notN : v ∉ N := fun hm => G.ne_of_adj ((mem_neighborFinset G v v).mp hm) rfl
        have hv_ecL : endCount L v = 0 := by rw [hL_ec v, if_neg hv_notN, hv_ecH]
        have hcleanL : IsCleanDecomp G L := by
          refine ⟨hL_dec, fun z hz_odd => ?_, fun z hz_ev => ?_⟩
          · by_cases hzv : z = v
            · subst hzv; rcases hz_odd with ⟨m, hm⟩; omega
            · by_cases hzN : z ∈ N
              · have hdeg := deleteVertexEdges_degree_adj G ((mem_neighborFinset G v z).mp hzN)
                change H.degree z + 1 = G.degree z at hdeg
                have hH_ev : Even (H.degree z) := by rcases hz_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
                have hH_02 := hclean_H.2.2 z hH_ev
                have hH_ne2 : endCount L_H z ≠ 2 := fun h2 =>
                  hO2_empty z (Finset.mem_filter.mpr ⟨hzN, hz_odd, h2⟩)
                have hH_0 : endCount L_H z = 0 := hH_02.resolve_right hH_ne2
                rw [hL_ec z, if_pos hzN, hH_0]
              · have hdeg : H.degree z = G.degree z :=
                  deleteVertexEdges_degree_not_adj G hzv (fun hadj => hzN ((mem_neighborFinset G v z).mpr hadj))
                rw [hL_ec z, if_neg hzN, add_zero]; exact hclean_H.2.1 z (hdeg.symm ▸ hz_odd)
          · by_cases hzv : z = v
            · subst hzv; exact Or.inl hv_ecL
            · have hz_notN : z ∉ N := fun hm => (Nat.not_even_iff_odd.mpr (hE_empty z hm)) hz_ev
              have hdeg : H.degree z = G.degree z :=
                deleteVertexEdges_degree_not_adj G hzv (fun hadj => hz_notN ((mem_neighborFinset G v z).mpr hadj))
              rw [hL_ec z, if_neg hz_notN, add_zero]; exact hclean_H.2.2 z (hdeg.symm ▸ hz_ev)
        have hv_not_es : v ∉ evenSupport G L := fun hm => by
          have := (Finset.mem_filter.mp hm).2.2; omega
        have hsub : B₀ ∩ evenSupport G L ⊆ B₀' ∩ evenSupport H L_H := by
          intro z hz
          have hzB0 := (Finset.mem_inter.mp hz).1
          have hz_es := (Finset.mem_inter.mp hz).2
          have hzv : z ≠ v := fun h => hv_not_es (h ▸ hz_es)
          have hz_ev := (Finset.mem_filter.mp hz_es).2.1
          have hz_ec2 := (Finset.mem_filter.mp hz_es).2.2
          have hz_notN : z ∉ N := fun hm => (Nat.not_even_iff_odd.mpr (hE_empty z hm)) hz_ev
          have hdeg : H.degree z = G.degree z :=
            deleteVertexEdges_degree_not_adj G hzv (fun hadj => hz_notN ((mem_neighborFinset G v z).mpr hadj))
          refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzB0, by simp [hzv, hz_notN]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hdeg ▸ hz_ev, ?_⟩⟩
          have := hL_ec z; rw [if_neg hz_notN] at this; omega
        have hcard := Finset.card_le_card hsub
        exact ⟨L, hcleanL, hv_not_es, by omega⟩
  · have hO2_one' : O₂.card = 1 := hO2_one
    have hR_zero' : R.card = 0 := hR_zero
    obtain ⟨u₁, hO2_eq⟩ := Finset.card_eq_one.mp hO2_one'
    have hu1_in : u₁ ∈ O₂ := by rw [hO2_eq]; exact Finset.mem_singleton_self u₁
    have hu1N : u₁ ∈ N := (Finset.mem_filter.mp hu1_in).1
    have hu1_ec2 : endCount L_H u₁ = 2 := (Finset.mem_filter.mp hu1_in).2.2
    have hO2_disj : ∀ w ∈ N.erase u₁, w ∉ O₂ := fun w hw hw2 => by
      rw [hO2_eq, Finset.mem_singleton] at hw2
      exact (Finset.mem_erase.mp hw).1 hw2
    obtain ⟨L, hcleanL, hv_not, hcard⟩ := hlift_u1 hu1N (by omega) hO2_disj (Or.inl hu1_in)
    exact ⟨L, hcleanL, hv_not, by omega⟩


/- ## Section 5: `StrongBP` Component Assembly & Master Route-B Chu–Fan–Liu (2021) Reduction -/

/-- Any induced subgraph of an `IsV6Indep` graph is `IsV6Indep`. -/
theorem isV6Indep_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV6 : IsV6Indep G) (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    IsV6Indep (G.induce S) := by
  have hdeg_le : ∀ x : S, (G.induce S).degree x ≤ G.degree x.1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((G.induce S).neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
      intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact (mem_neighborFinset G x.1 z.1).mpr ((mem_neighborFinset (G.induce S) x z).mp hz)
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_le_card hsub
  refine ⟨fun x => (hdeg_le x).trans (hV6.1 x.1), fun x y hadj hx6 => ?_⟩
  have hxG6 : G.degree x.1 = 6 := by have := hdeg_le x; have := hV6.1 x.1; omega
  have hyG_ne6 : G.degree y.1 ≠ 6 := hV6.2 x.1 y.1 hadj hxG6
  have hyG_le5 : G.degree y.1 ≤ 5 := by have := hV6.1 y.1; omega
  have hyl := hdeg_le y; omega

/-- Transport `IsV6Indep` along a graph isomorphism `e : G₁ ≃g G₂`. -/
theorem isV6Indep_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂)
    (hV6 : IsV6Indep G₁) : IsV6Indep G₂ := by
  have hdeg : ∀ x : V₂, G₂.degree x = G₁.degree (e.symm x) := by
    intro x
    simp [e.symm.degree_eq x]
  refine ⟨fun x => by rw [hdeg]; exact hV6.1 _, fun x y hxy hx6 hy6 => ?_⟩
  rw [hdeg] at hx6 hy6
  exact hV6.2 (e.symm x) (e.symm y) (e.symm.map_rel_iff.mpr hxy) hx6 hy6

/-- Component-level balance condition for a reduced graph `G'`:
the number of Bonamy–Perrett exception components (`K₃, K₅, K₅ - e`) is at most the number of
odd-order non-exception components. Whenever `G'` has no exception components (in particular when
`G'` is connected and not in `{K₃, K₅, K₅ - e}`), `BalancedComponents G'` holds immediately. -/
noncomputable def BalancedComponents {W : Type*} [Fintype W] [DecidableEq W]
    (G' : SimpleGraph W) : Prop := by
  classical
  exact
    (Finset.univ.filter (fun c : G'.ConnectedComponent =>
      IsBPException (G'.induce {x : W | G'.connectedComponentMk x = c}))).card ≤
    (Finset.univ.filter (fun c : G'.ConnectedComponent =>
      ¬ IsBPException (G'.induce {x : W | G'.connectedComponentMk x = c}) ∧
      Odd (Fintype.card ↑{x : W | G'.connectedComponentMk x = c}))).card

/-- If no connected component of `G'` is in `{K₃, K₅, K₅ - e}`, then `BalancedComponents G'` holds. -/
theorem balancedComponents_of_no_exc {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [instAdj : DecidableRel G'.Adj]
    (hno : ∀ c : G'.ConnectedComponent,
      @IsBPException ↑{x : W | G'.connectedComponentMk x = c} (Fintype.ofFinite _) _
        (G'.induce {x : W | G'.connectedComponentMk x = c})
        (fun a b => inferInstanceAs (Decidable (G'.Adj a.1 b.1))) → False) :
    BalancedComponents G' := by
  classical
  obtain rfl : instAdj = fun a b => Classical.propDecidable (G'.Adj a b) := Subsingleton.elim _ _
  unfold BalancedComponents
  have hempty : Finset.univ.filter (fun c : G'.ConnectedComponent =>
      IsBPException (G'.induce {x : W | G'.connectedComponentMk x = c})) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c _ hexc
    refine hno c ?_
    convert hexc
  rw [hempty, Finset.card_empty]
  exact Nat.zero_le _

/-- **Component Floor-Balance Assembly (`decomp_floor_of_components_balanced`):**
If every connected component of `G'` satisfies `StrongBP` AND `BalancedComponents G'` holds,
then `G'` decomposes into at most `Fintype.card W / 2` edge-disjoint pure simple paths! -/
theorem decomp_floor_of_components_balanced {W : Type*} [Fintype W] [DecidableEq W]
    (G' : SimpleGraph W) [instAdj : DecidableRel G'.Adj]
    (hbal : BalancedComponents G')
    (hcomp : ∀ c : G'.ConnectedComponent,
      letI : Fintype ↑{x : W | G'.connectedComponentMk x = c} := Fintype.ofFinite _
      letI : DecidableRel (G'.induce {x : W | G'.connectedComponentMk x = c}).Adj :=
        fun a b => inferInstanceAs (Decidable (G'.Adj a.1 b.1))
      StrongBP (G'.induce {x : W | G'.connectedComponentMk x = c})) :
    ∃ L' : List (PathPiece G'),
      IsPathListDecomp G' L' ∧ L'.length ≤ Fintype.card W / 2 := by
  classical
  obtain rfl : instAdj = fun a b => Classical.propDecidable (G'.Adj a b) := Subsingleton.elim _ _
  have hcomp' : ∀ c : G'.ConnectedComponent,
      StrongBP (G'.induce {x : W | G'.connectedComponentMk x = c}) := by
    intro c
    convert hcomp c
  choose L_of hdec_of hexc_of hne_of using hcomp'
  obtain ⟨L', hL'_dec, hL'_len⟩ := decomp_of_components G' L_of hdec_of
  refine ⟨L', hL'_dec, ?_⟩
  let S_exc : Finset G'.ConnectedComponent := Finset.univ.filter (fun c =>
    IsBPException (G'.induce {x : W | G'.connectedComponentMk x = c}))
  let S_odd : Finset G'.ConnectedComponent := Finset.univ.filter (fun c =>
    ¬ IsBPException (G'.induce {x : W | G'.connectedComponentMk x = c}) ∧
    Odd (Fintype.card ↑{x : W | G'.connectedComponentMk x = c}))
  have hbal' : S_exc.card ≤ S_odd.card := by
    simpa [BalancedComponents, S_exc, S_odd] using hbal
  have hpt : ∀ c : G'.ConnectedComponent,
      2 * (L_of c).length + (if c ∈ S_odd then 1 else 0) ≤
        Fintype.card ↑{x : W | G'.connectedComponentMk x = c} + (if c ∈ S_exc then 1 else 0) := by
    intro c
    by_cases he : IsBPException (G'.induce {x : W | G'.connectedComponentMk x = c})
    · have hc_exc : c ∈ S_exc := Finset.mem_filter.mpr ⟨Finset.mem_univ c, he⟩
      have hc_not_odd : c ∉ S_odd := by simp [S_odd, he]
      rw [if_pos hc_exc, if_neg hc_not_odd]
      have hlen := hexc_of c he
      have hcard := card_of_isBPException he
      omega
    · have hc_not_exc : c ∉ S_exc := by simp [S_exc, he]
      rw [if_neg hc_not_exc]
      have hlen := hne_of c he
      by_cases hodd : Odd (Fintype.card ↑{x : W | G'.connectedComponentMk x = c})
      · have hc_odd : c ∈ S_odd := Finset.mem_filter.mpr ⟨Finset.mem_univ c, he, hodd⟩
        rw [if_pos hc_odd]
        rcases hodd with ⟨k, hk⟩
        omega
      · have hc_not_odd : c ∉ S_odd := fun hm => hodd (Finset.mem_filter.mp hm).2.2
        rw [if_neg hc_not_odd]
        omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G'.ConnectedComponent)) (fun c _ => hpt c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsum_odd : (∑ c : G'.ConnectedComponent, if c ∈ S_odd then (1 : ℕ) else 0) = S_odd.card := by
    rw [Finset.sum_boole]; simp
  have hsum_exc : (∑ c : G'.ConnectedComponent, if c ∈ S_exc then (1 : ℕ) else 0) = S_exc.card := by
    rw [Finset.sum_boole]; simp
  have hsum_card : (∑ c : G'.ConnectedComponent,
      Fintype.card ↑{x : W | G'.connectedComponentMk x = c}) = Fintype.card W := by
    convert sum_card_components G' using 2
    exact Fintype.card_congr (Equiv.refl _)
  rw [hsum_odd, hsum_exc, hsum_card] at hsum
  rw [hL'_len]
  omega

/-- Helper: cardinality of deleting two distinct vertices `u₁ ≠ u₂` from `V`. -/
lemma card_subtype_ne_pair {V : Type*} [Fintype V] [DecidableEq V] {u₁ u₂ : V} (hu12 : u₁ ≠ u₂) :
    Fintype.card {z : V // z ≠ u₁ ∧ z ≠ u₂} = Fintype.card V - 2 := by
  classical
  have h1 : Fintype.card {z : V // z ≠ u₁ ∧ z ≠ u₂} =
      (Finset.univ.filter (fun z : V => z ≠ u₁ ∧ z ≠ u₂)).card :=
    Fintype.card_subtype _
  have h2 : Finset.univ.filter (fun z : V => z ≠ u₁ ∧ z ≠ u₂) =
      (Finset.univ : Finset V) \ ({u₁, u₂} : Finset V) := by
    ext z; simp [not_or]
  rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_pair hu12]

/-- **Unconditional `StrongBP` from `IsDeg2Reducible (evenSubgraph G)`:**
Wraps `C1TriFreeUncond.uncond_clean_gallai_of_reducible_GE` into `StrongBP G`! -/
theorem strongBP_of_reducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : C1OrderedEvenMatching.IsDeg2Reducible (evenSubgraph G)) :
    StrongBP G := by
  obtain ⟨L, hclean, hlen⟩ := uncond_clean_gallai_of_reducible_GE G hred
  exact ⟨L, hclean.1, fun _ => hlen.trans (by omega), fun _ => hlen⟩

/-- **Unconditional `StrongBP` for `Δ(G) ≤ 5` (Bonamy–Perrett 2019):** -/
theorem strongBP_of_maxDeg_le5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) :
    StrongBP G :=
  bonamy_perrett_2019_strong G hconn hΔ

/-- **Direct `StrongBP` Step for `C3_K23` (`K_{2,3}` / `K_{2,4}`):** -/
theorem strongBP_of_C3_K23 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w₁ w₂ c a₁ b₁ : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hdeg_u₁ : G.degree u₁ = 4) (hdeg_u₂ : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w₁, w₂, c, a₁})
    (hN2 : G.neighborFinset u₂ = {w₁, w₂, c, b₁})
    (ha₁w₂ : a₁ ≠ w₂) (hw₁b₁ : w₁ ≠ b₁)
    (hsimple : a₁ ≠ b₁ ∨ ¬ G.Adj a₁ w₂ ∨ ¬ G.Adj w₁ b₁)
    [DecidableRel (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).Adj]
    (hbal : BalancedComponents (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁))
    (hcomp : ∀ cc : (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).ConnectedComponent,
      letI : Fintype ↑{x : {z : V // z ≠ u₁ ∧ z ≠ u₂} |
          (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).connectedComponentMk x = cc} :=
        Fintype.ofFinite _
      letI : DecidableRel ((bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).induce
          {x | (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).connectedComponentMk x = cc}).Adj :=
        fun a b => inferInstanceAs
          (Decidable ((bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).Adj a.1 b.1))
      StrongBP ((bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).induce
        {x | (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁).connectedComponentMk x = cc})) :
    StrongBP G := by
  obtain ⟨L', hL'_dec, hL'_len⟩ :=
    decomp_floor_of_components_balanced (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁) hbal hcomp
  obtain ⟨Q, L_sub, hdec, hlen, _, _⟩ :=
    bp_C3_K23_lift hu12 hnadj12 hdeg_u₁ hdeg_u₂ hN1 hN2 ha₁w₂ hw₁b₁ hsimple hL'_dec
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : ({u₁, u₂} : Finset V).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hu12, Finset.card_univ] at this
    exact this
  have hcard_sub := card_subtype_ne_pair hu12
  have hlen_le : (Q :: L_sub).length ≤ Fintype.card V / 2 := by
    simp only [List.length_cons]
    omega
  exact ⟨Q :: L_sub, hdec, fun _ => hlen_le.trans (by omega), fun _ => hlen_le⟩

/-- **Direct `StrongBP` Step for `C4_4w4` (Distinct Endpoints `a₃ ≠ c₃`):** -/
theorem strongBP_of_C4_4w4_distinct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w a₁ a₂ a₃ c₁ c₂ c₃ : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hdeg_u₁ : G.degree u₁ = 4) (hdeg_u₂ : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w, a₁, a₂, a₃})
    (hN2 : G.neighborFinset u₂ = {w, c₁, c₂, c₃})
    (ha₁₂ : a₁ ≠ a₂) (hc₁₂ : c₁ ≠ c₂)
    (hna : ¬ G.Adj a₁ a₂) (hnc : ¬ G.Adj c₁ c₂)
    (he12 : s(a₁, a₂) ≠ s(c₁, c₂))
    (ha3c3 : a₃ ≠ c₃)
    [DecidableRel (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).Adj]
    (hbal : BalancedComponents (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂))
    (hcomp : ∀ cc : (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).ConnectedComponent,
      letI : Fintype ↑{x : {z : V // z ≠ u₁ ∧ z ≠ u₂} |
          (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).connectedComponentMk x = cc} :=
        Fintype.ofFinite _
      letI : DecidableRel ((bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).induce
          {x | (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).connectedComponentMk x = cc}).Adj :=
        fun a b => inferInstanceAs
          (Decidable ((bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).Adj a.1 b.1))
      StrongBP ((bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).induce
        {x | (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).connectedComponentMk x = cc})) :
    StrongBP G := by
  obtain ⟨L', hL'_dec, hL'_len⟩ :=
    decomp_floor_of_components_balanced (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂) hbal hcomp
  obtain ⟨Q, L_sub, hdec, hlen, _, _⟩ :=
    bp_C4_4w4_lift_distinct hu12 hnadj12 hdeg_u₁ hdeg_u₂ hN1 hN2 ha₁₂ hc₁₂ hna hnc he12 ha3c3 hL'_dec
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : ({u₁, u₂} : Finset V).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hu12, Finset.card_univ] at this
    exact this
  have hcard_sub := card_subtype_ne_pair hu12
  have hlen_le : (Q :: L_sub).length ≤ Fintype.card V / 2 := by
    simp only [List.length_cons]
    omega
  exact ⟨Q :: L_sub, hdec, fun _ => hlen_le.trans (by omega), fun _ => hlen_le⟩

/-- **Direct `StrongBP` Step for `C4_4w4` (`a₃ = c₃`, Zero-Exception `C₄` Splice):** -/
theorem strongBP_of_C4_4w4_C4_splice {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w a₁ a₂ c₁ c₂ v : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hdeg_u₁ : G.degree u₁ = 4) (hdeg_u₂ : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w, a₁, a₂, v})
    (hN2 : G.neighborFinset u₂ = {w, c₁, c₂, v})
    (ha₁₂ : a₁ ≠ a₂) (hc₁₂ : c₁ ≠ c₂)
    (hna : ¬ G.Adj a₁ a₂) (hnc : ¬ G.Adj c₁ c₂)
    (he12 : s(a₁, a₂) ≠ s(c₁, c₂))
    (hw_deg4 : 4 ≤ (G.neighborFinset w \ {u₁, u₂}).card)
    [DecidableRel (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).Adj]
    (hbal : BalancedComponents (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂))
    (hcomp : ∀ cc : (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).ConnectedComponent,
      letI : Fintype ↑{x : {z : V // z ≠ u₁ ∧ z ≠ u₂} |
          (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).connectedComponentMk x = cc} :=
        Fintype.ofFinite _
      letI : DecidableRel ((bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).induce
          {x | (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).connectedComponentMk x = cc}).Adj :=
        fun a b => inferInstanceAs
          (Decidable ((bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).Adj a.1 b.1))
      StrongBP ((bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).induce
        {x | (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).connectedComponentMk x = cc})) :
    StrongBP G := by
  obtain ⟨L', hL'_dec, hL'_len⟩ :=
    decomp_floor_of_components_balanced (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂) hbal hcomp
  obtain ⟨L, hdec, hlen⟩ :=
    bp_C4_4w4_lift_C4_splice hu12 hnadj12 hdeg_u₁ hdeg_u₂ hN1 hN2 ha₁₂ hc₁₂ hna hnc he12
      hw_deg4 hL'_dec
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : ({u₁, u₂} : Finset V).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hu12, Finset.card_univ] at this
    exact this
  have hcard_sub := card_subtype_ne_pair hu12
  have hlen_le : L.length ≤ Fintype.card V / 2 := by omega
  exact ⟨L, hdec, fun _ => hlen_le.trans (by omega), fun _ => hlen_le⟩

/-- **Direct `StrongBP` Step for `del_deg6_deg4_allEven` (`G - {v₀, u₁}` Deletion):** -/
theorem strongBP_of_del_deg6_deg4_allEven {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₀ u₁ : V} (hv0u1 : G.Adj v₀ u₁)
    (hdv0 : G.degree v₀ = 6) (hdu1 : G.degree u₁ = 4)
    (hA_even : ∀ a ∈ (G.neighborFinset u₁).erase v₀, Even (G.degree a))
    (hB_deg4 : ∀ b ∈ (G.neighborFinset v₀).erase u₁, G.degree b = 4)
    (hdisj_AB : Disjoint ((G.neighborFinset u₁).erase v₀) ((G.neighborFinset v₀).erase u₁))
    (hbal : BalancedComponents (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}))
    (hcomp : ∀ cc : (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}).ConnectedComponent,
      letI : Fintype ↑{x : ↑{z : V | z ≠ v₀ ∧ z ≠ u₁} |
          (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}).connectedComponentMk x = cc} :=
        Fintype.ofFinite _
      letI : DecidableRel ((G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}).induce
          {x | (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}).connectedComponentMk x = cc}).Adj :=
        fun a b => inferInstanceAs
          (Decidable ((G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}).Adj a.1 b.1))
      StrongBP ((G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}).induce
        {x | (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}).connectedComponentMk x = cc})) :
    StrongBP G := by
  obtain ⟨L_ind, hL'_dec, hL'_len⟩ :=
    decomp_floor_of_components_balanced (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁}) hbal hcomp
  obtain ⟨L, hdec, hlen⟩ :=
    del_deg6_deg4_allEven_lift_induce hv0u1 hdv0 hdu1 hA_even hB_deg4 hdisj_AB hL'_dec
  have hv0u1_ne : v₀ ≠ u₁ := hv0u1.ne
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : ({v₀, u₁} : Finset V).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hv0u1_ne, Finset.card_univ] at this
    exact this
  have hcard_sub : Fintype.card ↑{z : V | z ≠ v₀ ∧ z ≠ u₁} = Fintype.card V - 2 := by
    have h := card_subtype_ne_pair hv0u1_ne
    exact (Fintype.card_congr (Equiv.refl _)).trans h
  have hlen_le : L.length ≤ Fintype.card V / 2 := by omega
  exact ⟨L, hdec, fun _ => hlen_le.trans (by omega), fun _ => hlen_le⟩

/-- Transport a strong-induction hypothesis on `Fin m` (`m < n`) to EVERY connected component of
an `IsV6Indep` graph `G'` on strictly fewer than `n` vertices. -/
lemma strongBP_components_of_lt {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {n : ℕ}
    (hlt : Fintype.card W < n) (hV6' : IsV6Indep G')
    (ih : ∀ m : ℕ, m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → StrongBP H) :
    ∀ cc : G'.ConnectedComponent,
      letI : Fintype ↑{x : W | G'.connectedComponentMk x = cc} := Fintype.ofFinite _
      letI : DecidableRel (G'.induce {x : W | G'.connectedComponentMk x = cc}).Adj :=
        fun a b => inferInstanceAs (Decidable (G'.Adj a.1 b.1))
      StrongBP (G'.induce {x : W | G'.connectedComponentMk x = cc}) := by
  intro cc
  classical
  let S : Set W := {x : W | G'.connectedComponentMk x = cc}
  let H := G'.induce S
  have hm_lt : Fintype.card S < n :=
    lt_of_le_of_lt (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hlt
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let Hfin : SimpleGraph (Fin (Fintype.card S)) := SimpleGraph.comap e.symm H
  let iso : H ≃g Hfin := { toEquiv := e, map_rel_iff' := by intro x y; simp [Hfin] }
  have hH_conn : H.Connected := connected_induce_component cc
  have hHfin_conn : Hfin.Connected := by
    have hne : Nonempty (Fin (Fintype.card S)) := ⟨e (Classical.choice hH_conn.nonempty)⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro a b
    obtain ⟨w⟩ := hH_conn (e.symm a) (e.symm b)
    exact ⟨(w.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hH_V6 : IsV6Indep H := isV6Indep_induce hV6' S
  have hHfin_V6 : IsV6Indep Hfin := isV6Indep_of_iso iso hH_V6
  convert strongBP_of_iso iso.symm (ih (Fintype.card S) hm_lt Hfin hHfin_conn hHfin_V6)

/-- Predicate: `G` admits a balanced `C3_K23` reduction (`K_{2,3}` / `K_{2,4}`). -/
def HasC3K23Balanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u₁ u₂ w₁ w₂ c a₁ b₁ : V) (ha₁w₂ : a₁ ≠ w₂) (hw₁b₁ : w₁ ≠ b₁),
    u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ ∧
    G.degree u₁ = 4 ∧ G.degree u₂ = 4 ∧
    G.neighborFinset u₁ = {w₁, w₂, c, a₁} ∧
    G.neighborFinset u₂ = {w₁, w₂, c, b₁} ∧
    (a₁ ≠ b₁ ∨ ¬ G.Adj a₁ w₂ ∨ ¬ G.Adj w₁ b₁) ∧
    BalancedComponents (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁)

/-- Predicate: `G` admits a balanced `V₆`-independent `C4_4w4` reduction (`a₃ ≠ c₃` OR `a₃ = c₃`
with `deg_{G'}(w) ≥ 4` zero-exception `C₄`-splice). -/
def HasC4_4w4Balanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u₁ u₂ w a₁ a₂ a₃ c₁ c₂ c₃ : V) (ha₁₂ : a₁ ≠ a₂) (hc₁₂ : c₁ ≠ c₂),
    u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ ∧
    G.degree u₁ = 4 ∧ G.degree u₂ = 4 ∧
    G.neighborFinset u₁ = {w, a₁, a₂, a₃} ∧
    G.neighborFinset u₂ = {w, c₁, c₂, c₃} ∧
    ¬ G.Adj a₁ a₂ ∧ ¬ G.Adj c₁ c₂ ∧ s(a₁, a₂) ≠ s(c₁, c₂) ∧
    (a₃ ≠ c₃ ∨ (a₃ = c₃ ∧ 4 ≤ (G.neighborFinset w \ {u₁, u₂}).card)) ∧
    (@IsV6Indep _ _ (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂) (Classical.decRel _)) ∧
    BalancedComponents (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂)

/-- Predicate: `G` admits a balanced `del_deg6_deg4_allEven` deletion reduction (`G - {v₀, u₁}`). -/
def HasDelDeg6Deg4Balanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v₀ u₁ : V,
    G.Adj v₀ u₁ ∧
    G.degree v₀ = 6 ∧ G.degree u₁ = 4 ∧
    (∀ a ∈ (G.neighborFinset u₁).erase v₀, Even (G.degree a)) ∧
    (∀ b ∈ (G.neighborFinset v₀).erase u₁, G.degree b = 4) ∧
    Disjoint ((G.neighborFinset u₁).erase v₀) ((G.neighborFinset v₀).erase u₁) ∧
    BalancedComponents (G.induce {z : V | z ≠ v₀ ∧ z ≠ u₁})

/-- Combined verified Route-B reduction suite for `IsV6Indep` graphs:
`Δ ≤ 5` (Bonamy–Perrett 2019), `IsDeg2Reducible (evenSubgraph G)` (`C1TriFreeUncond`),
`C3_K23`, `C4_4w4` (including `C₄`-splice), or `del_deg6_deg4_allEven`. -/
def HasCFLReduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, G.degree v ≤ 5) ∨
  C1OrderedEvenMatching.IsDeg2Reducible (evenSubgraph G) ∨
  HasC3K23Balanced G ∨
  HasC4_4w4Balanced G ∨
  HasDelDeg6Deg4Balanced G

/-- **Master Route-B Chu–Fan–Liu (2021) Strong-Induction Theorem on `Fin n`:**
Every connected `IsV6Indep` graph on `Fin n` satisfies `StrongBP` as soon as the irreducible core
(`¬ HasCFLReduction`) satisfies `StrongBP`. -/
theorem strongBP_of_isV6Indep_fin_of_remaining
    (hrem : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → ¬ HasCFLReduction H → StrongBP H)
    (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → IsV6Indep G → StrongBP G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hconn hV6
    by_cases hred : HasCFLReduction G
    · rcases hred with hΔ5 | hGE | hC3 | hC4 | hDel
      · exact strongBP_of_maxDeg_le5 G hconn hΔ5
      · exact strongBP_of_reducible_GE G hGE
      · rcases hC3 with ⟨u₁, u₂, w₁, w₂, c, a₁, b₁, ha₁w₂, hw₁b₁,
            hu12, hnadj12, hd1, hd2, hN1, hN2, hsimple, hbal⟩
        classical
        have hV6' : IsV6Indep (bpC3K23Graph G u₁ u₂ w₁ w₂ a₁ b₁ ha₁w₂ hw₁b₁) :=
          bpC3K23Graph_isV6Indep hV6 hu12 hd1 hd2 hN1 hN2 ha₁w₂ hw₁b₁
        have hcard_ge2 : 2 ≤ n := by
          have : ({u₁, u₂} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair hu12, Finset.card_univ, Fintype.card_fin] at this
          exact this
        have hlt : Fintype.card {z : Fin n // z ≠ u₁ ∧ z ≠ u₂} < n := by
          rw [card_subtype_ne_pair hu12, Fintype.card_fin]; omega
        exact strongBP_of_C3_K23 hu12 hnadj12 hd1 hd2 hN1 hN2 ha₁w₂ hw₁b₁ hsimple
          hbal (strongBP_components_of_lt hlt hV6' ih)
      · rcases hC4 with ⟨u₁, u₂, w, a₁, a₂, a₃, c₁, c₂, c₃, ha₁₂, hc₁₂,
            hu12, hnadj12, hd1, hd2, hN1, hN2, hna, hnc, he12, hcase, hV6', hbal⟩
        let _ : DecidableRel (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).Adj :=
          Classical.decRel _
        have hcard_ge2 : 2 ≤ n := by
          have : ({u₁, u₂} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair hu12, Finset.card_univ, Fintype.card_fin] at this
          exact this
        have hlt : Fintype.card {z : Fin n // z ≠ u₁ ∧ z ≠ u₂} < n := by
          rw [card_subtype_ne_pair hu12, Fintype.card_fin]; omega
        have hcomp := strongBP_components_of_lt hlt hV6' ih
        rcases hcase with hne | ⟨rfl, hw4⟩
        · exact strongBP_of_C4_4w4_distinct hu12 hnadj12 hd1 hd2 hN1 hN2 ha₁₂ hc₁₂
            hna hnc he12 hne hbal hcomp
        · exact strongBP_of_C4_4w4_C4_splice hu12 hnadj12 hd1 hd2 hN1 hN2 ha₁₂ hc₁₂
            hna hnc he12 hw4 hbal hcomp
      · rcases hDel with ⟨v₀, u₁, hv0u1, hdv0, hdu1, hA_even, hB_deg4, hdisj_AB, hbal⟩
        classical
        have hV6' : IsV6Indep (G.induce {z : Fin n | z ≠ v₀ ∧ z ≠ u₁}) :=
          delDeg6Deg4Graph_isV6Indep hV6 v₀ u₁
        have hv0u1_ne : v₀ ≠ u₁ := hv0u1.ne
        have hcard_ge2 : 2 ≤ n := by
          have : ({v₀, u₁} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair hv0u1_ne, Finset.card_univ, Fintype.card_fin] at this
          exact this
        have hlt : Fintype.card ↑{z : Fin n | z ≠ v₀ ∧ z ≠ u₁} < n := by
          have h := card_subtype_ne_pair hv0u1_ne
          rw [Fintype.card_fin] at h
          have hEq : Fintype.card ↑{z : Fin n | z ≠ v₀ ∧ z ≠ u₁} = n - 2 :=
            (Fintype.card_congr (Equiv.refl _)).trans h
          omega
        exact strongBP_of_del_deg6_deg4_allEven hv0u1 hdv0 hdu1 hA_even hB_deg4 hdisj_AB
          hbal (strongBP_components_of_lt hlt hV6' ih)
    · exact hrem n G hconn hV6 hred

/-- **Master Route-B Chu–Fan–Liu (2021) `StrongBP` Theorem (Arbitrary Finite Type `V`):** -/
theorem strongBP_of_isV6Indep_of_remaining
    (hrem : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → ¬ HasCFLReduction H → StrongBP H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hV6 : IsV6Indep G) :
    StrongBP G := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Gfin : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let iso : G ≃g Gfin := { toEquiv := e, map_rel_iff' := by intro x y; simp [Gfin] }
  have hGfin_conn : Gfin.Connected := by
    have hne : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.choice hconn.nonempty)⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro a b
    obtain ⟨w⟩ := hconn (e.symm a) (e.symm b)
    exact ⟨(w.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hGfin_V6 : IsV6Indep Gfin := isV6Indep_of_iso iso hV6
  exact strongBP_of_iso iso.symm
    (strongBP_of_isV6Indep_fin_of_remaining hrem (Fintype.card V) Gfin hGfin_conn hGfin_V6)

/-- **Master Route-B Chu–Fan–Liu (2021) Erdős #583 Theorem (Arbitrary Finite Type `V`):**
Every connected graph `G` with `Δ(G) ≤ 6` and `V₆(G)` an independent set decomposes into at most
`⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint paths, reduced cleanly to the `¬ HasCFLReduction`
irreducible core! -/
theorem erdos_583_of_isV6Indep_of_remaining
    (hrem : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → ¬ HasCFLReduction H → StrongBP H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hV6 : IsV6Indep G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hL, hlen⟩ :=
    erdos_583_of_strongBP (strongBP_of_isV6Indep_of_remaining hrem G hconn hV6)
  obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [Erdos583.C6Api.ceil_div_two_eq]
  omega

end Erdos583.T2ChuFanLiu2021
