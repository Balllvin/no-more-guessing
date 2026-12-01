import C6FanGeneral

/-!
# Erdős Problem 583 — Unconditional ALL-`Δ` `g ≤ 5` and Arbitrary `K₄`-Component Reductions (Coworker 6)

Zero `sorry`, zero warnings, strictly `[propext, Classical.choice, Quot.sound]`.
Works for **ARBITRARY maximum degree `Δ`** (both `H1` (`Δ ≤ 5`) and `H2` (`Δ ≥ 6`)!) and
**BOTH even and odd orders `n`** (without even requiring `G.Connected` for the core clean theorems!):

1. **Universal Localized Surplus Absorption (`absorb_uncovered_edge_of_nb_surplus`):**
   Generalizes `C6AllOdd.absorb_uncovered_edge`: given `PairwiseEdgeDisj L`, `G.Adj p y`,
   `s(p, y) ∉ edgeUnion L`, if the number of neighbors `v` of `p` in `G` with `endCount L v = 0`
   is strictly less than `endCount L y`, then `s(p, y)` can be absorbed into `L` with **ZERO new
   paths** (`L'.length = L.length`), `endCount L' p = endCount L p + 1`,
   `endCount L' y + 1 = endCount L y`, and all other `endCount`s unchanged!
2. **Universal `K_{1,3}` / `K₄` Component Peeling (`clean_absorb_K4_component`):**
   Peels ANY 4-vertex connected component `{a, b, c, d}` of `G[V_E]` with `a` adjacent to `b, c, d`
   (covering `K₄`, diamond `K₄ - e`, paw `K₃ + e`, and claw `K_{1,3}`!) with **ZERO new paths**,
   preserving `endCount` at every vertex outside `{a, b, c, d}` (and hence preserving `HasCleanAtTwo`)!
   Works for BOTH even and odd order, ALL `Δ`, connected or disconnected!
3. **Zero-Hypothesis `K₃` Peeling (`clean_absorb_K3_of_choose_two`):**
   Peels ANY isolated triangle component `{a, b, c}` of `G[V_E]` from `HasCleanAtTwo H a` without
   requiring `G.Connected` or any odd neighbor `z`!
4. **100% UNCONDITIONAL ALL-`Δ` `g ≤ 4` AND `g ≤ 5` (ZERO EXCEPTIONS!!):**
   - `clean_even_g_four_of_deg3_in_VE`: closes ALL even-order `g = 4` graphs where some even vertex
     has degree 3 in `G[V_E]` (including ALL `K₄`, ALL dense `K₄`, diamonds, paws, claws!).
   - `clean_even_g_le_four_uncond`: EVERY finite simple graph on even `n` with `g ≤ 4` (connected
     or disconnected, ALL `Δ`, ZERO exceptions!) has a clean path decomposition of size `≤ n / 2`!
   - `clean_of_g_le_five_uncond`: EVERY finite simple graph (EVEN OR ODD `n`, connected or
     disconnected, ALL `Δ`, ZERO exceptions!) with `g ≤ 5` has a clean path decomposition of size
     `≤ (n + 1) / 2`!
   - `erdos_583_of_g_le_four` & `erdos_583_of_g_le_five`: 100% unconditional Erdős #583 for ALL
     `g ≤ 5` across ALL `Δ` and ALL `n`!
5. **Arbitrary Disjoint `K₄` / `K_{1,3}` / Diamond / Paw Components (`IsK4StarReducibleTo`):**
   - `clean_of_K4s_plus_g_le_five` & `erdos_583_of_K4s_plus_g_le_five`
   - `clean_of_K4s_plus_diamondDeg2Reducible` & `erdos_583_of_K4s_plus_diamondDeg2Reducible`
   - `erdos_583_of_K4s_plus_triFreeCactus`
   - `clean_even_of_K4s_plus_K3_plus_indep` & `erdos_583_even_of_K4s_plus_K3_plus_indep`
-/

set_option linter.style.moduleDocstring false

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1SemiMatching
open Erdos583.C1OrderedEvenMatching
open Erdos583.C5PyberClean
open Erdos583.C1TriFreeUncond
open Erdos583.C6LovaszExtremal
open Erdos583.C6ExtremalExt
open Erdos583.C6FanTriangles
open Erdos583.C6FanGeneral

namespace Erdos583.C6UncondG4AndTriangles

/-! ### Section 1: Universal Localized Surplus Absorption Engine -/

/-- Helper: `IsFirstStepFrom Q p v w` implies `G.Adj p w`. -/
private lemma isFirstStepFrom_adj {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) : G.Adj p w := by
  rcases h with ⟨_, _, hadj, _, _, _, _, _⟩
  exact hadj

/-- Helper: extract a simple (injective) chain from `Relation.ReflTransGen R y u` by taking
minimal length! -/
private lemma exists_simple_chain_of_reflTransGen {V : Type*} (R : V → V → Prop) {y u : V}
    (h : Relation.ReflTransGen R y u) :
    ∃ (m : ℕ) (w : Fin (m + 1) → V),
      w 0 = y ∧ w (Fin.last m) = u ∧ Function.Injective w ∧
      ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
  classical
  -- First extract SOME finite chain of length `m`.
  have hex : ∃ m : ℕ, ∃ w : Fin (m + 1) → V,
      w 0 = y ∧ w (Fin.last m) = u ∧ ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
    induction h with
    | refl =>
      exact ⟨0, fun _ => y, rfl, rfl, fun i => i.elim0⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨m, w, hw0, hwl, hstep⟩
      let w' : Fin (m + 2) → V := fun k => if h : k.val < m + 1 then w ⟨k.val, h⟩ else c
      refine ⟨m + 1, w', ?_, ?_, ?_⟩
      · simp [w', hw0]
      · simp [w', Fin.last]
      · intro i
        by_cases hi : i.val < m
        · have h1 : w' i.castSucc = w ⟨i.val, by omega⟩ := by
            simp only [w', Fin.val_castSucc, show i.val < m + 1 by omega, ↓reduceDIte]
          have h2 : w' i.succ = w ⟨i.val + 1, by omega⟩ := by
            simp only [w', Fin.val_succ, show i.val + 1 < m + 1 by omega, ↓reduceDIte]
          rw [h1, h2]
          exact hstep ⟨i.val, hi⟩
        · have him : i.val = m := by omega
          have h1 : w' i.castSucc = w (Fin.last m) := by
            simp only [w', Fin.val_castSucc, him, Nat.lt_add_one, ↓reduceDIte]; rfl
          have h2 : w' i.succ = c := by simp [w', him]
          rw [h1, h2, hwl]
          exact hbc
  -- Take minimal `m`!
  let m := Nat.find hex
  obtain ⟨w, hw0, hwl, hstep⟩ := Nat.find_spec hex
  refine ⟨m, w, hw0, hwl, ?_, hstep⟩
  -- Any non-injective `w` can be shortcut to a strictly shorter chain, contradicting minimality!
  intro i j hij
  by_contra hne
  -- WLOG `i.val < j.val`
  have hshortcut : ∀ (a b : Fin (m + 1)), a.val < b.val → w a = w b → False := by
    intro a b hab hweq
    let d := b.val - a.val
    have hd_pos : 0 < d := by omega
    let m' := m - d
    have hm'_lt : m' < m := by omega
    let w' : Fin (m' + 1) → V := fun k =>
      if h : k.val ≤ a.val then w ⟨k.val, by omega⟩ else w ⟨k.val + d, by omega⟩
    have hw'0 : w' 0 = y := by
      simp only [w', Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact hw0
    have hw'l : w' (Fin.last m') = u := by
      simp only [w', Fin.val_last]
      by_cases h : m' ≤ a.val
      · have hma : m' = a.val := by omega
        have hbm : b.val = m := by omega
        have h1 : (⟨m', by omega⟩ : Fin (m + 1)) = a := by ext; exact hma
        have h2 : b = Fin.last m := by ext; exact hbm
        simp only [h, ↓reduceDIte, h1, hweq, h2]
        exact hwl
      · have h1 : (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [Fin.last]; omega
        simp only [h, ↓reduceDIte, h1]
        exact hwl
    have hw'step : ∀ k : Fin m', R (w' k.castSucc) (w' k.succ) := by
      intro k
      by_cases h1 : k.val + 1 ≤ a.val
      · have h0 : k.val ≤ a.val := by omega
        simp only [w', Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        exact hstep ⟨k.val, by omega⟩
      · by_cases h0 : k.val ≤ a.val
        · have hka : k.val = a.val := by omega
          have hLHS : w' k.castSucc = w b := by
            simp only [w', Fin.val_castSucc, h0, ↓reduceDIte]
            have : (⟨k.val, by omega⟩ : Fin (m + 1)) = a := by ext; exact hka
            rw [this, hweq]
          have hRHS : w' k.succ = w ⟨b.val + 1, by omega⟩ := by
            simp only [w', Fin.val_succ, h1, ↓reduceDIte]
            congr 1; ext; dsimp; omega
          rw [hLHS, hRHS]
          have hb_lt : b.val < m := by omega
          exact hstep ⟨b.val, hb_lt⟩
        · simp only [w', Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hkd : k.val + d < m := by omega
          have hst := hstep ⟨k.val + d, hkd⟩
          have heq_r : (⟨k.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨k.val + d, hkd⟩ : Fin m).succ := by
            ext; simp only [Fin.val_succ]; omega
          rw [heq_r]
          exact hst
    exact Nat.find_min hex hm'_lt ⟨w', hw'0, hw'l, hw'step⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hshortcut i j hlt hij
  · exact hshortcut j i hgt hij.symm

/-- Helper: express `endCount L v` as the cardinality of `{ib : Fin L.length × Bool | endV ib = v}`. -/
private lemma endCount_eq_card_endpoint_pairs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) :
    endCount L v =
      (Finset.univ.filter (fun ib : Fin L.length × Bool =>
        (if ib.2 then (L[ib.1.val]).snd else (L[ib.1.val]).fst) = v)).card := by
  classical
  unfold endCount
  -- Both sides equal `(Finset.univ.filter (fun i : Fin L.length => v = (L[i.val]).fst ∨ v = (L[i.val]).snd)).card`!
  have hL_count : L.countP (fun P => decide (v = P.fst ∨ v = P.snd)) =
      (Finset.univ.filter (fun i : Fin L.length => v = (L[i.val]).fst ∨ v = (L[i.val]).snd)).card := by
    induction L with
    | nil => simp
    | cons P rest ih =>
      rw [List.countP_cons, ih]
      -- Split `Fin (rest.length + 1)` into `0` and `Fin.succ`!
      let S := Finset.univ.filter (fun i : Fin (rest.length + 1) =>
        v = ((P :: rest)[i.val]).fst ∨ v = ((P :: rest)[i.val]).snd)
      let S' := Finset.univ.filter (fun i : Fin rest.length =>
        v = (rest[i.val]).fst ∨ v = (rest[i.val]).snd)
      have hcard_map : (S'.map ⟨Fin.succ, Fin.succ_injective _⟩).card = S'.card :=
        Finset.card_map _
      by_cases hP : v = P.fst ∨ v = P.snd
      · have hS_eq : S = insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [S, hP]
          · intro j; simp [S, S']
        rw [if_pos (decide_eq_true hP)]
        change S'.card + 1 = S.card
        rw [hS_eq, Finset.card_insert_of_notMem, hcard_map, Nat.add_comm]
        simp
      · have hS_eq : S = S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [S, hP]
          · intro j; simp [S, S']
        rw [if_neg (by simp [hP]), Nat.add_zero]
        change S'.card = S.card
        rw [hS_eq, hcard_map]
  rw [hL_count]
  -- Now exhibit a bijection between `{i : Fin L.length | v = fst ∨ v = snd}` and `{ib : Fin L.length × Bool | endV ib = v}`!
  refine Finset.card_bij
    (fun i _ => (i, decide (v = (L[i.val]).snd)))
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hs : v = (L[i.val]).snd
    · simp [hs]
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hi with h | h
      · exact h.symm
      · exact (hs h).elim
  · intro i₁ _ i₂ _ h
    exact (Prod.mk.inj h).1
  · intro ib hib
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hib
    refine ⟨ib.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h2 : ib.2
      · rw [h2] at hib; simp at hib; exact Or.inl hib.symm
      · rw [h2] at hib; simp at hib; exact Or.inr hib.symm
    · ext
      · rfl
      · cases h2 : ib.2
        · rw [h2] at hib; simp at hib
          have hne : (L[ib.1.val]).fst ≠ (L[ib.1.val]).snd := (L[ib.1.val]).ne_ends
          simp [show v ≠ (L[ib.1.val]).snd from hib ▸ hne]
        · rw [h2] at hib; simp at hib
          simp [hib.symm]

/-- Step-relation helper for `absorb_uncovered_edge_of_nb_surplus`: finds a sink reachable from `y`. -/
private lemma exists_sink_of_nb_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hsurp : (Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)).card < endCount L y) :
    let StepRel : V → V → Prop := fun u w =>
      ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ IsFirstStepFrom (L[i.val]) p u w
    let HasSink : V → Prop := fun u =>
      ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ p ∉ (L[i.val]).walk.support
    ∃ u : V, Relation.ReflTransGen StepRel y u ∧ HasSink u := by
  classical
  intro StepRel HasSink
  let R : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen StepRel y v)
  have hyR : y ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hR_ne_p : ∀ v ∈ R, v ≠ p := by
    intro v hv
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    induction hv with
    | refl => exact hpy.ne.symm
    | tail _ hstep _ =>
      rcases hstep with ⟨_, _, hfs⟩
      exact (isFirstStepFrom_ne hfs).1.symm
  have hR_adj_of_ne : ∀ v ∈ R, v ≠ y → G.Adj p v := by
    intro v hv hvy
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases Relation.ReflTransGen.cases_tail hv with rfl | ⟨u, _, hstep⟩
    · exact (hvy rfl).elim
    · rcases hstep with ⟨_, _, hfs⟩
      exact isFirstStepFrom_adj hfs
  by_contra hno_sink
  push Not at hno_sink
  let endV : Fin L.length × Bool → V := fun ib =>
    if ib.2 then (L[ib.1.val]).snd else (L[ib.1.val]).fst
  let E_R : Finset (Fin L.length × Bool) := Finset.univ.filter (fun ib => endV ib ∈ R)
  have hER_card : E_R.card = ∑ v ∈ R, endCount L v := by
    have hfib : E_R.card = ∑ v ∈ R, (E_R.filter (fun ib => endV ib = v)).card :=
      Finset.card_eq_sum_card_fiberwise (fun ib hib => (Finset.mem_filter.mp hib).2)
    rw [hfib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [endCount_eq_card_endpoint_pairs L v]
    congr 1; ext ib
    simp only [E_R, Finset.mem_filter, Finset.mem_univ, true_and, endV]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
  have hstep_ex : ∀ ib : {x // x ∈ E_R},
      ∃ w : {v // v ∈ R.erase y}, IsFirstStepFrom (L[ib.val.1.val]) p (endV ib.val) w.val := by
    intro ib
    have hvR : endV ib.val ∈ R := (Finset.mem_filter.mp ib.property).2
    have hend : endV ib.val = (L[ib.val.1.val]).fst ∨ endV ib.val = (L[ib.val.1.val]).snd := by
      cases h2 : ib.val.2 <;> simp [endV, h2]
    have hp_in : p ∈ (L[ib.val.1.val]).walk.support := by
      by_contra hnot_p
      exact hno_sink (endV ib.val) (Finset.mem_filter.mp hvR).2 ⟨ib.val.1, hend, hnot_p⟩
    have hne_p : p ≠ endV ib.val := (hR_ne_p _ hvR).symm
    obtain ⟨w, hfs⟩ := exists_isFirstStepFrom (L[ib.val.1.val]) hend hp_in hne_p
    have hwR : w ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hvR ⊢
      exact Relation.ReflTransGen.tail hvR ⟨ib.val.1, hend, hfs⟩
    have hwy : w ≠ y := by
      intro hwy; subst hwy
      have hm : s(p, w) ∈ (L[ib.val.1.val]).walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hfs
      exact hnot (Set.mem_iUnion₂.mpr ⟨L[ib.val.1.val], List.getElem_mem _, hm⟩)
    exact ⟨⟨w, Finset.mem_erase.mpr ⟨hwy, hwR⟩⟩, hfs⟩
  choose target htarget using hstep_ex
  have htarget_inj : Function.Injective target := by
    intro ib₁ ib₂ heq
    have hfs₁ := htarget ib₁
    have hfs₂ := htarget ib₂
    rw [heq] at hfs₁
    have hm₁ : s(p, (target ib₂).val) ∈ (L[ib₁.val.1.val]).walk.toSubgraph.edgeSet :=
      isFirstStepFrom_edge_mem hfs₁
    have hm₂ : s(p, (target ib₂).val) ∈ (L[ib₂.val.1.val]).walk.toSubgraph.edgeSet :=
      isFirstStepFrom_edge_mem hfs₂
    have hi_eq : ib₁.val.1 = ib₂.val.1 := by
      by_contra hne
      have hdisj : Disjoint (L[ib₁.val.1.val]).walk.toSubgraph.edgeSet
          (L[ib₂.val.1.val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL ib₁.val.1.val ib₂.val.1.val
            ib₁.val.1.isLt ib₂.val.1.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL ib₂.val.1.val ib₁.val.1.val
            ib₂.val.1.isLt ib₁.val.1.isLt hgt).symm
      exact Set.disjoint_left.mp hdisj hm₁ hm₂
    have hfs₁' : IsFirstStepFrom (L[ib₂.val.1.val]) p (endV ib₁.val) (target ib₂).val := by
      simpa [hi_eq] using hfs₁
    have hend_eq : endV ib₁.val = endV ib₂.val := isFirstStepFrom_same_path_eq hfs₁' hfs₂
    ext
    · exact congrArg Fin.val hi_eq
    · cases hb1 : ib₁.val.2 <;> cases hb2 : ib₂.val.2
      · rfl
      · simp only [endV, hb1, hb2, Bool.false_eq_true, ↓reduceIte, hi_eq] at hend_eq
        exact ((L[ib₂.val.1.val]).ne_ends hend_eq).elim
      · simp only [endV, hb1, hb2, Bool.false_eq_true, ↓reduceIte, hi_eq] at hend_eq
        exact ((L[ib₂.val.1.val]).ne_ends hend_eq.symm).elim
      · rfl
  have hupper : ∑ v ∈ R, endCount L v ≤ R.card - 1 := by
    have hc := Fintype.card_le_of_injective target htarget_inj
    simp only [Fintype.card_coe] at hc
    rw [← hER_card]
    calc E_R.card ≤ (R.erase y).card := hc
      _ = R.card - 1 := Finset.card_erase_of_mem hyR
  let Z_p := Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)
  let Z_R := R.filter (fun v : V => endCount L v = 0)
  have hZR_sub : Z_R ⊆ Z_p := by
    intro v hv
    simp only [Z_R, Finset.mem_filter] at hv
    have hvy : v ≠ y := by intro h; subst h; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hR_adj_of_ne v hv.1 hvy, hv.2⟩
  have hZR_lt : Z_R.card < endCount L y := lt_of_le_of_lt (Finset.card_le_card hZR_sub) hsurp
  have hy_not_ZR : y ∉ Z_R := by intro hm; simp only [Z_R, Finset.mem_filter] at hm; omega
  let R_pos := R \ insert y Z_R
  have hsub_ins : insert y Z_R ⊆ R := by
    intro v hv; simp only [Finset.mem_insert] at hv
    rcases hv with rfl | hv; exact hyR; exact (Finset.mem_filter.mp hv).1
  have hR_card_split : R_pos.card + (Z_R.card + 1) = R.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub_ins
    rw [Finset.card_insert_of_notMem hy_not_ZR] at h1; exact h1
  have hsum_ge_pos : R_pos.card ≤ ∑ v ∈ R_pos, endCount L v := by
    calc R_pos.card = ∑ _v ∈ R_pos, 1 := by simp
      _ ≤ ∑ v ∈ R_pos, endCount L v := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        simp only [R_pos, Finset.mem_sdiff, Finset.mem_insert, Z_R, Finset.mem_filter] at hv
        have hne0 : endCount L v ≠ 0 := fun h0 => hv.2 (Or.inr ⟨hv.1, h0⟩)
        omega
  have hdisj_y : Disjoint ({y} : Finset V) R_pos := by rw [Finset.disjoint_singleton_left]; simp [R_pos]
  have hsub_y_pos : {y} ∪ R_pos ⊆ R := by
    intro v hv; simp only [Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | hv; exact hyR; exact (Finset.mem_sdiff.mp hv).1
  have hlower : R.card ≤ ∑ v ∈ R, endCount L v := by
    have h1 : endCount L y + ∑ v ∈ R_pos, endCount L v ≤ ∑ v ∈ R, endCount L v := by
      have h2 := Finset.sum_le_sum_of_subset (f := fun v => endCount L v) hsub_y_pos
      rw [Finset.sum_union hdisj_y, Finset.sum_singleton] at h2; exact h2
    omega
  have hR_pos_card : 1 ≤ R.card := Finset.card_pos.mpr ⟨y, hyR⟩
  omega

/-- **Universal Localized Surplus Absorption Theorem (`absorb_uncovered_edge_of_nb_surplus`):**
Generalizes `C6AllOdd.absorb_uncovered_edge` to decompositions with zero-`endCount` vertices!
Given `PairwiseEdgeDisj L`, pivot `p`, neighbor `y` (`G.Adj p y`), uncovered edge
`s(p, y) ∉ edgeUnion L`, if the number of neighbors `v` of `p` in `G` with `endCount L v = 0` is
strictly less than `endCount L y`, then `s(p, y)` can be absorbed into `L` with **ZERO new paths**:
`L'.length = L.length`, `endCount L' p = endCount L p + 1`, `endCount L' y + 1 = endCount L y`,
and all other `endCount`s unchanged! -/
theorem absorb_uncovered_edge_of_nb_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hsurp : (Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)).card < endCount L y) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  classical
  let StepRel : V → V → Prop := fun u w =>
    ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ IsFirstStepFrom (L[i.val]) p u w
  obtain ⟨u, hreach, ⟨i_last, hu_end, hp_not_last⟩⟩ :=
    exists_sink_of_nb_surplus L hL p y hpy hnot hsurp
  obtain ⟨m, w, hw0, hwl, hw_inj, hw_step⟩ := exists_simple_chain_of_reflTransGen StepRel hreach
  have hw_ne_p : ∀ k : Fin (m + 1), w k ≠ p := by
    intro k
    by_cases hk : k.val = 0
    · have : k = 0 := Fin.ext hk; rw [this, hw0]; exact hpy.ne.symm
    · have hlt : k.val - 1 < m := by omega
      rcases hw_step ⟨k.val - 1, hlt⟩ with ⟨_, _, hfs⟩
      have hks : (⟨k.val - 1, hlt⟩ : Fin m).succ = k := by ext; simp only [Fin.val_succ]; omega
      rw [hks] at hfs
      exact (isFirstStepFrom_ne hfs).1.symm
  choose idx_step hend_step hfs_step using hw_step
  let idx : Fin (m + 1) → Fin L.length := fun k =>
    if h : k.val < m then idx_step ⟨k.val, h⟩ else i_last
  have hL_cast : ∀ i : Fin m, L[(idx i.castSucc).val] = L[(idx_step i).val] := fun i => by
    congr 1; simp [idx, i.isLt]
  have hL_last : L[(idx (Fin.last m)).val] = L[i_last.val] := by
    congr 1; simp [idx, Fin.last]
  have hw_ends : ∀ k : Fin (m + 1), w k = (L[idx k]).fst ∨ w k = (L[idx k]).snd := by
    intro k
    by_cases hk : k.val < m
    · let i : Fin m := ⟨k.val, hk⟩
      have hk_eq : k = i.castSucc := by ext; rfl
      rw [hk_eq]
      change w i.castSucc = (L[(idx i.castSucc).val]).fst ∨ w i.castSucc = (L[(idx i.castSucc).val]).snd
      rw [hL_cast i]; exact hend_step i
    · have hk_eq : k = Fin.last m := by ext; simp [Fin.last]; omega
      rw [hk_eq, hwl]
      change u = (L[(idx (Fin.last m)).val]).fst ∨ u = (L[(idx (Fin.last m)).val]).snd
      rw [hL_last]; exact hu_end
  have hpy' : G.Adj p (w 0) := by rwa [hw0]
  have hnot' : s(p, w 0) ∉ edgeUnion L := by rwa [hw0]
  have hsteps' : ∀ i : Fin m, IsFirstStepFrom (L[idx i.castSucc]) p (w i.castSucc) (w i.succ) := fun i => by
    change IsFirstStepFrom (L[(idx i.castSucc).val]) p (w i.castSucc) (w i.succ)
    rw [hL_cast i]; exact hfs_step i
  have hlast' : p ∉ (L[idx (Fin.last m)]).walk.support := by
    change p ∉ (L[(idx (Fin.last m)).val]).walk.support
    rw [hL_last]; exact hp_not_last
  obtain ⟨L', hL'_len, hL'_pd, hL'_u, hL'_p, hL'_w0, hL'_o⟩ :=
    absorb_chain m L hL p w idx hw_inj hw_ne_p hpy' hnot' hw_ends hsteps' hlast'
  rw [hw0] at hL'_u hL'_w0 hL'_o
  exact ⟨L', hL'_len, hL'_pd, hL'_u, hL'_p, hL'_w0, hL'_o⟩

/-! ### Section 2: Universal `K_{1,3}` / `K₄` Component Peeling (ALL `Δ`, Even & Odd!) -/

/-- Helper: adjacency in `delEdges G S`. -/
private lemma delEdges_adj_iff {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) (u v : V) :
    (delEdges G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ S := Iff.rfl

/-- Helper: exact degree drop when deleting the 3-edge star `{s(a, b), s(a, c), s(a, d)}`. -/
private lemma degree_delStar3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d : V} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    [DecidableRel (delEdges G {s(a, b), s(a, c), s(a, d)}).Adj] :
    let H := delEdges G {s(a, b), s(a, c), s(a, d)}
    H.degree a + 3 = G.degree a ∧
    H.degree b + 1 = G.degree b ∧
    H.degree c + 1 = G.degree c ∧
    H.degree d + 1 = G.degree d ∧
    (∀ v : V, v ≠ a → v ≠ b → v ≠ c → v ≠ d → H.degree v = G.degree v) := by
  classical
  let S : Set (Sym2 V) := {s(a, b), s(a, c), s(a, d)}
  let H := delEdges G S
  have hnb_a : G.neighborFinset a = H.neighborFinset a ∪ {b, c, d} := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      H, delEdges_adj_iff, S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · intro hav
      by_cases hvb : v = b; exact Or.inr (Or.inl hvb)
      by_cases hvc : v = c; exact Or.inr (Or.inr (Or.inl hvc))
      by_cases hvd : v = d; exact Or.inr (Or.inr (Or.inr hvd))
      left; refine ⟨hav, ?_⟩
      rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
      · exact hvb h
      · exact hab.ne h
      · exact hvc h
      · exact hac.ne h
      · exact hvd h
      · exact had.ne h
    · rintro (⟨hav, _⟩ | rfl | rfl | rfl)
      · exact hav
      · exact hab
      · exact hac
      · exact had
  have hdisj_a : Disjoint (H.neighborFinset a) {b, c, d} := by
    rw [Finset.disjoint_right]; intro v hv hm
    simp only [mem_neighborFinset, H, delEdges_adj_iff, S] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact hm.2 (by simp)
  have hcard3 : ({b, c, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hcd]
    simp [hbc, hbd]
  have hdeg_a : H.degree a + 3 = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_a,
      Finset.card_union_of_disjoint hdisj_a, hcard3]
  have hdeg_leaf : ∀ x : V, (x = b ∨ x = c ∨ x = d) → G.Adj a x → H.degree x + 1 = G.degree x := by
    intro x hx hax
    have hnb_x : G.neighborFinset x = insert a (H.neighborFinset x) := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_insert, H, delEdges_adj_iff, S,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · intro hxv
        by_cases hva : v = a; exact Or.inl hva
        right; refine ⟨hxv, ?_⟩
        rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)) <;>
          first | exact hax.ne h1.symm | exact hva h2
      · rintro (rfl | ⟨hxv, _⟩)
        · exact hax.symm
        · exact hxv
    have ha_not : a ∉ H.neighborFinset x := by
      simp only [mem_neighborFinset, H, delEdges_adj_iff, S, Set.mem_insert_iff, Set.mem_singleton_iff, not_and, not_not]
      intro _
      rcases hx with rfl | rfl | rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_x,
      Finset.card_insert_of_notMem ha_not, Nat.add_comm]
  refine ⟨hdeg_a, hdeg_leaf b (Or.inl rfl) hab, hdeg_leaf c (Or.inr (Or.inl rfl)) hac,
    hdeg_leaf d (Or.inr (Or.inr rfl)) had, ?_⟩
  intro v hva hvb hvc hvd
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  congr 1; ext w
  simp only [mem_neighborFinset, H, delEdges_adj_iff, S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · exact fun h => h.1
  · intro hvw; refine ⟨hvw, ?_⟩
    rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
    · exact hva h1
    · exact hvb h1
    · exact hva h1
    · exact hvc h1
    · exact hva h1
    · exact hvd h1

/-- Helper: `evenVerts (delEdges G {s(a, b), s(a, c), s(a, d)}) = (evenVerts G) \ {a, b, c, d}`. -/
lemma evenVerts_delStar3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d : V} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (hc_ev : Even (G.degree c)) (hd_ev : Even (G.degree d))
    [DecidableRel (delEdges G {s(a, b), s(a, c), s(a, d)}).Adj] :
    C1OrderedEvenMatching.evenVerts (delEdges G {s(a, b), s(a, c), s(a, d)}) =
      C1OrderedEvenMatching.evenVerts G \ {a, b, c, d} := by
  let H := delEdges G {s(a, b), s(a, c), s(a, d)}
  obtain ⟨hda, hdb, hdc, hdd, hdo⟩ := degree_delStar3 G hbc hbd hcd hab hac had
  ext v
  simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
  by_cases hva : v = a
  · subst hva; simp only [not_true_eq_false, false_and, and_false, iff_false]
    rw [Nat.not_even_iff_odd]; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
  · by_cases hvb : v = b
    · subst hvb; simp only [not_true_eq_false, false_and, and_false, iff_false]
      rw [Nat.not_even_iff_odd]; rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    · by_cases hvc : v = c
      · subst hvc; simp only [not_true_eq_false, false_and, and_false, iff_false]
        rw [Nat.not_even_iff_odd]; rcases hc_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · by_cases hvd : v = d
        · subst hvd; simp only [not_true_eq_false, and_false, iff_false]
          rw [Nat.not_even_iff_odd]; rcases hd_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        · rw [hdo v hva hvb hvc hvd]
          exact ⟨fun h => ⟨h, hva, hvb, hvc, hvd⟩, fun h => h.1⟩

/-- **Universal `K_{1,3}` / `K₄` Component Peeling Theorem (`clean_absorb_K4_component`):**
Works for **ALL `Δ`**, **BOTH even AND odd order**, connected or disconnected!
If `{a, b, c, d}` is a 4-vertex connected component of `G[V_E]` with `a` adjacent to `b, c, d`
(covering `K₄`, diamond `K₄ - e`, paw `K₃ + e`, and claw `K_{1,3}`!), then ANY clean path
decomposition `L₀` of `H = delEdges G {s(a, b), s(a, c), s(a, d)}` lifts to a clean path
decomposition `L₂` of `G` with the **EXACT SAME LENGTH** `L₂.length = L₀.length` AND
**UNCHANGED `endCount`** at every vertex outside `{a, b, c, d}`! -/
theorem clean_absorb_K4_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d : V}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (hc_ev : Even (G.degree c)) (hd_ev : Even (G.degree d))
    (hcomp : ∀ u ∈ ({a, b, c, d} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) →
      v ∈ ({a, b, c, d} : Finset V))
    [DecidableRel (delEdges G {s(a, b), s(a, c), s(a, d)}).Adj]
    {L₀ : List (PathPiece (delEdges G {s(a, b), s(a, c), s(a, d)}))}
    (hclean₀ : IsCleanDecomp (delEdges G {s(a, b), s(a, c), s(a, d)}) L₀) :
    ∃ L₂ : List (PathPiece G),
      IsCleanDecomp G L₂ ∧
      L₂.length = L₀.length ∧
      (∀ v : V, v ∉ ({a, b, c, d} : Finset V) → endCount L₂ v = endCount L₀ v) := by
  let S : Set (Sym2 V) := {s(a, b), s(a, c), s(a, d)}
  let H := delEdges G S
  obtain ⟨hda, hdb, hdc, hdd, hdo⟩ := degree_delStar3 G hbc hbd hcd hab hac had
  change H.degree a + 3 = G.degree a at hda
  change H.degree b + 1 = G.degree b at hdb
  change H.degree c + 1 = G.degree c at hdc
  change H.degree d + 1 = G.degree d at hdd
  change ∀ v : V, v ≠ a → v ≠ b → v ≠ c → v ≠ d → H.degree v = G.degree v at hdo
  have hH_odd_a : Odd (H.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
  have hH_odd_b : Odd (H.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_c : Odd (H.degree c) := by rcases hc_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_d : Odd (H.degree d) := by rcases hd_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_of_G_odd : ∀ v : V, Odd (G.degree v) → Odd (H.degree v) := by
    intro v hv
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ ha_ev)
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ hb_ev)
    have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ hc_ev)
    have hvd : v ≠ d := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ hd_ev)
    rwa [hdo v hva hvb hvc hvd]
  -- Map `L₀` into `G` via `H ≤ G`.
  let hle : H ≤ G := delEdges_le G S
  let L : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = G.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff, S]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  have hL_ec_one : ∀ v : V, (v ∈ ({a, b, c, d} : Finset V) ∨ Odd (G.degree v)) → endCount L v = 1 := by
    intro v hv; rw [hL_ec v]
    rcases hv with hv4 | hodd
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv4
      rcases hv4 with h | h | h | h <;> subst v
      · exact hclean₀.2.1 a hH_odd_a
      · exact hclean₀.2.1 b hH_odd_b
      · exact hclean₀.2.1 c hH_odd_c
      · exact hclean₀.2.1 d hH_odd_d
    · exact hclean₀.2.1 v (hH_odd_of_G_odd v hodd)
  -- Step 1: `phase1_absorb_subset` at pivot `a`, `B = {b, c, d}`, `k = 2`!
  let B : Finset V := {b, c, d}
  have hB_card : B.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hcd]; simp [hbc, hbd]
  have hB_adj : ∀ x ∈ B, G.Adj a x := by
    intro x hx; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact hab; exact hac; exact had
  have hB_not : ∀ x ∈ B, s(a, x) ∉ edgeUnion L := by
    intro x hx; rw [hL_u]; simp only [Set.mem_sdiff, S, Set.mem_insert_iff, Set.mem_singleton_iff, not_and, not_not]
    intro _
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hnb_a_pos : ∀ v : V, G.Adj a v → 1 ≤ endCount L v := by
    intro v hav
    rcases Nat.even_or_odd (G.degree v) with hev | hodd
    · have hv4 := hcomp a (by simp) v hav hev
      rw [hL_ec_one v (Or.inl hv4)]
    · rw [hL_ec_one v (Or.inr hodd)]
  obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ :=
    phase1_absorb_subset L hL_disj a B hB_adj hB_not hnb_a_pos 2 (by rw [hB_card])
  -- Extract the unique remaining vertex `d' ∈ B \ A`!
  have hBA_card : (B \ A).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA_sub
    omega
  obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hBA_card
  have hd'_mem : d' ∈ B \ A := by rw [hd'_eq]; exact Finset.mem_singleton_self d'
  have hd'_B : d' ∈ B := (Finset.mem_sdiff.mp hd'_mem).1
  have hd'_notA : d' ∉ A := (Finset.mem_sdiff.mp hd'_mem).2
  have ha_notB : a ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab.ne, hac.ne, had.ne⟩
  have ha_notA : a ∉ A := fun h => ha_notB (hA_sub h)
  have had' : G.Adj d' a := (hB_adj d' hd'_B).symm
  have hd'_not_L₁ : s(d', a) ∉ edgeUnion L₁ := by
    rw [hL₁_u, Sym2.eq_swap]; rintro (h | ⟨x, hxA, heq⟩)
    · exact hB_not d' hd'_B h
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
      · exact hd'_notA hxA
      · exact had'.ne h2
  have hL₁_eca_eq : endCount L₁ a = 3 := by
    rw [hL₁_eca, hL_ec_one a (Or.inl (by simp))]
  have hL₁_ecd'_eq : endCount L₁ d' = 1 := by
    rw [hL₁_ecO d' had'.ne hd'_notA, hL_ec_one d' (Or.inl (by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hd'_B ⊢
      rcases hd'_B with rfl | rfl | rfl <;> simp))]
  -- Step 2: `absorb_uncovered_edge_of_nb_surplus` at pivot `p = d'`, `y = a`!
  -- Every neighbor of `d'` in `G` with `endCount L₁ = 0` must lie in `A` (`|A| = 2 < 3 = endCount L₁ a`)!
  have hZ_sub_A : Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₁ v = 0) ⊆ A := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hvA
    by_cases hva : v = a
    · subst hva; omega
    · have hv_ec1 : endCount L v = 1 := by
        rcases Nat.even_or_odd (G.degree v) with hev | hodd
        · have hd'4 : d' ∈ ({a, b, c, d} : Finset V) := by
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at hd'_B ⊢
            rcases hd'_B with rfl | rfl | rfl <;> simp
          exact hL_ec_one v (Or.inl (hcomp d' hd'4 v hv.1 hev))
        · exact hL_ec_one v (Or.inr hodd)
      have := hL₁_ecO v hva hvA
      omega
  have hsurp : (Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₁ v = 0)).card < endCount L₁ a := by
    calc (Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₁ v = 0)).card
        ≤ A.card := Finset.card_le_card hZ_sub_A
      _ = 2 := hA_card
      _ < 3 := by omega
      _ = endCount L₁ a := hL₁_eca_eq.symm
  obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_ecd', hL₂_eca, hL₂_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj d' a had' hd'_not_L₁ hsurp
  -- Verify `edgeUnion L₂ = G.edgeSet`!
  have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
    rw [hL₂_u, hL₁_u, hL_u]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, S,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨heG, _⟩ | ⟨x, hxA, rfl⟩)
      · exact had'
      · exact heG
      · exact hB_adj x (hA_sub hxA)
    · intro heG
      by_cases heS : e = s(a, b) ∨ e = s(a, c) ∨ e = s(a, d)
      · have hexB : ∃ x ∈ B, e = s(a, x) := by
          rcases heS with rfl | rfl | rfl
          · exact ⟨b, by simp [B], rfl⟩
          · exact ⟨c, by simp [B], rfl⟩
          · exact ⟨d, by simp [B], rfl⟩
        rcases hexB with ⟨x, hxB, rfl⟩
        by_cases hxA : x ∈ A
        · exact Or.inr (Or.inr ⟨x, hxA, rfl⟩)
        · have hxd' : x = d' := by
            have hm : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
            rw [hd'_eq, Finset.mem_singleton] at hm; exact hm
          subst hxd'; exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl ⟨heG, heS⟩)
  -- Helper: `endCount L₂ v = endCount L₀ v` for all `v ∉ {a, b, c, d}`.
  have hL₂_out : ∀ v : V, v ∉ ({a, b, c, d} : Finset V) → endCount L₂ v = endCount L₀ v := by
    intro v hv4
    have hva : v ≠ a := fun h => hv4 (h ▸ by simp)
    have hvB : v ∉ B := fun h => hv4 (by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl <;> simp)
    have hvd' : v ≠ d' := fun h => hvB (h ▸ hd'_B)
    have hvA : v ∉ A := fun h => hvB (hA_sub h)
    rw [hL₂_ecO v hvd' hva, hL₁_ecO v hva hvA, hL_ec v]
  refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, by rw [hL₂_len, hL₁_len, hL_len], hL₂_out⟩
  · -- Odd vertices of `G` have `endCount L₂ v = 1`.
    intro v hv_odd
    have hv4 : v ∉ ({a, b, c, d} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev),
        fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev),
        fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev),
        fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hd_ev)⟩
    rw [hL₂_out v hv4]
    exact hclean₀.2.1 v (hH_odd_of_G_odd v hv_odd)
  · -- Even vertices of `G` have `endCount L₂ v = 0 ∨ endCount L₂ v = 2`.
    intro v hv_ev
    by_cases hv4 : v ∈ ({a, b, c, d} : Finset V)
    · by_cases hva : v = a
      · subst hva; right; omega
      · by_cases hvd' : v = d'
        · subst hvd'; right; omega
        · have hvB : v ∈ B := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv4
            simp only [B, Finset.mem_insert, Finset.mem_singleton]
            rcases hv4 with rfl | rfl | rfl | rfl
            · exact (hva rfl).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have hvA : v ∈ A := by
            by_contra hnotA
            have hm : v ∈ B \ A := Finset.mem_sdiff.mpr ⟨hvB, hnotA⟩
            rw [hd'_eq, Finset.mem_singleton] at hm
            exact hvd' hm
          left
          rw [hL₂_ecO v hvd' hva]
          have h1 := hL₁_ecA v hvA
          have h2 := hL_ec_one v (Or.inl hv4)
          omega
    · rw [hL₂_out v hv4]
      have hva : v ≠ a := fun h => hv4 (h ▸ by simp)
      have hvb : v ≠ b := fun h => hv4 (h ▸ by simp)
      have hvc : v ≠ c := fun h => hv4 (h ▸ by simp)
      have hvd : v ≠ d := fun h => hv4 (h ▸ by simp)
      exact hclean₀.2.2 v (by rwa [hdo v hva hvb hvc hvd])

/-- Corollary: `clean_absorb_K4_component` preserves `HasCleanAtTwo` at any even vertex
`z ∉ {a, b, c, d}`! -/
theorem clean_absorb_K4_component_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d z : V}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (hc_ev : Even (G.degree c)) (hd_ev : Even (G.degree d))
    (hcomp : ∀ u ∈ ({a, b, c, d} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) →
      v ∈ ({a, b, c, d} : Finset V))
    (hz_not4 : z ∉ ({a, b, c, d} : Finset V))
    [DecidableRel (delEdges G {s(a, b), s(a, c), s(a, d)}).Adj]
    (hH_two : HasCleanAtTwo (delEdges G {s(a, b), s(a, c), s(a, d)}) z) :
    HasCleanAtTwo G z := by
  let H := delEdges G {s(a, b), s(a, c), s(a, d)}
  obtain ⟨_, _, _, _, hdo⟩ := degree_delStar3 G hbc hbd hcd hab hac had
  have hza : z ≠ a := fun h => hz_not4 (h ▸ by simp)
  have hzb : z ≠ b := fun h => hz_not4 (h ▸ by simp)
  have hzc : z ≠ c := fun h => hz_not4 (h ▸ by simp)
  have hzd : z ≠ d := fun h => hz_not4 (h ▸ by simp)
  have hdeg_z : H.degree z = G.degree z := hdo z hza hzb hzc hzd
  obtain ⟨L₀, hclean₀, hcase⟩ := hH_two
  obtain ⟨L₂, hclean₂, hlen₂, hout₂⟩ :=
    clean_absorb_K4_component G hbc hbd hcd hab hac had ha_ev hb_ev hc_ev hd_ev hcomp hclean₀
  refine ⟨L₂, hclean₂, ?_⟩
  rcases hcase with ⟨hdeg0, hec0, hlen0⟩ | ⟨hdegp, hec2, hlen0⟩
  · left; exact ⟨hdeg_z ▸ hdeg0, by rw [hout₂ z hz_not4]; exact hec0, by rw [hlen₂]; exact hlen0⟩
  · right; exact ⟨hdeg_z ▸ hdegp, by rw [hout₂ z hz_not4]; exact hec2, by rw [hlen₂]; exact hlen0⟩

/-! ### Section 3: Zero-Hypothesis `K₃` Peeling + 100% UNCONDITIONAL `g ≤ 4` and `g ≤ 5` (ALL `Δ`!) -/

/-- Helper: exact degree drop when deleting the 2-edge star `{s(a, b), s(a, c)}`. -/
private lemma degree_delStar2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (hbc : b ≠ c) (hab : G.Adj a b) (hac : G.Adj a c)
    [DecidableRel (delEdges G {s(a, b), s(a, c)}).Adj] :
    let H := delEdges G {s(a, b), s(a, c)}
    H.degree a + 2 = G.degree a ∧
    H.degree b + 1 = G.degree b ∧
    H.degree c + 1 = G.degree c ∧
    (∀ v : V, v ≠ a → v ≠ b → v ≠ c → H.degree v = G.degree v) := by
  classical
  let S : Set (Sym2 V) := {s(a, b), s(a, c)}
  let H := delEdges G S
  have hnb_a : G.neighborFinset a = H.neighborFinset a ∪ {b, c} := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      H, delEdges_adj_iff, S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · intro hav
      by_cases hvb : v = b; exact Or.inr (Or.inl hvb)
      by_cases hvc : v = c; exact Or.inr (Or.inr hvc)
      left; refine ⟨hav, ?_⟩
      rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
      · exact hvb h
      · exact hab.ne h
      · exact hvc h
      · exact hac.ne h
    · rintro (⟨hav, _⟩ | rfl | rfl)
      · exact hav
      · exact hab
      · exact hac
  have hdisj_a : Disjoint (H.neighborFinset a) {b, c} := by
    rw [Finset.disjoint_right]; intro v hv hm
    simp only [mem_neighborFinset, H, delEdges_adj_iff, S] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact hm.2 (by simp)
  have hdeg_a : H.degree a + 2 = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_a,
      Finset.card_union_of_disjoint hdisj_a, Finset.card_pair hbc]
  have hdeg_leaf : ∀ x : V, (x = b ∨ x = c) → G.Adj a x → H.degree x + 1 = G.degree x := by
    intro x hx hax
    have hnb_x : G.neighborFinset x = insert a (H.neighborFinset x) := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_insert, H, delEdges_adj_iff, S,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · intro hxv
        by_cases hva : v = a; exact Or.inl hva
        right; refine ⟨hxv, ?_⟩
        rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)) <;>
          first | exact hax.ne h1.symm | exact hva h2
      · rintro (rfl | ⟨hxv, _⟩)
        · exact hax.symm
        · exact hxv
    have ha_not : a ∉ H.neighborFinset x := by
      simp only [mem_neighborFinset, H, delEdges_adj_iff, S, Set.mem_insert_iff, Set.mem_singleton_iff, not_and, not_not]
      intro _
      rcases hx with rfl | rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr Sym2.eq_swap
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_x,
      Finset.card_insert_of_notMem ha_not, Nat.add_comm]
  refine ⟨hdeg_a, hdeg_leaf b (Or.inl rfl) hab, hdeg_leaf c (Or.inr rfl) hac, ?_⟩
  intro v hva hvb hvc
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  congr 1; ext w
  simp only [mem_neighborFinset, H, delEdges_adj_iff, S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · exact fun h => h.1
  · intro hvw; refine ⟨hvw, ?_⟩
    rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
    · exact hva h1
    · exact hvb h1
    · exact hva h1
    · exact hvc h1

/-- **Zero-Hypothesis `K₃` Peeling Theorem (`clean_absorb_K3_of_choose_two`):**
Works for **ALL `Δ`** and **WITHOUT `G.Connected` or any odd neighbor `z`**!
If `{a, b, c}` is a 3-vertex connected component of `G[V_E]` with `a` adjacent to `b` and `c`,
and `H = delEdges G {s(a, b), s(a, c)}` satisfies `HasCleanAtTwo H a`, then `G` admits a clean
pure path decomposition of size `≤ Fintype.card V / 2`! -/
theorem clean_absorb_K3_of_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (hbc : b ≠ c) (hab : G.Adj a b) (hac : G.Adj a c)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b)) (hc_ev : Even (G.degree c))
    (hcomp : ∀ u ∈ ({a, b, c} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) →
      v ∈ ({a, b, c} : Finset V))
    [DecidableRel (delEdges G {s(a, b), s(a, c)}).Adj]
    (hH_two : HasCleanAtTwo (delEdges G {s(a, b), s(a, c)}) a) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  let S : Set (Sym2 V) := {s(a, b), s(a, c)}
  let H := delEdges G S
  obtain ⟨hda, hdb, hdc, hdo⟩ := degree_delStar2 G hbc hab hac
  change H.degree a + 2 = G.degree a at hda
  change H.degree b + 1 = G.degree b at hdb
  change H.degree c + 1 = G.degree c at hdc
  change ∀ v : V, v ≠ a → v ≠ b → v ≠ c → H.degree v = G.degree v at hdo
  have hH_ev_a : Even (H.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_b : Odd (H.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_c : Odd (H.degree c) := by rcases hc_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_of_G_odd : ∀ v : V, Odd (G.degree v) → Odd (H.degree v) := by
    intro v hv
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ ha_ev)
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ hb_ev)
    have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ hc_ev)
    rwa [hdo v hva hvb hvc]
  obtain ⟨L₀, hclean₀, hcase⟩ := hH_two
  let hle : H ≤ G := delEdges_le G S
  let L : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = G.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff, S]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  rcases hcase with ⟨hdeg0, hlen_spare⟩ | ⟨_, hL₀_eca2, hlen_le⟩
  · -- Case 1: `H.degree a = 0` and we have a spare path slot (`L₀.length + 1 ≤ n / 2`)!
    -- Just add the 2-edge path `P = (b - a - c)`!
    let wP : G.Walk b c := Walk.cons hab.symm (Walk.cons hac Walk.nil)
    have hwP_path : wP.IsPath := by
      rw [Walk.isPath_def]
      simp [wP, hab.ne.symm, hbc, hac.ne]
    let P : PathPiece G := ⟨b, c, wP, hwP_path, hbc⟩
    have hP_edge : P.walk.toSubgraph.edgeSet = S := by
      ext e
      simp only [P, wP, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, S, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [Sym2.eq_swap (a := b) (b := a)]
    have hL_disj_P : PairwiseEdgeDisj (P :: L) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, hL_disj⟩
      rw [hP_edge, Set.disjoint_left]; intro e heS heQ
      have hm : e ∈ G.edgeSet \ S := hL_u ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      exact hm.2 heS
    have hL_edge_P : edgeUnion (P :: L) = G.edgeSet := by
      rw [edgeUnion_cons, hP_edge, hL_u, Set.union_comm, Set.sdiff_union_of_subset]
      intro e he; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl; exact hab; exact hac
    have hL₀_eca0 : endCount L₀ a = 0 := by
      unfold endCount; rw [List.countP_eq_zero]
      intro Q _ hdec; rw [decide_eq_true_iff] at hdec
      have hwalk_adj : ∀ {u v : V} (p : H.Walk u v), u ≠ v → ∃ w, H.Adj u w := by
        intro u v p hne; cases p with
        | nil => exact (hne rfl).elim
        | cons hadj _ => exact ⟨_, hadj⟩
      have hdeg_pos : 1 ≤ H.degree a := by
        have hstep : ∃ w, H.Adj a w := by
          rcases hdec with ha_eq | ha_eq
          · obtain ⟨w, hw⟩ := hwalk_adj Q.walk Q.ne_ends
            exact ⟨w, ha_eq ▸ hw⟩
          · obtain ⟨w, hw⟩ := hwalk_adj Q.walk.reverse Q.ne_ends.symm
            exact ⟨w, ha_eq ▸ hw⟩
        rcases hstep with ⟨w, haw⟩
        rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset H a w).mpr haw⟩
      change H.degree a = 0 at hdeg0
      omega
    refine ⟨P :: L, ⟨⟨hL_disj_P, hL_edge_P⟩, ?_, ?_⟩, by simp [hL_len]; omega⟩
    · intro v hv_odd
      have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
      have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
      have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev)
      rw [endCount_cons, if_neg (by simp [P, hvb, hvc]), zero_add, hL_ec v]
      exact hclean₀.2.1 v (hH_odd_of_G_odd v hv_odd)
    · intro v hv_ev
      by_cases hva : v = a
      · subst v; left
        rw [endCount_cons, if_neg (by simp [P, hab.ne, hac.ne]), zero_add, hL_ec a, hL₀_eca0]
      · by_cases hvb : v = b
        · subst v; right
          rw [endCount_cons, if_pos (by simp [P]), hL_ec b, hclean₀.2.1 b hH_odd_b]
        · by_cases hvc : v = c
          · subst v; right
            rw [endCount_cons, if_pos (by simp [P]), hL_ec c, hclean₀.2.1 c hH_odd_c]
          · rw [endCount_cons, if_neg (by simp [P, hvb, hvc]), zero_add, hL_ec v]
            exact hclean₀.2.2 v (by rwa [hdo v hva hvb hvc])
  · -- Case 2: `endCount L₀ a = 2`! Absorb `s(a, b)` at `p = a`, then `s(c, a)` at `p = c`!
    have hL_eca : endCount L a = 2 := by rw [hL_ec a, hL₀_eca2]
    have hL_ecb : endCount L b = 1 := by rw [hL_ec b, hclean₀.2.1 b hH_odd_b]
    have hL_ecc : endCount L c = 1 := by rw [hL_ec c, hclean₀.2.1 c hH_odd_c]
    have hL_ec_odd : ∀ v : V, Odd (G.degree v) → endCount L v = 1 := fun v hv => by
      rw [hL_ec v]; exact hclean₀.2.1 v (hH_odd_of_G_odd v hv)
    -- Step A: Absorb `s(a, b)` with `p = a, y = b` (`Z_a = ∅`, `0 < 1 = endCount L b`)!
    have hZa_empty : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L v = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro v _ ⟨hav, h0⟩
      rcases Nat.even_or_odd (G.degree v) with hev | hodd
      · have hv3 := hcomp a (by simp) v hav hev
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases hv3 with rfl | rfl | rfl <;> omega
      · have := hL_ec_odd v hodd; omega
    have hab_not : s(a, b) ∉ edgeUnion L := by rw [hL_u]; simp [S]
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecb, hL₁_ecO⟩ :=
      absorb_uncovered_edge_of_nb_surplus L hL_disj a b hab hab_not (by rw [hZa_empty]; simp [hL_ecb])
    -- Step B: Absorb `s(c, a)` with `p = c, y = a` (`Z_c ⊆ {b}`, `|Z_c| ≤ 1 < 3 = endCount L₁ a`)!
    have hca_not : s(c, a) ∉ edgeUnion L₁ := by
      rw [hL₁_u, hL_u, Set.mem_insert_iff, Sym2.eq_swap]; rintro (h | h)
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨_, hcb⟩ | ⟨hab_eq, _⟩
        · exact hbc hcb.symm
        · exact hab.ne hab_eq
      · exact h.2 (by simp [S])
    have hZc_sub : Finset.univ.filter (fun v : V => G.Adj c v ∧ endCount L₁ v = 0) ⊆ {b} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_singleton]
      by_contra hvb
      by_cases hva : v = a
      · subst v; omega
      · rw [hL₁_ecO v hva hvb] at hv
        rcases Nat.even_or_odd (G.degree v) with hev | hodd
        · have hv3 := hcomp c (by simp) v hv.1 hev
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
          rcases hv3 with rfl | rfl | rfl
          · exact hva rfl
          · exact hvb rfl
          · exact hv.1.ne rfl
        · have := hL_ec_odd v hodd; omega
    have hsurp_c : (Finset.univ.filter (fun v : V => G.Adj c v ∧ endCount L₁ v = 0)).card < endCount L₁ a := by
      calc (Finset.univ.filter (fun v : V => G.Adj c v ∧ endCount L₁ v = 0)).card
          ≤ ({b} : Finset V).card := Finset.card_le_card hZc_sub
        _ = 1 := Finset.card_singleton b
        _ < 3 := by omega
        _ = endCount L₁ a := by omega
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_ecc, hL₂_eca, hL₂_ecO⟩ :=
      absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj c a hac.symm hca_not hsurp_c
    have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
      rw [hL₂_u, hL₁_u, hL_u]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_sdiff, S, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | ⟨heG, _⟩)
        · exact hac.symm
        · exact hab
        · exact heG
      · intro heG
        by_cases h1 : e = s(a, b)
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : e = s(a, c)
          · exact Or.inl (h2.trans Sym2.eq_swap)
          · exact Or.inr (Or.inr ⟨heG, by tauto⟩)
    refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, by rw [hL₂_len, hL₁_len, hL_len]; exact hlen_le⟩
    · intro v hv_odd
      have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
      have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
      have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev)
      rw [hL₂_ecO v hvc hva, hL₁_ecO v hva hvb]
      exact hL_ec_odd v hv_odd
    · intro v hv_ev
      by_cases hva : v = a
      · subst v; right; omega
      · by_cases hvc : v = c
        · subst v; right
          have h1 := hL₁_ecO c hac.ne.symm hbc.symm
          omega
        · by_cases hvb : v = b
          · subst v; left
            rw [hL₂_ecO b hbc hab.ne.symm]; omega
          · rw [hL₂_ecO v hvc hva, hL₁_ecO v hva hvb, hL_ec v]
            exact hclean₀.2.2 v (by rwa [hdo v hva hvb hvc])

/-- **ALL-`Δ` Even-Order `g = 4` with a Degree-3 Even Vertex (`clean_even_g_four_of_deg3_in_VE`):**
Closes ALL `K₄` (including dense `K₄`!), diamonds, paws, and claws in `G[V_E]` — **WITHOUT
`G.Connected`**!! -/
theorem clean_even_g_four_of_deg3_in_VE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d : V} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d})
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hev_of : ∀ v ∈ ({a, b, c, d} : Finset V), Even (G.degree v) := by
    intro v hv; rw [← heq] at hv; exact (Finset.mem_filter.mp hv).2
  have ha_ev := hev_of a (by simp)
  have hb_ev := hev_of b (by simp)
  have hc_ev := hev_of c (by simp)
  have hd_ev := hev_of d (by simp)
  let H := delEdges G {s(a, b), s(a, c), s(a, d)}
  have hH_ev_empty : C1OrderedEvenMatching.evenVerts H = ∅ := by
    rw [evenVerts_delStar3 G hbc hbd hcd hab hac had ha_ev hb_ev hc_ev hd_ev, heq, Finset.sdiff_self]
  have hH_odd : ∀ v : V, Odd (H.degree v) := by
    intro v
    rw [← Nat.not_even_iff_odd]
    intro hev
    have hm : v ∈ C1OrderedEvenMatching.evenVerts H := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩
    rw [hH_ev_empty] at hm
    exact Finset.notMem_empty v hm
  obtain ⟨L₀, hL₀_dec, hL₀_len, hL₀_ec⟩ := lovasz_all_odd_list H hH_odd
  have hclean₀ : IsCleanDecomp H L₀ :=
    ⟨hL₀_dec, fun v _ => hL₀_ec v, fun v hv => ((Nat.not_even_iff_odd.mpr (hH_odd v)) hv).elim⟩
  have hcomp : ∀ u ∈ ({a, b, c, d} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) →
      v ∈ ({a, b, c, d} : Finset V) := by
    intro _ _ v _ hv_ev
    rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
  obtain ⟨L₂, hclean₂, hlen₂, _⟩ :=
    clean_absorb_K4_component G hbc hbd hcd hab hac had ha_ev hb_ev hc_ev hd_ev hcomp hclean₀
  exact ⟨L₂, hclean₂, by omega⟩

/-- Helper: every vertex in the support of a positive-length walk is incident to some edge of the walk. -/
private lemma walk_exists_edge_of_mem_support {V : Type*} {F : SimpleGraph V}
    {u w : V} (p : F.Walk u w) (hpos : 0 < p.length) {x : V} (hx : x ∈ p.support) :
    ∃ e ∈ p.edges, x ∈ e := by
  induction p with
  | nil => simp at hpos
  | @cons x₁ x₂ x₃ h12 rest ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with h | hrest
    · exact ⟨s(x₁, x₂), by rw [Walk.edges_cons]; exact List.mem_cons_self, h ▸ Sym2.mem_mk_left _ _⟩
    · cases rest with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hrest
        exact ⟨s(x₁, x₂), by rw [Walk.edges_cons]; exact List.mem_cons_self, hrest ▸ Sym2.mem_mk_right _ _⟩
      | cons h23 rest' =>
        obtain ⟨e, he, hxe⟩ := ih (by simp) hrest
        exact ⟨e, by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he, hxe⟩

/-- Helper: on an even number of vertices, the number of even-degree vertices is even (handshaking). -/
private lemma even_card_evenVerts_of_even_card' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V)) :
    Even (C1OrderedEvenMatching.evenVerts G).card := by
  classical
  have hsum : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨G.edgeFinset.card, by omega⟩
  have hodd_card : Even (Finset.univ.filter (fun v : V => Odd (G.degree v))).card := by
    have hmod : (∑ v : V, G.degree v) % 2 =
        (Finset.univ.filter (fun v : V => Odd (G.degree v))).card % 2 := by
      have h1 : ∀ S : Finset V, (∑ v ∈ S, G.degree v) % 2 = (S.filter (fun v => Odd (G.degree v))).card % 2 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.filter_insert]
          by_cases hxo : Odd (G.degree x)
          · rw [if_pos hxo, Finset.card_insert_of_notMem (by simp [hx])]
            rcases hxo with ⟨k, hk⟩; omega
          · rw [if_neg hxo]
            have hxe : Even (G.degree x) := Nat.not_odd_iff_even.mp hxo
            rcases hxe with ⟨k, hk⟩; omega
      exact h1 Finset.univ
    rcases hsum with ⟨k, hk⟩
    exact Nat.even_iff.mpr (by omega)
  have hpart : (C1OrderedEvenMatching.evenVerts G).card +
      (Finset.univ.filter (fun v : V => Odd (G.degree v))).card = Fintype.card V := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v : V => Even (G.degree v))
    rw [Finset.card_univ] at h1
    have heq_f : Finset.univ.filter (fun v : V => ¬Even (G.degree v)) =
        Finset.univ.filter (fun v : V => Odd (G.degree v)) := by
      ext v; simp [Nat.not_even_iff_odd]
    rw [heq_f] at h1; exact h1
  rcases heven with ⟨a, ha⟩
  rcases hodd_card with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

/-- Helper: if `G` has 4 even vertices `{a, b, c, d}`, NO vertex of degree 3 in `G[V_E]`, and NO
triangle in `G[V_E]`, then `evenSubgraph G` is `IsDiamondDeg2Reducible` (it is a forest or `C₄`)! -/
private lemma isDiamondDeg2Reducible_of_four_no_deg3_no_tri {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d : V} (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d})
    (hno_tri : ∀ x y z : V, (evenSubgraph G).Adj x y → (evenSubgraph G).Adj y z →
      ¬(evenSubgraph G).Adj z x) :
    IsDiamondDeg2Reducible (evenSubgraph G) := by
  classical
  refine isDiamondDeg2Reducible_of_isDeg2Reducible
    (isDeg2Reducible_of_triangleFreeCactus (evenSubgraph G) ?_ hno_tri)
  have hmem4 : ∀ {x y : V}, (evenSubgraph G).Adj x y → x ∈ ({a, b, c, d} : Finset V) ∧ y ∈ ({a, b, c, d} : Finset V) := by
    intro x y hxy
    rw [← heq]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy.2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.2.2⟩⟩
  intro u₁ u₂ cy₁ cy₂ hc₁ hc₂ _
  have hcyc_all_edges : ∀ {u : V} (cy : (evenSubgraph G).Walk u u), cy.IsCycle →
      ∀ x y : V, (evenSubgraph G).Adj x y → s(x, y) ∈ cy.edges := by
    intro u cy hc
    have hge3 : 3 ≤ cy.length := hc.three_le_length
    have hsupp_sub : cy.support.tail.toFinset ⊆ ({a, b, c, d} : Finset V) := by
      intro v hv
      rw [List.mem_toFinset] at hv
      have hvm : v ∈ cy.support := List.mem_of_mem_tail hv
      obtain ⟨e, he_in, hv_e⟩ := walk_exists_edge_of_mem_support cy (by omega) hvm
      rcases Sym2.mem_iff_exists.mp hv_e with ⟨z, rfl⟩
      exact (hmem4 (Walk.adj_of_mem_edges cy he_in)).1
    have hnodup : cy.support.tail.Nodup := hc.support_nodup
    have hlen_tail : cy.support.tail.length = cy.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hle4 : cy.length ≤ 4 := by
      calc cy.length = cy.support.tail.length := hlen_tail.symm
        _ = cy.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ ({a, b, c, d} : Finset V).card := Finset.card_le_card hsupp_sub
        _ ≤ 4 := by
          calc ({a, b, c, d} : Finset V).card
              ≤ ({b, c, d} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c, d} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({d} : Finset V).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = 4 := by simp
    have hne3 : cy.length ≠ 3 := by
      intro h3
      cases hc0 : cy with
      | nil => simp [hc0] at h3
      | @cons _ v₁ _ h01 r1 =>
        cases hr1 : r1 with
        | nil => simp [hc0, hr1] at h3
        | @cons _ v₂ _ h12 r2 =>
          cases hr2 : r2 with
          | nil => simp [hc0, hr1, hr2] at h3
          | @cons _ v₃ _ h23 r3 =>
            cases hr3 : r3 with
            | nil => exact hno_tri u v₁ v₂ h01 h12 h23
            | cons _ _ => simp [hc0, hr1, hr2, hr3] at h3
    have hlen4 : cy.length = 4 := by omega
    cases hc0 : cy with
    | nil => simp [hc0] at hlen4
    | @cons _ v₁ _ h01 r1 =>
      cases hr1 : r1 with
      | nil => simp [hc0, hr1] at hlen4
      | @cons _ v₂ _ h12 r2 =>
        cases hr2 : r2 with
        | nil => simp [hc0, hr1, hr2] at hlen4
        | @cons _ v₃ _ h23 r3 =>
          cases hr3 : r3 with
          | nil => simp [hc0, hr1, hr2, hr3] at hlen4
          | @cons _ v₄ _ h34 r4 =>
            cases hr4 : r4 with
            | cons _ _ => simp [hc0, hr1, hr2, hr3, hr4] at hlen4
            | nil =>
              have hcard4 : ({a, b, c, d} : Finset V).card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd_ne]
                · simp [hbc_ne, hbd_ne]
                · simp [hab_ne, hac_ne, had_ne]
              have heq_set : cy.support.tail.toFinset = {a, b, c, d} := by
                apply Finset.eq_of_subset_of_card_le hsupp_sub
                rw [List.toFinset_card_of_nodup hnodup, hlen_tail, hlen4, hcard4]
              have hv_all : ∀ w ∈ ({a, b, c, d} : Finset V), w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = u := by
                intro w hw
                rw [← heq_set, List.mem_toFinset, hc0, hr1, hr2, hr3, hr4] at hw
                simpa using hw
              intro x y hxy
              have hx4 := hv_all x (hmem4 hxy).1
              have hy4 := hv_all y (hmem4 hxy).2
              simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
              rcases hx4 with hx | hx | hx | hx <;> subst x <;> rcases hy4 with hy | hy | hy | hy <;> subst y
              · exact (hxy.ne rfl).elim
              · exact Or.inr (Or.inl rfl)
              · exact (hno_tri v₁ v₂ v₃ h12 h23 hxy.symm).elim
              · exact Or.inl Sym2.eq_swap
              · exact Or.inr (Or.inl Sym2.eq_swap)
              · exact (hxy.ne rfl).elim
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact (hno_tri u v₁ v₂ h01 h12 hxy).elim
              · exact (hno_tri v₁ v₂ v₃ h12 h23 hxy).elim
              · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
              · exact (hxy.ne rfl).elim
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inl rfl
              · exact (hno_tri u v₁ v₂ h01 h12 hxy.symm).elim
              · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
              · exact (hxy.ne rfl).elim
  ext e
  simp only [Walk.mem_edges_toSubgraph]
  induction e using Sym2.ind with
  | _ x y =>
    constructor
    · intro he1; exact hcyc_all_edges cy₂ hc₂ x y (Walk.adj_of_mem_edges cy₁ he1)
    · intro he2; exact hcyc_all_edges cy₁ hc₁ x y (Walk.adj_of_mem_edges cy₂ he2)

/-- **100% UNCONDITIONAL ALL-`Δ` Even-Order `g ≤ 4` Theorem (`clean_even_g_le_four_uncond`):**
For **EVERY** finite simple graph `G` (connected OR disconnected, ARBITRARY `Δ`, ZERO exceptions!)
on an even number of vertices with `(evenVerts G).card ≤ 4`, `G` admits a **clean** pure path
decomposition of size `≤ Fintype.card V / 2`! -/
theorem clean_even_g_le_four_uncond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    (hg4 : (C1OrderedEvenMatching.evenVerts G).card ≤ 4) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hg_ev : Even (C1OrderedEvenMatching.evenVerts G).card :=
    even_card_evenVerts_of_even_card' G heven
  by_cases hg2 : (C1OrderedEvenMatching.evenVerts G).card ≤ 2
  · -- `g ∈ {0, 2}`: `G[V_E]` is a forest (≤ 2 vertices → acyclic)!
    exact pyber_1996_clean G (by
      intro v c hc
      have hge3 : 3 ≤ c.length := hc.three_le_length
      have hsub : c.support.tail.toFinset ⊆ C1OrderedEvenMatching.evenVerts G := by
        intro u hu
        rw [List.mem_toFinset] at hu
        have hm : u ∈ c.support := List.mem_of_mem_tail hu
        obtain ⟨e, he_in, hu_e⟩ := walk_exists_edge_of_mem_support c (by omega) hm
        rcases Sym2.mem_iff_exists.mp hu_e with ⟨z, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Walk.adj_of_mem_edges c he_in).2.1⟩
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support] at hcard
      omega)
  · -- `g = 4`: extract the 4 distinct even vertices `{a, b, c, d}`!
    have hg_eq4 : (C1OrderedEvenMatching.evenVerts G).card = 4 := by
      rcases hg_ev with ⟨k, hk⟩; omega
    obtain ⟨a, ha, S3, hS3_card, ha_notS3, heq4a⟩ :
        ∃ a ∈ C1OrderedEvenMatching.evenVerts G, ∃ S3 : Finset V,
          S3.card = 3 ∧ a ∉ S3 ∧ C1OrderedEvenMatching.evenVerts G = insert a S3 := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (C1OrderedEvenMatching.evenVerts G).card)
      refine ⟨a, ha, (C1OrderedEvenMatching.evenVerts G).erase a, ?_, Finset.notMem_erase a _,
        (Finset.insert_erase ha).symm⟩
      rw [Finset.card_erase_of_mem ha, hg_eq4]
    obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd, hS3_eq⟩ :
        ∃ b c d : V, b ∈ S3 ∧ c ∈ S3 ∧ d ∈ S3 ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ S3 = {b, c, d} := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S3.card)
      have h2 : (S3.erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hS3_card]
      obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp h2
      have hbc : b ≠ c := fun h => by
        subst h; have hm : b ∈ S3.erase b := by rw [hcd_eq]; simp
        exact (Finset.mem_erase.mp hm).1 rfl
      have hbd : b ≠ d := fun h => by
        subst h; have hm : b ∈ S3.erase b := by rw [hcd_eq]; simp
        exact (Finset.mem_erase.mp hm).1 rfl
      have hc3 : c ∈ S3 := (Finset.mem_erase.mp (hcd_eq ▸ Finset.mem_insert_self c _)).2
      have hd3 : d ∈ S3 := (Finset.mem_erase.mp (hcd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).2
      refine ⟨b, c, d, hb, hc3, hd3, hbc, hbd, hcd, ?_⟩
      rw [← Finset.insert_erase hb, hcd_eq]
    have hab_ne : a ≠ b := fun h => ha_notS3 (h ▸ hb)
    have hac_ne : a ≠ c := fun h => ha_notS3 (h ▸ hc)
    have had_ne : a ≠ d := fun h => ha_notS3 (h ▸ hd)
    have heq4 : C1OrderedEvenMatching.evenVerts G = {a, b, c, d} := by rw [heq4a, hS3_eq]
    -- Case 1: Some vertex of `{a, b, c, d}` is adjacent to the other 3!
    by_cases hda : G.Adj a b ∧ G.Adj a c ∧ G.Adj a d
    · exact clean_even_g_four_of_deg3_in_VE G hbc hbd hcd heq4 hda.1 hda.2.1 hda.2.2
    · by_cases hdb : G.Adj b a ∧ G.Adj b c ∧ G.Adj b d
      · refine clean_even_g_four_of_deg3_in_VE G hac_ne had_ne hcd ?_ hdb.1 hdb.2.1 hdb.2.2
        rw [heq4]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
          fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
      · by_cases hdc : G.Adj c a ∧ G.Adj c b ∧ G.Adj c d
        · refine clean_even_g_four_of_deg3_in_VE G hab_ne had_ne hbd ?_ hdc.1 hdc.2.1 hdc.2.2
          rw [heq4]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
            fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
        · by_cases hdd : G.Adj d a ∧ G.Adj d b ∧ G.Adj d c
          · refine clean_even_g_four_of_deg3_in_VE G hab_ne hac_ne hbc ?_ hdd.1 hdd.2.1 hdd.2.2
            rw [heq4]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
              fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
          · -- Case 2: Every vertex in `{a, b, c, d}` has degree ≤ 2 in `G[V_E]`!
            -- Helper for the `K₃ ⊔ K₁` subcase:
            have hK3_K1 : ∀ x y z w : V,
                y ≠ z → w ≠ x → w ≠ y → w ≠ z →
                C1OrderedEvenMatching.evenVerts G = {x, y, z, w} →
                G.Adj x y → G.Adj x z → G.Adj y z →
                ¬G.Adj x w → ¬G.Adj y w → ¬G.Adj z w →
                ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
              intro x y z w hyz hwx hwy hwz heq' hxy hxz _ hnxw hnyw hnzw
              have hev' : ∀ v ∈ ({x, y, z, w} : Finset V), Even (G.degree v) := by
                intro v hv; rw [← heq'] at hv; exact (Finset.mem_filter.mp hv).2
              have hx_ev := hev' x (by simp)
              have hy_ev := hev' y (by simp)
              have hz_ev := hev' z (by simp)
              have hw_ev := hev' w (by simp)
              have hcomp : ∀ u ∈ ({x, y, z} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) →
                  v ∈ ({x, y, z} : Finset V) := by
                intro u hu v huv hv_ev
                have hv4 : v ∈ ({x, y, z, w} : Finset V) := by
                  rw [← heq']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv4 ⊢
                rcases hv4 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · rcases hu with rfl | rfl | rfl
                  · exact (hnxw huv).elim
                  · exact (hnyw huv).elim
                  · exact (hnzw huv).elim
              let H := delEdges G {s(x, y), s(x, z)}
              obtain ⟨hdx, hdy, hdz, hdo⟩ := degree_delStar2 G hyz hxy hxz
              change H.degree x + 2 = G.degree x at hdx
              change H.degree y + 1 = G.degree y at hdy
              change H.degree z + 1 = G.degree z at hdz
              change ∀ v : V, v ≠ x → v ≠ y → v ≠ z → H.degree v = G.degree v at hdo
              have hH_indep : IsEvenIndepSet H := by
                intro u v huv hu
                rw [← Nat.not_even_iff_odd]; intro hv
                have hG_uv : G.Adj u v := delEdges_le G _ huv
                have hnot_y : ∀ t : V, Even (H.degree t) → t ≠ y := by
                  intro t ht hty; subst t
                  have hodd : Odd (H.degree y) := by rcases hy_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
                  exact (Nat.not_even_iff_odd.mpr hodd) ht
                have hnot_z : ∀ t : V, Even (H.degree t) → t ≠ z := by
                  intro t ht htz; subst t
                  have hodd : Odd (H.degree z) := by rcases hz_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
                  exact (Nat.not_even_iff_odd.mpr hodd) ht
                have hmem_xw : ∀ t : V, Even (H.degree t) → t = x ∨ t = w := by
                  intro t ht
                  by_cases htx : t = x; exact Or.inl htx
                  have hty := hnot_y t ht
                  have htz := hnot_z t ht
                  have ht_G : Even (G.degree t) := by rwa [← hdo t htx hty htz]
                  have ht4 : t ∈ ({x, y, z, w} : Finset V) := by
                    rw [← heq']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_G⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ht4
                  rcases ht4 with rfl | rfl | rfl | rfl
                  · exact (htx rfl).elim
                  · exact (hty rfl).elim
                  · exact (htz rfl).elim
                  · exact Or.inr rfl
                rcases hmem_xw u hu with rfl | rfl <;> rcases hmem_xw v hv with rfl | rfl
                · exact hG_uv.ne rfl
                · exact hnxw hG_uv
                · exact hnxw hG_uv.symm
                · exact hG_uv.ne rfl
              have hH_x_ev : Even (H.degree x) := by rcases hx_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
              exact clean_absorb_K3_of_choose_two G hyz hxy hxz hx_ev hy_ev hz_ev hcomp
                (pyber_1996_clean_indep_choose_two H heven hH_indep hH_x_ev)
            -- Subcase 2a: Check if ANY of the 4 triangles exists!
            by_cases ht1 : G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
            · exact hK3_K1 a b c d hbc had_ne.symm hbd.symm hcd.symm heq4 ht1.1 ht1.2.1 ht1.2.2
                (fun h => hda ⟨ht1.1, ht1.2.1, h⟩)
                (fun h => hdb ⟨ht1.1.symm, ht1.2.2, h⟩)
                (fun h => hdc ⟨ht1.2.1.symm, ht1.2.2.symm, h⟩)
            · by_cases ht2 : G.Adj a b ∧ G.Adj a d ∧ G.Adj b d
              · refine hK3_K1 a b d c hbd hac_ne.symm hbc.symm hcd ?_ ht2.1 ht2.2.1 ht2.2.2
                  (fun h => hda ⟨ht2.1, h, ht2.2.1⟩)
                  (fun h => hdb ⟨ht2.1.symm, h, ht2.2.2⟩)
                  (fun h => hdd ⟨ht2.2.1.symm, ht2.2.2.symm, h⟩)
                rw [heq4]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                  fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
              · by_cases ht3 : G.Adj a c ∧ G.Adj a d ∧ G.Adj c d
                · refine hK3_K1 a c d b hcd hab_ne.symm hbc hbd ?_ ht3.1 ht3.2.1 ht3.2.2
                    (fun h => hda ⟨h, ht3.1, ht3.2.1⟩)
                    (fun h => hdc ⟨ht3.1.symm, h, ht3.2.2⟩)
                    (fun h => hdd ⟨ht3.2.1.symm, h, ht3.2.2.symm⟩)
                  rw [heq4]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                    fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
                · by_cases ht4 : G.Adj b c ∧ G.Adj b d ∧ G.Adj c d
                  · refine hK3_K1 b c d a hcd hab_ne hac_ne had_ne ?_ ht4.1 ht4.2.1 ht4.2.2
                      (fun h => hdb ⟨h, ht4.1, ht4.2.1⟩)
                      (fun h => hdc ⟨h, ht4.1.symm, ht4.2.2⟩)
                      (fun h => hdd ⟨h, ht4.2.1.symm, ht4.2.2.symm⟩)
                    rw [heq4]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                      fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
                  · -- Subcase 2b: NO triangle in `G[V_E]` → `IsDiamondDeg2Reducible (evenSubgraph G)`!
                    refine uncond_clean_gallai_of_diamondDeg2Reducible_GE G
                      (isDiamondDeg2Reducible_of_four_no_deg3_no_tri G hab_ne hac_ne had_ne hbc hbd hcd heq4 ?_)
                    intro x y z hxy hyz hzx
                    have hx4 : x ∈ ({a, b, c, d} : Finset V) := by
                      rw [← heq4]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy.2.1⟩
                    have hy4 : y ∈ ({a, b, c, d} : Finset V) := by
                      rw [← heq4]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.2.2⟩
                    have hz4 : z ∈ ({a, b, c, d} : Finset V) := by
                      rw [← heq4]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hyz.2.2⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 hy4 hz4
                    have hxy' : G.Adj x y := hxy.1
                    have hyz' : G.Adj y z := hyz.1
                    have hzx' : G.Adj z x := hzx.1
                    rcases hx4 with hx | hx | hx | hx <;> subst x <;>
                      rcases hy4 with hy | hy | hy | hy <;> subst y <;>
                      rcases hz4 with hz | hz | hz | hz <;> subst z
                    all_goals first
                      | exact hxy'.ne rfl
                      | exact hyz'.ne rfl
                      | exact hzx'.ne rfl
                      | exact ht1 ⟨hxy', hzx'.symm, hyz'⟩
                      | exact ht1 ⟨hzx'.symm, hxy', hyz'.symm⟩
                      | exact ht1 ⟨hxy'.symm, hyz', hzx'.symm⟩
                      | exact ht1 ⟨hzx', hyz'.symm, hxy'⟩
                      | exact ht1 ⟨hyz', hxy'.symm, hzx'⟩
                      | exact ht1 ⟨hyz'.symm, hzx', hxy'.symm⟩
                      | exact ht2 ⟨hxy', hzx'.symm, hyz'⟩
                      | exact ht2 ⟨hzx'.symm, hxy', hyz'.symm⟩
                      | exact ht2 ⟨hxy'.symm, hyz', hzx'.symm⟩
                      | exact ht2 ⟨hzx', hyz'.symm, hxy'⟩
                      | exact ht2 ⟨hyz', hxy'.symm, hzx'⟩
                      | exact ht2 ⟨hyz'.symm, hzx', hxy'.symm⟩
                      | exact ht3 ⟨hxy', hzx'.symm, hyz'⟩
                      | exact ht3 ⟨hzx'.symm, hxy', hyz'.symm⟩
                      | exact ht3 ⟨hxy'.symm, hyz', hzx'.symm⟩
                      | exact ht3 ⟨hzx', hyz'.symm, hxy'⟩
                      | exact ht3 ⟨hyz', hxy'.symm, hzx'⟩
                      | exact ht3 ⟨hyz'.symm, hzx', hxy'.symm⟩
                      | exact ht4 ⟨hxy', hzx'.symm, hyz'⟩
                      | exact ht4 ⟨hzx'.symm, hxy', hyz'.symm⟩
                      | exact ht4 ⟨hxy'.symm, hyz', hzx'.symm⟩
                      | exact ht4 ⟨hzx', hyz'.symm, hxy'⟩
                      | exact ht4 ⟨hyz', hxy'.symm, hzx'⟩
                      | exact ht4 ⟨hyz'.symm, hzx', hxy'.symm⟩

/-- **100% UNCONDITIONAL ALL-`Δ`, ALL-`n` Clean `g ≤ 5` Theorem (`clean_of_g_le_five_uncond`):**
For **EVERY** finite simple graph `G` (connected OR disconnected, EVEN OR ODD order `n`,
ARBITRARY `Δ`, **ZERO EXCEPTIONS**!!) with `(evenVerts G).card ≤ 5`, `G` admits a clean pure path
decomposition of size `≤ (Fintype.card V + 1) / 2`! -/
theorem clean_of_g_le_five_uncond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg5 : (C1OrderedEvenMatching.evenVerts G).card ≤ 5) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  classical
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · have hg_ev : Even (C1OrderedEvenMatching.evenVerts G).card :=
      even_card_evenVerts_of_even_card' G heven
    have hg4 : (C1OrderedEvenMatching.evenVerts G).card ≤ 4 := by
      rcases hg_ev with ⟨k, hk⟩; omega
    obtain ⟨L, hclean, hlen⟩ := clean_even_g_le_four_uncond G heven hg4
    exact ⟨L, hclean, le_trans hlen (Nat.div_le_div_right (Nat.le_succ _))⟩
  · exact clean_odd_g_le_five_uncond G hodd hg5

/-- **100% UNCONDITIONAL ALL-`Δ`, ALL-`n` `g ≤ 4` Erdős #583 Theorem (`erdos_583_of_g_le_four`):**
Every finite simple graph `G` (ALL `Δ`, BOTH even AND odd order, ZERO exceptions!) with at most
4 even-degree vertices decomposes into at most `⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint paths! -/
theorem erdos_583_of_g_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg4 : (C1OrderedEvenMatching.evenVerts G).card ≤ 4) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_of_g_le_five_uncond G (le_trans hg4 (by omega))
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by rw [ceil_div_two_eq]; exact le_trans hCard hlen⟩

/-- **100% UNCONDITIONAL ALL-`Δ`, ALL-`n` `g ≤ 5` Erdős #583 Theorem (`erdos_583_of_g_le_five`):**
Every finite simple graph `G` (ALL `Δ`, BOTH even AND odd order, ZERO exceptions!) with at most
5 even-degree vertices decomposes into at most `⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint paths! -/
theorem erdos_583_of_g_le_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg5 : (C1OrderedEvenMatching.evenVerts G).card ≤ 5) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_of_g_le_five_uncond G hg5
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by rw [ceil_div_two_eq]; exact le_trans hCard hlen⟩

/-! ### Section 4: Arbitrary Disjoint `K₄` / `K_{1,3}` / Diamond / Paw Components -/

/-- `IsK4StarReducibleTo P G`: `G` reduces to a graph satisfying `P` by peeling any number of
disjoint 4-vertex connected components `{a, b, c, d}` of `G[V_E]` in which `a` is adjacent to
`b, c, d` (covering `K₄`, diamond `K₄ - e`, paw `K₃ + e`, and claw `K_{1,3}`)! -/
inductive IsK4StarReducibleTo {V : Type*} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V → Prop) : SimpleGraph V → Prop
  | base {G : SimpleGraph V} : P G → IsK4StarReducibleTo P G
  | peel_star4 {G : SimpleGraph V} [DecidableRel G.Adj]
      (a b c d : V) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
      (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
      (hc_ev : Even (G.degree c)) (hd_ev : Even (G.degree d))
      (hcomp : ∀ u ∈ ({a, b, c, d} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) →
        v ∈ ({a, b, c, d} : Finset V)) :
      IsK4StarReducibleTo P (delEdges G {s(a, b), s(a, c), s(a, d)}) →
      IsK4StarReducibleTo P G

/-- Helper: `SimpleGraph.degree` is independent of the `Fintype` instance on `neighborSet v`. -/
private lemma degree_eq_of_fintype {V : Type*}
    (G : SimpleGraph V) (v : V) (f₁ f₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v f₁ = @SimpleGraph.degree V G v f₂ := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
  exact @Fintype.card_congr _ _ f₁ f₂ (Equiv.refl (G.neighborSet v))

/-- Helper: `IsCleanDecomp` is independent of the `DecidableRel` instance. -/
private lemma isCleanDecomp_of_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) {L : List (PathPiece G)}
    (h : @IsCleanDecomp V _ _ G d₁ L) : @IsCleanDecomp V _ _ G d₂ L :=
  ⟨h.1, fun v hv => h.2.1 v (by rwa [degree_eq_of_fintype G v _ _]),
    fun v hv => h.2.2 v (by rwa [degree_eq_of_fintype G v _ _])⟩

/-- Master induction: ANY clean decomposition property with bound `B` lifts across arbitrarily
many disjoint `K₄` / diamond / paw / `K_{1,3}` components! -/
theorem clean_of_isK4StarReducibleTo {V : Type*} [Fintype V] [DecidableEq V]
    {P : SimpleGraph V → Prop} {B : ℕ}
    (hbase : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], P H →
      ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ B)
    {G : SimpleGraph V} [dG : DecidableRel G.Adj] (hred : IsK4StarReducibleTo P G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ B := by
  have hmain : ∀ {G' : SimpleGraph V}, IsK4StarReducibleTo P G' →
      ∃ L : List (PathPiece G'), @IsCleanDecomp V _ _ G' (Classical.decRel _) L ∧ L.length ≤ B := by
    intro G' hr
    induction hr with
    | base hP => exact @hbase _ (Classical.decRel _) hP
    | @peel_star4 G₁ inst₁ a b c d hbc hbd hcd hab hac had ha_ev hb_ev hc_ev hd_ev hcomp _ ih =>
      obtain ⟨L₀, hclean₀, hlen₀⟩ := ih
      obtain ⟨L₂, hclean₂, hlen₂, _⟩ :=
        @clean_absorb_K4_component V _ _ G₁ (Classical.decRel _) a b c d hbc hbd hcd hab hac had
          (by rw [degree_eq_of_fintype G₁ a _ _]; exact ha_ev)
          (by rw [degree_eq_of_fintype G₁ b _ _]; exact hb_ev)
          (by rw [degree_eq_of_fintype G₁ c _ _]; exact hc_ev)
          (by rw [degree_eq_of_fintype G₁ d _ _]; exact hd_ev)
          (fun u hu v huv hv_ev => hcomp u hu v huv (by rw [degree_eq_of_fintype G₁ v _ _]; exact hv_ev))
          (Classical.decRel _) L₀ hclean₀
      exact ⟨L₂, hclean₂, hlen₂.symm ▸ hlen₀⟩
  obtain ⟨L, hclean, hlen⟩ := hmain hred
  exact ⟨L, isCleanDecomp_of_dec G (Classical.decRel _) dG hclean, hlen⟩

/-- **ALL-`Δ`, ALL-`n` Arbitrary `K₄`s + ANY `g ≤ 5` Remainder (`erdos_583_of_K4s_plus_g_le_five`):**
Every finite simple graph (EVEN OR ODD order, connected OR disconnected, ALL `Δ`!) whose `G[V_E]`
reduces via peeling arbitrarily many disjoint `K₄`/diamond/paw/`K_{1,3}` components to ANY graph
with `≤ 5` even-degree vertices (e.g. `m` disjoint `K₄`s + `K₅`, or `m` disjoint `K₄`s + `K₃` + `K₂`!)
satisfies Erdős #583! -/
theorem erdos_583_of_K4s_plus_g_le_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsK4StarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), (C1OrderedEvenMatching.evenVerts H).card ≤ 5) G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_of_isK4StarReducibleTo (B := (Fintype.card V + 1) / 2)
    (fun H dH ⟨inst, hg5⟩ => by
      obtain ⟨L, hc, hl⟩ := @clean_of_g_le_five_uncond V _ _ H inst hg5
      exact ⟨L, isCleanDecomp_of_dec H inst dH hc, hl⟩) hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by rw [ceil_div_two_eq]; exact le_trans hCard hlen⟩

/-- **ALL-`Δ`, ALL-`n` Arbitrary `K₄`s + `IsDiamondDeg2Reducible` (`erdos_583_of_K4s_plus_diamondDeg2Reducible`):**
Every finite simple graph (EVEN OR ODD order, connected OR disconnected, ALL `Δ`!) whose `G[V_E]`
reduces via peeling arbitrarily many disjoint `K₄`/diamond/paw/`K_{1,3}` components to an arbitrary
`IsDiamondDeg2Reducible` graph (covering ALL forests, ALL triangle-free cacti, ALL diamonds!)
satisfies clean Gallai (`≤ ⌊n/2⌋` paths!) and Erdős #583! -/
theorem clean_of_K4s_plus_diamondDeg2Reducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsK4StarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), IsDiamondDeg2Reducible (evenSubgraph H)) G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  refine clean_of_isK4StarReducibleTo (B := Fintype.card V / 2) (fun H dH ⟨inst, hH⟩ => ?_) hred
  obtain ⟨L, hc, hl⟩ := @uncond_clean_gallai_of_diamondDeg2Reducible_GE V _ _ H inst hH
  exact ⟨L, isCleanDecomp_of_dec H inst dH hc, hl⟩

theorem erdos_583_of_K4s_plus_diamondDeg2Reducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsK4StarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), IsDiamondDeg2Reducible (evenSubgraph H)) G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_of_K4s_plus_diamondDeg2Reducible G hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by
    rw [ceil_div_two_eq]
    exact le_trans hCard (le_trans hlen (Nat.div_le_div_right (Nat.le_succ _)))⟩

/-- **ALL-`Δ`, ALL-`n` Arbitrary `K₄`s + Triangle-Free Cactus (`erdos_583_of_K4s_plus_triFreeCactus`):** -/
theorem erdos_583_of_K4s_plus_triFreeCactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsK4StarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), IsCactus (evenSubgraph H) ∧ IsTriangleFree (evenSubgraph H)) G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_K4s_plus_diamondDeg2Reducible G ?_
  induction hred with
  | base h =>
    rcases h with ⟨inst, hcac, htf⟩
    exact IsK4StarReducibleTo.base ⟨inst,
      isDiamondDeg2Reducible_of_isDeg2Reducible (isDeg2Reducible_of_triangleFreeCactus _ hcac htf)⟩
  | peel_star4 a b c d hbc hbd hcd hab hac had ha_ev hb_ev hc_ev hd_ev hcomp _ ih =>
    exact IsK4StarReducibleTo.peel_star4 a b c d hbc hbd hcd hab hac had ha_ev hb_ev hc_ev hd_ev hcomp ih

/-- **ALL-`Δ` Even-Order Arbitrary `K₄`s + `K₃` + Independent Set (`clean_even_of_K4s_plus_K3_plus_indep`):**
Does NOT even require `G.Connected`! Uses `clean_absorb_K3_of_choose_two` + `pyber_1996_clean_indep_choose_two`! -/
theorem clean_even_of_K4s_plus_K3_plus_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V))
    (hred : IsK4StarReducibleTo (fun H =>
      ∃ (_ : DecidableRel H.Adj) (a b c : V),
        b ≠ c ∧ H.Adj a b ∧ H.Adj a c ∧
        Even (H.degree a) ∧ Even (H.degree b) ∧ Even (H.degree c) ∧
        (∀ u ∈ ({a, b, c} : Finset V), ∀ v : V, H.Adj u v → Even (H.degree v) → v ∈ ({a, b, c} : Finset V)) ∧
        ∃ (_ : DecidableRel (delEdges H {s(a, b), s(a, c)}).Adj),
          IsEvenIndepSet (delEdges H {s(a, b), s(a, c)})) G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  refine clean_of_isK4StarReducibleTo (B := Fintype.card V / 2) ?_ hred
  intro H dH ⟨inst, a, b, c, hbc, hab, hac, ha_ev, hb_ev, hc_ev, hcomp, inst', hindep⟩
  let H' := delEdges H {s(a, b), s(a, c)}
  obtain ⟨hda, _, _, _⟩ := @degree_delStar2 V _ _ H inst a b c hbc hab hac inst'
  have hH'_ev_a : Even (@SimpleGraph.degree V H' a _) := by
    have h1 : @SimpleGraph.degree V H' a _ + 2 = @SimpleGraph.degree V H a _ := by
      rw [degree_eq_of_fintype H' a _ _, degree_eq_of_fintype H a _ _]; exact hda
    rcases ha_ev with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  obtain ⟨L, hc, hl⟩ :=
    @clean_absorb_K3_of_choose_two V _ _ H inst a b c hbc hab hac ha_ev hb_ev hc_ev hcomp inst'
      (@pyber_1996_clean_indep_choose_two V _ _ H' inst' heven hindep a hH'_ev_a)
  exact ⟨L, isCleanDecomp_of_dec H inst dH hc, hl⟩

theorem erdos_583_even_of_K4s_plus_K3_plus_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V))
    (hred : IsK4StarReducibleTo (fun H =>
      ∃ (_ : DecidableRel H.Adj) (a b c : V),
        b ≠ c ∧ H.Adj a b ∧ H.Adj a c ∧
        Even (H.degree a) ∧ Even (H.degree b) ∧ Even (H.degree c) ∧
        (∀ u ∈ ({a, b, c} : Finset V), ∀ v : V, H.Adj u v → Even (H.degree v) → v ∈ ({a, b, c} : Finset V)) ∧
        ∃ (_ : DecidableRel (delEdges H {s(a, b), s(a, c)}).Adj),
          IsEvenIndepSet (delEdges H {s(a, b), s(a, c)})) G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_even_of_K4s_plus_K3_plus_indep G heven hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by
    rw [ceil_div_two_eq]
    exact le_trans hCard (le_trans hlen (Nat.div_le_div_right (Nat.le_succ _)))⟩

end Erdos583.C6UncondG4AndTriangles
