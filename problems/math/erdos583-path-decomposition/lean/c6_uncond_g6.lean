import C6OddStarAndG7
import C4ApexForest

/-!
# Unconditional `g ≤ 6` Clean Absorption Stack (`ALL Δ`, `ALL n`) — `C6UncondG6`

Builds the complete ALL-`Δ` `g = 6` reduction machinery on top of `C6OddStarAndG7` + `C4ApexForest`:
1. **`absorb_one_of_set_of_nb_surplus`**: Set-target generalization of
   `C6UncondG4AndTriangles.absorb_uncovered_edge_of_nb_surplus`: if `T` is a finset of uncovered
   neighbors of `p` with `|Z_p| < ∑ y ∈ T, endCount L y`, then some `s(p, y)` (`y ∈ T`) absorbs
   into `L` with **ZERO new paths**!
2. **`clean_even_g_four_choose_two`**: For EVERY even-order graph `H` with `g(H) = 4`, `v ∈ V_E(H)`,
   `0 < H.degree v`, and `H[V_E(H)] ≠ K₃ ⊔ {v}`, there exists a clean decomposition `L` of length
   `≤ n / 2` with **`endCount L v = 2`**!
3. **5 `g = 6` Clean Absorption Theorems** covering **154 / 156** unlabeled 6-vertex topologies of
   `G[V_E]` (ALL `Δ`, ALL `n`, ZERO exceptions outside `{K₆ - e, K₆}`):
   - `clean_even_g_six_of_deg1_in_VE` (deg-1 vertex in `G[V_E]`)
   - `clean_even_g_six_of_good_deg2_in_VE` (deg-2 vertex in `G[V_E]` with `G[V_E \ {a, b}] ≠ K₃ ⊔ {v}`)
   - `clean_even_g_six_of_star3_nonadj_exc1` (1-exception non-adjacent `K_{1,3}` star; kills
     `K_{2,2,2}` for `n ≥ 8`, `K₆ - P₄`, `K₆ - 2K₂`, etc.)
   - `clean_even_g_six_of_forced_oddStar` (forced-`b₀ ∈ A` `K_{1,5}` absorption; kills `K₆ - K₃`, `K₆ - P₃`)
   - `clean_even_g_six_of_2K3` (unified shortest-path `2K₃` closer — ZERO universal-`z` restriction!)
4. **`erdos_583_of_g_le_six_except_K6_K6e`**: Complete unification via `six_vertex_classification`
   (including explicit 3-path decomposition of the `n = 6` octahedron `K_{2,2,2}`)!
-/

set_option linter.style.moduleDocstring false

namespace Erdos583.C6UncondG6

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
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6OddStarAndG7
open Erdos583.C4ApexForest

/- ### Section 1: Universal Set-Target Surplus Absorption (`absorb_one_of_set_of_nb_surplus`) -/

private lemma isFirstStepFrom_adj_g6 {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) : G.Adj p w := by
  rcases h with ⟨_, _, hadj, _, _, _, _, _⟩
  exact hadj

private lemma exists_simple_chain_of_reflTransGen_g6 {V : Type*} (R : V → V → Prop) {y u : V}
    (h : Relation.ReflTransGen R y u) :
    ∃ (m : ℕ) (w : Fin (m + 1) → V),
      w 0 = y ∧ w (Fin.last m) = u ∧ Function.Injective w ∧
      ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
  classical
  have hex : ∃ m : ℕ, ∃ w : Fin (m + 1) → V,
      w 0 = y ∧ w (Fin.last m) = u ∧ ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
    induction h with
    | refl => exact ⟨0, fun _ => y, rfl, rfl, fun i => i.elim0⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨m, w, hw0, hwl, hstep⟩
      let w' : Fin (m + 2) → V := fun k => if h : k.val < m + 1 then w ⟨k.val, h⟩ else c
      refine ⟨m + 1, w', by simp [w', hw0], by simp [w', Fin.last], ?_⟩
      intro i
      by_cases hi : i.val < m
      · have h1 : w' i.castSucc = w ⟨i.val, by omega⟩ := by
          simp only [w', Fin.val_castSucc, show i.val < m + 1 by omega, ↓reduceDIte]
        have h2 : w' i.succ = w ⟨i.val + 1, by omega⟩ := by
          simp only [w', Fin.val_succ, show i.val + 1 < m + 1 by omega, ↓reduceDIte]
        rw [h1, h2]; exact hstep ⟨i.val, hi⟩
      · have him : i.val = m := by omega
        have h1 : w' i.castSucc = w (Fin.last m) := by
          simp only [w', Fin.val_castSucc, him, Nat.lt_add_one, ↓reduceDIte]; rfl
        have h2 : w' i.succ = c := by simp [w', him]
        rw [h1, h2, hwl]; exact hbc
  let m := Nat.find hex
  obtain ⟨w, hw0, hwl, hstep⟩ := Nat.find_spec hex
  refine ⟨m, w, hw0, hwl, ?_, hstep⟩
  intro i j hij; by_contra hne
  have hshortcut : ∀ (a b : Fin (m + 1)), a.val < b.val → w a = w b → False := by
    intro a b hab hweq
    let d := b.val - a.val
    let m' := m - d
    have hm'_lt : m' < m := by omega
    let w' : Fin (m' + 1) → V := fun k =>
      if h : k.val ≤ a.val then w ⟨k.val, by omega⟩ else w ⟨k.val + d, by omega⟩
    have hw'0 : w' 0 = y := by simp only [w', Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hw0
    have hw'l : w' (Fin.last m') = u := by
      simp only [w', Fin.val_last]
      by_cases h : m' ≤ a.val
      · have h1 : (⟨m', by omega⟩ : Fin (m + 1)) = a := by ext; dsimp; omega
        have h2 : b = Fin.last m := by ext; simp [Fin.last]; omega
        simp only [h, ↓reduceDIte, h1, hweq, h2]; exact hwl
      · have h1 : (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [Fin.last]; omega
        simp only [h, ↓reduceDIte, h1]; exact hwl
    have hw'step : ∀ k : Fin m', R (w' k.castSucc) (w' k.succ) := by
      intro k
      by_cases h1 : k.val + 1 ≤ a.val
      · have h0 : k.val ≤ a.val := by omega
        simp only [w', Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        exact hstep ⟨k.val, by omega⟩
      · by_cases h0 : k.val ≤ a.val
        · have hLHS : w' k.castSucc = w b := by
            simp only [w', Fin.val_castSucc, h0, ↓reduceDIte]
            have : (⟨k.val, by omega⟩ : Fin (m + 1)) = a := by ext; dsimp; omega
            rw [this, hweq]
          have hRHS : w' k.succ = w ⟨b.val + 1, by omega⟩ := by
            simp only [w', Fin.val_succ, h1, ↓reduceDIte]; congr 1; ext; dsimp; omega
          rw [hLHS, hRHS]; exact hstep ⟨b.val, by omega⟩
        · simp only [w', Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hkd : k.val + d < m := by omega
          have hst := hstep ⟨k.val + d, hkd⟩
          have heq_r : (⟨k.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨k.val + d, hkd⟩ : Fin m).succ := by
            ext; simp only [Fin.val_succ]; omega
          rw [heq_r]; exact hst
    exact Nat.find_min hex hm'_lt ⟨w', hw'0, hw'l, hw'step⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hshortcut i j hlt hij
  · exact hshortcut j i hgt hij.symm

private lemma endCount_eq_card_pairs {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (L : List (PathPiece G)) (v : V) :
    endCount L v = (Finset.univ.filter (fun ib : Fin L.length × Bool =>
      (if ib.2 then (L[ib.1.val]).snd else (L[ib.1.val]).fst) = v)).card := by
  classical
  unfold endCount
  have hL_count : L.countP (fun P => decide (v = P.fst ∨ v = P.snd)) =
      (Finset.univ.filter (fun i : Fin L.length =>
        v = (L[i.val]).fst ∨ v = (L[i.val]).snd)).card := by
    induction L with
    | nil => simp
    | cons P rest ih =>
      rw [List.countP_cons, ih]
      let S := Finset.univ.filter (fun i : Fin (rest.length + 1) =>
        v = ((P :: rest)[i.val]).fst ∨ v = ((P :: rest)[i.val]).snd)
      let S' := Finset.univ.filter (fun i : Fin rest.length =>
        v = (rest[i.val]).fst ∨ v = (rest[i.val]).snd)
      have hcard_map : (S'.map ⟨Fin.succ, Fin.succ_injective _⟩).card = S'.card :=
        Finset.card_map _
      by_cases hP : v = P.fst ∨ v = P.snd
      · have hS_eq : S = insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [S, hP]
          · intro j; simp [S, S']
        rw [if_pos (decide_eq_true hP)]
        change S'.card + 1 = S.card
        rw [hS_eq, Finset.card_insert_of_notMem, hcard_map, Nat.add_comm]; simp
      · have hS_eq : S = S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [S, hP]
          · intro j; simp [S, S']
        rw [if_neg (by simp [hP]), Nat.add_zero]
        change S'.card = S.card
        rw [hS_eq, hcard_map]
  rw [hL_count]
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
  · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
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
        · rw [h2] at hib; simp at hib; simp [hib.symm]

/-- Step-relation helper for `absorb_one_of_set_of_nb_surplus`: finds a sink reachable from `T`. -/
private lemma exists_sink_of_set_nb_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (T : Finset V)
    (hT_adj : ∀ y ∈ T, G.Adj p y)
    (hT_not : ∀ y ∈ T, s(p, y) ∉ edgeUnion L)
    (hsurp : (Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)).card <
      ∑ y ∈ T, endCount L y) :
    let StepRel : V → V → Prop := fun u w =>
      ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ IsFirstStepFrom (L[i.val]) p u w
    let HasSink : V → Prop := fun u =>
      ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ p ∉ (L[i.val]).walk.support
    ∃ y ∈ T, ∃ u : V, Relation.ReflTransGen StepRel y u ∧ HasSink u := by
  classical
  intro StepRel HasSink
  let R : Finset V := Finset.univ.filter (fun v => ∃ y ∈ T, Relation.ReflTransGen StepRel y v)
  have hTR : T ⊆ R := by
    intro y hy
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, hy, Relation.ReflTransGen.refl⟩
  have hR_ne_p : ∀ v ∈ R, v ≠ p := by
    intro v hv
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨y, hyT, hreach⟩
    induction hreach with
    | refl => exact (hT_adj y hyT).ne.symm
    | tail _ hstep _ =>
      rcases hstep with ⟨_, _, hfs⟩
      exact (isFirstStepFrom_ne hfs).1.symm
  have hR_adj_of_not_T : ∀ v ∈ R, v ∉ T → G.Adj p v := by
    intro v hv hvT
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨y, hyT, hreach⟩
    rcases Relation.ReflTransGen.cases_tail hreach with rfl | ⟨u, _, hstep⟩
    · exact (hvT hyT).elim
    · rcases hstep with ⟨_, _, hfs⟩
      exact isFirstStepFrom_adj_g6 hfs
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
    rw [endCount_eq_card_pairs L v]
    congr 1; ext ib
    simp only [E_R, Finset.mem_filter, Finset.mem_univ, true_and, endV]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
  have hstep_ex : ∀ ib : {x // x ∈ E_R},
      ∃ w : {v // v ∈ R \ T}, IsFirstStepFrom (L[ib.val.1.val]) p (endV ib.val) w.val := by
    intro ib
    have hvR : endV ib.val ∈ R := (Finset.mem_filter.mp ib.property).2
    have hend : endV ib.val = (L[ib.val.1.val]).fst ∨ endV ib.val = (L[ib.val.1.val]).snd := by
      cases h2 : ib.val.2 <;> simp [endV, h2]
    have hreach_v : ∃ y ∈ T, Relation.ReflTransGen StepRel y (endV ib.val) :=
      (Finset.mem_filter.mp hvR).2
    have hp_in : p ∈ (L[ib.val.1.val]).walk.support := by
      by_contra hnot_p
      rcases hreach_v with ⟨y, hyT, hry⟩
      exact hno_sink y hyT (endV ib.val) hry ⟨ib.val.1, hend, hnot_p⟩
    have hne_p : p ≠ endV ib.val := (hR_ne_p _ hvR).symm
    obtain ⟨w, hfs⟩ := exists_isFirstStepFrom (L[ib.val.1.val]) hend hp_in hne_p
    have hwR : w ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hreach_v with ⟨y, hyT, hry⟩
      exact ⟨y, hyT, Relation.ReflTransGen.tail hry ⟨ib.val.1, hend, hfs⟩⟩
    have hwT : w ∉ T := by
      intro hwT
      have hm : s(p, w) ∈ (L[ib.val.1.val]).walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hfs
      exact hT_not w hwT (Set.mem_iUnion₂.mpr ⟨L[ib.val.1.val], List.getElem_mem _, hm⟩)
    exact ⟨⟨w, Finset.mem_sdiff.mpr ⟨hwR, hwT⟩⟩, hfs⟩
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
    · cases hb₁ : ib₁.val.2 <;> cases hb₂ : ib₂.val.2
      · rfl
      · simp only [endV, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, hi_eq] at hend_eq
        exact ((L[ib₂.val.1.val]).ne_ends hend_eq).elim
      · simp only [endV, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, hi_eq] at hend_eq
        exact ((L[ib₂.val.1.val]).ne_ends hend_eq.symm).elim
      · rfl
  have hcard_le : E_R.card ≤ (R \ T).card := by
    have hc := Fintype.card_le_of_injective target htarget_inj
    simp only [Fintype.card_coe] at hc
    exact hc
  -- Partition `R \ T` into `Z_R` (`endCount = 0`) and `R_pos = (R \ T) \ Z_R` (`endCount ≥ 1`).
  let Z_R : Finset V := (R \ T).filter (fun v => endCount L v = 0)
  let R_pos : Finset V := (R \ T) \ Z_R
  have hZ_sub_RT : Z_R ⊆ R \ T := Finset.filter_subset _ _
  have hpart : R_pos.card + Z_R.card = (R \ T).card :=
    Finset.card_sdiff_add_card_eq_card hZ_sub_RT
  have hZ_sub : Z_R ⊆ Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0) := by
    intro v hv
    simp only [Z_R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hR_adj_of_not_T v hv.1.1 hv.1.2, hv.2⟩
  have hZ_card : Z_R.card ≤ (Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)).card :=
    Finset.card_le_card hZ_sub
  have hpos_sum : R_pos.card ≤ ∑ v ∈ R_pos, endCount L v := by
    calc R_pos.card = ∑ _v ∈ R_pos, 1 := by simp
      _ ≤ ∑ v ∈ R_pos, endCount L v := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        have hvRT := (Finset.mem_sdiff.mp hv).1
        have hvnotZ := (Finset.mem_sdiff.mp hv).2
        have hne0 : endCount L v ≠ 0 := fun h0 => hvnotZ (Finset.mem_filter.mpr ⟨hvRT, h0⟩)
        omega
  have hdisj_T_pos : Disjoint T R_pos := by
    rw [Finset.disjoint_left]
    intro v hvT hvP
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvP).1).2 hvT
  have hsub_T_pos : T ∪ R_pos ⊆ R := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvT | hvP
    · exact hTR hvT
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvP).1).1
  have hlower : (∑ y ∈ T, endCount L y) + R_pos.card ≤ ∑ v ∈ R, endCount L v := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun v => endCount L v) hsub_T_pos
    rw [Finset.sum_union hdisj_T_pos] at h1
    omega
  omega

/-- **Universal Set-Target Surplus Absorption (`absorb_one_of_set_of_nb_surplus`):**
Given `PairwiseEdgeDisj L`, pivot `p`, finset `T` of uncovered neighbors of `p` with
`|(G.neighborSet p) ∩ {v | endCount L v = 0}| < ∑ y ∈ T, endCount L y`, there exists `y ∈ T` and
a path list `L'` of the **EXACT SAME LENGTH** absorbing `s(p, y)`, raising `endCount p` by `1`,
lowering `endCount y` by `1`, and leaving every other `endCount` unchanged! -/
theorem absorb_one_of_set_of_nb_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (T : Finset V)
    (hT_adj : ∀ y ∈ T, G.Adj p y)
    (hT_not : ∀ y ∈ T, s(p, y) ∉ edgeUnion L)
    (hsurp : (Finset.univ.filter (fun v : V => G.Adj p v ∧ endCount L v = 0)).card <
      ∑ y ∈ T, endCount L y) :
    ∃ y ∈ T, ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  classical
  let StepRel : V → V → Prop := fun u w =>
    ∃ i : Fin L.length, (u = (L[i.val]).fst ∨ u = (L[i.val]).snd) ∧ IsFirstStepFrom (L[i.val]) p u w
  obtain ⟨y, hyT, u, hreach, ⟨i_last, hu_end, hp_not_last⟩⟩ :=
    exists_sink_of_set_nb_surplus L hL p T hT_adj hT_not hsurp
  obtain ⟨m, w, hw0, hwl, hw_inj, hw_step⟩ := exists_simple_chain_of_reflTransGen_g6 StepRel hreach
  have hw_ne_p : ∀ k : Fin (m + 1), w k ≠ p := by
    intro k
    by_cases hk : k.val = 0
    · have : k = 0 := Fin.ext hk; rw [this, hw0]; exact (hT_adj y hyT).ne.symm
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
  have hpy' : G.Adj p (w 0) := by rw [hw0]; exact hT_adj y hyT
  have hnot' : s(p, w 0) ∉ edgeUnion L := by rw [hw0]; exact hT_not y hyT
  have hsteps' : ∀ i : Fin m, IsFirstStepFrom (L[idx i.castSucc]) p (w i.castSucc) (w i.succ) := fun i => by
    change IsFirstStepFrom (L[(idx i.castSucc).val]) p (w i.castSucc) (w i.succ)
    rw [hL_cast i]; exact hfs_step i
  have hlast' : p ∉ (L[idx (Fin.last m)]).walk.support := by
    change p ∉ (L[(idx (Fin.last m)).val]).walk.support
    rw [hL_last]; exact hp_not_last
  obtain ⟨L', hL'_len, hL'_pd, hL'_u, hL'_p, hL'_w0, hL'_o⟩ :=
    absorb_chain m L hL p w idx hw_inj hw_ne_p hpy' hnot' hw_ends hsteps' hlast'
  rw [hw0] at hL'_u hL'_w0 hL'_o
  exact ⟨y, hyT, L', hL'_len, hL'_pd, hL'_u, hL'_p, hL'_w0, hL'_o⟩

/- ### Section 2: `g = 2` & `g = 4` `HasCleanAtTwo` + Single-Edge Clean Peeling -/

/-- Helper: deleting a single edge `s(a, b)` drops `a, b` degrees by `1` and preserves all others. -/
lemma degree_delSingle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    (delEdges G {s(a, b)}).degree a + 1 = G.degree a ∧
    (delEdges G {s(a, b)}).degree b + 1 = G.degree b ∧
    (∀ v : V, v ≠ a → v ≠ b → (delEdges G {s(a, b)}).degree v = G.degree v) := by
  let H := delEdges G {s(a, b)}
  have hnb_a : G.neighborFinset a = insert b (H.neighborFinset a) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert]
    change G.Adj a w ↔ w = b ∨ G.Adj a w ∧ s(a, w) ∉ ({s(a, b)} : Set (Sym2 V))
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    constructor
    · intro haw
      by_cases hwb : w = b
      · exact Or.inl hwb
      · exact Or.inr ⟨haw, fun h => hwb h.2, fun h => hab.ne h.1⟩
    · rintro (rfl | ⟨haw, _⟩); exact hab; exact haw
  have hb_not_Ha : b ∉ H.neighborFinset a := by
    rw [mem_neighborFinset]; intro h; exact h.2 rfl
  have hnb_b : G.neighborFinset b = insert a (H.neighborFinset b) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert]
    change G.Adj b w ↔ w = a ∨ G.Adj b w ∧ s(b, w) ∉ ({s(a, b)} : Set (Sym2 V))
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    constructor
    · intro hbw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · exact Or.inr ⟨hbw, fun h => hab.ne.symm h.1, fun h => hwa h.2⟩
    · rintro (rfl | ⟨hbw, _⟩); exact hab.symm; exact hbw
  have ha_not_Hb : a ∉ H.neighborFinset b := by
    rw [mem_neighborFinset]; intro h; exact h.2 Sym2.eq_swap
  refine ⟨?_, ?_, ?_⟩
  · change H.degree a + 1 = G.degree a
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_a,
      Finset.card_insert_of_notMem hb_not_Ha]
  · change H.degree b + 1 = G.degree b
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_b,
      Finset.card_insert_of_notMem ha_not_Hb]
  · intro v hva hvb
    change H.degree v = G.degree v
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [mem_neighborFinset]
    change (G.Adj v w ∧ s(v, w) ∉ ({s(a, b)} : Set (Sym2 V))) ↔ G.Adj v w
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hva hc.1, fun hc => hvb hc.1⟩⟩

/-- Helper: `evenVerts (delEdges G {s(a, b)}) = (evenVerts G) \ {a, b}` when `a, b` are even. -/
lemma evenVerts_delSingle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    C1OrderedEvenMatching.evenVerts (delEdges G {s(a, b)}) =
      C1OrderedEvenMatching.evenVerts G \ {a, b} := by
  let H := delEdges G {s(a, b)}
  obtain ⟨hda, hdb, hdo⟩ := degree_delSingle G hab
  change H.degree a + 1 = G.degree a at hda
  change H.degree b + 1 = G.degree b at hdb
  change ∀ v : V, v ≠ a → v ≠ b → H.degree v = G.degree v at hdo
  ext v
  simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
  by_cases hva : v = a
  · subst hva; simp only [not_true_eq_false, false_and, and_false, iff_false]
    change ¬Even (H.degree v)
    rw [Nat.not_even_iff_odd]; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  · by_cases hvb : v = b
    · subst hvb; simp only [not_true_eq_false, and_false, iff_false]
      change ¬Even (H.degree v)
      rw [Nat.not_even_iff_odd]; rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    · simp only [hva, hvb, not_false_eq_true, and_self, and_true]
      change Even (H.degree v) ↔ Even (G.degree v)
      rw [hdo v hva hvb]

/-- Single-edge clean absorption: if `s(a, b)` is deleted (`a, b` even in `G`), `L₀` is a clean
decomposition of `H = delEdges G {s(a, b)}`, and EVERY neighbor `w ≠ a` of `b` in `G` has
`1 ≤ endCount L₀ w`, then `G` admits a clean decomposition `L` of the SAME length `L₀.length`
with `endCount L b = 2`, `endCount L a = 0`, and unchanged `endCount` outside `{a, b}`! -/
theorem clean_absorb_single_edge_of_no_zero_nb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    [DecidableRel (delEdges G {s(a, b)}).Adj]
    {L₀ : List (PathPiece (delEdges G {s(a, b)}))}
    (hclean₀ : IsCleanDecomp (delEdges G {s(a, b)}) L₀)
    (hnb_pos : ∀ w : V, G.Adj b w → w ≠ a → 1 ≤ endCount L₀ w) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length = L₀.length ∧
      endCount L b = 2 ∧
      endCount L a = 0 ∧
      (∀ v : V, v ≠ a → v ≠ b → endCount L v = endCount L₀ v) := by
  let H := delEdges G {s(a, b)}
  obtain ⟨hda, hdb, hdo⟩ := degree_delSingle G hab
  change H.degree a + 1 = G.degree a at hda
  change H.degree b + 1 = G.degree b at hdb
  change ∀ v : V, v ≠ a → v ≠ b → H.degree v = G.degree v at hdo
  have hH_odd_a : Odd (H.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_b : Odd (H.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hle : H ≤ G := delEdges_le G {s(a, b)}
  let L₁ : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL₁_len : L₁.length = L₀.length := List.length_map _
  have hL₁_disj : PairwiseEdgeDisj L₁ := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL₁_u : edgeUnion L₁ = G.edgeSet \ {s(a, b)} := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL₁_ec : ∀ v : V, endCount L₁ v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  have hL₁_eca : endCount L₁ a = 1 := by rw [hL₁_ec]; exact hclean₀.2.1 a hH_odd_a
  have hL₁_ecb : endCount L₁ b = 1 := by rw [hL₁_ec]; exact hclean₀.2.1 b hH_odd_b
  have hnot_ba : s(b, a) ∉ edgeUnion L₁ := by
    rw [hL₁_u]; simp [Sym2.eq_swap]
  have hZ_empty : Finset.univ.filter (fun v : V => G.Adj b v ∧ endCount L₁ v = 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_cases hva : v = a
    · subst v; omega
    · have := hnb_pos v hv.1 hva; rw [hL₁_ec] at hv; omega
  have hsurp : (Finset.univ.filter (fun v : V => G.Adj b v ∧ endCount L₁ v = 0)).card < endCount L₁ a := by
    rw [hZ_empty, Finset.card_empty, hL₁_eca]; omega
  obtain ⟨L, hL_len, hL_disj, hL_u, hL_ecb, hL_eca, hL_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj b a hab.symm hnot_ba hsurp
  refine ⟨L, ⟨⟨hL_disj, ?_⟩, ?_, ?_⟩, by omega, by omega, by omega, ?_⟩
  · rw [hL_u, hL₁_u]; ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩)
      · exact hab.symm
      · exact he
    · intro he
      by_cases hba : e = s(b, a)
      · exact Or.inl hba
      · exact Or.inr ⟨he, by rwa [Sym2.eq_swap]⟩
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
    rw [hL_ecO v hvb hva, hL₁_ec]
    exact hclean₀.2.1 v (by rwa [hdo v hva hvb])
  · intro v hv_ev
    by_cases hvb : v = b
    · subst v; exact Or.inr (by omega)
    · by_cases hva : v = a
      · subst v; exact Or.inl (by omega)
      · rw [hL_ecO v hvb hva, hL₁_ec]
        exact hclean₀.2.2 v (by rwa [hdo v hva hvb])
  · intro v hva hvb
    rw [hL_ecO v hvb hva, hL₁_ec]

/-- Helper: For ANY even-order graph `H` with `evenVerts H = {e, f}` (`e ≠ f`) and `0 < H.degree e`,
there is a clean decomposition `L` of length `≤ n / 2` with `endCount L e = 2` and `endCount L f = 0`! -/
theorem clean_even_g_two_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : Even (Fintype.card V))
    {e f : V} (hef : e ≠ f)
    (heq : C1OrderedEvenMatching.evenVerts H = {e, f})
    (he_pos : 0 < H.degree e) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧
      L.length ≤ Fintype.card V / 2 ∧
      endCount L e = 2 ∧
      endCount L f = 0 := by
  have he_ev : Even (H.degree e) := by
    have hm : e ∈ C1OrderedEvenMatching.evenVerts H := by rw [heq]; simp
    exact (Finset.mem_filter.mp hm).2
  have hf_ev : Even (H.degree f) := by
    have hm : f ∈ C1OrderedEvenMatching.evenVerts H := by rw [heq]; simp
    exact (Finset.mem_filter.mp hm).2
  have hstar : ∀ u v : V, H.Adj u v → Even (H.degree u) → Even (H.degree v) → u = e ∨ v = e := by
    intro u v huv hu_ev hv_ev
    have hu : u ∈ ({e, f} : Finset V) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ev⟩
    have hv : v ∈ ({e, f} : Finset V) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl
    · exact Or.inl rfl
    · rcases hv with rfl | rfl
      · exact Or.inr rfl
      · exact (huv.ne rfl).elim
  obtain ⟨L, hcl, hcases⟩ := clean_star_plus_indep_choose_two H heven he_ev hstar
  rcases hcases with ⟨hdeg0, _, _⟩ | ⟨_, he2, hlen⟩
  · omega
  · have h2len := two_mul_length_of_clean hcl
    have htot := card_odd_add_even H
    have hev_card : (Finset.univ.filter (fun v : V => Even (H.degree v))).card = 2 := by
      change (C1OrderedEvenMatching.evenVerts H).card = 2
      rw [heq, Finset.card_pair hef]
    have he_in_sup : e ∈ evenSupport H L := mem_evenSupport.mpr ⟨he_ev, he2⟩
    have hf_not_sup : f ∉ evenSupport H L := by
      intro hf_in
      have hsub2 : ({e, f} : Finset V) ⊆ evenSupport H L := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl; exact he_in_sup; exact hf_in
      have hcard2 : 2 ≤ (evenSupport H L).card := by
        calc 2 = ({e, f} : Finset V).card := (Finset.card_pair hef).symm
          _ ≤ (evenSupport H L).card := Finset.card_le_card hsub2
      rcases heven with ⟨m, hm⟩
      omega
    have hf0 : endCount L f = 0 := by
      rcases hcl.2.2 f hf_ev with h0 | h2
      · exact h0
      · exact (hf_not_sup (mem_evenSupport.mpr ⟨hf_ev, h2⟩)).elim
    exact ⟨L, hcl, hlen, he2, hf0⟩

/-- Direct `g = 4` universal-vertex `HasCleanAtTwo`: if `evenVerts H = {a, b, c, d}` and `a` is
adjacent to `b, c, d`, then `H` has a clean decomposition `L` of length `≤ n / 2` with
`endCount L a = 2`! -/
theorem clean_even_g_four_of_universal_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {a b c d : V}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab : H.Adj a b) (hac : H.Adj a c) (had : H.Adj a d)
    (heq : C1OrderedEvenMatching.evenVerts H = {a, b, c, d}) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧
      L.length ≤ Fintype.card V / 2 ∧
      endCount L a = 2 := by
  classical
  have ha_ev : Even (H.degree a) := (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts H by rw [heq]; simp)).2
  have hb_ev : Even (H.degree b) := (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts H by rw [heq]; simp)).2
  have hc_ev : Even (H.degree c) := (Finset.mem_filter.mp (show c ∈ C1OrderedEvenMatching.evenVerts H by rw [heq]; simp)).2
  have hd_ev : Even (H.degree d) := (Finset.mem_filter.mp (show d ∈ C1OrderedEvenMatching.evenVerts H by rw [heq]; simp)).2
  let B : Finset V := {b, c, d}
  have hB_card : B.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hB_adj : ∀ x ∈ B, H.Adj a x := by
    intro x hx; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact hab; exact hac; exact had
  let S := starEdges a B
  let H₀ := delEdges H S
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset H a B hB_adj
  change H₀.degree a + B.card = H.degree a at hda
  change ∀ x ∈ B, H₀.degree x + 1 = H.degree x at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H₀.degree v = H.degree v at hdo
  have hH₀_odd : ∀ v : V, Odd (H₀.degree v) := by
    intro v
    by_cases hva : v = a
    · subst v; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    · by_cases hvB : v ∈ B
      · have h1 := hdb v hvB
        have hv_ev : Even (H.degree v) := by
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hvB
          rcases hvB with rfl | rfl | rfl; exact hb_ev; exact hc_ev; exact hd_ev
        rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rw [hdo v hva hvB, ← Nat.not_even_iff_odd]
        intro hv_ev
        have hm : v ∈ ({a, b, c, d} : Finset V) :=
          heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hva rfl
        · exact hvB (by simp [B])
        · exact hvB (by simp [B])
        · exact hvB (by simp [B])
  obtain ⟨L₀, ⟨hL₀_disj, hL₀_u⟩, hL₀_len, hL₀_ec⟩ := lovasz_all_odd_list H₀ hH₀_odd
  have hle : H₀ ≤ H := delEdges_le H S
  let L : List (PathPiece H) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hL₀_disj.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = H.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hL₀_u]
    ext e; simp only [Set.mem_image, H₀, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = 1 := fun v => by
    change endCount (L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))) ((homLe hle) v) = 1
    rw [endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v, hL₀_ec v]
  have hB_not : ∀ x ∈ B, s(a, x) ∉ edgeUnion L := by
    intro x hx hm; rw [hL_u] at hm; exact hm.2 ⟨x, hx, rfl⟩
  obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ :=
    phase1_absorb_subset L hL_disj a B hB_adj hB_not (fun v _ => by rw [hL_ec]) 2 (by rw [hB_card])
  have hBA_card : (B \ A).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hA_sub; omega
  obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hBA_card
  have hd'_mem : d' ∈ B \ A := by rw [hd'_eq]; exact Finset.mem_singleton_self d'
  have hd'_B : d' ∈ B := (Finset.mem_sdiff.mp hd'_mem).1
  have hd'_notA : d' ∉ A := (Finset.mem_sdiff.mp hd'_mem).2
  have had' : H.Adj a d' := hB_adj d' hd'_B
  have hnot_d'a : s(d', a) ∉ edgeUnion L₁ := by
    intro hm; rw [hL₁_u] at hm
    rcases hm with hmL | ⟨x, hxA, heq_e⟩
    · rw [Sym2.eq_swap] at hmL; exact hB_not d' hd'_B hmL
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact had'.ne.symm h1
      · exact hd'_notA (h2 ▸ hxA)
  have hL₁_eca_eq : endCount L₁ a = 3 := by rw [hL₁_eca, hL_ec]
  have hL₁_ecd' : endCount L₁ d' = 1 := by rw [hL₁_ecO d' had'.ne.symm hd'_notA, hL_ec]
  have hZ_sub : Finset.univ.filter (fun v : V => H.Adj d' v ∧ endCount L₁ v = 0) ⊆ A := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hvA
    by_cases hva : v = a
    · subst v; omega
    · rw [hL₁_ecO v hva hvA, hL_ec] at hv; omega
  have hsurp : (Finset.univ.filter (fun v : V => H.Adj d' v ∧ endCount L₁ v = 0)).card < endCount L₁ a := by
    calc (Finset.univ.filter (fun v : V => H.Adj d' v ∧ endCount L₁ v = 0)).card
        ≤ A.card := Finset.card_le_card hZ_sub
      _ = 2 := hA_card
      _ < 3 := by omega
      _ = endCount L₁ a := hL₁_eca_eq.symm
  obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_ecd', hL₂_eca, hL₂_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj d' a had'.symm hnot_d'a hsurp
  have hB_eq : B = insert d' A := by
    ext x; constructor
    · intro hx; by_cases hxA : x ∈ A
      · exact Finset.mem_insert_of_mem hxA
      · have hxBA : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
        rw [hd'_eq, Finset.mem_singleton] at hxBA; rw [hxBA]; exact Finset.mem_insert_self _ _
    · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxA; exact hd'_B; exact hA_sub hxA
  refine ⟨L₂, ⟨⟨hL₂_disj, ?_⟩, ?_, ?_⟩, by omega, by omega⟩
  · rw [hL₂_u, hL₁_u, hL_u]
    ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, S, starEdges]
    constructor
    · rintro (rfl | ⟨he, _⟩ | ⟨x, hxA, rfl⟩)
      · exact had'.symm
      · exact he
      · exact hB_adj x (hA_sub hxA)
    · intro he
      by_cases hS : ∃ x ∈ B, e = s(a, x)
      · rcases hS with ⟨x, hxB, rfl⟩
        rw [hB_eq, Finset.mem_insert] at hxB
        rcases hxB with rfl | hxA
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr ⟨x, hxA, rfl⟩)
      · exact Or.inr (Or.inl ⟨he, hS⟩)
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hvB : v ∉ B := fun hm => by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hb_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hc_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hd_ev
    have hvd' : v ≠ d' := fun h => hvB (h ▸ hd'_B)
    have hvA : v ∉ A := fun h => hvB (hA_sub h)
    rw [hL₂_ecO v hvd' hva, hL₁_ecO v hva hvA, hL_ec]
  · intro v hv_ev
    by_cases hva : v = a
    · subst v; exact Or.inr (by omega)
    · by_cases hvd' : v = d'
      · subst v; exact Or.inr (by omega)
      · by_cases hvA : v ∈ A
        · rw [hL₂_ecO v hvd' hva]
          have := hL₁_ecA v hvA; rw [hL_ec] at this; exact Or.inl (by omega)
        · exfalso
          have hm : v ∈ ({a, b, c, d} : Finset V) :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
          have hvB : v ∈ B := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact (hva rfl).elim
            · exact by simp [B]
            · exact by simp [B]
            · exact by simp [B]
          rw [hB_eq, Finset.mem_insert] at hvB
          rcases hvB with rfl | h; exact hvd' rfl; exact hvA h

/-- **Complete `g = 4` `HasCleanAtTwo` Theorem (`clean_even_g_four_choose_two`):**
For EVERY even-order graph `H` with `evenVerts H = {v, x, y, z}` (4 distinct vertices),
`0 < H.degree v`, such that `H[V_E(H)]` is NOT `K₃({x, y, z}) ⊔ {v}`, there exists a clean
decomposition `L` of `H` of length `≤ n / 2` with **`endCount L v = 2`**! -/
theorem clean_even_g_four_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : Even (Fintype.card V))
    {v x y z : V}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : C1OrderedEvenMatching.evenVerts H = {v, x, y, z})
    (hv_pos : 0 < H.degree v)
    (hnot_k3_iso : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬H.Adj v x ∧ ¬H.Adj v y ∧ ¬H.Adj v z)) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧
      L.length ≤ Fintype.card V / 2 ∧
      endCount L v = 2 := by
  classical
  have hv_ev : Even (H.degree v) := (Finset.mem_filter.mp (show v ∈ C1OrderedEvenMatching.evenVerts H by rw [heq]; simp)).2
  by_cases htri : H.Adj x y ∧ H.Adj y z ∧ H.Adj x z
  · have hnb_v : H.Adj v x ∨ H.Adj v y ∨ H.Adj v z := by
      by_contra hnone; push Not at hnone
      exact hnot_k3_iso ⟨htri.1, htri.2.1, htri.2.2, hnone.1, hnone.2.1, hnone.2.2⟩
    by_cases hall : H.Adj v x ∧ H.Adj v y ∧ H.Adj v z
    · exact clean_even_g_four_of_universal_choose_two H hxy hxz hyz hall.1 hall.2.1 hall.2.2 heq
    · have hex_abc : ∃ a b c : V,
          a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
          C1OrderedEvenMatching.evenVerts H = {v, a, b, c} ∧
          H.Adj v a ∧ ¬H.Adj v c ∧ H.Adj b c := by
        by_cases hvx_a : H.Adj v x
        · by_cases hvy_a : H.Adj v y
          · have hvz_n : ¬H.Adj v z := fun h => hall ⟨hvx_a, hvy_a, h⟩
            exact ⟨x, y, z, hxy, hxz, hyz, hvx, hvy, hvz, heq, hvx_a, hvz_n, htri.2.1⟩
          · exact ⟨x, z, y, hxz, hxy, hyz.symm, hvx, hvz, hvy,
              by rw [heq]; ext u; simp [or_comm],
              hvx_a, hvy_a, htri.2.1.symm⟩
        · rcases hnb_v with h | hvy_a | hvz_a
          · exact (hvx_a h).elim
          · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, hvy, hvz, hvx,
              by rw [heq]; ext u; simp [or_comm, or_left_comm],
              hvy_a, hvx_a, htri.2.2.symm⟩
          · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, hvz, hvy, hvx,
              by rw [heq]; ext u; simp [or_comm, or_left_comm],
              hvz_a, hvx_a, htri.1.symm⟩
      obtain ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc, heq', hva_adj, hvc_not, hbc_adj⟩ := hex_abc
      have ha_ev' : Even (H.degree a) := (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts H by rw [heq']; simp)).2
      let H' := delEdges H {s(a, v)}
      have hev_H' : C1OrderedEvenMatching.evenVerts H' = {b, c} := by
        rw [evenVerts_delSingle H hva_adj.symm ha_ev' hv_ev, heq']
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h1, h2⟩
          · exact (h2 rfl).elim
          · exact (h1 rfl).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hab.symm, hvb.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hac.symm, hvc.symm⟩
      have hb_adj_H' : H'.Adj b c := by
        refine ⟨hbc_adj, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
        exact ⟨fun h => hab h.1.symm, fun h => hvb h.1.symm⟩
      have hb_pos_H' : 0 < H'.degree b := by
        rw [← H'.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨c, (mem_neighborFinset H' b c).mpr hb_adj_H'⟩
      obtain ⟨L₀, hcl₀, hlen₀, hb2, hc0⟩ :=
        clean_even_g_two_choose_two H' heven hbc hev_H' hb_pos_H'
      have hnb_pos : ∀ w : V, H.Adj v w → w ≠ a → 1 ≤ endCount L₀ w := by
        intro w hvw hwa
        by_cases hwb : w = b
        · subst w; omega
        · by_cases hwc : w = c
          · subst w; exact (hvc_not hvw).elim
          · have hw_odd : Odd (H'.degree w) := by
              rw [← Nat.not_even_iff_odd]; intro hw_ev
              have hm : w ∈ ({b, c} : Finset V) :=
                hev_H' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ev⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl; exact hwb rfl; exact hwc rfl
            rw [hcl₀.2.1 w hw_odd]
      obtain ⟨L, hcl, hlen, hv2, _, _⟩ :=
        clean_absorb_single_edge_of_no_zero_nb H hva_adj.symm ha_ev' hv_ev hcl₀ hnb_pos
      exact ⟨L, hcl, by omega, hv2⟩
  · have hapex : IsApexEvenForest H v := by
      intro u p hp
      have hlen : 3 ≤ p.length := hp.three_le_length
      have hsup_sub : ∀ w ∈ p.support, w = x ∨ w = y ∨ w = z := by
        intro w hw
        have hedge : ∃ w', (evenSubgraphMinus H v).Adj w w' := by
          cases hp_eq : p with
          | nil => rw [hp_eq] at hlen; simp at hlen
          | @cons a b c hab q =>
            rw [hp_eq, Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hwq
            · exact ⟨b, hab⟩
            · have hq_ne : ¬q.Nil := by
                intro hqn
                have h0 : q.length = 0 := by cases q with | nil => rfl | cons _ _ => cases hqn
                rw [hp_eq, Walk.length_cons, h0] at hlen; omega
              clear hp hlen hp_eq hab p
              induction q with
              | nil => exact (hq_ne Walk.Nil.nil).elim
              | @cons d e f hde r ihr =>
                rw [Walk.support_cons, List.mem_cons] at hwq
                rcases hwq with rfl | hwr
                · exact ⟨e, hde⟩
                · cases r with
                  | nil =>
                    rw [Walk.support_nil, List.mem_singleton] at hwr
                    subst hwr; exact ⟨d, hde.symm⟩
                  | cons h1 h2 =>
                    exact ihr hwr (fun hn => by cases hn)
        rcases hedge with ⟨w', hww'⟩
        have hw_ev : Even (H.degree w) := hww'.2.1
        have hw_ne_v : w ≠ v := hww'.2.2.2.1
        have hm : w ∈ ({v, x, y, z} : Finset V) :=
          heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ev⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | h; exact (hw_ne_v rfl).elim; exact h
      cases p with
      | nil => simp at hlen
      | @cons _ u₁ _ huu₁ q₁ =>
        cases q₁ with
        | nil => simp at hlen
        | @cons _ u₂ _ hu₁u₂ q₂ =>
          cases q₂ with
          | nil => simp at hlen
          | @cons _ u₃ _ hu₂u₃ q₃ =>
            have hu12 : u₁ ≠ u₂ := hu₁u₂.ne
            have huu1 : u ≠ u₁ := huu₁.ne
            have huu2 : u ≠ u₂ := by
              intro heq2; subst heq2
              have hnd_e := hp.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd_e
              exact hnd_e.1 (Or.inl Sym2.eq_swap)
            have hsub3 : ∀ w ∈ [u, u₁, u₂], w = x ∨ w = y ∨ w = z := fun w hw =>
              hsup_sub w (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                simp only [Walk.support_cons, List.mem_cons]
                rcases hw with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl)))
            have hu_mem := hsub3 u (by simp)
            have hu1_mem := hsub3 u₁ (by simp)
            have hu2_mem := hsub3 u₂ (by simp)
            have hu3_eq_u : u₃ = u := by
              by_contra hu3_ne
              have htail := hp.support_nodup
              simp only [Walk.support_cons, List.tail_cons] at htail
              have h1 := List.nodup_cons.mp htail
              have h2 := List.nodup_cons.mp h1.2
              have hu3_ne1 : u₃ ≠ u₁ := fun h => h1.1 (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support q₃))
              have hu3_ne2 : u₃ ≠ u₂ := fun h => h2.1 (h ▸ Walk.start_mem_support q₃)
              have hu3_mem : u₃ = x ∨ u₃ = y ∨ u₃ = z :=
                hsup_sub u₃ (by simp [Walk.support_cons])
              rcases hu_mem with rfl | rfl | rfl <;>
                rcases hu1_mem with rfl | rfl | rfl <;>
                rcases hu2_mem with rfl | rfl | rfl <;>
                rcases hu3_mem with rfl | rfl | rfl <;>
                simp_all
            subst u₃
            have e1 : H.Adj u u₁ := huu₁.1
            have e2 : H.Adj u₁ u₂ := hu₁u₂.1
            have e3 : H.Adj u₂ u := hu₂u₃.1
            rcases hu_mem with rfl | rfl | rfl <;>
              rcases hu1_mem with rfl | rfl | rfl <;>
              rcases hu2_mem with rfl | rfl | rfl <;>
              first
              | exact (huu1 rfl).elim
              | exact (huu2 rfl).elim
              | exact (hu12 rfl).elim
              | exact htri ⟨e1, e2, e3.symm⟩
              | exact htri ⟨e3.symm, e2.symm, e1⟩
              | exact htri ⟨e1.symm, e3.symm, e2⟩
              | exact htri ⟨e2, e3, e1.symm⟩
              | exact htri ⟨e3, e1, e2.symm⟩
              | exact htri ⟨e2.symm, e1.symm, e3⟩
    obtain ⟨L, hcl, hv2, hbd⟩ := apex_forest_clean_decomp H hv_ev hv_pos hapex
    have h2len := two_mul_length_of_clean hcl
    have htot := card_odd_add_even H
    have hv_in_sup : v ∈ evenSupport H L := mem_evenSupport.mpr ⟨hv_ev, hv2⟩
    have hv_in_ev : v ∈ Finset.univ.filter (fun u : V => Even (H.degree u)) := by simp [hv_ev]
    have hsup_card : (evenSupport H L).card = ((evenSupport H L).erase v).card + 1 :=
      (Finset.card_erase_add_one hv_in_sup).symm
    have hev_card : (Finset.univ.filter (fun u : V => Even (H.degree u))).card = 4 := by
      change (C1OrderedEvenMatching.evenVerts H).card = 4
      rw [heq]
      rw [Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]),
          Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_pair hyz]
    have herase_card : ((Finset.univ.filter (fun u : V => Even (H.degree u))).erase v).card = 3 := by
      have := Finset.card_erase_add_one hv_in_ev; omega
    rcases heven with ⟨m, hm⟩
    exact ⟨L, hcl, by omega, hv2⟩

/- ### Section 3: The Five `g = 6` Clean Closers (154 / 156 Unlabeled Topologies, ALL `Δ`!) -/

/-- **Closer 1 (`clean_even_g_six_of_deg1_in_VE`):**
If `G` has even order, `(evenVerts G).card = 6`, and `b ∈ evenVerts G` has a UNIQUE even neighbor
`a` in `G`, then deleting `s(a, b)` drops `g` to `4` (unconditionally solved by
`clean_even_g_le_four_uncond`) and absorbs `s(a, b)` cleanly with ZERO new paths! -/
theorem clean_even_g_six_of_deg1_in_VE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card = 6)
    {a b : V} (hab : G.Adj a b)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (hdeg1 : ∀ w : V, G.Adj b w → Even (G.degree w) → w = a) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  let H := delEdges G {s(a, b)}
  have hev_H : C1OrderedEvenMatching.evenVerts H = C1OrderedEvenMatching.evenVerts G \ {a, b} :=
    evenVerts_delSingle G hab ha_ev hb_ev
  have hab_sub : ({a, b} : Finset V) ⊆ C1OrderedEvenMatching.evenVerts G := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hcard_H : (C1OrderedEvenMatching.evenVerts H).card ≤ 4 := by
    rw [hev_H]
    have h1 := Finset.card_sdiff_add_card_eq_card hab_sub
    rw [Finset.card_pair hab.ne] at h1
    omega
  obtain ⟨L₀, hcl₀, hlen₀⟩ := clean_even_g_le_four_uncond H heven hcard_H
  obtain ⟨_, _, hdo⟩ := degree_delSingle G hab
  change ∀ v : V, v ≠ a → v ≠ b → H.degree v = G.degree v at hdo
  have hnb_pos : ∀ w : V, G.Adj b w → w ≠ a → 1 ≤ endCount L₀ w := by
    intro w hbw hwa
    have hw_odd_G : Odd (G.degree w) := by
      rw [← Nat.not_even_iff_odd]; intro hw_ev; exact hwa (hdeg1 w hbw hw_ev)
    have hwb : w ≠ b := hbw.ne.symm
    have hw_odd_H : Odd (H.degree w) := by rwa [hdo w hwa hwb]
    rw [hcl₀.2.1 w hw_odd_H]
  obtain ⟨L, hcl, hlen, _, _, _⟩ :=
    clean_absorb_single_edge_of_no_zero_nb G hab ha_ev hb_ev hcl₀ hnb_pos
  exact ⟨L, hcl, by omega⟩

/-- **Closer 2 (`clean_even_g_six_of_good_deg2_in_VE`):**
If `G` has even order, `evenVerts G = {a, b, v, x, y, z}` (6 distinct vertices), `b` has EXACT
two even neighbors `a` and `v`, `0 < G.degree v`, and `G[{v, x, y, z}] ≠ K₃({x, y, z}) ⊔ {v}`,
then deleting `s(a, b)` gives `g(H) = 4` with `HasCleanAtTwo H v` (`clean_even_g_four_choose_two`),
and absorbing `s(a, b)` yields a clean decomposition of `G` of length `≤ n / 2`! -/
theorem clean_even_g_six_of_good_deg2_in_VE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    {a b v x y z : V}
    (hav : a ≠ v) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbv : b ≠ v) (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, v, x, y, z})
    (hab : G.Adj a b)
    (hdeg2 : ∀ w : V, G.Adj b w → Even (G.degree w) → w = a ∨ w = v)
    (hv_pos : 0 < G.degree v)
    (hnot_k3_iso : ¬(G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ ¬G.Adj v x ∧ ¬G.Adj v y ∧ ¬G.Adj v z)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have ha_ev : Even (G.degree a) := (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hb_ev : Even (G.degree b) := (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  let H := delEdges G {s(a, b)}
  have hev_H : C1OrderedEvenMatching.evenVerts H = {v, x, y, z} := by
    rw [evenVerts_delSingle G hab ha_ev hb_ev, heq]
    ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hav.symm, hbv.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hax.symm, hbx.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hay.symm, hby.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), haz.symm, hbz.symm⟩
  obtain ⟨_, _, hdo⟩ := degree_delSingle G hab
  change ∀ u : V, u ≠ a → u ≠ b → H.degree u = G.degree u at hdo
  have hv_pos_H : 0 < H.degree v := by rw [hdo v hav.symm hbv.symm]; exact hv_pos
  have hH_adj_iff : ∀ u w : V, u ≠ a → u ≠ b → w ≠ a → w ≠ b → (H.Adj u w ↔ G.Adj u w) := by
    intro u w hua hub _ _
    change (G.Adj u w ∧ s(u, w) ∉ ({s(a, b)} : Set (Sym2 V))) ↔ G.Adj u w
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hua hc.1, fun hc => hub hc.1⟩⟩
  have hnot_k3_H : ¬(H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧ ¬H.Adj v x ∧ ¬H.Adj v y ∧ ¬H.Adj v z) := by
    rw [hH_adj_iff x y hax.symm hbx.symm hay.symm hby.symm,
        hH_adj_iff y z hay.symm hby.symm haz.symm hbz.symm,
        hH_adj_iff x z hax.symm hbx.symm haz.symm hbz.symm,
        hH_adj_iff v x hav.symm hbv.symm hax.symm hbx.symm,
        hH_adj_iff v y hav.symm hbv.symm hay.symm hby.symm,
        hH_adj_iff v z hav.symm hbv.symm haz.symm hbz.symm]
    exact hnot_k3_iso
  obtain ⟨L₀, hcl₀, hlen₀, hv2⟩ :=
    clean_even_g_four_choose_two H heven hvx hvy hvz hxy hxz hyz hev_H hv_pos_H hnot_k3_H
  have hnb_pos : ∀ w : V, G.Adj b w → w ≠ a → 1 ≤ endCount L₀ w := by
    intro w hbw hwa
    rcases Nat.even_or_odd (G.degree w) with hw_ev | hw_odd
    · rcases hdeg2 w hbw hw_ev with rfl | rfl
      · exact (hwa rfl).elim
      · omega
    · have hwb : w ≠ b := hbw.ne.symm
      rw [hcl₀.2.1 w (by rwa [hdo w hwa hwb])]
  obtain ⟨L, hcl, hlen, _, _, _⟩ :=
    clean_absorb_single_edge_of_no_zero_nb G hab ha_ev hb_ev hcl₀ hnb_pos
  exact ⟨L, hcl, by omega⟩

/-- **Closer 3 (`clean_even_g_six_of_star3_nonadj_exc1` — 1-Exception Non-Adjacent `K_{1,3}` Star!):**
Kills `K_{2,2,2}` (`n ≥ 8`), `K₆ - P₄`, `K₆ - 2K₂`, and 12 other dense 6-vertex graphs!
Given `evenVerts G = {a, b, c, d, e, f}` with `¬G.Adj a f`, `0 < G.degree e`, `B = {b, c, d} ⊆ N(a)`,
and `b_exc ∈ B` such that every `x ∈ B` with `x ≠ b_exc` has a non-neighbor in `(B.erase x) ∪ {f}`:
deletes `starEdges a B` (`g(H) = 2` on `{e, f}`), chooses `e : 2, f : 0`, forces `b_exc` into `A`
at step 1 (`Z_a = ∅ < 1`), absorbs a 2nd element of `B \ {b_exc}` via `absorb_one_of_set_of_nb_surplus`
(`|Z_a| = 1 < 2`), and absorbs the remaining `d' ≠ b_exc` via `absorb_uncovered_edge_of_nb_surplus`
(`|Z_{d'}| ≤ 2 < 3 = endCount a`)! -/
theorem clean_even_g_six_of_star3_nonadj_exc1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    {a b c d e f b_exc : V}
    (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d, e, f})
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hnot_af : ¬G.Adj a f)
    (he_pos : 0 < G.degree e)
    (hbexc_mem : b_exc ∈ ({b, c, d} : Finset V))
    (hgood : ∀ x ∈ ({b, c, d} : Finset V), x ≠ b_exc →
      ∃ w ∈ (({b, c, d} : Finset V).erase x ∪ {f}), ¬G.Adj x w) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have ha_ev : Even (G.degree a) := (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hb_ev : Even (G.degree b) := (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hc_ev : Even (G.degree c) := (Finset.mem_filter.mp (show c ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hd_ev : Even (G.degree d) := (Finset.mem_filter.mp (show d ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have he_ev : Even (G.degree e) := (Finset.mem_filter.mp (show e ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hf_ev : Even (G.degree f) := (Finset.mem_filter.mp (show f ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  let B : Finset V := {b, c, d}
  have hB_card : B.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hB_adj : ∀ x ∈ B, G.Adj a x := by
    intro x hx; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact hab; exact hac; exact had
  have ha_notB : a ∉ B := fun hm => (hB_adj a hm).ne rfl
  have he_notB : e ∉ B := by simp [B, hbe.symm, hce.symm, hde.symm]
  have hf_notB : f ∉ B := by simp [B, hbf.symm, hcf.symm, hdf.symm]
  let S := starEdges a B
  let H := delEdges G S
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset G a B hB_adj
  change H.degree a + B.card = G.degree a at hda
  change ∀ x ∈ B, H.degree x + 1 = G.degree x at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H.degree v = G.degree v at hdo
  have hev_H : C1OrderedEvenMatching.evenVerts H = {e, f} := by
    ext v; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hva : v = a
    · subst v; simp only [hae, haf, or_self, iff_false]
      rw [Nat.not_even_iff_odd]; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    · by_cases hvB : v ∈ B
      · have h1 := hdb v hvB
        have hv_ne_e : v ≠ e := fun h => he_notB (h ▸ hvB)
        have hv_ne_f : v ≠ f := fun h => hf_notB (h ▸ hvB)
        simp only [hv_ne_e, hv_ne_f, or_self, iff_false]
        have hv_ev : Even (G.degree v) := by
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hvB
          rcases hvB with rfl | rfl | rfl; exact hb_ev; exact hc_ev; exact hd_ev
        rw [Nat.not_even_iff_odd]; rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rw [hdo v hva hvB]
        constructor
        · intro hv_ev
          have hm : v ∈ ({a, b, c, d, e, f} : Finset V) :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hva rfl).elim
          · exact (hvB (by simp [B])).elim
          · exact (hvB (by simp [B])).elim
          · exact (hvB (by simp [B])).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl); exact he_ev; exact hf_ev
  have he_pos_H : 0 < H.degree e := by rw [hdo e hae.symm he_notB]; exact he_pos
  obtain ⟨L₀, hcl₀, hlen₀, he2, hf0⟩ := clean_even_g_two_choose_two H heven hef hev_H he_pos_H
  have hle : H ≤ G := delEdges_le G S
  let L : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hcl₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = G.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hcl₀.1.2]
    ext q; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨q', hq', rfl⟩; induction q' using Sym2.ind with | _ x y => exact hq'
    · intro hq; induction q using Sym2.ind with | _ x y => exact ⟨s(x, y), hq, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  have hL_ec_one : ∀ v : V, v ≠ e → v ≠ f → endCount L v = 1 := by
    intro v hve hvf
    rw [hL_ec]
    have hv_odd : Odd (H.degree v) := by
      rw [← Nat.not_even_iff_odd]; intro hv_ev
      have hm : v ∈ ({e, f} : Finset V) :=
        hev_H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hve rfl; exact hvf rfl
    exact hcl₀.2.1 v hv_odd
  have hB_not : ∀ x ∈ B, s(a, x) ∉ edgeUnion L := by
    intro x hx hm; rw [hL_u] at hm; exact hm.2 ⟨x, hx, rfl⟩
  -- Step 1: Absorb `s(a, b_exc)` FIRST (`Z_a = ∅ < 1 = endCount L b_exc` since `¬G.Adj a f`)!
  have hZa0 : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L v = 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_cases hvf : v = f
    · subst v; exact hnot_af hv.1
    · by_cases hve : v = e
      · subst v; rw [hL_ec] at hv; omega
      · rw [hL_ec_one v hve hvf] at hv; omega
  have hsurp1 : (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L v = 0)).card < endCount L b_exc := by
    rw [hZa0, Finset.card_empty, hL_ec_one b_exc (fun h => he_notB (h ▸ hbexc_mem)) (fun h => hf_notB (h ▸ hbexc_mem))]
    omega
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecb, hL₁_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L hL_disj a b_exc (hB_adj b_exc hbexc_mem) (hB_not b_exc hbexc_mem) hsurp1
  have hL₁_eca_eq : endCount L₁ a = 2 := by rw [hL₁_eca, hL_ec_one a hae haf]
  have hL₁_ecb_eq : endCount L₁ b_exc = 0 := by
    have := hL_ec_one b_exc (fun h => he_notB (h ▸ hbexc_mem)) (fun h => hf_notB (h ▸ hbexc_mem)); omega
  -- Step 2: Absorb ONE of `T = B.erase b_exc` into `a` (`|Z_a| ≤ |{b_exc}| = 1 < 2 = ∑_{y ∈ T} endCount L₁ y`)!
  let T := B.erase b_exc
  have hT_card : T.card = 2 := by
    have h1 : (B.erase b_exc).card + 1 = B.card := Finset.card_erase_add_one hbexc_mem
    dsimp only [T]; omega
  have hT_adj : ∀ y ∈ T, G.Adj a y := fun y hy => hB_adj y (Finset.mem_erase.mp hy).2
  have hT_not : ∀ y ∈ T, s(a, y) ∉ edgeUnion L₁ := by
    intro y hy hm
    rw [hL₁_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hmL
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact (Finset.mem_erase.mp hy).1 rfl
      · exact (hB_adj b_exc hbexc_mem).ne h1
    · exact hB_not y (Finset.mem_erase.mp hy).2 hmL
  have hT_ec : ∀ y ∈ T, endCount L₁ y = 1 := by
    intro y hy
    have hyB : y ∈ B := (Finset.mem_erase.mp hy).2
    have hya : y ≠ a := (hB_adj y hyB).ne.symm
    have hyb : y ≠ b_exc := (Finset.mem_erase.mp hy).1
    rw [hL₁_ecO y hya hyb, hL_ec_one y (fun h => he_notB (h ▸ hyB)) (fun h => hf_notB (h ▸ hyB))]
  have hZa1_sub : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0) ⊆ {b_exc} := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
    by_contra hvb
    by_cases hva : v = a
    · subst v; omega
    · rw [hL₁_ecO v hva hvb] at hv
      by_cases hvf : v = f
      · subst v; exact hnot_af hv.1
      · by_cases hve : v = e
        · subst v; rw [hL_ec] at hv; omega
        · rw [hL_ec_one v hve hvf] at hv; omega
  have hsurp2 : (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0)).card <
      ∑ y ∈ T, endCount L₁ y := by
    have hsum : ∑ y ∈ T, endCount L₁ y = 2 := by
      rw [Finset.sum_congr rfl hT_ec, Finset.sum_const, smul_eq_mul, mul_one, hT_card]
    calc (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0)).card
        ≤ ({b_exc} : Finset V).card := Finset.card_le_card hZa1_sub
      _ = 1 := Finset.card_singleton _
      _ < 2 := by omega
      _ = ∑ y ∈ T, endCount L₁ y := hsum.symm
  obtain ⟨x, hxT, L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_ecx, hL₂_ecO⟩ :=
    absorb_one_of_set_of_nb_surplus L₁ hL₁_disj a T hT_adj hT_not hsurp2
  have hxB : x ∈ B := (Finset.mem_erase.mp hxT).2
  have hxb : x ≠ b_exc := (Finset.mem_erase.mp hxT).1
  have hL₂_eca_eq : endCount L₂ a = 3 := by omega
  have hL₂_ecx_eq : endCount L₂ x = 0 := by have := hT_ec x hxT; omega
  -- Extract the unique remaining vertex `d' ∈ T.erase x`!
  have hTx_card : (T.erase x).card = 1 := by
    have := Finset.card_erase_add_one hxT; omega
  obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hTx_card
  have hd'_mem : d' ∈ T.erase x := by rw [hd'_eq]; exact Finset.mem_singleton_self d'
  have hd'_ne_x : d' ≠ x := (Finset.mem_erase.mp hd'_mem).1
  have hd'_T : d' ∈ T := (Finset.mem_erase.mp hd'_mem).2
  have hd'_ne_bexc : d' ≠ b_exc := (Finset.mem_erase.mp hd'_T).1
  have hd'_B : d' ∈ B := (Finset.mem_erase.mp hd'_T).2
  have had' : G.Adj a d' := hB_adj d' hd'_B
  have hB_eq : B = {d', b_exc, x} := by
    ext u; constructor
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hub : u = b_exc; exact Or.inr (Or.inl hub)
      by_cases hux : u = x; exact Or.inr (Or.inr hux)
      have huTx : u ∈ T.erase x := Finset.mem_erase.mpr ⟨hux, Finset.mem_erase.mpr ⟨hub, hu⟩⟩
      rw [hd'_eq, Finset.mem_singleton] at huTx; exact Or.inl huTx
    · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl; exact hd'_B; exact hbexc_mem; exact hxB
  -- Step 3: Absorb `s(d', a)` using `hgood d' hd'_B hd'_ne_bexc`: `|Z_{d'}| ≤ 2 < 3 = endCount L₂ a`!
  have hnot_d'a : s(d', a) ∉ edgeUnion L₂ := by
    intro hm; rw [hL₂_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₁
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact had'.ne.symm h1
      · exact hd'_ne_x h2
    · rw [Sym2.eq_swap] at hm₁; exact hT_not d' hd'_T hm₁
  have hZ_sub3 : Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₂ v = 0) ⊆
      (B.erase d' ∪ {f}).filter (fun v => G.Adj d' v) := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨?_, hv.1⟩
    have hv_ne_a : v ≠ a := fun h => by subst v; omega
    by_cases hvx : v = x
    · subst v; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hd'_ne_x.symm, hxB⟩)
    · rw [hL₂_ecO v hv_ne_a hvx] at hv
      by_cases hvb : v = b_exc
      · subst v; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hd'_ne_bexc.symm, hbexc_mem⟩)
      · rw [hL₁_ecO v hv_ne_a hvb] at hv
        by_cases hvf : v = f
        · subst v; exact Finset.mem_union_right _ (Finset.mem_singleton_self f)
        · by_cases hve : v = e
          · subst v; rw [hL_ec] at hv; omega
          · rw [hL_ec_one v hve hvf] at hv; omega
  obtain ⟨w_miss, hw_miss_mem, hw_miss_not⟩ := hgood d' hd'_B hd'_ne_bexc
  have hcard_U : (B.erase d' ∪ {f}).card ≤ 3 := by
    have h1 : (B.erase d').card = 2 := by have := Finset.card_erase_add_one hd'_B; omega
    calc (B.erase d' ∪ {f}).card ≤ (B.erase d').card + ({f} : Finset V).card := Finset.card_union_le _ _
      _ = 3 := by simp [h1]
  have hcard_filt : ((B.erase d' ∪ {f}).filter (fun v => G.Adj d' v)).card ≤ 2 := by
    have hsub_er : (B.erase d' ∪ {f}).filter (fun v => G.Adj d' v) ⊆ (B.erase d' ∪ {f}).erase w_miss := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_erase] at hv ⊢
      exact ⟨fun h => hw_miss_not (h ▸ hv.2), hv.1⟩
    have h1 : ((B.erase d' ∪ {f}).erase w_miss).card + 1 = (B.erase d' ∪ {f}).card :=
      Finset.card_erase_add_one hw_miss_mem
    calc ((B.erase d' ∪ {f}).filter (fun v => G.Adj d' v)).card
        ≤ ((B.erase d' ∪ {f}).erase w_miss).card := Finset.card_le_card hsub_er
      _ ≤ 2 := by omega
  have hsurp3 : (Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₂ v = 0)).card < endCount L₂ a := by
    calc (Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₂ v = 0)).card
        ≤ ((B.erase d' ∪ {f}).filter (fun v => G.Adj d' v)).card := Finset.card_le_card hZ_sub3
      _ ≤ 2 := hcard_filt
      _ < 3 := by omega
      _ = endCount L₂ a := hL₂_eca_eq.symm
  obtain ⟨L₃, hL₃_len, hL₃_disj, hL₃_u, hL₃_ecd', hL₃_eca, hL₃_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₂ hL₂_disj d' a had'.symm hnot_d'a hsurp3
  have hL₂_ecd'_eq : endCount L₂ d' = 1 := by
    rw [hL₂_ecO d' had'.ne.symm hd'_ne_x, hT_ec d' hd'_T]
  refine ⟨L₃, ⟨⟨hL₃_disj, ?_⟩, ?_, ?_⟩, by omega⟩
  · rw [hL₃_u, hL₂_u, hL₁_u, hL_u]
    ext q; simp only [Set.mem_insert_iff, Set.mem_sdiff, S, starEdges, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | ⟨hq, _⟩)
      · exact had'.symm
      · exact hB_adj x hxB
      · exact hB_adj b_exc hbexc_mem
      · exact hq
    · intro hq
      by_cases hS : ∃ u ∈ B, q = s(a, u)
      · rcases hS with ⟨u, huB, rfl⟩
        rw [hB_eq] at huB; simp only [Finset.mem_insert, Finset.mem_singleton] at huB
        rcases huB with rfl | rfl | rfl
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨hq, hS⟩))
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hve : v ≠ e := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ he_ev)
    have hvf : v ≠ f := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hf_ev)
    have hvB : v ∉ B := fun hm => by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hb_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hc_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hd_ev
    have hvd' : v ≠ d' := fun h => hvB (h ▸ hd'_B)
    have hvx : v ≠ x := fun h => hvB (h ▸ hxB)
    have hvb : v ≠ b_exc := fun h => hvB (h ▸ hbexc_mem)
    rw [hL₃_ecO v hvd' hva, hL₂_ecO v hva hvx, hL₁_ecO v hva hvb, hL_ec_one v hve hvf]
  · intro v hv_ev
    by_cases hva : v = a
    · subst v; exact Or.inr (by omega)
    · by_cases hvd' : v = d'
      · subst v; exact Or.inr (by omega)
      · rw [hL₃_ecO v hvd' hva]
        by_cases hvx : v = x
        · subst v; exact Or.inl hL₂_ecx_eq
        · rw [hL₂_ecO v hva hvx]
          by_cases hvb : v = b_exc
          · subst v; exact Or.inl hL₁_ecb_eq
          · rw [hL₁_ecO v hva hvb, hL_ec]
            have hm : v ∈ ({a, b, c, d, e, f} : Finset V) :=
              heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hva rfl).elim
            · have hvB : v ∈ ({d', b_exc, x} : Finset V) := hB_eq ▸ by simp [B]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
              rcases hvB with h | h | h; exact (hvd' h).elim; exact (hvb h).elim; exact (hvx h).elim
            · have hvB : v ∈ ({d', b_exc, x} : Finset V) := hB_eq ▸ by simp [B]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
              rcases hvB with h | h | h; exact (hvd' h).elim; exact (hvb h).elim; exact (hvx h).elim
            · have hvB : v ∈ ({d', b_exc, x} : Finset V) := hB_eq ▸ by simp [B]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
              rcases hvB with h | h | h; exact (hvd' h).elim; exact (hvb h).elim; exact (hvx h).elim
            · exact Or.inr he2
            · exact Or.inl hf0

/-- **Closer 4 (`clean_even_g_six_of_forced_oddStar` — Forced-`b₀ ∈ A` `K_{1,5}` Absorption!):**
Kills `K₆ - K₃` and `K₆ - P₃` (and every 6-vertex graph with a universal vertex `a` and two
adjacent non-edges in `B = V_E \ {a}`)!
Deletes `starEdges a B` (`H` all-odd!), forces `b₀ ∈ A` at step 1 (`0 < 1`), absorbs `a₂, a₃` via
`absorb_one_of_set_of_nb_surplus` (`1 < 4`, `2 < 3`), leaving `D = {d₁, d₂}` where some `d_good ∈ D`
has a non-neighbor in `A = B \ D`; absorbs the other `d_bad` first (`≤ 3 < 4`) then `d_good` (`≤ 2 < 3`)! -/
theorem clean_even_g_six_of_forced_oddStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b₀ : V} {B : Finset V}
    (hB_card : B.card = 5)
    (hadj : ∀ x ∈ B, G.Adj a x)
    (heq : C1OrderedEvenMatching.evenVerts G = insert a B)
    (hb₀_mem : b₀ ∈ B)
    (hforced : ∀ d₁ ∈ B.erase b₀, ∀ d₂ ∈ B.erase b₀, d₁ ≠ d₂ →
      (∃ w ∈ (B.erase d₁).erase d₂, ¬G.Adj d₁ w) ∨
      (∃ w ∈ (B.erase d₁).erase d₂, ¬G.Adj d₂ w)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have ha_notB : a ∉ B := fun hm => (hadj a hm).ne rfl
  have ha_ev : Even (G.degree a) := (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hB_ev : ∀ x ∈ B, Even (G.degree x) := fun x hx =>
    (Finset.mem_filter.mp (show x ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; exact Finset.mem_insert_of_mem hx)).2
  let S := starEdges a B
  let H := delEdges G S
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset G a B hadj
  change H.degree a + B.card = G.degree a at hda
  change ∀ x ∈ B, H.degree x + 1 = G.degree x at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H.degree v = G.degree v at hdo
  have hH_odd : ∀ v : V, Odd (H.degree v) := by
    intro v
    by_cases hva : v = a
    · subst v; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 3, by omega⟩
    · by_cases hvB : v ∈ B
      · have h1 := hdb v hvB; rcases hB_ev v hvB with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rw [hdo v hva hvB, ← Nat.not_even_iff_odd]; intro hv_ev
        have hm : v ∈ insert a B := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
        rcases Finset.mem_insert.mp hm with rfl | h; exact hva rfl; exact hvB h
  obtain ⟨L₀, ⟨hL₀_disj, hL₀_u⟩, hL₀_len, hL₀_ec⟩ := lovasz_all_odd_list H hH_odd
  have hle : H ≤ G := delEdges_le G S
  let L : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hL₀_disj.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = G.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hL₀_u]
    ext q; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨q', hq', rfl⟩; induction q' using Sym2.ind with | _ x y => exact hq'
    · intro hq; induction q using Sym2.ind with | _ x y => exact ⟨s(x, y), hq, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = 1 := fun v => by
    change endCount (L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))) ((homLe hle) v) = 1
    rw [endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v, hL₀_ec v]
  have hB_not : ∀ x ∈ B, s(a, x) ∉ edgeUnion L := by
    intro x hx hm; rw [hL_u] at hm; exact hm.2 ⟨x, hx, rfl⟩
  -- Step 1a: Absorb `s(a, b₀)` FIRST (`|Z_a| = 0 < 1`)!
  have hZa0 : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L v = 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; rw [hL_ec] at hv; omega
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecb0, hL₁_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L hL_disj a b₀ (hadj b₀ hb₀_mem) (hB_not b₀ hb₀_mem)
      (by rw [hZa0, Finset.card_empty, hL_ec]; omega)
  have hL₁_eca_eq : endCount L₁ a = 2 := by rw [hL₁_eca, hL_ec]
  have hL₁_ecb0_eq : endCount L₁ b₀ = 0 := by rw [hL_ec] at hL₁_ecb0; omega
  -- Step 1b: Absorb `a₂ ∈ T₁ = B.erase b₀` (`|Z_a| ≤ 1 < 4`)!
  let T₁ := B.erase b₀
  have hT₁_card : T₁.card = 4 := by have := Finset.card_erase_add_one hb₀_mem; dsimp only [T₁]; omega
  have hT₁_not : ∀ y ∈ T₁, s(a, y) ∉ edgeUnion L₁ := by
    intro y hy hm; rw [hL₁_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hmL
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact (Finset.mem_erase.mp hy).1 rfl
      · exact (hadj b₀ hb₀_mem).ne h1
    · exact hB_not y (Finset.mem_erase.mp hy).2 hmL
  have hT₁_ec : ∀ y ∈ T₁, endCount L₁ y = 1 := by
    intro y hy
    rw [hL₁_ecO y (hadj y (Finset.mem_erase.mp hy).2).ne.symm (Finset.mem_erase.mp hy).1, hL_ec]
  have hZa1_sub : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0) ⊆ {b₀} := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
    by_contra hvb; by_cases hva : v = a; · subst v; omega
    · rw [hL₁_ecO v hva hvb, hL_ec] at hv; omega
  have hsurp1b : (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0)).card <
      ∑ y ∈ T₁, endCount L₁ y := by
    have hsum : ∑ y ∈ T₁, endCount L₁ y = 4 := by
      rw [Finset.sum_congr rfl hT₁_ec, Finset.sum_const, smul_eq_mul, mul_one, hT₁_card]
    calc (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0)).card
        ≤ ({b₀} : Finset V).card := Finset.card_le_card hZa1_sub
      _ = 1 := Finset.card_singleton _
      _ < 4 := by omega
      _ = ∑ y ∈ T₁, endCount L₁ y := hsum.symm
  obtain ⟨a₂, ha₂T₁, L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_eca₂, hL₂_ecO⟩ :=
    absorb_one_of_set_of_nb_surplus L₁ hL₁_disj a T₁ (fun y hy => hadj y (Finset.mem_erase.mp hy).2) hT₁_not hsurp1b
  have ha₂B : a₂ ∈ B := (Finset.mem_erase.mp ha₂T₁).2
  have ha₂_ne_b0 : a₂ ≠ b₀ := (Finset.mem_erase.mp ha₂T₁).1
  have hL₂_eca_eq : endCount L₂ a = 3 := by omega
  have hL₂_eca₂_eq : endCount L₂ a₂ = 0 := by have := hT₁_ec a₂ ha₂T₁; omega
  -- Step 1c: Absorb `a₃ ∈ T₂ = T₁.erase a₂` (`|Z_a| ≤ 2 < 3`)!
  let T₂ := T₁.erase a₂
  have hT₂_card : T₂.card = 3 := by have := Finset.card_erase_add_one ha₂T₁; dsimp only [T₂]; omega
  have hT₂_not : ∀ y ∈ T₂, s(a, y) ∉ edgeUnion L₂ := by
    intro y hy hm; rw [hL₂_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₁
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact (Finset.mem_erase.mp hy).1 rfl
      · exact (hadj a₂ ha₂B).ne h1
    · exact hT₁_not y (Finset.mem_erase.mp hy).2 hm₁
  have hT₂_ec : ∀ y ∈ T₂, endCount L₂ y = 1 := by
    intro y hy
    have hyT₁ := (Finset.mem_erase.mp hy).2
    rw [hL₂_ecO y (hadj y (Finset.mem_erase.mp hyT₁).2).ne.symm (Finset.mem_erase.mp hy).1, hT₁_ec y hyT₁]
  have hZa2_sub : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₂ v = 0) ⊆ {b₀, a₂} := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    by_contra hnot2; push Not at hnot2
    by_cases hva : v = a; · subst v; omega
    · rw [hL₂_ecO v hva hnot2.2, hL₁_ecO v hva hnot2.1, hL_ec] at hv; omega
  have hsurp1c : (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₂ v = 0)).card <
      ∑ y ∈ T₂, endCount L₂ y := by
    have hsum : ∑ y ∈ T₂, endCount L₂ y = 3 := by
      rw [Finset.sum_congr rfl hT₂_ec, Finset.sum_const, smul_eq_mul, mul_one, hT₂_card]
    calc (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₂ v = 0)).card
        ≤ ({b₀, a₂} : Finset V).card := Finset.card_le_card hZa2_sub
      _ ≤ 2 := Finset.card_le_two
      _ < 3 := by omega
      _ = ∑ y ∈ T₂, endCount L₂ y := hsum.symm
  obtain ⟨a₃, ha₃T₂, L₃, hL₃_len, hL₃_disj, hL₃_u, hL₃_eca, hL₃_eca₃, hL₃_ecO⟩ :=
    absorb_one_of_set_of_nb_surplus L₂ hL₂_disj a T₂
      (fun y hy => hadj y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2) hT₂_not hsurp1c
  have ha₃T₁ : a₃ ∈ T₁ := (Finset.mem_erase.mp ha₃T₂).2
  have ha₃_ne_a₂ : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃T₂).1
  have ha₃_ne_b0 : a₃ ≠ b₀ := (Finset.mem_erase.mp ha₃T₁).1
  have ha₃B : a₃ ∈ B := (Finset.mem_erase.mp ha₃T₁).2
  have hL₃_eca_eq : endCount L₃ a = 4 := by omega
  have hL₃_eca₃_eq : endCount L₃ a₃ = 0 := by have := hT₂_ec a₃ ha₃T₂; omega
  -- Extract the 2 remaining vertices `D = T₂.erase a₃ = {x₁, x₂}`!
  let D := T₂.erase a₃
  have hD_card : D.card = 2 := by have := Finset.card_erase_add_one ha₃T₂; dsimp only [D]; omega
  obtain ⟨x₁, x₂, hx12, hD_eq⟩ := Finset.card_eq_two.mp hD_card
  have hx₁D : x₁ ∈ D := by rw [hD_eq]; simp
  have hx₂D : x₂ ∈ D := by rw [hD_eq]; simp
  have hx₁T₁ : x₁ ∈ T₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁D).2).2
  have hx₂T₁ : x₂ ∈ T₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂D).2).2
  -- Orient `(d_bad, d_good)` so `d_good` has a non-neighbor in `A = {b₀, a₂, a₃} = (B.erase x₁).erase x₂`!
  have hA_eq : (B.erase x₁).erase x₂ = {b₀, a₂, a₃} := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hu2, hu1, huB⟩
      by_cases hub : u = b₀; exact Or.inl hub
      by_cases hu_a2 : u = a₂; exact Or.inr (Or.inl hu_a2)
      by_cases hu_a3 : u = a₃; exact Or.inr (Or.inr hu_a3)
      have huD : u ∈ D := Finset.mem_erase.mpr ⟨hu_a3, Finset.mem_erase.mpr ⟨hu_a2, Finset.mem_erase.mpr ⟨hub, huB⟩⟩⟩
      rw [hD_eq] at huD; simp only [Finset.mem_insert, Finset.mem_singleton] at huD
      rcases huD with h | h; exact (hu1 h).elim; exact (hu2 h).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨(Finset.mem_erase.mp hx₂T₁).1.symm, (Finset.mem_erase.mp hx₁T₁).1.symm, hb₀_mem⟩
      · exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx₂D).2).1.symm,
               (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁D).2).1.symm, ha₂B⟩
      · exact ⟨(Finset.mem_erase.mp hx₂D).1.symm, (Finset.mem_erase.mp hx₁D).1.symm, ha₃B⟩
  have hpair : ∃ d_bad d_good w_miss : V,
      d_bad ≠ d_good ∧ D = {d_bad, d_good} ∧
      w_miss ∈ ({b₀, a₂, a₃} : Finset V) ∧ ¬G.Adj d_good w_miss := by
    rcases hforced x₁ hx₁T₁ x₂ hx₂T₁ hx12 with ⟨w, hw, hnot⟩ | ⟨w, hw, hnot⟩
    · rw [hA_eq] at hw
      exact ⟨x₂, x₁, w, hx12.symm, by rw [hD_eq, Finset.pair_comm], hw, hnot⟩
    · rw [hA_eq] at hw
      exact ⟨x₁, x₂, w, hx12, hD_eq, hw, hnot⟩
  obtain ⟨d_bad, d_good, w_miss, hdb_dg, hD_eq', hw_miss_A, hw_miss_not⟩ := hpair
  have hdb_D : d_bad ∈ D := by rw [hD_eq']; simp
  have hdg_D : d_good ∈ D := by rw [hD_eq']; simp
  have hdb_T₂ : d_bad ∈ T₂ := (Finset.mem_erase.mp hdb_D).2
  have hdg_T₂ : d_good ∈ T₂ := (Finset.mem_erase.mp hdg_D).2
  have hdb_B : d_bad ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hdb_T₂).2).2
  have hdg_B : d_good ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hdg_T₂).2).2
  have hdb_not3 : s(d_bad, a) ∉ edgeUnion L₃ := by
    intro hm; rw [hL₃_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₂
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (hadj d_bad hdb_B).ne.symm h1
      · exact (Finset.mem_erase.mp hdb_D).1 h2
    · rw [Sym2.eq_swap] at hm₂; exact hT₂_not d_bad hdb_T₂ hm₂
  have hdg_not3 : s(d_good, a) ∉ edgeUnion L₃ := by
    intro hm; rw [hL₃_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₂
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (hadj d_good hdg_B).ne.symm h1
      · exact (Finset.mem_erase.mp hdg_D).1 h2
    · rw [Sym2.eq_swap] at hm₂; exact hT₂_not d_good hdg_T₂ hm₂
  have hL₃_zero_in_A : ∀ v : V, endCount L₃ v = 0 → v ∈ ({b₀, a₂, a₃} : Finset V) := by
    intro v hv0
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot3; push Not at hnot3
    by_cases hva : v = a; · subst v; omega
    · rw [hL₃_ecO v hva hnot3.2.2, hL₂_ecO v hva hnot3.2.1, hL₁_ecO v hva hnot3.1, hL_ec] at hv0; omega
  -- Step 2a: Absorb `s(d_bad, a)` FIRST (`|Z_{d_bad}| ≤ |{b₀, a₂, a₃}| ≤ 3 < 4 = endCount L₃ a`)!
  have hsurp2a : (Finset.univ.filter (fun v : V => G.Adj d_bad v ∧ endCount L₃ v = 0)).card < endCount L₃ a := by
    have hsub : Finset.univ.filter (fun v : V => G.Adj d_bad v ∧ endCount L₃ v = 0) ⊆ ({b₀, a₂, a₃} : Finset V) :=
      fun v hv => hL₃_zero_in_A v (Finset.mem_filter.mp hv).2.2
    have hcard3 : ({b₀, a₂, a₃} : Finset V).card ≤ 3 := by
      calc ({b₀, a₂, a₃} : Finset V).card ≤ ({a₂, a₃} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by have := Finset.card_le_two (a := a₂) (b := a₃); omega
    calc (Finset.univ.filter (fun v : V => G.Adj d_bad v ∧ endCount L₃ v = 0)).card
        ≤ ({b₀, a₂, a₃} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 3 := hcard3
      _ < 4 := by omega
      _ = endCount L₃ a := hL₃_eca_eq.symm
  obtain ⟨L₄, hL₄_len, hL₄_disj, hL₄_u, hL₄_ecdb, hL₄_eca, hL₄_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₃ hL₃_disj d_bad a (hadj d_bad hdb_B).symm hdb_not3 hsurp2a
  have hL₃_ecdb : endCount L₃ d_bad = 1 := by
    rw [hL₃_ecO d_bad (hadj d_bad hdb_B).ne.symm (Finset.mem_erase.mp hdb_D).1, hT₂_ec d_bad hdb_T₂]
  have hL₃_ecdg : endCount L₃ d_good = 1 := by
    rw [hL₃_ecO d_good (hadj d_good hdg_B).ne.symm (Finset.mem_erase.mp hdg_D).1, hT₂_ec d_good hdg_T₂]
  have hL₄_eca_eq : endCount L₄ a = 3 := by omega
  have hL₄_ecdb_eq : endCount L₄ d_bad = 2 := by omega
  have hL₄_ecdg_eq : endCount L₄ d_good = 1 := by
    rw [hL₄_ecO d_good hdb_dg.symm (hadj d_good hdg_B).ne.symm, hL₃_ecdg]
  -- Step 2b: Absorb `s(d_good, a)` SECOND (`|Z_{d_good}| ≤ |{b₀, a₂, a₃}.erase w_miss| ≤ 2 < 3 = endCount L₄ a`)!
  have hdg_not4 : s(d_good, a) ∉ edgeUnion L₄ := by
    intro hm; rw [hL₄_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₃
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hdb_dg h1.symm
      · exact (hadj d_good hdg_B).ne.symm h2
    · exact hdg_not3 hm₃
  have hZdg_sub : Finset.univ.filter (fun v : V => G.Adj d_good v ∧ endCount L₄ v = 0) ⊆
      ({b₀, a₂, a₃} : Finset V).erase w_miss := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
    refine ⟨fun h => hw_miss_not (h ▸ hv.1), ?_⟩
    by_cases hvdb : v = d_bad; · subst v; omega
    by_cases hva : v = a; · subst v; omega
    rw [hL₄_ecO v hvdb hva] at hv
    exact hL₃_zero_in_A v hv.2
  have hcard_Aer : (({b₀, a₂, a₃} : Finset V).erase w_miss).card ≤ 2 := by
    have hcard3 : ({b₀, a₂, a₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha₂_ne_b0.symm, ha₃_ne_b0.symm]),
          Finset.card_pair ha₃_ne_a₂.symm]
    have h1 := Finset.card_erase_add_one hw_miss_A
    omega
  have hsurp2b : (Finset.univ.filter (fun v : V => G.Adj d_good v ∧ endCount L₄ v = 0)).card < endCount L₄ a := by
    calc (Finset.univ.filter (fun v : V => G.Adj d_good v ∧ endCount L₄ v = 0)).card
        ≤ (({b₀, a₂, a₃} : Finset V).erase w_miss).card := Finset.card_le_card hZdg_sub
      _ ≤ 2 := hcard_Aer
      _ < 3 := by omega
      _ = endCount L₄ a := hL₄_eca_eq.symm
  obtain ⟨L₅, hL₅_len, hL₅_disj, hL₅_u, hL₅_ecdg, hL₅_eca, hL₅_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₄ hL₄_disj d_good a (hadj d_good hdg_B).symm hdg_not4 hsurp2b
  have hB_eq : B = {b₀, a₂, a₃, d_bad, d_good} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      by_cases h1 : u = b₀; exact Or.inl h1
      by_cases h2 : u = a₂; exact Or.inr (Or.inl h2)
      by_cases h3 : u = a₃; exact Or.inr (Or.inr (Or.inl h3))
      have huD : u ∈ D := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩⟩
      rw [hD_eq'] at huD; simp only [Finset.mem_insert, Finset.mem_singleton] at huD
      rcases huD with h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rintro (rfl | rfl | rfl | rfl | rfl); exact hb₀_mem; exact ha₂B; exact ha₃B; exact hdb_B; exact hdg_B
  refine ⟨L₅, ⟨⟨hL₅_disj, ?_⟩, ?_, ?_⟩, by omega⟩
  · rw [hL₅_u, hL₄_u, hL₃_u, hL₂_u, hL₁_u, hL_u]
    ext q; simp only [Set.mem_insert_iff, Set.mem_sdiff, S, starEdges, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | ⟨hq, _⟩)
      · exact (hadj d_good hdg_B).symm
      · exact (hadj d_bad hdb_B).symm
      · exact hadj a₃ ha₃B
      · exact hadj a₂ ha₂B
      · exact hadj b₀ hb₀_mem
      · exact hq
    · intro hq
      by_cases hS : ∃ u ∈ B, q = s(a, u)
      · rcases hS with ⟨u, huB, rfl⟩
        rw [hB_eq] at huB; simp only [Finset.mem_insert, Finset.mem_singleton] at huB
        rcases huB with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, hS⟩))))
  · intro v hv_odd
    have hv_not : v ∉ insert a B := fun hm =>
      (Nat.not_even_iff_odd.mpr hv_odd)
        (Finset.mem_filter.mp (show v ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; exact hm)).2
    have hva : v ≠ a := fun h => hv_not (h ▸ Finset.mem_insert_self a B)
    have hvB : v ∉ B := fun h => hv_not (Finset.mem_insert_of_mem h)
    rw [hL₅_ecO v (fun h => hvB (h ▸ hdg_B)) hva,
        hL₄_ecO v (fun h => hvB (h ▸ hdb_B)) hva,
        hL₃_ecO v hva (fun h => hvB (h ▸ ha₃B)),
        hL₂_ecO v hva (fun h => hvB (h ▸ ha₂B)),
        hL₁_ecO v hva (fun h => hvB (h ▸ hb₀_mem)), hL_ec]
  · intro v hv_ev
    by_cases hva : v = a; · subst v; exact Or.inr (by omega)
    by_cases hvdg : v = d_good; · subst v; exact Or.inr (by omega)
    rw [hL₅_ecO v hvdg hva]
    by_cases hvdb : v = d_bad; · subst v; exact Or.inr hL₄_ecdb_eq
    rw [hL₄_ecO v hvdb hva]
    by_cases hva3 : v = a₃; · subst v; exact Or.inl hL₃_eca₃_eq
    rw [hL₃_ecO v hva hva3]
    by_cases hva2 : v = a₂; · subst v; exact Or.inl hL₂_eca₂_eq
    rw [hL₂_ecO v hva hva2]
    by_cases hvb0 : v = b₀; · subst v; exact Or.inl hL₁_ecb0_eq
    exfalso
    have hm : v ∈ insert a B := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    rcases Finset.mem_insert.mp hm with rfl | hvB
    · exact hva rfl
    · rw [hB_eq] at hvB; simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
      rcases hvB with rfl | rfl | rfl | rfl | rfl
      · exact hvb0 rfl
      · exact hva2 rfl
      · exact hva3 rfl
      · exact hvdb rfl
      · exact hvdg rfl

/-- Shortest-walk helper between two disjoint nonempty finsets in a connected graph. -/
private lemma exists_shortest_walk_g6 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ (a b : V) (p : G.Walk a b),
      a ∈ A ∧ b ∈ B ∧ p.IsPath ∧ a ≠ b ∧
      (∀ x ∈ p.support, x ∈ A → x = a) ∧
      (∀ x ∈ p.support, x ∈ B → x = b) ∧
      (∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → s(x, y) ∈ p.edges) ∧
      (∀ x ∈ p.support, x ≠ b → ∀ y ∈ B, G.Adj x y → s(x, b) ∈ p.edges) := by
  classical
  have hex : ∃ n : ℕ, ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ p.length = n := by
    rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
    obtain ⟨w⟩ := hconn a₀ b₀
    exact ⟨w.bypass.length, a₀, ha₀, b₀, hb₀, w.bypass, w.bypass_isPath, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨a, haA, b, hbB, p, hp_path, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ (a' b' : V), a' ∈ A → b' ∈ B → ∀ q : G.Walk a' b', p.length ≤ q.length := by
    intro a' b' ha' hb' q
    have h1 : p.length ≤ q.bypass.length := by
      rw [hplen]; exact Nat.find_min' hex ⟨a', ha', b', hb', q.bypass, q.bypass_isPath, rfl⟩
    exact le_trans h1 (Walk.length_bypass_le_length q)
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
  have honly_A : ∀ x ∈ p.support, x ∈ A → x = a := by
    intro x hx hxA; by_contra hxa
    have hsplit : p.length = (p.takeUntil x hx).length + (p.dropUntil x hx).length := by
      have h := congrArg Walk.length (Walk.take_spec p hx); rw [Walk.length_append] at h; exact h.symm
    have hpos : 0 < (p.takeUntil x hx).length := by
      cases hEq : p.takeUntil x hx with | nil => exact (hxa rfl).elim | cons _ _ => simp
    have hge := hmin x b hxA hbB (p.dropUntil x hx); omega
  have honly_B : ∀ x ∈ p.support, x ∈ B → x = b := by
    intro x hx hxB; by_contra hxb
    have hsplit : p.length = (p.takeUntil x hx).length + (p.dropUntil x hx).length := by
      have h := congrArg Walk.length (Walk.take_spec p hx); rw [Walk.length_append] at h; exact h.symm
    have hpos : 0 < (p.dropUntil x hx).length := by
      cases hEq : p.dropUntil x hx with | nil => exact (hxb rfl).elim | cons _ _ => simp
    have hge := hmin a x haA hxB (p.takeUntil x hx); omega
  have hchord : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → s(x, y) ∈ p.edges := by
    intro x hx y hy hxy; by_contra hnot_e
    have hord : y ∈ (p.dropUntil x hx).support ∨ x ∈ (p.dropUntil y hy).support := by
      have hsup : p.support = (p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail := by
        have h := congrArg Walk.support (Walk.take_spec p hx); rw [Walk.support_append] at h; exact h.symm
      rw [hsup, List.mem_append] at hy
      rcases hy with hy1 | hy2
      · right
        have htake_eq := Walk.take_spec (p.takeUntil x hx) hy1
        have hmem_drop : x ∈ ((p.takeUntil x hx).dropUntil y hy1).support := Walk.end_mem_support _
        have heq_p : p = ((p.takeUntil x hx).takeUntil y hy1).append
            (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)) := by
          rw [Walk.append_assoc, htake_eq, Walk.take_spec p hx]
        have hsub : ((p.takeUntil x hx).dropUntil y hy1).support ⊆ (p.dropUntil y hy).support := by
          intro z hz
          have hz_in_tail : z ∈ (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)).support := by
            rw [Walk.support_append]; exact List.mem_append_left _ hz
          have hlen_pre : ((p.takeUntil x hx).takeUntil y hy1).length = (p.takeUntil y hy).length := by
            have hy_not_pre1 : y ∉ ((p.takeUntil x hx).takeUntil y hy1).support.dropLast := by
              have hnd1 := (Walk.IsPath.takeUntil hp_path hx |>.takeUntil hy1).support_nodup
              have hlast := Walk.getLast_support ((p.takeUntil x hx).takeUntil y hy1)
              intro hm; have hdl := List.dropLast_append_getLast (Walk.support_ne_nil ((p.takeUntil x hx).takeUntil y hy1))
              rw [hlast] at hdl; rw [← hdl, List.nodup_append] at hnd1
              exact hnd1.2.2 y hm y (by simp) rfl
            have hy_not_pre2 : y ∉ (p.takeUntil y hy).support.dropLast := by
              have hnd2 := (Walk.IsPath.takeUntil hp_path hy).support_nodup
              have hlast := Walk.getLast_support (p.takeUntil y hy)
              intro hm; have hdl := List.dropLast_append_getLast (Walk.support_ne_nil (p.takeUntil y hy))
              rw [hlast] at hdl; rw [← hdl, List.nodup_append] at hnd2
              exact hnd2.2.2 y hm y (by simp) rfl
            have hidx : ∀ {v' : V} (q₁ : G.Walk a v') (q₂ : G.Walk v' b),
                p = q₁.append q₂ → v' ∉ q₁.support.dropLast → p.support.idxOf v' = q₁.length := by
              intro v' q₁ q₂ hpq hnv
              have hs := congrArg Walk.support hpq; rw [Walk.support_append] at hs
              have hdl := List.dropLast_append_getLast (Walk.support_ne_nil q₁)
              rw [Walk.getLast_support] at hdl
              rw [hs, ← hdl, List.append_assoc, List.singleton_append,
                List.idxOf_append_of_notMem hnv, List.idxOf_cons_self]
              simp [Walk.length_support]
            have h1 := hidx ((p.takeUntil x hx).takeUntil y hy1)
              (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)) heq_p hy_not_pre1
            have h2 := hidx (p.takeUntil y hy) (p.dropUntil y hy) (Walk.take_spec p hy).symm hy_not_pre2
            omega
          have hs_eq : (p.dropUntil y hy).support =
              (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)).support := by
            have h1 := congrArg Walk.support heq_p
            have h2 := congrArg Walk.support (Walk.take_spec p hy)
            rw [Walk.support_append] at h1 h2
            have hdl1 := List.dropLast_append_getLast (Walk.support_ne_nil ((p.takeUntil x hx).takeUntil y hy1))
            have hdl2 := List.dropLast_append_getLast (Walk.support_ne_nil (p.takeUntil y hy))
            rw [Walk.getLast_support] at hdl1 hdl2
            have hdrop1 : p.support.drop ((p.takeUntil x hx).takeUntil y hy1).length =
                (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)).support := by
              rw [h1, ← hdl1, List.append_assoc, List.singleton_append]
              have hlen_dl : ((p.takeUntil x hx).takeUntil y hy1).support.dropLast.length =
                  ((p.takeUntil x hx).takeUntil y hy1).length := by simp [Walk.length_support]
              rw [← hlen_dl, List.drop_left, Walk.cons_tail_support]
            have hdrop2 : p.support.drop (p.takeUntil y hy).length = (p.dropUntil y hy).support := by
              rw [← h2, ← hdl2, List.append_assoc, List.singleton_append]
              have hlen_dl : (p.takeUntil y hy).support.dropLast.length = (p.takeUntil y hy).length := by
                simp [Walk.length_support]
              rw [← hlen_dl, List.drop_left, Walk.cons_tail_support]
            rw [← hdrop2, ← hlen_pre, hdrop1]
          rw [hs_eq]; exact hz_in_tail
        exact hsub hmem_drop
      · left; exact List.mem_of_mem_tail hy2
    have hcut : ∀ {u₁ u₂ : V} (hu₁ : u₁ ∈ p.support) (hu₂ : u₂ ∈ (p.dropUntil u₁ hu₁).support)
        (h12 : G.Adj u₁ u₂) (hnot : s(u₁, u₂) ∉ p.edges), False := by
      intro u₁ u₂ hu₁ hu₂ h12 hnot
      let p₁ := p.takeUntil u₁ hu₁
      let p₂ := (p.dropUntil u₁ hu₁).takeUntil u₂ hu₂
      let p₃ := (p.dropUntil u₁ hu₁).dropUntil u₂ hu₂
      have hdecomp : p = p₁.append (p₂.append p₃) := by
        rw [Walk.take_spec (p.dropUntil u₁ hu₁) hu₂, Walk.take_spec p hu₁]
      have hlen_p : p.length = p₁.length + p₂.length + p₃.length := by
        have := congrArg Walk.length hdecomp; simp only [Walk.length_append] at this; omega
      have hp₂_ge2 : 2 ≤ p₂.length := by
        cases hEq : p₂ with
        | nil => exact (h12.ne rfl).elim
        | @cons _ w _ h1w r =>
          cases hr : r with
          | nil =>
            exfalso; apply hnot
            have hm1 : s(u₁, u₂) ∈ p₂.edges := by rw [hEq, hr]; simp
            have hm2 : s(u₁, u₂) ∈ (p₂.append p₃).edges := by rw [Walk.edges_append]; exact List.mem_append_left _ hm1
            rw [hdecomp, Walk.edges_append]; exact List.mem_append_right _ hm2
          | cons _ _ => simp
      let q : G.Walk a b := p₁.append (Walk.cons h12 p₃)
      have hq_len : q.length = p₁.length + 1 + p₃.length := by simp [q]; omega
      have hge := hmin a b haA hbB q; omega
    rcases hord with hy_after | hx_after
    · exact hcut hx hy_after hxy hnot_e
    · exact hcut hy hx_after hxy.symm (by rwa [Sym2.eq_swap])
  have hlast_B : ∀ x ∈ p.support, x ≠ b → ∀ y ∈ B, G.Adj x y → s(x, b) ∈ p.edges := by
    intro x hx hxb y hyB hxy
    let p₁ := p.takeUntil x hx; let p₂ := p.dropUntil x hx
    have hsplit : p.length = p₁.length + p₂.length := by
      have h := congrArg Walk.length (Walk.take_spec p hx); rw [Walk.length_append] at h; exact h.symm
    let q : G.Walk a y := p₁.append (Walk.cons hxy Walk.nil)
    have hge := hmin a y haA hyB q
    have hqlen : q.length = p₁.length + 1 := by simp [q]
    have hp₂_le1 : p₂.length ≤ 1 := by omega
    cases hEq : p₂ with
    | nil => exact (hxb rfl).elim
    | @cons _ w _ hxw r =>
      cases hr : r with
      | nil =>
        have h1 : s(x, b) ∈ p₂.edges := by rw [hEq, hr]; simp
        rw [← Walk.take_spec p hx, Walk.edges_append]; exact List.mem_append_right _ h1
      | cons _ _ => simp [hEq, hr] at hp₂_le1
  exact ⟨a, b, p, haA, hbB, hp_path, hab, honly_A, honly_B, hchord, hlast_B⟩

/-- Helper: equal simple graphs have equal degrees regardless of `DecidableRel` instances. -/
private lemma degree_eq_of_eq_g6 {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁ = G₂) (w : V) : G₁.degree w = G₂.degree w := by
  subst h; simp only [SimpleGraph.degree]; congr 1; ext v; simp [mem_neighborFinset]

/-- Degree drop when deleting the edge set of a simple path `p : G.Walk u v` (`u ≠ v`). -/
private lemma degree_delEdges_walk_g6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v) :
    letI := Classical.decRel (delEdges G p.toSubgraph.edgeSet).Adj
    (delEdges G p.toSubgraph.edgeSet).degree u + 1 = G.degree u ∧
    (delEdges G p.toSubgraph.edgeSet).degree v + 1 = G.degree v ∧
    (∀ w ∈ p.support, w ≠ u → w ≠ v → (delEdges G p.toSubgraph.edgeSet).degree w + 2 = G.degree w) ∧
    (∀ w : V, w ∉ p.support → (delEdges G p.toSubgraph.edgeSet).degree w = G.degree w) := by
  classical
  induction p with
  | nil => exact (hne rfl).elim
  | @cons x y v hxy q ih =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hx_not_q : x ∉ q.support := hnd.1
    have hq_path : q.IsPath := Walk.IsPath.mk' hnd.2
    cases hq_eq : q with
    | nil =>
      have hset : (Walk.cons hxy Walk.nil).toSubgraph.edgeSet = {s(x, y)} := by ext e; simp
      have hG_eq : delEdges G (Walk.cons hxy Walk.nil).toSubgraph.edgeSet = delEdges G {s(x, y)} := by rw [hset]
      obtain ⟨hdx, hdy, hdo⟩ := degree_delSingle G hxy
      have hdeg_eq := degree_eq_of_eq_g6 hG_eq
      refine ⟨by rw [hdeg_eq]; exact hdx, by rw [hdeg_eq]; exact hdy, ?_, ?_⟩
      · intro w hw hwx hwy; simp at hw; rcases hw with rfl | rfl; exact (hwx rfl).elim; exact (hwy rfl).elim
      · intro w hw
        rw [hdeg_eq]; exact hdo w (fun h => hw (by simp [h])) (fun h => hw (by simp [h]))
    | @cons _ z _ hyz r =>
      have hyv : y ≠ v := by
        intro h; subst h
        have hqnd := hq_path.support_nodup
        rw [hq_eq, Walk.support_cons, List.nodup_cons] at hqnd
        exact hqnd.1 (Walk.end_mem_support _)
      have hxy_not_q : s(x, y) ∉ q.toSubgraph.edgeSet := by
        intro hm; exact hx_not_q (Walk.fst_mem_support_of_mem_edges q ((Walk.mem_edges_toSubgraph q).mp hm))
      obtain ⟨hd₁_y, hd₁_v, hd₁_int, hd₁_out⟩ := ih hq_path hyv
      let Hq := delEdges G q.toSubgraph.edgeSet
      have hxy_Hq : Hq.Adj x y := ⟨hxy, hxy_not_q⟩
      have hH_eq2 : delEdges G (Walk.cons hxy q).toSubgraph.edgeSet = delEdges Hq {s(x, y)} := by
        ext a b
        change (G.Adj a b ∧ s(a, b) ∉ (Walk.cons hxy q).toSubgraph.edgeSet) ↔
          ((G.Adj a b ∧ s(a, b) ∉ q.toSubgraph.edgeSet) ∧ s(a, b) ∉ ({s(x, y)} : Set (Sym2 V)))
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_singleton_iff, not_or]
        tauto
      obtain ⟨hd₂_x, hd₂_y, hd₂_o⟩ := degree_delSingle Hq hxy_Hq
      have hdeg_eq := degree_eq_of_eq_g6 hH_eq2
      have hxv : x ≠ v := fun h => hx_not_q (h ▸ Walk.end_mem_support q)
      rw [← hq_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdeg_eq, ← hd₁_out x hx_not_q]; exact hd₂_x
      · rw [hdeg_eq, hd₂_o v hxv.symm hyv.symm]; exact hd₁_v
      · intro w hw hwx hwv
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwq; · exact (hwx rfl).elim
        by_cases hwy : w = y
        · subst w; rw [hdeg_eq]
          change Hq.degree y + 1 = G.degree y at hd₁_y; omega
        · rw [hdeg_eq, hd₂_o w hwx hwy]; exact hd₁_int w hwq hwy hwv
      · intro w hw
        have hwx : w ≠ x := fun h => hw (by simp [h])
        have hw_not_q : w ∉ q.support := fun hm => hw (by simp [hm])
        have hwy : w ≠ y := fun h => hw_not_q (h ▸ Walk.start_mem_support q)
        rw [hdeg_eq, hd₂_o w hwx hwy, hd₁_out w hw_not_q]

/-- **Closer 5 (`clean_even_g_six_of_2K3` — 100% UNCONDITIONAL `2K₃` Closer, ZERO Universal-`z` Restriction!):**
For EVERY even-order connected graph `G` whose `G[V_E]` is two disjoint triangles `T₁ ⊔ T₂`:
takes a shortest path `p = (u₁ - ... - z - u₂)` from `T₁` to `T₂`, deletes `p' = (u₁ - ... - z)`
and the opposite edge `s(x₁, y₁)` of `T₁`, solves `H` (`evenVerts H = {z} ∪ T₂`, `H.Adj z u₂`) via
`clean_even_g_four_choose_two` (`endCount L₀ z = 2`), absorbs `p'` via `clean_absorb_path_avoiding_zeros`,
and absorbs `s(x₁, y₁)` via `absorb_uncovered_edge_of_nb_surplus`! -/
theorem clean_even_g_six_of_2K3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    (hconn : G.Connected)
    {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (hT1_ne : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁)
    (hT2_ne : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset V) ({a₂, b₂, c₂} : Finset V))
    (heq : C1OrderedEvenMatching.evenVerts G = {a₁, b₁, c₁, a₂, b₂, c₂})
    (hT1_adj : G.Adj a₁ b₁ ∧ G.Adj b₁ c₁ ∧ G.Adj c₁ a₁)
    (hT2_adj : G.Adj a₂ b₂ ∧ G.Adj b₂ c₂ ∧ G.Adj c₂ a₂)
    (hno_cross : ∀ u ∈ ({a₁, b₁, c₁} : Finset V), ∀ v ∈ ({a₂, b₂, c₂} : Finset V), ¬G.Adj u v) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  let T₁ : Finset V := {a₁, b₁, c₁}
  let T₂ : Finset V := {a₂, b₂, c₂}
  obtain ⟨u₁, u₂, p, hu₁T₁, hu₂T₂, hp_path, hu12, honly1, honly2, hchord, hlast2⟩ :=
    exists_shortest_walk_g6 G hconn T₁ T₂ hdisj ⟨a₁, by simp [T₁]⟩ ⟨a₂, by simp [T₂]⟩
  have hrev_ne : ¬p.reverse.Nil := by
    intro hn
    have h1 : p.length = 0 := by
      have h0 : p.reverse.length = 0 := by
        generalize hq : p.reverse = q at hn; cases hn; rfl
      rwa [Walk.length_reverse] at h0
    cases p with | nil => exact hu12 rfl | cons _ _ => simp at h1
  cases hrev : p.reverse with
  | nil => exact (hrev_ne (hrev ▸ Walk.Nil.nil)).elim
  | @cons _ z _ hu₂z qrev =>
    have hz_in_p : z ∈ p.support := by
      have hm : z ∈ p.reverse.support := by rw [hrev]; simp
      rwa [Walk.support_reverse, List.mem_reverse] at hm
    have hzu₂ : z ≠ u₂ := hu₂z.ne.symm
    have hz_not_T₂ : z ∉ T₂ := fun hm => hzu₂ (honly2 z hz_in_p hm)
    have hz_not_T₁ : z ∉ T₁ := fun hm => hno_cross z hm u₂ hu₂T₂ hu₂z.symm
    have hz_odd : Odd (G.degree z) := by
      rw [← Nat.not_even_iff_odd]; intro hz_ev
      have hm : z ∈ ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) :=
        heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz_not_T₁ (by simp [T₁])
      · exact hz_not_T₁ (by simp [T₁])
      · exact hz_not_T₁ (by simp [T₁])
      · exact hz_not_T₂ (by simp [T₂])
      · exact hz_not_T₂ (by simp [T₂])
      · exact hz_not_T₂ (by simp [T₂])
    let p' : G.Walk u₁ z := qrev.reverse
    have hp'_path : p'.IsPath := by
      have hnd_rev := (hp_path.reverse).support_nodup
      rw [hrev, Walk.support_cons, List.nodup_cons] at hnd_rev
      exact (Walk.IsPath.mk' hnd_rev.2).reverse
    have hu1z : u₁ ≠ z := fun h => hz_not_T₁ (h ▸ hu₁T₁)
    have hp'_sub_p : ∀ w ∈ p'.support, w ∈ p.support := by
      intro w hw
      have h1 : w ∈ qrev.support := by rwa [Walk.support_reverse, List.mem_reverse] at hw
      have h2 : w ∈ p.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ h1
      rwa [Walk.support_reverse, List.mem_reverse] at h2
    have hu₂_not_p' : u₂ ∉ p'.support := by
      intro hm
      have h1 : u₂ ∈ qrev.support := by rwa [Walk.support_reverse, List.mem_reverse] at hm
      have hnd_rev := (hp_path.reverse).support_nodup
      rw [hrev, Walk.support_cons, List.nodup_cons] at hnd_rev
      exact hnd_rev.1 h1
    have hp'_disj_T₂ : ∀ w ∈ p'.support, w ∉ T₂ := by
      intro w hw hwT₂
      exact hu₂_not_p' (honly2 w (hp'_sub_p w hw) hwT₂ ▸ hw)
    -- Extract the opposite edge `s(x₁, y₁)` of `T₁`!
    have hex_xy : ∃ x₁ y₁ : V, x₁ ≠ y₁ ∧ x₁ ≠ u₁ ∧ y₁ ≠ u₁ ∧ T₁ = {u₁, x₁, y₁} ∧ G.Adj x₁ y₁ := by
      simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hu₁T₁
      rcases hu₁T₁ with rfl | rfl | rfl
      · exact ⟨b₁, c₁, hT1_ne.2.2, hT1_ne.1.symm, hT1_ne.2.1.symm, rfl, hT1_adj.2.1⟩
      · exact ⟨a₁, c₁, hT1_ne.2.1, hT1_ne.1, hT1_ne.2.2.symm,
          by ext u; simp [T₁, or_comm, or_left_comm], hT1_adj.2.2.symm⟩
      · exact ⟨a₁, b₁, hT1_ne.1, hT1_ne.2.1, hT1_ne.2.2,
          by ext u; simp [T₁, or_comm, or_left_comm], hT1_adj.1⟩
    obtain ⟨x₁, y₁, hxy1, hx1u1, hy1u1, hT1_eq, hxy1_adj⟩ := hex_xy
    have hx₁_T₁ : x₁ ∈ T₁ := by rw [hT1_eq]; simp
    have hy₁_T₁ : y₁ ∈ T₁ := by rw [hT1_eq]; simp
    have hx₁_not_p' : x₁ ∉ p'.support := fun hm => hx1u1 (honly1 x₁ (hp'_sub_p x₁ hm) hx₁_T₁)
    have hy₁_not_p' : y₁ ∉ p'.support := fun hm => hy1u1 (honly1 y₁ (hp'_sub_p y₁ hm) hy₁_T₁)
    -- Delete `p'` first, then `s(x₁, y₁)`!
    let Hp := delEdges G p'.toSubgraph.edgeSet
    obtain ⟨hd_u1, hd_z, hd_int, hd_out⟩ := degree_delEdges_walk_g6 G p' hp'_path hu1z
    change Hp.degree u₁ + 1 = G.degree u₁ at hd_u1
    change Hp.degree z + 1 = G.degree z at hd_z
    change ∀ w ∈ p'.support, w ≠ u₁ → w ≠ z → Hp.degree w + 2 = G.degree w at hd_int
    change ∀ w : V, w ∉ p'.support → Hp.degree w = G.degree w at hd_out
    have hxy1_not_p' : s(x₁, y₁) ∉ p'.toSubgraph.edgeSet := by
      intro hm; exact hx₁_not_p' (Walk.fst_mem_support_of_mem_edges p' ((Walk.mem_edges_toSubgraph p').mp hm))
    have hxy1_Hp : Hp.Adj x₁ y₁ := ⟨hxy1_adj, hxy1_not_p'⟩
    let H := delEdges Hp {s(x₁, y₁)}
    obtain ⟨hd2_x1, hd2_y1, hd2_o⟩ := degree_delSingle Hp hxy1_Hp
    change H.degree x₁ + 1 = Hp.degree x₁ at hd2_x1
    change H.degree y₁ + 1 = Hp.degree y₁ at hd2_y1
    change ∀ w : V, w ≠ x₁ → w ≠ y₁ → H.degree w = Hp.degree w at hd2_o
    have hT1_ev : ∀ u ∈ T₁, Even (G.degree u) := fun u hu => by
      have hm : u ∈ C1OrderedEvenMatching.evenVerts G := by
        rw [heq]; simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl <;> simp
      exact (Finset.mem_filter.mp hm).2
    have hT2_ev : ∀ u ∈ T₂, Even (G.degree u) := fun u hu => by
      have hm : u ∈ C1OrderedEvenMatching.evenVerts G := by
        rw [heq]; simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl <;> simp
      exact (Finset.mem_filter.mp hm).2
    have hz_ne_x1 : z ≠ x₁ := fun h => hz_not_T₁ (h ▸ hx₁_T₁)
    have hz_ne_y1 : z ≠ y₁ := fun h => hz_not_T₁ (h ▸ hy₁_T₁)
    have hev_H : C1OrderedEvenMatching.evenVerts H = {z, a₂, b₂, c₂} := by
      ext v; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hvx1 : v = x₁
      · subst v
        have h1 : x₁ ∉ T₂ := Finset.disjoint_left.mp hdisj hx₁_T₁
        have hx1_ne_a2 : x₁ ≠ a₂ := fun h => h1 (by simp [T₂, h])
        have hx1_ne_b2 : x₁ ≠ b₂ := fun h => h1 (by simp [T₂, h])
        have hx1_ne_c2 : x₁ ≠ c₂ := fun h => h1 (by simp [T₂, h])
        simp only [hz_ne_x1.symm, hx1_ne_a2, hx1_ne_b2, hx1_ne_c2, or_self, iff_false]
        rw [Nat.not_even_iff_odd]
        have hdx := hd_out x₁ hx₁_not_p'; rcases hT1_ev x₁ hx₁_T₁ with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · by_cases hvy1 : v = y₁
        · subst v
          have h1 : y₁ ∉ T₂ := Finset.disjoint_left.mp hdisj hy₁_T₁
          have hy1_ne_a2 : y₁ ≠ a₂ := fun h => h1 (by simp [T₂, h])
          have hy1_ne_b2 : y₁ ≠ b₂ := fun h => h1 (by simp [T₂, h])
          have hy1_ne_c2 : y₁ ≠ c₂ := fun h => h1 (by simp [T₂, h])
          simp only [hz_ne_y1.symm, hy1_ne_a2, hy1_ne_b2, hy1_ne_c2, or_self, iff_false]
          rw [Nat.not_even_iff_odd]
          have hdy := hd_out y₁ hy₁_not_p'; rcases hT1_ev y₁ hy₁_T₁ with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        · rw [hd2_o v hvx1 hvy1]
          by_cases hvz : v = z
          · subst v; simp only [true_or, iff_true]
            rcases hz_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
          · by_cases hvu1 : v = u₁
            · subst v
              have h1 : u₁ ∉ T₂ := Finset.disjoint_left.mp hdisj hu₁T₁
              have hu1_ne_a2 : u₁ ≠ a₂ := fun h => h1 (by simp [T₂, h])
              have hu1_ne_b2 : u₁ ≠ b₂ := fun h => h1 (by simp [T₂, h])
              have hu1_ne_c2 : u₁ ≠ c₂ := fun h => h1 (by simp [T₂, h])
              simp only [hvz, hu1_ne_a2, hu1_ne_b2, hu1_ne_c2, or_self, iff_false]
              rw [Nat.not_even_iff_odd]
              rcases hT1_ev u₁ hu₁T₁ with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
            · have hev_iff : Even (Hp.degree v) ↔ Even (G.degree v) := by
                by_cases hvp : v ∈ p'.support
                · have h2 := hd_int v hvp hvu1 hvz
                  constructor
                  · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
                  · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
                · rw [hd_out v hvp]
              rw [hev_iff]
              constructor
              · intro hv_ev
                have hm : v ∈ ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) :=
                  heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                have hv_not_T₁ : v ∉ T₁ := by
                  rw [hT1_eq]; simp [hvu1, hvx1, hvy1]
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                · exact (hv_not_T₁ (by simp [T₁])).elim
                · exact (hv_not_T₁ (by simp [T₁])).elim
                · exact (hv_not_T₁ (by simp [T₁])).elim
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              · rintro (rfl | rfl | rfl | rfl)
                · exact (hvz rfl).elim
                · exact hT2_ev v (by simp [T₂])
                · exact hT2_ev v (by simp [T₂])
                · exact hT2_ev v (by simp [T₂])
    have hzu2_H : H.Adj z u₂ := by
      refine ⟨⟨hu₂z.symm, ?_⟩, ?_⟩
      · intro hm; exact hu₂_not_p' (Walk.snd_mem_support_of_mem_edges p' ((Walk.mem_edges_toSubgraph p').mp hm))
      · simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
        exact ⟨fun h => hz_ne_x1 h.1, fun h => hz_ne_y1 h.1⟩
    have hz_pos_H : 0 < H.degree z := by
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₂, (mem_neighborFinset H z u₂).mpr hzu2_H⟩
    have hnot_k3_iso : ¬(H.Adj a₂ b₂ ∧ H.Adj b₂ c₂ ∧ H.Adj a₂ c₂ ∧ ¬H.Adj z a₂ ∧ ¬H.Adj z b₂ ∧ ¬H.Adj z c₂) := by
      rintro ⟨_, _, _, hna, hnb, hnc⟩
      simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hu₂T₂
      rcases hu₂T₂ with rfl | rfl | rfl
      · exact hna hzu2_H
      · exact hnb hzu2_H
      · exact hnc hzu2_H
    have hz_ne_a2 : z ≠ a₂ := fun h => hz_not_T₂ (by simp [T₂, h])
    have hz_ne_b2 : z ≠ b₂ := fun h => hz_not_T₂ (by simp [T₂, h])
    have hz_ne_c2 : z ≠ c₂ := fun h => hz_not_T₂ (by simp [T₂, h])
    obtain ⟨L₀, hcl₀, hlen₀, hz2⟩ :=
      clean_even_g_four_choose_two H heven hz_ne_a2 hz_ne_b2 hz_ne_c2
        hT2_ne.1 hT2_ne.2.1 hT2_ne.2.2 hev_H hz_pos_H hnot_k3_iso
    -- Map `L₀` into `G` via `H ≤ G`.
    have hle : H ≤ G := le_trans (delEdges_le Hp {s(x₁, y₁)}) (delEdges_le G p'.toSubgraph.edgeSet)
    let L₁ : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
    have hL₁_len : L₁.length = L₀.length := List.length_map _
    have hL₁_disj : PairwiseEdgeDisj L₁ := hcl₀.1.1.map (homLe hle) (homLe_injective hle)
    have hH_edges : H.edgeSet = G.edgeSet \ (p'.toSubgraph.edgeSet ∪ {s(x₁, y₁)}) := by
      ext e; simp only [H, Hp, delEdges_edgeSet, Set.mem_sdiff, Set.mem_union]; tauto
    have hL₁_u : edgeUnion L₁ = G.edgeSet \ (p'.toSubgraph.edgeSet ∪ {s(x₁, y₁)}) := by
      rw [edgeUnion_map (homLe hle) (homLe_injective hle), hcl₀.1.2, hH_edges]
      ext q; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨q', hq', rfl⟩; induction q' using Sym2.ind with | _ x y => exact hq'
      · intro hq; induction q using Sym2.ind with | _ x y => exact ⟨s(x, y), hq, by simp [homLe]⟩
    have hL₁_ec : ∀ v : V, endCount L₁ v = endCount L₀ v := fun v =>
      endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
    have hL₁_ec_one : ∀ v : V, v ≠ z → v ∉ T₂ → endCount L₁ v = 1 := by
      intro v hvz hvT₂; rw [hL₁_ec]
      have hv_odd : Odd (H.degree v) := by
        rw [← Nat.not_even_iff_odd]; intro hv_ev
        have hm : v ∈ ({z, a₂, b₂, c₂} : Finset V) :=
          hev_H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hvz rfl
        · exact hvT₂ (by simp [T₂])
        · exact hvT₂ (by simp [T₂])
        · exact hvT₂ (by simp [T₂])
      exact hcl₀.2.1 v hv_odd
    -- Absorb `p'` (from `u₁` to `z`) via `clean_absorb_path_avoiding_zeros`!
    have hp'_disj_L₁ : Disjoint p'.toSubgraph.edgeSet (edgeUnion L₁) := by
      rw [hL₁_u, Set.disjoint_left]; intro e he1 he2; exact he2.2 (Or.inl he1)
    have hp'_chord : ∀ x ∈ p'.support, ∀ y ∈ p'.support, s(x, y) ∉ edgeUnion L₁ := by
      intro x hx y hy hm
      rw [hL₁_u] at hm
      have hxy : G.Adj x y := hm.1
      have hmem_p : s(x, y) ∈ p.edges := hchord x (hp'_sub_p x hx) y (hp'_sub_p y hy) hxy
      have hmem_rev : s(x, y) ∈ p.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
      rw [hrev, Walk.edges_cons, List.mem_cons] at hmem_rev
      rcases hmem_rev with heq_e | hmq
      · rw [Sym2.eq_iff] at heq_e
        rcases heq_e with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hu₂_not_p' hx
        · exact hu₂_not_p' hy
      · have hmp' : s(x, y) ∈ p'.toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph]; dsimp only [p']; rwa [Walk.edges_reverse, List.mem_reverse]
        exact hm.2 (Or.inl hmp')
    have hp'_nb : ∀ x ∈ p'.support, x ≠ z → ∀ w : V, s(x, w) ∈ edgeUnion L₁ → 1 ≤ endCount L₁ w := by
      intro x hx hxz w hmw
      by_cases hwz : w = z; · subst w; rw [hL₁_ec]; omega
      by_cases hwT₂ : w ∈ T₂
      · exfalso
        rw [hL₁_u] at hmw
        have hxu2 : x ≠ u₂ := fun h => hu₂_not_p' (h ▸ hx)
        have hmem_p : s(x, u₂) ∈ p.edges := hlast2 x (hp'_sub_p x hx) hxu2 w hwT₂ hmw.1
        have hmem_rev : s(x, u₂) ∈ p.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
        rw [hrev, Walk.edges_cons, List.mem_cons] at hmem_rev
        rcases hmem_rev with heq_e | hmq
        · rw [Sym2.eq_iff] at heq_e
          rcases heq_e with ⟨rfl, _⟩ | ⟨h1, _⟩
          · exact hxu2 rfl
          · exact hxz h1
        · have hnd_rev := (hp_path.reverse).support_nodup
          rw [hrev, Walk.support_cons, List.nodup_cons] at hnd_rev
          exact hnd_rev.1 (Walk.snd_mem_support_of_mem_edges qrev hmq)
      · rw [hL₁_ec_one w hwz hwT₂]
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_ecu1, hL₂_ecz, hL₂_ecO⟩ :=
      clean_absorb_path_avoiding_zeros p' hp'_path hu1z L₁ hL₁_disj hp'_disj_L₁ hp'_chord
        (by rw [hL₁_ec]; omega)
        (fun x hx _ hxz => by rw [hL₁_ec_one x hxz (hp'_disj_T₂ x hx)])
        hp'_nb
    have hL₁_ecu1 : endCount L₁ u₁ = 1 := hL₁_ec_one u₁ hu1z (Finset.disjoint_left.mp hdisj hu₁T₁)
    have hL₁_ecz : endCount L₁ z = 2 := by rw [hL₁_ec]; exact hz2
    have hL₂_ecu1_eq : endCount L₂ u₁ = 2 := by omega
    have hL₂_ecz_eq : endCount L₂ z = 1 := by omega
    -- Finally absorb `s(x₁, y₁)` via `absorb_uncovered_edge_of_nb_surplus` (`Z_{x₁} = ∅ < 1`)!
    have hnot_xy1 : s(x₁, y₁) ∉ edgeUnion L₂ := by
      intro hm; rw [hL₂_u, hL₁_u, Set.mem_union] at hm
      rcases hm with ⟨_, hnot⟩ | hmp'
      · exact hnot (Or.inr rfl)
      · exact hxy1_not_p' hmp'
    have hL₂_ecx1 : endCount L₂ x₁ = 1 := by
      rw [hL₂_ecO x₁ hx1u1 hz_ne_x1.symm, hL₁_ec_one x₁ hz_ne_x1.symm (Finset.disjoint_left.mp hdisj hx₁_T₁)]
    have hL₂_ecy1 : endCount L₂ y₁ = 1 := by
      rw [hL₂_ecO y₁ hy1u1 hz_ne_y1.symm, hL₁_ec_one y₁ hz_ne_y1.symm (Finset.disjoint_left.mp hdisj hy₁_T₁)]
    have hZx1_empty : Finset.univ.filter (fun v : V => G.Adj x₁ v ∧ endCount L₂ v = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      by_cases hvu1 : v = u₁; · subst v; omega
      by_cases hvz : v = z; · subst v; omega
      rw [hL₂_ecO v hvu1 hvz] at hv
      by_cases hvT₂ : v ∈ T₂
      · exact hno_cross x₁ hx₁_T₁ v hvT₂ hv.1
      · rw [hL₁_ec_one v hvz hvT₂] at hv; omega
    obtain ⟨L₃, hL₃_len, hL₃_disj, hL₃_u, hL₃_ecx1, hL₃_ecy1, hL₃_ecO⟩ :=
      absorb_uncovered_edge_of_nb_surplus L₂ hL₂_disj x₁ y₁ hxy1_adj hnot_xy1
        (by rw [hZx1_empty, Finset.card_empty, hL₂_ecy1]; omega)
    refine ⟨L₃, ⟨⟨hL₃_disj, ?_⟩, ?_, ?_⟩, by omega⟩
    · rw [hL₃_u, hL₂_u, hL₁_u]
      ext q; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨hq, _⟩ | hqp)
        · exact hxy1_adj
        · exact hq
        · exact p'.toSubgraph.edgeSet_subset hqp
      · intro hq
        by_cases h1 : q = s(x₁, y₁); · exact Or.inl h1
        by_cases h2 : q ∈ p'.toSubgraph.edgeSet; · exact Or.inr (Or.inr h2)
        exact Or.inr (Or.inl ⟨hq, by rintro (h | h); exact h2 h; exact h1 h⟩)
    · intro v hv_odd
      have hv_not_ev : v ∉ ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) := fun hm =>
        (Nat.not_even_iff_odd.mpr hv_odd)
          (Finset.mem_filter.mp (show v ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; exact hm)).2
      have hv_not_T₁ : v ∉ T₁ := fun hm => by
        simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> exact hv_not_ev (by simp)
      have hv_not_T₂ : v ∉ T₂ := fun hm => by
        simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> exact hv_not_ev (by simp)
      have hvx1 : v ≠ x₁ := fun h => hv_not_T₁ (h ▸ hx₁_T₁)
      have hvy1 : v ≠ y₁ := fun h => hv_not_T₁ (h ▸ hy₁_T₁)
      have hvu1 : v ≠ u₁ := fun h => hv_not_T₁ (h ▸ hu₁T₁)
      rw [hL₃_ecO v hvx1 hvy1]
      by_cases hvz : v = z
      · subst v; exact hL₂_ecz_eq
      · rw [hL₂_ecO v hvu1 hvz, hL₁_ec_one v hvz hv_not_T₂]
    · intro v hv_ev
      by_cases hvx1 : v = x₁; · subst v; exact Or.inr (by omega)
      by_cases hvy1 : v = y₁; · subst v; exact Or.inl (by omega)
      rw [hL₃_ecO v hvx1 hvy1]
      by_cases hvu1 : v = u₁; · subst v; exact Or.inr hL₂_ecu1_eq
      have hvz : v ≠ z := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hv_ev)
      rw [hL₂_ecO v hvu1 hvz, hL₁_ec]
      have hm : v ∈ ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) :=
        heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
      have hv_not_T₁ : v ∉ T₁ := by rw [hT1_eq]; simp [hvu1, hvx1, hvy1]
      have hvT₂ : v ∈ T₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hv_not_T₁ (by simp [T₁])).elim
        · exact (hv_not_T₁ (by simp [T₁])).elim
        · exact (hv_not_T₁ (by simp [T₁])).elim
        · exact by simp [T₂]
        · exact by simp [T₂]
        · exact by simp [T₂]
      have hv_ev_H : Even (H.degree v) := by
        have hmH : v ∈ C1OrderedEvenMatching.evenVerts H := by
          rw [hev_H]; simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hvT₂ ⊢
          rcases hvT₂ with rfl | rfl | rfl <;> simp
        exact (Finset.mem_filter.mp hmH).2
      exact hcl₀.2.2 v hv_ev_H

/- ### Section 4: Complete 154 / 156 Classification & Unification (`erdos_583_of_g_le_six_except_K6_K6e`) -/

/-- `G[V_E]` is `K₆`: `(evenVerts G).card = 6` and every two distinct even vertices are adjacent. -/
def IsK6Even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (C1OrderedEvenMatching.evenVerts G).card = 6 ∧
  ∀ u ∈ C1OrderedEvenMatching.evenVerts G, ∀ v ∈ C1OrderedEvenMatching.evenVerts G, u ≠ v → G.Adj u v

/-- `G[V_E]` is `K₆ - e`: `(evenVerts G).card = 6` and there is a unique non-adjacent pair `{u₀, v₀}`
among distinct vertices of `evenVerts G`. -/
def IsK6MinusEEven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (C1OrderedEvenMatching.evenVerts G).card = 6 ∧
  ∃ u₀ ∈ C1OrderedEvenMatching.evenVerts G, ∃ v₀ ∈ C1OrderedEvenMatching.evenVerts G,
    u₀ ≠ v₀ ∧ ¬G.Adj u₀ v₀ ∧
    ∀ u ∈ C1OrderedEvenMatching.evenVerts G, ∀ v ∈ C1OrderedEvenMatching.evenVerts G,
      u ≠ v → ({u, v} : Finset V) ≠ {u₀, v₀} → G.Adj u v

/-- Helper: extract 3 distinct elements from a 3-element finset. -/
private lemma card_eq_three_iff {α : Type*} [DecidableEq α] {s : Finset α} :
    s.card = 3 ↔ ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ s = {x, y, z} := by
  constructor
  · intro h
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    have h2 : (s.erase x).card = 2 := by have := Finset.card_erase_add_one hx; omega
    obtain ⟨y, z, hyz, heq2⟩ := Finset.card_eq_two.mp h2
    have hy : y ∈ s.erase x := by rw [heq2]; simp
    have hz : z ∈ s.erase x := by rw [heq2]; simp
    refine ⟨x, y, z, (Finset.mem_erase.mp hy).1.symm, (Finset.mem_erase.mp hz).1.symm, hyz, ?_⟩
    rw [← Finset.insert_erase hx, heq2]
  · rintro ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]

/-- Helper: in a connected graph with `Fintype.card V ≥ 2`, every vertex has positive degree. -/
private lemma degree_pos_of_connected_card_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  have hex : ∃ u : V, u ≠ v := by
    by_contra hall; push Not at hall
    have h1 : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]; intro a b; rw [hall a, hall b]
    omega
  rcases hex with ⟨u, huv⟩
  obtain ⟨w⟩ := hconn v u
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ x _ hvx _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G v x).mpr hvx⟩

/-- Helper: extract 3 distinct elements from a finset of card ≥ 3. -/
private lemma exists_three_of_card_ge_three {α : Type*} [DecidableEq α] {s : Finset α}
    (h : 3 ≤ s.card) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ s ∧ y ∈ s ∧ z ∈ s := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 2 ≤ (s.erase x).card := by have := Finset.card_erase_add_one hx; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase x).card)
  have h2 : 1 ≤ ((s.erase x).erase y).card := by have := Finset.card_erase_add_one hy; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase x).erase y).card)
  exact ⟨x, y, z, (Finset.mem_erase.mp hy).1.symm,
    (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1.symm,
    (Finset.mem_erase.mp hz).1.symm, hx, (Finset.mem_erase.mp hy).2,
    (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2⟩

/-- Subbranch 4a helper: `G[V_E]` has a universal vertex `a` (`deg_S(a) = 5`) and is neither
`K₆` nor `K₆ - e` -> clean decomposition of length `≤ n / 2`! -/
private lemma clean_even_g_six_univ_except_K6_K6e {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card = 6)
    (hdeg_pos : ∀ v : V, 0 < G.degree v)
    (hnotK6 : ¬IsK6Even G)
    (hnotK6e : ¬IsK6MinusEEven G)
    {a : V} (haS : a ∈ C1OrderedEvenMatching.evenVerts G)
    (ha5 : ((C1OrderedEvenMatching.evenVerts G).filter (fun w => G.Adj a w)).card = 5) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  let S := C1OrderedEvenMatching.evenVerts G
  let B := S.erase a
  have hB_card : B.card = 5 := by have := Finset.card_erase_add_one haS; dsimp only [B, S] at *; omega
  have hB_adj : ∀ x ∈ B, G.Adj a x := by
    have hsub : S.filter (fun w => G.Adj a w) ⊆ B := by
      intro w hw; simp only [Finset.mem_filter, B, Finset.mem_erase] at hw ⊢
      exact ⟨hw.2.ne.symm, hw.1⟩
    have heq_f : S.filter (fun w => G.Adj a w) = B :=
      Finset.eq_of_subset_of_card_le hsub (by dsimp only [S] at ha5 ⊢; omega)
    intro x hx; rw [← heq_f] at hx; exact (Finset.mem_filter.mp hx).2
  have heq_ins : C1OrderedEvenMatching.evenVerts G = insert a B := (Finset.insert_erase haS).symm
  have hex1 : ∃ u₁ ∈ B, ∃ u₂ ∈ B, u₁ ≠ u₂ ∧ ¬G.Adj u₁ u₂ := by
    by_contra hnone; push Not at hnone
    apply hnotK6; refine ⟨hg6, fun u hu v hv huv => ?_⟩
    by_cases hua : u = a
    · subst u; exact hB_adj v (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
    · by_cases hva : v = a
      · subst v; exact (hB_adj u (Finset.mem_erase.mpr ⟨hua, hu⟩)).symm
      · exact hnone u (Finset.mem_erase.mpr ⟨hua, hu⟩) v (Finset.mem_erase.mpr ⟨hva, hv⟩) huv
  rcases hex1 with ⟨u₁, hu₁B, u₂, hu₂B, hu12, hnot12⟩
  have hex2 : ∃ v₁ ∈ B, ∃ v₂ ∈ B, v₁ ≠ v₂ ∧ ¬G.Adj v₁ v₂ ∧ ({v₁, v₂} : Finset V) ≠ {u₁, u₂} := by
    by_contra hnone; push Not at hnone
    apply hnotK6e
    refine ⟨hg6, u₁, (Finset.mem_erase.mp hu₁B).2, u₂, (Finset.mem_erase.mp hu₂B).2, hu12, hnot12, ?_⟩
    intro u hu v hv huv hpair_ne
    by_cases hua : u = a
    · subst u; exact hB_adj v (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
    · by_cases hva : v = a
      · subst v; exact (hB_adj u (Finset.mem_erase.mpr ⟨hua, hu⟩)).symm
      · by_contra hnot_uv
        exact hpair_ne (hnone u (Finset.mem_erase.mpr ⟨hua, hu⟩) v (Finset.mem_erase.mpr ⟨hva, hv⟩) huv hnot_uv)
  rcases hex2 with ⟨v₁, hv₁B, v₂, hv₂B, hv12, hnotv12, hne_pair⟩
  have hstar_nonedge : ∀ w ∈ B, ∀ p ∈ B, ∀ q ∈ B,
      w ≠ p → w ≠ q → p ≠ q → ¬G.Adj w p → ¬G.Adj w q →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
    intro w hwB p hpB q hqB hwp hwq hpq hnwp hnwq
    let rem := ((B.erase w).erase p).erase q
    have hrem_pos : 0 < rem.card := by
      have h1 := Finset.card_erase_add_one hwB
      have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hwp.symm, hpB⟩)
      have h3 := Finset.card_erase_add_one
        (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hwq.symm, hqB⟩⟩)
      dsimp only [rem]; omega
    obtain ⟨b₀, hb₀_rem⟩ := Finset.card_pos.mp hrem_pos
    have hb₀B : b₀ ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb₀_rem).2).2).2
    refine clean_even_g_six_of_forced_oddStar G hB_card hB_adj heq_ins hb₀B ?_
    intro d₁ hd₁ d₂ hd₂ hd12
    by_cases h1w : d₁ = w
    · subst d₁
      by_cases h2p : d₂ = p
      · exact Or.inl ⟨q, Finset.mem_erase.mpr ⟨h2p ▸ hpq.symm, Finset.mem_erase.mpr ⟨hwq.symm, hqB⟩⟩, hnwq⟩
      · exact Or.inl ⟨p, Finset.mem_erase.mpr ⟨Ne.symm h2p, Finset.mem_erase.mpr ⟨hwp.symm, hpB⟩⟩, hnwp⟩
    · by_cases h2w : d₂ = w
      · subst d₂
        by_cases h1p : d₁ = p
        · exact Or.inr ⟨q, Finset.mem_erase.mpr ⟨hwq.symm, Finset.mem_erase.mpr ⟨h1p ▸ hpq.symm, hqB⟩⟩, hnwq⟩
        · exact Or.inr ⟨p, Finset.mem_erase.mpr ⟨hwp.symm, Finset.mem_erase.mpr ⟨Ne.symm h1p, hpB⟩⟩, hnwp⟩
      · have hwA : w ∈ (B.erase d₁).erase d₂ :=
          Finset.mem_erase.mpr ⟨Ne.symm h2w, Finset.mem_erase.mpr ⟨Ne.symm h1w, hwB⟩⟩
        by_cases h1p : d₁ = p; · exact Or.inl ⟨w, hwA, h1p ▸ fun h => hnwp h.symm⟩
        by_cases h1q : d₁ = q; · exact Or.inl ⟨w, hwA, h1q ▸ fun h => hnwq h.symm⟩
        by_cases h2p : d₂ = p; · exact Or.inr ⟨w, hwA, h2p ▸ fun h => hnwp h.symm⟩
        by_cases h2q : d₂ = q; · exact Or.inr ⟨w, hwA, h2q ▸ fun h => hnwq h.symm⟩
        exfalso
        have hsub2 : ({d₁, d₂} : Finset V) ⊆ rem.erase b₀ := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd₁).1,
              Finset.mem_erase.mpr ⟨h1q, Finset.mem_erase.mpr ⟨h1p, Finset.mem_erase.mpr ⟨h1w, (Finset.mem_erase.mp hd₁).2⟩⟩⟩⟩
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd₂).1,
              Finset.mem_erase.mpr ⟨h2q, Finset.mem_erase.mpr ⟨h2p, Finset.mem_erase.mpr ⟨h2w, (Finset.mem_erase.mp hd₂).2⟩⟩⟩⟩
        have h1 := Finset.card_erase_add_one hwB
        have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hwp.symm, hpB⟩)
        have h3 := Finset.card_erase_add_one
          (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hwq.symm, hqB⟩⟩)
        have h4 := Finset.card_erase_add_one hb₀_rem
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_pair hd12] at hle
        dsimp only [rem] at h3 h4 hle; omega
  by_cases hshare : v₁ = u₁ ∨ v₁ = u₂ ∨ v₂ = u₁ ∨ v₂ = u₂
  · rcases hshare with rfl | rfl | rfl | rfl
    · have hv2_ne_u2 : v₂ ≠ u₂ := fun h => hne_pair (by rw [h])
      exact hstar_nonedge v₁ hu₁B u₂ hu₂B v₂ hv₂B hu12 hv12 hv2_ne_u2.symm hnot12 hnotv12
    · have hv2_ne_u1 : v₂ ≠ u₁ := fun h => hne_pair (by rw [h, Finset.pair_comm])
      exact hstar_nonedge v₁ hu₂B u₁ hu₁B v₂ hv₂B hu12.symm hv12 hv2_ne_u1.symm (fun h => hnot12 h.symm) hnotv12
    · have hv1_ne_u2 : v₁ ≠ u₂ := fun h => hne_pair (by rw [h, Finset.pair_comm])
      exact hstar_nonedge v₂ hu₁B u₂ hu₂B v₁ hv₁B hu12 hv12.symm hv1_ne_u2.symm hnot12 (fun h => hnotv12 h.symm)
    · have hv1_ne_u1 : v₁ ≠ u₁ := fun h => hne_pair (by rw [h])
      exact hstar_nonedge v₂ hu₂B u₁ hu₁B v₁ hv₁B hu12.symm hv12.symm hv1_ne_u1.symm (fun h => hnot12 h.symm) (fun h => hnotv12 h.symm)
  · push Not at hshare
    rcases hshare with ⟨hv1u1, hv1u2, hv2u1, hv2u2⟩
    by_cases hu1v1 : G.Adj u₁ v₁
    · by_cases hu1v2 : G.Adj u₁ v₂
      · let W := (((B.erase u₁).erase u₂).erase v₁).erase v₂
        have hW_card : W.card = 1 := by
          have h1 := Finset.card_erase_add_one hu₁B
          have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hu12.symm, hu₂B⟩)
          have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hv1u2, Finset.mem_erase.mpr ⟨hv1u1, hv₁B⟩⟩)
          have h4 := Finset.card_erase_add_one
            (Finset.mem_erase.mpr ⟨hv12.symm, Finset.mem_erase.mpr ⟨hv2u2, Finset.mem_erase.mpr ⟨hv2u1, hv₂B⟩⟩⟩)
          dsimp only [W]; omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hW_card
        have hwW : w ∈ W := by rw [hw_eq]; simp
        have hwv2 : w ≠ v₂ := (Finset.mem_erase.mp hwW).1
        have hwv1 : w ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).1
        have hwu2 : w ≠ u₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).2).1
        have hwu1 : w ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).2).2).1
        have hwB : w ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).2).2).2
        have heq6 : C1OrderedEvenMatching.evenVerts G = {u₁, a, v₁, v₂, w, u₂} := by
          rw [heq_ins]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | huB)
            · exact Or.inr (Or.inl rfl)
            · by_cases h1 : u = u₁; exact Or.inl h1
              by_cases h2 : u = u₂; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
              by_cases h3 : u = v₁; exact Or.inr (Or.inr (Or.inl h3))
              by_cases h4 : u = v₂; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
              have huW : u ∈ W := Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, huB⟩⟩⟩⟩
              rw [hw_eq, Finset.mem_singleton] at huW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl huW))))
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact Or.inr hu₁B
            · exact Or.inl rfl
            · exact Or.inr hv₁B
            · exact Or.inr hv₂B
            · exact Or.inr hwB
            · exact Or.inr hu₂B
        exact clean_even_g_six_of_star3_nonadj_exc1 G heven (b_exc := a)
          hwu1.symm hu12 (hB_adj v₁ hv₁B).ne (hB_adj v₂ hv₂B).ne (hB_adj w hwB).ne (hB_adj u₂ hu₂B).ne
          hv12 hwv1.symm hv1u2 hwv2.symm hv2u2 hwu2 heq6
          (hB_adj u₁ hu₁B).symm hu1v1 hu1v2 hnot12 (hdeg_pos w) (by simp)
          (fun x hx hxa => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact (hxa rfl).elim
            · exact ⟨v₂, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv12.symm, by simp⟩), hnotv12⟩
            · exact ⟨v₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv12, by simp⟩), fun h => hnotv12 h.symm⟩)
      · exact hstar_nonedge u₁ hu₁B u₂ hu₂B v₂ hv₂B hu12 hv2u1.symm hv2u2.symm hnot12 hu1v2
    · exact hstar_nonedge u₁ hu₁B u₂ hu₂B v₁ hv₁B hu12 hv1u1.symm hv1u2.symm hnot12 hu1v1

/-- Subbranch 4b helper: every vertex in `S = evenVerts G` has `deg_S ∈ {0, 3, 4}` and at least
one edge exists in `G[S]` -> clean decomposition of length `≤ n / 2`! -/
private lemma clean_even_g_six_nonuniv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card = 6)
    (hdeg_pos : ∀ v : V, 0 < G.degree v)
    (hnonempty : ∃ u ∈ C1OrderedEvenMatching.evenVerts G, ∃ v ∈ C1OrderedEvenMatching.evenVerts G, G.Adj u v)
    (hdeg_0_or_ge3 : ∀ u ∈ C1OrderedEvenMatching.evenVerts G,
      ((C1OrderedEvenMatching.evenVerts G).filter (fun w => G.Adj u w)).card = 0 ∨
      3 ≤ ((C1OrderedEvenMatching.evenVerts G).filter (fun w => G.Adj u w)).card)
    (hdeg_le4 : ∀ u ∈ C1OrderedEvenMatching.evenVerts G,
      ((C1OrderedEvenMatching.evenVerts G).filter (fun w => G.Adj u w)).card ≤ 4) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  let S := C1OrderedEvenMatching.evenVerts G
  have hS_card : S.card = 6 := hg6
  change ∀ u ∈ S, (S.filter (fun w => G.Adj u w)).card = 0 ∨
      3 ≤ (S.filter (fun w => G.Adj u w)).card at hdeg_0_or_ge3
  change ∀ u ∈ S, (S.filter (fun w => G.Adj u w)).card ≤ 4 at hdeg_le4
  -- Case i: `G[S]` has an isolated vertex `f` (`deg_S(f) = 0`)!
  by_cases hiso : ∃ f ∈ S, (S.filter (fun w => G.Adj f w)).card = 0
  · rcases hiso with ⟨f, hfS, hf0⟩
    have hf_not : ∀ w ∈ S, ¬G.Adj f w := fun w hw hfw => by
      have hm : w ∈ S.filter (fun u => G.Adj f u) := Finset.mem_filter.mpr ⟨hw, hfw⟩
      rw [Finset.card_eq_zero.mp hf0] at hm; exact Finset.notMem_empty w hm
    rcases hnonempty with ⟨a, haS, u₀, hu₀S, hau₀⟩
    have ha_ge3 : 3 ≤ (S.filter (fun w => G.Adj a w)).card := by
      rcases hdeg_0_or_ge3 a haS with h0 | h3
      · exfalso
        have hm : u₀ ∈ S.filter (fun w => G.Adj a w) := Finset.mem_filter.mpr ⟨hu₀S, hau₀⟩
        rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty u₀ hm
      · exact h3
    obtain ⟨b, c, d, hbc, hbd, hcd, hb_f, hc_f, hd_f⟩ := exists_three_of_card_ge_three ha_ge3
    have hbS : b ∈ S := (Finset.mem_filter.mp hb_f).1
    have hcS : c ∈ S := (Finset.mem_filter.mp hc_f).1
    have hdS : d ∈ S := (Finset.mem_filter.mp hd_f).1
    have hab : G.Adj a b := (Finset.mem_filter.mp hb_f).2
    have hac : G.Adj a c := (Finset.mem_filter.mp hc_f).2
    have had : G.Adj a d := (Finset.mem_filter.mp hd_f).2
    have haf : a ≠ f := fun h => hf_not b hbS (h ▸ hab)
    have hbf : b ≠ f := fun h => hf_not a haS (h ▸ hab.symm)
    have hcf : c ≠ f := fun h => hf_not a haS (h ▸ hac.symm)
    have hdf : d ≠ f := fun h => hf_not a haS (h ▸ had.symm)
    let Eset := ((((S.erase a).erase b).erase c).erase d).erase f
    have hE_card : Eset.card = 1 := by
      have h1 := Finset.card_erase_add_one haS
      have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hab.ne.symm, hbS⟩)
      have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.ne.symm, hcS⟩⟩)
      have h4 := Finset.card_erase_add_one
        (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.ne.symm, hdS⟩⟩⟩)
      have h5 := Finset.card_erase_add_one
        (Finset.mem_erase.mpr ⟨hdf.symm, Finset.mem_erase.mpr ⟨hcf.symm, Finset.mem_erase.mpr ⟨hbf.symm, Finset.mem_erase.mpr ⟨haf.symm, hfS⟩⟩⟩⟩)
      dsimp only [Eset, S] at *; omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hE_card
    have heE : e ∈ Eset := by rw [he_eq]; simp
    have hef : e ≠ f := (Finset.mem_erase.mp heE).1
    have hed : e ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).1
    have hec : e ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).1
    have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).2).1
    have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).2).2).1
    have heS : e ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).2).2).2
    have heq6 : C1OrderedEvenMatching.evenVerts G = {a, b, c, d, e, f} := by
      change S = {a, b, c, d, e, f}
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro huS
        by_cases h1 : u = a; exact Or.inl h1
        by_cases h2 : u = b; exact Or.inr (Or.inl h2)
        by_cases h3 : u = c; exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : u = d; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        by_cases h5 : u = f; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
        have huE : u ∈ Eset := Finset.mem_erase.mpr ⟨h5, Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, huS⟩⟩⟩⟩⟩
        rw [he_eq, Finset.mem_singleton] at huE; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl huE))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl); exact haS; exact hbS; exact hcS; exact hdS; exact heS; exact hfS
    exact clean_even_g_six_of_star3_nonadj_exc1 G heven (b_exc := b)
      hea.symm haf hbc hbd heb.symm hbf hcd hec.symm hcf hed.symm hdf hef heq6
      hab hac had (fun h => hf_not a haS h.symm) (hdeg_pos e) (by simp)
      (fun x hx _ => ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f),
        fun h => hf_not x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl; exact hbS; exact hcS; exact hdS) h.symm⟩)
  -- Case ii: EVERY vertex in `S` has `3 ≤ deg_S(u) ≤ 4`!
  push Not at hiso
  have hdeg_ge3 : ∀ u ∈ S, 3 ≤ (S.filter (fun w => G.Adj u w)).card := fun u hu => by
    rcases hdeg_0_or_ge3 u hu with h0 | h3; · exact (hiso u hu h0).elim
    · exact h3
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hex_f : ∃ f ∈ S.erase a, ¬G.Adj a f := by
    by_contra hall; push Not at hall
    have hsub : S.erase a ⊆ S.filter (fun w => G.Adj a w) := fun w hw =>
      Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hw).2, hall w hw⟩
    have h1 := Finset.card_erase_add_one haS
    have h2 := Finset.card_le_card hsub
    have h3 := hdeg_le4 a haS
    omega
  rcases hex_f with ⟨f, hf_er, hnot_af⟩
  have haf : a ≠ f := (Finset.mem_erase.mp hf_er).1.symm
  have hfS : f ∈ S := (Finset.mem_erase.mp hf_er).2
  obtain ⟨b, c, d, hbc, hbd, hcd, hb_f, hc_f, hd_f⟩ := exists_three_of_card_ge_three (hdeg_ge3 a haS)
  have hbS : b ∈ S := (Finset.mem_filter.mp hb_f).1
  have hcS : c ∈ S := (Finset.mem_filter.mp hc_f).1
  have hdS : d ∈ S := (Finset.mem_filter.mp hd_f).1
  have hab : G.Adj a b := (Finset.mem_filter.mp hb_f).2
  have hac : G.Adj a c := (Finset.mem_filter.mp hc_f).2
  have had : G.Adj a d := (Finset.mem_filter.mp hd_f).2
  have hbf : b ≠ f := fun h => hnot_af (h ▸ hab)
  have hcf : c ≠ f := fun h => hnot_af (h ▸ hac)
  have hdf : d ≠ f := fun h => hnot_af (h ▸ had)
  let Eset := ((((S.erase a).erase b).erase c).erase d).erase f
  have hE_card : Eset.card = 1 := by
    have h1 := Finset.card_erase_add_one haS
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hab.ne.symm, hbS⟩)
    have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.ne.symm, hcS⟩⟩)
    have h4 := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.ne.symm, hdS⟩⟩⟩)
    have h5 := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨hdf.symm, Finset.mem_erase.mpr ⟨hcf.symm, Finset.mem_erase.mpr ⟨hbf.symm, Finset.mem_erase.mpr ⟨haf.symm, hfS⟩⟩⟩⟩)
    dsimp only [Eset]; omega
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hE_card
  have heE : e ∈ Eset := by rw [he_eq]; simp
  have hef : e ≠ f := (Finset.mem_erase.mp heE).1
  have hed : e ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).1
  have hec : e ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).1
  have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).2).1
  have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).2).2).1
  have heS : e ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).2).2).2
  have heq6 : C1OrderedEvenMatching.evenVerts G = {a, b, c, d, e, f} := by
    change S = {a, b, c, d, e, f}
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro huS
      by_cases h1 : u = a; exact Or.inl h1
      by_cases h2 : u = b; exact Or.inr (Or.inl h2)
      by_cases h3 : u = c; exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : u = d; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      by_cases h5 : u = f; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
      have huE : u ∈ Eset := Finset.mem_erase.mpr ⟨h5, Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, huS⟩⟩⟩⟩⟩
      rw [he_eq, Finset.mem_singleton] at huE; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl huE))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl); exact haS; exact hbS; exact hcS; exact hdS; exact heS; exact hfS
  have htwo_bad : ∀ (x₁ x₂ x₃ : V),
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      a ≠ x₁ → a ≠ x₂ → a ≠ x₃ →
      f ≠ x₁ → f ≠ x₂ → f ≠ x₃ →
      e ≠ x₁ → e ≠ x₂ → e ≠ x₃ →
      C1OrderedEvenMatching.evenVerts G = {a, x₁, x₂, x₃, e, f} →
      x₁ ∈ S → x₂ ∈ S → x₃ ∈ S →
      G.Adj a x₁ → G.Adj a x₂ → G.Adj a x₃ →
      (G.Adj x₁ x₂ ∧ G.Adj x₁ x₃ ∧ G.Adj x₁ f) →
      (G.Adj x₂ x₁ ∧ G.Adj x₂ x₃ ∧ G.Adj x₂ f) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
    intro x₁ x₂ x₃ hx12 hx13 hx23 hax1 hax2 hax3 hfx1 hfx2 hfx3 hex1 hex2 hex3
      heq6' hx1S hx2S hx3S hax1_a hax2_a hax3_a hbad1 hbad2
    have hnot_x1e : ¬G.Adj x₁ e := by
      intro hx1e
      have hsub5 : ({a, x₂, x₃, f, e} : Finset V) ⊆ S.filter (fun w => G.Adj x₁ w) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rcases hw with rfl | rfl | rfl | rfl | rfl; exact haS; exact hx2S; exact hx3S; exact hfS; exact heS
        · rcases hw with rfl | rfl | rfl | rfl | rfl; exact hax1_a.symm; exact hbad1.1; exact hbad1.2.1; exact hbad1.2.2; exact hx1e
      have hcard5 : ({a, x₂, x₃, f, e} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hax2, hax3, haf, hea.symm]),
            Finset.card_insert_of_notMem (by simp [hx23, hfx2.symm, hex2.symm]),
            Finset.card_insert_of_notMem (by simp [hfx3.symm, hex3.symm]),
            Finset.card_pair hef.symm]
      have := Finset.card_le_card hsub5; have := hdeg_le4 x₁ hx1S; omega
    have hnot_x2e : ¬G.Adj x₂ e := by
      intro hx2e
      have hsub5 : ({a, x₁, x₃, f, e} : Finset V) ⊆ S.filter (fun w => G.Adj x₂ w) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rcases hw with rfl | rfl | rfl | rfl | rfl; exact haS; exact hx1S; exact hx3S; exact hfS; exact heS
        · rcases hw with rfl | rfl | rfl | rfl | rfl; exact hax2_a.symm; exact hbad2.1; exact hbad2.2.1; exact hbad2.2.2; exact hx2e
      have hcard5 : ({a, x₁, x₃, f, e} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hax1, hax3, haf, hea.symm]),
            Finset.card_insert_of_notMem (by simp [hx13, hfx1.symm, hex1.symm]),
            Finset.card_insert_of_notMem (by simp [hfx3.symm, hex3.symm]),
            Finset.card_pair hef.symm]
      have := Finset.card_le_card hsub5; have := hdeg_le4 x₂ hx2S; omega
    have hsub3 : S.filter (fun w => G.Adj e w) ⊆ {a, x₃, f} := by
      intro w hw; simp only [Finset.mem_filter] at hw
      have hw6 : w ∈ ({a, x₁, x₂, x₃, e, f} : Finset V) := heq6' ▸ hw.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
      rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hnot_x1e hw.2.symm).elim
      · exact (hnot_x2e hw.2.symm).elim
      · exact Or.inr (Or.inl rfl)
      · exact (hw.2.ne rfl).elim
      · exact Or.inr (Or.inr rfl)
    have hcard3 : ({a, x₃, f} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hax3, haf]), Finset.card_pair hfx3.symm]
    have heq_ef : S.filter (fun w => G.Adj e w) = {a, x₃, f} :=
      Finset.eq_of_subset_of_card_le hsub3 (by have := hdeg_ge3 e heS; omega)
    have hea_adj : G.Adj e a := (Finset.mem_filter.mp (show a ∈ S.filter (fun w => G.Adj e w) by rw [heq_ef]; simp)).2
    have hex3_adj : G.Adj e x₃ := (Finset.mem_filter.mp (show x₃ ∈ S.filter (fun w => G.Adj e w) by rw [heq_ef]; simp)).2
    have hef_adj : G.Adj e f := (Finset.mem_filter.mp (show f ∈ S.filter (fun w => G.Adj e w) by rw [heq_ef]; simp)).2
    have heq6'' : C1OrderedEvenMatching.evenVerts G = {e, a, x₃, f, x₂, x₁} := by
      rw [heq6']; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
    exact clean_even_g_six_of_star3_nonadj_exc1 G heven (b_exc := x₃)
      hex2 hex1 hax3 haf hax2 hax1 hfx3.symm hx23.symm hx13.symm hfx2 hfx1 hx12.symm heq6''
      hea_adj hex3_adj hef_adj (fun h => hnot_x1e h.symm) (hdeg_pos x₂) (by simp)
      (fun x hx hxx3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨f, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨haf.symm, by simp⟩), hnot_af⟩
        · exact (hxx3 rfl).elim
        · exact ⟨a, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨haf, by simp⟩), fun h => hnot_af h.symm⟩)
  by_cases hbad_b : G.Adj b c ∧ G.Adj b d ∧ G.Adj b f
  · by_cases hbad_c : G.Adj c b ∧ G.Adj c d ∧ G.Adj c f
    · exact htwo_bad b c d hbc hbd hcd hab.ne hac.ne had.ne hbf.symm hcf.symm hdf.symm
        heb hec hed heq6 hbS hcS hdS hab hac had hbad_b hbad_c
    · by_cases hbad_d : G.Adj d b ∧ G.Adj d c ∧ G.Adj d f
      · have heq6_bdc : C1OrderedEvenMatching.evenVerts G = {a, b, d, c, e, f} := by
          rw [heq6]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        exact htwo_bad b d c hbd hbc hcd.symm hab.ne had.ne hac.ne hbf.symm hdf.symm hcf.symm
          heb hed hec heq6_bdc hbS hdS hcS hab had hac
          ⟨hbad_b.2.1, hbad_b.1, hbad_b.2.2⟩ ⟨hbad_d.1, hbad_d.2.1, hbad_d.2.2⟩
      · exact clean_even_g_six_of_star3_nonadj_exc1 G heven (b_exc := b)
          hea.symm haf hbc hbd heb.symm hbf hcd hec.symm hcf hed.symm hdf hef heq6
          hab hac had hnot_af (hdeg_pos e) (by simp)
          (fun x hx hxb => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx1 | hx2 | hx3
            · exact (hxb hx1).elim
            · subst x
              by_cases h1 : G.Adj c b
              · by_cases h2 : G.Adj c d
                · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h3 => hbad_c ⟨h1, h2, h3⟩⟩
                · exact ⟨d, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hcd.symm, by simp⟩), h2⟩
              · exact ⟨b, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbc, by simp⟩), h1⟩
            · subst x
              by_cases h1 : G.Adj d b
              · by_cases h2 : G.Adj d c
                · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h3 => hbad_d ⟨h1, h2, h3⟩⟩
                · exact ⟨c, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hcd, by simp⟩), h2⟩
              · exact ⟨b, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbd, by simp⟩), h1⟩)
  · by_cases hbad_c : G.Adj c b ∧ G.Adj c d ∧ G.Adj c f
    · by_cases hbad_d : G.Adj d b ∧ G.Adj d c ∧ G.Adj d f
      · have heq6_cdb : C1OrderedEvenMatching.evenVerts G = {a, c, d, b, e, f} := by
          rw [heq6]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        exact htwo_bad c d b hcd hbc.symm hbd.symm hac.ne had.ne hab.ne hcf.symm hdf.symm hbf.symm
          hec hed heb heq6_cdb hcS hdS hbS hac had hab
          ⟨hbad_c.2.1, hbad_c.1, hbad_c.2.2⟩ ⟨hbad_d.2.1, hbad_d.1, hbad_d.2.2⟩
      · exact clean_even_g_six_of_star3_nonadj_exc1 G heven (b_exc := c)
          hea.symm haf hbc hbd heb.symm hbf hcd hec.symm hcf hed.symm hdf hef heq6
          hab hac had hnot_af (hdeg_pos e) (by simp)
          (fun x hx hxc => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx1 | hx2 | hx3
            · subst x
              by_cases h1 : G.Adj b c
              · by_cases h2 : G.Adj b d
                · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h3 => hbad_b ⟨h1, h2, h3⟩⟩
                · exact ⟨d, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbd.symm, by simp⟩), h2⟩
              · exact ⟨c, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbc.symm, by simp⟩), h1⟩
            · exact (hxc hx2).elim
            · subst x
              by_cases h1 : G.Adj d b
              · by_cases h2 : G.Adj d c
                · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h3 => hbad_d ⟨h1, h2, h3⟩⟩
                · exact ⟨c, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hcd, by simp⟩), h2⟩
              · exact ⟨b, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbd, by simp⟩), h1⟩)
    · exact clean_even_g_six_of_star3_nonadj_exc1 G heven (b_exc := d)
        hea.symm haf hbc hbd heb.symm hbf hcd hec.symm hcf hed.symm hdf hef heq6
        hab hac had hnot_af (hdeg_pos e) (by simp)
        (fun x hx hxd => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx1 | hx2 | hx3
          · subst x
            by_cases h1 : G.Adj b c
            · by_cases h2 : G.Adj b d
              · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h3 => hbad_b ⟨h1, h2, h3⟩⟩
              · exact ⟨d, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbd.symm, by simp⟩), h2⟩
            · exact ⟨c, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbc.symm, by simp⟩), h1⟩
          · subst x
            by_cases h1 : G.Adj c b
            · by_cases h2 : G.Adj c d
              · exact ⟨f, Finset.mem_union_right _ (Finset.mem_singleton_self f), fun h3 => hbad_c ⟨h1, h2, h3⟩⟩
              · exact ⟨d, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hcd.symm, by simp⟩), h2⟩
            · exact ⟨b, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbc, by simp⟩), h1⟩
          · exact (hxd hx3).elim)

/-- **154 / 156 Unconditional Clean `g = 6` Theorem (`clean_even_g_six_except_K6_K6e`):**
For EVERY even-order connected graph `G` (ALL `Δ`, ALL `n ≥ 6` including `n = 6`!) with
`(evenVerts G).card = 6` whose induced even subgraph `G[V_E]` is NEITHER `K₆` NOR `K₆ - e`,
`G` admits a **CLEAN** path decomposition `L` of length `≤ Fintype.card V / 2`! -/
theorem clean_even_g_six_except_K6_K6e {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    (hconn : G.Connected)
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card = 6)
    (hnotK6 : ¬IsK6Even G)
    (hnotK6e : ¬IsK6MinusEEven G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  let S := C1OrderedEvenMatching.evenVerts G
  have hS_card : S.card = 6 := hg6
  have hcard_ge6 : 6 ≤ Fintype.card V := by
    calc 6 = S.card := hS_card.symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ S)
      _ = Fintype.card V := Finset.card_univ
  have hdeg_pos : ∀ v : V, 0 < G.degree v :=
    degree_pos_of_connected_card_ge_two hconn (by omega)
  have hmem_S_iff : ∀ u : V, u ∈ S ↔ Even (G.degree u) := fun u => by
    simp [S, C1OrderedEvenMatching.evenVerts]
  -- Branch 1: `G[V_E]` has ZERO edges (`IsEvenForest G` -> `pyber_1996_clean`)!
  by_cases hempty : ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v
  · have hfor : IsEvenForest G := by
      intro u p hp
      have hlen := hp.three_le_length
      cases p with
      | nil => simp at hlen
      | @cons _ w _ huw _ => exact hempty u ((hmem_S_iff u).mpr huw.2.1) w ((hmem_S_iff w).mpr huw.2.2) huw.1
    exact pyber_1996_clean G hfor
  -- Branch 2: `G[V_E]` has a vertex `b` of degree `1` in `G[V_E]` -> Closer 1!
  by_cases hdeg1 : ∃ b ∈ S, (S.filter (fun w => G.Adj b w)).card = 1
  · rcases hdeg1 with ⟨b, hbS, hcard1⟩
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
    have ha_mem : a ∈ S.filter (fun w => G.Adj b w) := by rw [ha_eq]; simp
    have hab : G.Adj a b := (Finset.mem_filter.mp ha_mem).2.symm
    have ha_ev : Even (G.degree a) := (hmem_S_iff a).mp (Finset.mem_filter.mp ha_mem).1
    have hb_ev : Even (G.degree b) := (hmem_S_iff b).mp hbS
    have huniq : ∀ w : V, G.Adj b w → Even (G.degree w) → w = a := by
      intro w hbw hw_ev
      have hm : w ∈ S.filter (fun u => G.Adj b u) := Finset.mem_filter.mpr ⟨(hmem_S_iff w).mpr hw_ev, hbw⟩
      rw [ha_eq, Finset.mem_singleton] at hm; exact hm
    exact clean_even_g_six_of_deg1_in_VE G heven hg6 hab ha_ev hb_ev huniq
  -- Branch 3: `G[V_E]` has a vertex `b` of degree `2` in `G[V_E]` -> Closer 2 or Closer 5 (`2K₃`)!
  by_cases hdeg2 : ∃ b ∈ S, (S.filter (fun w => G.Adj b w)).card = 2
  · rcases hdeg2 with ⟨b, hbS, hcard2⟩
    obtain ⟨a, v, hav, hnb_eq⟩ := Finset.card_eq_two.mp hcard2
    have ha_mem : a ∈ S.filter (fun w => G.Adj b w) := by rw [hnb_eq]; simp
    have hv_mem : v ∈ S.filter (fun w => G.Adj b w) := by rw [hnb_eq]; simp
    have haS : a ∈ S := (Finset.mem_filter.mp ha_mem).1
    have hvS : v ∈ S := (Finset.mem_filter.mp hv_mem).1
    have hab : G.Adj a b := (Finset.mem_filter.mp ha_mem).2.symm
    have hvb : G.Adj v b := (Finset.mem_filter.mp hv_mem).2.symm
    have hba_ne : b ≠ a := hab.ne.symm
    have hbv_ne : b ≠ v := hvb.ne.symm
    let R := ((S.erase a).erase b).erase v
    have hR_card : R.card = 3 := by
      have h1 := Finset.card_erase_add_one haS
      have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hba_ne, hbS⟩)
      have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hbv_ne.symm, Finset.mem_erase.mpr ⟨hav.symm, hvS⟩⟩)
      dsimp only [R]; omega
    obtain ⟨x, y, z, hxy, hxz, hyz, hR_eq⟩ := card_eq_three_iff.mp hR_card
    have hxR : x ∈ R := by rw [hR_eq]; simp
    have hyR : y ∈ R := by rw [hR_eq]; simp
    have hzR : z ∈ R := by rw [hR_eq]; simp
    have hxv : x ≠ v := (Finset.mem_erase.mp hxR).1
    have hyv : y ≠ v := (Finset.mem_erase.mp hyR).1
    have hzv : z ≠ v := (Finset.mem_erase.mp hzR).1
    have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1
    have hyb : y ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).1
    have hzb : z ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).2).1
    have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).2).1
    have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).2).1
    have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).2).2
    have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).2).2
    have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).2).2
    have heq6 : C1OrderedEvenMatching.evenVerts G = {a, b, v, x, y, z} := by
      change S = {a, b, v, x, y, z}
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro huS
        by_cases h1 : u = a; exact Or.inl h1
        by_cases h2 : u = b; exact Or.inr (Or.inl h2)
        by_cases h3 : u = v; exact Or.inr (Or.inr (Or.inl h3))
        have huR : u ∈ R := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, huS⟩⟩⟩
        rw [hR_eq] at huR; simp only [Finset.mem_insert, Finset.mem_singleton] at huR
        rcases huR with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl); exact haS; exact hbS; exact hvS; exact hxS; exact hyS; exact hzS
    have hdeg2_b : ∀ w : V, G.Adj b w → Even (G.degree w) → w = a ∨ w = v := by
      intro w hbw hw_ev
      have hm : w ∈ S.filter (fun u => G.Adj b u) := Finset.mem_filter.mpr ⟨(hmem_S_iff w).mpr hw_ev, hbw⟩
      rw [hnb_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    by_cases hk3_v : G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ ¬G.Adj v x ∧ ¬G.Adj v y ∧ ¬G.Adj v z
    · by_cases hk3_a : G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ ¬G.Adj a x ∧ ¬G.Adj a y ∧ ¬G.Adj a z
      · by_cases hav_adj : G.Adj a v
        · have hdisj : Disjoint ({a, b, v} : Finset V) ({x, y, z} : Finset V) := by
            rw [Finset.disjoint_left]; intro u hu1 hu2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
            rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with h | h | h
            · exact hxa h.symm
            · exact hya h.symm
            · exact hza h.symm
            · exact hxb h.symm
            · exact hyb h.symm
            · exact hzb h.symm
            · exact hxv h.symm
            · exact hyv h.symm
            · exact hzv h.symm
          have hno_cross : ∀ u ∈ ({a, b, v} : Finset V), ∀ w ∈ ({x, y, z} : Finset V), ¬G.Adj u w := by
            intro u hu w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
            rcases hu with rfl | rfl | rfl
            · rcases hw with rfl | rfl | rfl; exact hk3_a.2.2.2.1; exact hk3_a.2.2.2.2.1; exact hk3_a.2.2.2.2.2
            · intro hbw
              rcases hdeg2_b w hbw ((hmem_S_iff w).mp (by rcases hw with rfl | rfl | rfl; exact hxS; exact hyS; exact hzS)) with rfl | rfl
              · rcases hw with h | h | h; exact hxa h.symm; exact hya h.symm; exact hza h.symm
              · rcases hw with h | h | h; exact hxv h.symm; exact hyv h.symm; exact hzv h.symm
            · rcases hw with rfl | rfl | rfl; exact hk3_v.2.2.2.1; exact hk3_v.2.2.2.2.1; exact hk3_v.2.2.2.2.2
          exact clean_even_g_six_of_2K3 G heven hconn
            ⟨hab.ne, hav, hbv_ne⟩ ⟨hxy, hxz, hyz⟩ hdisj heq6
            ⟨hab, hvb.symm, hav_adj.symm⟩ ⟨hk3_v.1, hk3_v.2.1, hk3_v.2.2.1.symm⟩ hno_cross
        · exfalso; apply hdeg1
          refine ⟨a, haS, ?_⟩
          have hfa : S.filter (fun w => G.Adj a w) = {b} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨huS, hau⟩
              have hu6 : u ∈ ({a, b, v, x, y, z} : Finset V) := heq6 ▸ huS
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu6
              rcases hu6 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hau.ne rfl).elim
              · rfl
              · exact (hav_adj hau).elim
              · exact (hk3_a.2.2.2.1 hau).elim
              · exact (hk3_a.2.2.2.2.1 hau).elim
              · exact (hk3_a.2.2.2.2.2 hau).elim
            · rintro rfl; exact ⟨hbS, hab⟩
          rw [hfa, Finset.card_singleton]
      · have heq6' : C1OrderedEvenMatching.evenVerts G = {v, b, a, x, y, z} := by
          rw [heq6]; ext u; simp [or_left_comm]
        exact clean_even_g_six_of_good_deg2_in_VE G heven
          hav.symm hxv.symm hyv.symm hzv.symm hba_ne hxb.symm hyb.symm hzb.symm
          hxa.symm hya.symm hza.symm hxy hxz hyz heq6' hvb
          (fun w hbw hw_ev => (hdeg2_b w hbw hw_ev).symm) (hdeg_pos a) hk3_a
    · exact clean_even_g_six_of_good_deg2_in_VE G heven
        hav hxa.symm hya.symm hza.symm hbv_ne hxb.symm hyb.symm hzb.symm
        hxv.symm hyv.symm hzv.symm hxy hxz hyz heq6 hab hdeg2_b (hdeg_pos v) hk3_v
  -- Branch 4: Every vertex in `S` has degree `0` or `≥ 3`!
  push Not at hempty hdeg1 hdeg2
  have hdeg_0_or_ge3 : ∀ u ∈ S, (S.filter (fun w => G.Adj u w)).card = 0 ∨
      3 ≤ (S.filter (fun w => G.Adj u w)).card := fun u hu => by
    have h1 := hdeg1 u hu; have h2 := hdeg2 u hu; omega
  have hdeg_le5 : ∀ u ∈ S, (S.filter (fun w => G.Adj u w)).card ≤ 5 := by
    intro u hu
    have hsub : S.filter (fun w => G.Adj u w) ⊆ S.erase u := fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢; exact ⟨hw.2.ne.symm, hw.1⟩
    have h1 := Finset.card_erase_add_one hu
    calc (S.filter (fun w => G.Adj u w)).card ≤ (S.erase u).card := Finset.card_le_card hsub
      _ = 5 := by omega
  by_cases huniv : ∃ a ∈ S, (S.filter (fun w => G.Adj a w)).card = 5
  · rcases huniv with ⟨a, haS, ha5⟩
    exact clean_even_g_six_univ_except_K6_K6e G heven hg6 hdeg_pos hnotK6 hnotK6e haS ha5
  · push Not at huniv
    have hdeg_le4 : ∀ u ∈ S, (S.filter (fun w => G.Adj u w)).card ≤ 4 := fun u hu => by
      have h1 := hdeg_le5 u hu; have h2 := huniv u hu; omega
    exact clean_even_g_six_nonuniv G heven hg6 hdeg_pos hempty hdeg_0_or_ge3 hdeg_le4

/-- **Master `g ≤ 6` Theorem (`erdos_583_of_g_le_six_except_K6_K6e` — ALL `Δ`, ALL `n`, 154 / 156 Topologies!):**
For EVERY connected graph `G` (EVEN OR ODD order `n`, **ALL `Δ`** — both `H1` and `H2`!) with
`(evenVerts G).card ≤ 6` whose induced even subgraph `G[V_E]` is NEITHER `K₆` NOR `K₆ - e`,
Erdős–Gallai's conjecture holds unconditionally! -/
theorem erdos_583_of_g_le_six_except_K6_K6e {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card ≤ 6)
    (hnotK6 : ¬IsK6Even G)
    (hnotK6e : ¬IsK6MinusEEven G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  by_cases hg5 : (C1OrderedEvenMatching.evenVerts G).card ≤ 5
  · exact erdos_583_of_g_le_five G hg5
  · have hg_eq : (C1OrderedEvenMatching.evenVerts G).card = 6 := by omega
    have heven : Even (Fintype.card V) := by
      have htot := card_odd_add_even G
      have hodd_ev := even_card_odd_verts G
      rcases hodd_ev with ⟨r, hr⟩
      change (Finset.univ.filter (fun v : V => Odd (G.degree v))).card +
        (C1OrderedEvenMatching.evenVerts G).card = Fintype.card V at htot
      exact ⟨r + 3, by omega⟩
    obtain ⟨L, hcl, hlen⟩ := clean_even_g_six_except_K6_K6e G heven hconn hg_eq hnotK6 hnotK6e
    obtain ⟨D, hP, hDec, hCard⟩ := hcl.1.toFinset_decomp
    exact ⟨D, hP, hDec, by rw [ceil_div_two_eq]; omega⟩

end Erdos583.C6UncondG6
