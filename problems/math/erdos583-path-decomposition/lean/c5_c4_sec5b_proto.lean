import C5R2H1BridgeBase4

/-! Prototype for Section 5B of `c5_r2_h1_bridge.lean`:
1. `c4_two_pieces_avoid_one`: When `endCount L t = 2`, pick a piece ending at `t` avoiding any edge `e`.
2. `c4_caseA_get_LR` & `c4_caseA_solve_ord` & `c4_caseA_solve`: Complete Case A2/A1/A0 solver.
3. `c4_step_type1`, `c4_step_core`, `hcC4StepHyp_proved`: Unconditional proof of `HCC4StepHyp`.
4. `erdos_583_R2_H1_of_C3_C5`: Master theorem closing 5 of the 8 contracts of `erdos_583_R2_H1_of_steps`. -/

namespace Erdos583.C5R2H1Bridge

open SimpleGraph
open scoped Classical
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C3HalfCleanMasterSkeleton

/- ### Helper 1: Extracting a piece ending at `t` avoiding a forbidden edge (when `endCount L t = 2`) -/

lemma c4_two_pieces_avoid_one {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hcl : IsCleanDecomp H L)
    {t : W} (hec : endCount L t = 2)
    (e_forb : Option (Sym2 W)) :
    ∃ (P : PathPiece H) (L_rest : List (PathPiece H)),
      L.Perm (P :: L_rest) ∧
      (P.fst = t ∨ P.snd = t) ∧
      (∀ e, e_forb = some e → e ∉ P.walk.toSubgraph.edgeSet) := by
  obtain ⟨P₁, L₁, hP1_end, hperm1⟩ := extract_piece_ending_at (L := L) (w := t) (by omega)
  have hec1 : endCount (P₁ :: L₁) t = 2 := by rw [← perm_endCount hperm1]; exact hec
  have h1_c : endCount L₁ t = 1 := by
    rw [endCount_cons] at hec1
    have hP1_hit : (if t = P₁.fst ∨ t = P₁.snd then 1 else 0) = 1 := by
      rw [if_pos (by rcases hP1_end with h | h; exact Or.inl h.symm; exact Or.inr h.symm)]
    omega
  obtain ⟨P₂, L₂, hP2_end, hperm2⟩ := extract_piece_ending_at (L := L₁) (w := t) (by omega)
  have hperm12 : L.Perm (P₁ :: P₂ :: L₂) := hperm1.trans (List.Perm.cons P₁ hperm2)
  have hdisj : PairwiseEdgeDisj (P₁ :: P₂ :: L₂) := perm_pairwiseEdgeDisj hperm12 hcl.1.1
  have hdisj12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet :=
    (List.pairwise_cons.mp hdisj).1 P₂ (List.mem_cons_self ..)
  cases e_forb with
  | none =>
    exact ⟨P₁, L₁, hperm1, hP1_end, fun _ h => by cases h⟩
  | some e =>
    by_cases h1 : e ∉ P₁.walk.toSubgraph.edgeSet
    · exact ⟨P₁, L₁, hperm1, hP1_end, fun e' he' => by cases he'; exact h1⟩
    · push Not at h1
      have h2 : e ∉ P₂.walk.toSubgraph.edgeSet := Set.disjoint_left.mp hdisj12 h1
      exact ⟨P₂, P₁ :: L₂, hperm12.trans (List.Perm.swap P₂ P₁ L₂), hP2_end,
        fun e' he' => by cases he'; exact h2⟩

/- ### Helper 2: Component-wise assembly on `R = G.induce Sᶜ` for Case A1 / Case A0 -/

/-- When `c_12` contains BOTH `e₁ = s(t₁, t₂)` and `e₂ = s(w₁, w₂)`, the complement
`R = G.induce Sᶜ` (where `S = {u, v} ∪ V(c_12)`) has NO virtual edges and its connected components
are isomorphic to the components `c' ≠ c_12` of `G' = bpC4Graph`. Hence, if every `c' ≠ c_12`
satisfies `HalfCleanExc` and is NOT `exc_full` for `B₀'`, `R` admits a clean decomposition `L_R`
with strict half-budget `2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card`! -/
lemma c4_caseA_get_LR {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (c_12 : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (he1 : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c_12)
    (he2 : ∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ = c_12)
    (hcomp_hc : ∀ c' : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent, c' ≠ c_12 →
      C3HalfCleanMasterSkeleton.HalfCleanExc ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
        {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c'}))
    (hother_not_full : ∀ c' : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent, c' ≠ c_12 →
      let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
      let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
      ¬ C3HalfCleanMasterSkeleton.IsExcFull
          (G'.induce {x | G'.connectedComponentMk x = c'})
          (Finset.univ.filter (fun x : {x | G'.connectedComponentMk x = c'} => x.1 ∈ B₀'))) :
    let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
    let S : Set V := {z : V | z = u ∨ z = v ∨ ∃ hz : z ≠ u ∧ z ≠ v, G'.connectedComponentMk ⟨z, hz⟩ = c_12}
    let R := G.induce Sᶜ
    let B₀_R : Finset ↥(Sᶜ) := Finset.univ.filter (fun x : ↥(Sᶜ) =>
      if x.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
      else if x.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
      else x.1 ∈ B₀)
    ∃ L_R : List (PathPiece R),
      IsCleanDecomp R L_R ∧
      2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let S : Set V := {z : V | z = u ∨ z = v ∨ ∃ hz : z ≠ u ∧ z ≠ v, G'.connectedComponentMk ⟨z, hz⟩ = c_12}
  let R := G.induce Sᶜ
  let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
    if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
    else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
    else z.1 ∈ B₀)
  let B₀_R : Finset ↥(Sᶜ) := Finset.univ.filter (fun x : ↥(Sᶜ) =>
    if x.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
    else if x.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
    else x.1 ∈ B₀)
  obtain ⟨_, _, _, _, _, _, ht1_ne, ht2_ne, _, hw1_ne, hw2_ne, _, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have h1c : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c_12 := he1 ht1_ne
  have h2c : G'.connectedComponentMk ⟨t₂, ht2_ne⟩ = c_12 :=
    (ConnectedComponent.sound (show G'.Adj ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ from Or.inr (Or.inl rfl)).reachable).symm.trans h1c
  have hw1c : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c_12 := he2 hw1_ne
  have hw2c : G'.connectedComponentMk ⟨w₂, hw2_ne⟩ = c_12 :=
    (ConnectedComponent.sound (show G'.Adj ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ from Or.inr (Or.inr rfl)).reachable).symm.trans hw1c
  have hSc_ne : ∀ x : ↥(Sᶜ), x.1 ≠ u ∧ x.1 ≠ v := fun x =>
    ⟨fun h => x.2 (Or.inl h), fun h => x.2 (Or.inr (Or.inl h))⟩
  have hSc_cne : ∀ x : ↥(Sᶜ), G'.connectedComponentMk ⟨x.1, hSc_ne x⟩ ≠ c_12 := fun x h =>
    x.2 (Or.inr (Or.inr ⟨hSc_ne x, h⟩))
  have hSc_not_ve : ∀ x : ↥(Sᶜ), x.1 ≠ t₁ ∧ x.1 ≠ t₂ ∧ x.1 ≠ w₁ ∧ x.1 ≠ w₂ := fun x =>
    ⟨fun h => hSc_cne x (by convert h1c using 2; exact Subtype.ext h),
     fun h => hSc_cne x (by convert h2c using 2; exact Subtype.ext h),
     fun h => hSc_cne x (by convert hw1c using 2; exact Subtype.ext h),
     fun h => hSc_cne x (by convert hw2c using 2; exact Subtype.ext h)⟩
  -- `R` is isomorphic to `G'.induce {z | G'.connectedComponentMk z ≠ c_12}`!
  let toG' : ↥(Sᶜ) → {z : V // z ≠ u ∧ z ≠ v} := fun x => ⟨x.1, hSc_ne x⟩
  have hR_adj_iff : ∀ a b : ↥(Sᶜ), R.Adj a b ↔ G'.Adj (toG' a) (toG' b) := fun a b => by
    change G.Adj a.1 b.1 ↔ (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(t₁, t₂) ∨ s(a.1, b.1) = s(w₁, w₂))
    constructor
    · exact Or.inl
    · rintro (h | h | h)
      · exact h
      · exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hSc_not_ve a).1 h1
        · exact (hSc_not_ve a).2.1 h1
      · exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hSc_not_ve a).2.2.1 h1
        · exact (hSc_not_ve a).2.2.2 h1
  -- Map each component `cR` of `R` to a component `c' ≠ c_12` of `G'` with graph isomorphism!
  have hR_reach_iff : ∀ a b : ↥(Sᶜ), R.Reachable a b ↔ G'.Reachable (toG' a) (toG' b) := fun a b => by
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Reachable.refl _
      | @cons p q r hpq _ ih => exact ((hR_adj_iff p q).mp hpq).reachable.trans ih
    · rintro ⟨w⟩
      -- Every vertex on a `G'`-walk starting outside `c_12` stays outside `c_12`!
      have hwalk : ∀ {p q : {z : V // z ≠ u ∧ z ≠ v}} (wp : G'.Walk p q)
          (hp : G'.connectedComponentMk p ≠ c_12),
          ∀ (hpS : p.1 ∈ Sᶜ) (hqS : q.1 ∈ Sᶜ), R.Reachable ⟨p.1, hpS⟩ ⟨q.1, hqS⟩ := by
        intro p q wp
        induction wp with
        | nil => intro _ hpS hqS; exact Reachable.refl _
        | @cons p r q hpr wp' ih =>
          intro hp hpS hqS
          have hr_ne : G'.connectedComponentMk r ≠ c_12 := fun h =>
            hp ((ConnectedComponent.sound hpr.reachable).trans h)
          have hrS : r.1 ∈ Sᶜ := by
            rintro (h | h | ⟨_, hc⟩)
            · exact r.2.1 h
            · exact r.2.2 h
            · exact hr_ne hc
          have hstep : R.Adj ⟨p.1, hpS⟩ ⟨r.1, hrS⟩ := (hR_adj_iff ⟨p.1, hpS⟩ ⟨r.1, hrS⟩).mpr hpr
          exact hstep.reachable.trans (ih hr_ne hrS hqS)
      exact hwalk w (hSc_cne a) a.2 b.2
  have hB0_R_ev : ∀ x ∈ B₀_R, Even (R.degree x) := by
    intro x hx
    have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ (toG' x)
    -- `R.degree x = G'.degree (toG' x)` because all `G'`-neighbors of `toG' x` are outside `c_12`!
    have hdeg_eq : R.degree x = G'.degree (toG' x) := by
      simp only [SimpleGraph.degree]
      refine Finset.card_bij (fun y _ => toG' y) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighborFinset] at hy ⊢
        exact (hR_adj_iff x y).mp hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext (congrArg (fun p : {z : V // z ≠ u ∧ z ≠ v} => p.1) h)
      · intro z hz
        rw [mem_neighborFinset] at hz
        have hz_c : G'.connectedComponentMk z ≠ c_12 := fun h =>
          hSc_cne x ((ConnectedComponent.sound hz.reachable).trans h)
        have hzS : z.1 ∈ Sᶜ := by
          rintro (h | h | ⟨_, hc⟩); exact z.2.1 h; exact z.2.2 h; exact hz_c hc
        exact ⟨⟨z.1, hzS⟩, (mem_neighborFinset R x ⟨z.1, hzS⟩).mpr ((hR_adj_iff x ⟨z.1, hzS⟩).mpr hz),
          Subtype.ext rfl⟩
    rw [hdeg_eq]
    simp only [B₀_R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    change ((G'.degree (toG' x) + if x.1 = t₃ then 1 else 0) + if x.1 = w₃ then 1 else 0) = G.degree x.1 at hdeg_G'
    by_cases hxt3 : x.1 = t₃
    · rw [if_pos hxt3] at hx hdeg_G'; rw [if_neg (hxt3 ▸ htw), add_zero] at hdeg_G'
      rw [hxt3] at hdeg_G'
      obtain ⟨k, hk⟩ := hx.1; exact ⟨k, by omega⟩
    · rw [if_neg hxt3] at hx hdeg_G'; rw [add_zero] at hdeg_G'
      by_cases hxw3 : x.1 = w₃
      · rw [if_pos hxw3] at hx hdeg_G'
        rw [hxw3] at hdeg_G'
        obtain ⟨k, hk⟩ := hx.1; exact ⟨k, by omega⟩
      · rw [if_neg hxw3] at hx hdeg_G'; rw [add_zero] at hdeg_G'
        rw [hdeg_G']; exact hB₀ x.1 hx
  -- For each component `cR` of `R`, get `L_of cR` with strict half-budget (0 exc_full)!
  have hL_of_ex : ∀ cR : R.ConnectedComponent,
      let SR : Set ↥(Sᶜ) := {x : ↥(Sᶜ) | R.connectedComponentMk x = cR}
      let HR := R.induce SR
      let B0R_c : Finset SR := Finset.univ.filter (fun x : SR => x.1 ∈ B₀_R)
      ∃ Lc : List (PathPiece HR),
        IsCleanDecomp HR Lc ∧
        2 * (B0R_c ∩ evenSupport HR Lc).card ≤ B0R_c.card := by
    intro cR
    obtain ⟨x0, hx0⟩ := cR.exists_rep
    let c' : G'.ConnectedComponent := G'.connectedComponentMk (toG' x0)
    have hc'_ne : c' ≠ c_12 := hSc_cne x0
    let SR : Set ↥(Sᶜ) := {x | R.connectedComponentMk x = cR}
    let Sc' : Set {z : V // z ≠ u ∧ z ≠ v} := {z | G'.connectedComponentMk z = c'}
    let iso : R.induce SR ≃g G'.induce Sc' :=
      { toEquiv :=
          { toFun := fun x => ⟨toG' x.1, by
              have hrx : R.Reachable x.1 x0 := ConnectedComponent.exact (x.2.trans hx0.symm)
              exact ConnectedComponent.sound ((hR_reach_iff x.1 x0).mp hrx)⟩
            invFun := fun z =>
              have hz_c : G'.connectedComponentMk z.1 ≠ c_12 := by rw [z.2]; exact hc'_ne
              have hzS : z.1.1 ∈ Sᶜ := by
                rintro (h | h | ⟨_, hc⟩); exact z.1.2.1 h; exact z.1.2.2 h; exact hz_c hc
              ⟨⟨z.1.1, hzS⟩, by
                have hrz : G'.Reachable (toG' ⟨z.1.1, hzS⟩) (toG' x0) := ConnectedComponent.exact z.2
                exact (ConnectedComponent.sound ((hR_reach_iff _ x0).mpr hrz)).trans hx0⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
        map_rel_iff' := fun {a b} => (hR_adj_iff a.1 b.1).symm }
    have hhc_HR : C3HalfCleanMasterSkeleton.HalfCleanExc (R.induce SR) :=
      C3HalfCleanMasterSkeleton.halfCleanExc_of_iso iso.symm (hcomp_hc c' hc'_ne)
    let B0R_c : Finset SR := Finset.univ.filter (fun x : SR => x.1 ∈ B₀_R)
    have hB0R_c_ev : ∀ x ∈ B0R_c, Even ((R.induce SR).degree x) := by
      intro x hx
      simp only [B0R_c, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [degree_induce_component cR x]
      exact hB0_R_ev x.1 hx
    obtain ⟨Lc, hcl_c, hbud_c⟩ := hhc_HR B0R_c hB0R_c_ev
    -- Show `¬ IsExcFull (R.induce SR) B0R_c` from `hother_not_full c' hc'_ne`!
    have hnot_full : ¬ C3HalfCleanMasterSkeleton.IsExcFull (R.induce SR) B0R_c := by
      intro hfull
      apply hother_not_full c' hc'_ne
      refine ⟨(isBPException_iff_of_iso iso).mp hfull.1, ?_⟩
      ext y
      simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdeg_y : (G'.induce Sc').degree y = (R.induce SR).degree (iso.symm y) := by
        rw [← SimpleGraph.Iso.degree_eq iso.symm]
      have hmem_iff : iso.symm y ∈ B0R_c ↔ iso.symm y ∈ C3HalfCleanMasterSkeleton.evenVerts (R.induce SR) := by
        rw [hfull.2]
      simp only [B0R_c, B₀_R, C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_iff
      rw [hdeg_y]
      exact hmem_iff
    rw [if_neg hnot_full, add_zero] at hbud_c
    exact ⟨Lc, hcl_c, hbud_c⟩
  choose L_of hL_clean hL_bud using hL_of_ex
  -- Assemble across all components of `R`!
  obtain ⟨L_R, hcl_R, hend_R, _, _⟩ :=
    c4_assemble_from_lists R B₀_R hB0_R_ev L_of hL_clean (fun cR => (hL_bud cR).trans (Nat.le_add_right _ _))
  -- Sum the strict per-component budgets (with NO `+1`!) directly!
  have hbud_R : 2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card := by
    let SR (cR : R.ConnectedComponent) : Set ↥(Sᶜ) := {x | R.connectedComponentMk x = cR}
    let HR (cR : R.ConnectedComponent) := R.induce (SR cR)
    let B0R_c (cR : R.ConnectedComponent) : Finset (SR cR) := Finset.univ.filter (fun x : SR cR => x.1 ∈ B₀_R)
    have hB0_sum : B₀_R.card = ∑ cR : R.ConnectedComponent, (B0R_c cR).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨R.connectedComponentMk x, ⟨x, rfl⟩⟩) ?_ ?_ ?_
      · intro x hx; simp [B0R_c, hx]
      · intro x₁ _ x₂ _ h; exact congrArg (fun p : Σ cR : R.ConnectedComponent, SR cR => p.2.1) h
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B0R_c, Finset.mem_filter] at hp
        rcases p with ⟨cR, ⟨x, hxc⟩⟩; dsimp only at hp hxc; subst hxc
        exact ⟨x, hp, rfl⟩
    have hhit_sum : (B₀_R ∩ evenSupport R L_R).card =
        ∑ cR : R.ConnectedComponent, (B0R_c cR ∩ evenSupport (HR cR) (L_of cR)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨R.connectedComponentMk x, ⟨x, rfl⟩⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_inter, mem_evenSupport] at hx
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_inter, B0R_c,
          Finset.mem_filter, mem_evenSupport]
        refine ⟨hx.1, ?_, ?_⟩
        · rw [degree_induce_component (R.connectedComponentMk x) ⟨x, rfl⟩]; exact hx.2.1
        · rw [← hend_R (R.connectedComponentMk x) ⟨x, rfl⟩]; exact hx.2.2
      · intro x₁ _ x₂ _ h; exact congrArg (fun p : Σ cR : R.ConnectedComponent, SR cR => p.2.1) h
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_inter, B0R_c,
          Finset.mem_filter, mem_evenSupport] at hp
        rcases p with ⟨cR, ⟨x, hxc⟩⟩; dsimp only at hp hxc; subst hxc
        refine ⟨x, ?_, rfl⟩
        simp only [Finset.mem_inter, mem_evenSupport]
        refine ⟨hp.1, ?_, ?_⟩
        · rw [← degree_induce_component (R.connectedComponentMk x) ⟨x, rfl⟩]; exact hp.2.1
        · rw [hend_R (R.connectedComponentMk x) ⟨x, rfl⟩]; exact hp.2.2
    rw [hB0_sum, hhit_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun cR _ => hL_bud cR)
  exact ⟨L_R, hcl_R, hbud_R⟩

/- ### Helper 3: Case A2 / A1 / A0 Solver (`c4_caseA_solve_ord` & `c4_caseA_solve`) -/

/-- **Ordered Case A Solver (`c4_caseA_solve_ord`):**
Handles `E_full = {c_12}` (not slack, `e₁, e₂ ∈ c_12`, `K₅` or `K₅ - e`, ordered so
`t₃ ∈ c_12 ∨ w₃ ∉ c_12`). Covers A2 (direct iso), A1 (`glue_one_cut_edge` at `v - w₃`),
and A0 (`glue_two_cut_edges` at `u - t₃` and `v - w₃`)! -/
lemma c4_caseA_solve_ord {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hR2_u : ¬ (u ∉ B₀ ∧ Even (G.degree t₃)))
    (hR2_v : ¬ (v ∉ B₀ ∧ Even (G.degree w₃)))
    (hno_slack_u : ¬ (u ∈ B₀ ∧ Even (G.degree t₃) ∧ t₃ ∉ B₀))
    (hno_slack_v : ¬ (v ∈ B₀ ∧ Even (G.degree w₃) ∧ w₃ ∉ B₀))
    (c_12 : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (he1 : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c_12)
    (he2 : ∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ = c_12)
    (hord : (∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ = c_12) ∨
            (∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ ≠ c_12))
    (hK5_or : C5HalfCleanCore.IsK5 ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
                {x | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c_12}) ∨
              C5HalfCleanCore.IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
                {x | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c_12}))
    (hc12_full :
      let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
      let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
      ∀ x : {x | G'.connectedComponentMk x = c_12},
        Even ((G'.induce {x | G'.connectedComponentMk x = c_12}).degree x) → x.1 ∈ B₀')
    (hcomp_hc : ∀ c' : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent, c' ≠ c_12 →
      C3HalfCleanMasterSkeleton.HalfCleanExc ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
        {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c'}))
    (hother_not_full : ∀ c' : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent, c' ≠ c_12 →
      let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
      let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
      ¬ C3HalfCleanMasterSkeleton.IsExcFull
          (G'.induce {x | G'.connectedComponentMk x = c'})
          (Finset.univ.filter (fun x : {x | G'.connectedComponentMk x = c'} => x.1 ∈ B₀'))) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let Sc : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c_12}
  let Hc := G'.induce Sc
  let S : Set V := {z : V | z = u ∨ z = v ∨ ∃ hz : z ≠ u ∧ z ≠ v, G'.connectedComponentMk ⟨z, hz⟩ = c_12}
  let H := G.induce S
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne,
    ht1t3, ht2t3, hw1w3, hw2w3⟩ := c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have h1c : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c_12 := he1 ht1_ne
  have h2c : G'.connectedComponentMk ⟨t₂, ht2_ne⟩ = c_12 :=
    (ConnectedComponent.sound (show G'.Adj ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ from Or.inr (Or.inl rfl)).reachable).symm.trans h1c
  have hw1c : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c_12 := he2 hw1_ne
  have hw2c : G'.connectedComponentMk ⟨w₂, hw2_ne⟩ = c_12 :=
    (ConnectedComponent.sound (show G'.Adj ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ from Or.inr (Or.inr rfl)).reachable).symm.trans hw1c
  have huS : u ∈ S := Or.inl rfl
  have hvS : v ∈ S := Or.inr (Or.inl rfl)
  have ht1S : t₁ ∈ S := Or.inr (Or.inr ⟨ht1_ne, h1c⟩)
  have ht2S : t₂ ∈ S := Or.inr (Or.inr ⟨ht2_ne, h2c⟩)
  have hw1S : w₁ ∈ S := Or.inr (Or.inr ⟨hw1_ne, hw1c⟩)
  have hw2S : w₂ ∈ S := Or.inr (Or.inr ⟨hw2_ne, hw2c⟩)
  let t3_opt : Option V := if G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c_12 then some t₃ else none
  let w3_opt : Option V := if G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c_12 then some w₃ else none
  have hcardSc : Fintype.card Sc = 5 := by
    rcases hK5_or with h | h; exact h.1; exact h.1
  have hcardS : Fintype.card {z : V // z ∈ S} = 7 := by
    let eS : {z : V // z ∈ S} ≃ Option (Option Sc) :=
      { toFun := fun z =>
          if hzu : z.1 = u then none
          else if hzv : z.1 = v then some none
          else some (some ⟨⟨z.1, hzu, hzv⟩, by
            rcases z.2 with h1 | h1 | ⟨_, hc⟩
            · exact absurd h1 hzu
            · exact absurd h1 hzv
            · exact hc⟩)
        invFun := fun o =>
          match o with
          | none => ⟨u, huS⟩
          | some none => ⟨v, hvS⟩
          | some (some x) => ⟨x.1.1, Or.inr (Or.inr ⟨x.1.2, x.2⟩)⟩
        left_inv := fun z => by
          by_cases hzu : z.1 = u
          · dsimp only; rw [dif_pos hzu]; exact Subtype.ext hzu.symm
          · by_cases hzv : z.1 = v
            · dsimp only; rw [dif_neg hzu, dif_pos hzv]; exact Subtype.ext hzv.symm
            · dsimp only; rw [dif_neg hzu, dif_neg hzv]
        right_inv := fun o => by
          rcases o with _ | (_ | x)
          · simp
          · simp [huv.ne.symm]
          · simp [x.1.2.1, x.1.2.2] }
    rw [Fintype.card_congr eS, Fintype.card_option, Fintype.card_option, hcardSc]
  have hC_exc :
      let VC := {z : V // z ∈ S ∧ z ≠ u ∧ z ≠ v}
      let C : SimpleGraph VC := {
        Adj := fun x y => G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(t₁, t₂) ∨ s(x.1, y.1) = s(w₁, w₂)
        symm := ⟨fun _ _ h => by rcases h with h | h | h; exact Or.inl h.symm; exact Or.inr (Or.inl (Sym2.eq_swap.trans h)); exact Or.inr (Or.inr (Sym2.eq_swap.trans h))⟩
        loopless := ⟨fun x h => by
          rcases h with h | h | h
          · exact G.loopless.irrefl _ h
          · exact ht₁₂ (by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1.symm.trans h2; exact h2.symm.trans h1)
          · exact hw₁₂ (by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1.symm.trans h2; exact h2.symm.trans h1)⟩
      }
      C5HalfCleanCore.IsK5 C ∨ C5HalfCleanCore.IsK5MinusE C := by
    intro VC C
    let isoC : Hc ≃g C :=
      { toEquiv :=
          { toFun := fun x => ⟨x.1.1, Or.inr (Or.inr ⟨x.1.2, x.2⟩), x.1.2.1, x.1.2.2⟩
            invFun := fun y => ⟨⟨y.1, y.2.2.1, y.2.2.2⟩, by
              rcases y.2.1 with h | h | ⟨_, hc⟩
              · exact absurd h y.2.2.1
              · exact absurd h y.2.2.2
              · exact hc⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        map_rel_iff' := fun {a b} => Iff.rfl }
    rcases hK5_or with hK5 | ⟨hc5, a, b, hab, hadj⟩
    · left
      exact ⟨by rw [← Fintype.card_congr isoC.toEquiv]; exact hK5.1,
        fun x y hxy => isoC.symm.map_rel_iff.mp (hK5.2 _ _ (fun h => hxy (isoC.symm.injective h)))⟩
    · right
      refine ⟨by rw [← Fintype.card_congr isoC.toEquiv]; exact hc5,
        isoC a, isoC b, fun h => hab (isoC.injective h), fun x y hxy => ?_⟩
      rw [← isoC.symm.map_rel_iff, hadj _ _ (fun h => hxy (isoC.symm.injective h))]
      constructor <;> (intro h heq; apply h; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨by simpa using congrArg isoC.symm h1, by simpa using congrArg isoC.symm h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨by simpa using congrArg isoC.symm h1, by simpa using congrArg isoC.symm h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨by simpa using congrArg isoC h1, by simpa using congrArg isoC h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨by simpa using congrArg isoC h1, by simpa using congrArg isoC h2⟩)
  have hG_u : ∀ z ∈ S, G.Adj u z ↔ (z = v ∨ z = t₁ ∨ z = t₂ ∨ t3_opt = some z) := by
    intro z hz
    rw [← G.mem_neighborFinset u z, hNu]
    simp only [Finset.mem_insert, Finset.mem_singleton, t3_opt]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · right; right; right
        have ht3c : G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c_12 := by
          rw [h] at hz
          rcases hz with h1 | h1 | ⟨_, hc⟩
          · exact absurd h1 ht3_ne.1
          · exact absurd h1 ht3_ne.2
          · exact hc
        rw [if_pos ht3c, h]
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · split_ifs at h with ht3c
        exact Or.inr (Or.inr (Or.inr (Option.some.inj h).symm))
  have hG_v : ∀ z ∈ S, G.Adj v z ↔ (z = u ∨ z = w₁ ∨ z = w₂ ∨ w3_opt = some z) := by
    intro z hz
    rw [← G.mem_neighborFinset v z, hNv]
    simp only [Finset.mem_insert, Finset.mem_singleton, w3_opt]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · right; right; right
        have hw3c : G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c_12 := by
          rw [h] at hz
          rcases hz with h1 | h1 | ⟨_, hc⟩
          · exact absurd h1 hw3_ne.1
          · exact absurd h1 hw3_ne.2
          · exact hc
        rw [if_pos hw3c, h]
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · split_ifs at h with hw3c
        exact Or.inr (Or.inr (Or.inr (Option.some.inj h).symm))
  obtain ⟨L_H, hcl_H, hbud_H, hdiff_uv⟩ :=
    c4_caseA_clean_on_sub huS hvS huv.ne ht1S ht2S hw1S hw2S ht1_ne ht2_ne hw1_ne hw2_ne ht₁₂ hw₁₂ he12
      (t3_opt := t3_opt) (w3_opt := w3_opt)
      (fun x hx => by
        dsimp [t3_opt] at hx; split_ifs at hx with h
        cases hx; exact ⟨Or.inr (Or.inr ⟨ht3_ne, h⟩), ht3_ne.1, ht3_ne.2, ht1t3, ht2t3⟩)
      (fun y hy => by
        dsimp [w3_opt] at hy; split_ifs at hy with h
        cases hy
        refine ⟨Or.inr (Or.inr ⟨hw3_ne, h⟩), hw3_ne.1, hw3_ne.2, hw1w3, hw2w3, ?_⟩
        dsimp [t3_opt]; split_ifs
        · intro heq; exact htw (Option.some.inj heq)
        · intro heq; cases heq)
      (fun ht3n => by
        dsimp [t3_opt] at ht3n
        by_cases h : G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c_12
        · rw [if_pos h] at ht3n; cases ht3n
        · rcases hord with h1 | h2
          · exact absurd (h1 ht3_ne) h
          · dsimp [w3_opt]; rw [if_neg (h2 hw3_ne)])
      hcardS hC_exc hnt hnw hG_u hG_v
  -- Exact degrees in `H`!
  have hdeg_H_nonuv : ∀ x : S, x.1 ≠ u → x.1 ≠ v → H.degree x = G.degree x.1 := by
    intro x hxu hxv
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro z hz
      rw [mem_neighborFinset] at hz
      have hzS : z ∈ S := by
        by_cases hzu : z = u
        · exact hzu ▸ huS
        · by_cases hzv : z = v
          · exact hzv ▸ hvS
          · rcases x.2 with h | h | ⟨_, hxc⟩
            · exact absurd h hxu
            · exact absurd h hxv
            · exact Or.inr (Or.inr ⟨⟨hzu, hzv⟩,
                (ConnectedComponent.sound (show G'.Adj ⟨x.1, hxu, hxv⟩ ⟨z, hzu, hzv⟩ from Or.inl hz).reachable).symm.trans hxc⟩)
      exact ⟨⟨z, hzS⟩, (mem_neighborFinset H x ⟨z, hzS⟩).mpr hz, rfl⟩
  have hdeg_H_u : H.degree ⟨u, huS⟩ = if G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c_12 then 4 else 3 := by
    have hNu_H : H.neighborFinset ⟨u, huS⟩ =
        if ht3c : G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c_12 then
          {⟨v, hvS⟩, ⟨t₁, ht1S⟩, ⟨t₂, ht2S⟩, ⟨t₃, Or.inr (Or.inr ⟨ht3_ne, ht3c⟩)⟩}
        else {⟨v, hvS⟩, ⟨t₁, ht1S⟩, ⟨t₂, ht2S⟩} := by
      split_ifs with ht3c
      · ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
        change G.Adj u y.1 ↔ _; rw [hG_u y.1 y.2]; dsimp [t3_opt]; rw [if_pos ht3c]
        simp [eq_comm]
      · ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
        change G.Adj u y.1 ↔ _; rw [hG_u y.1 y.2]; dsimp [t3_opt]; rw [if_neg ht3c]
        simp
    rw [← H.card_neighborFinset_eq_degree, hNu_H]
    split_ifs with ht3c
    · rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, ht1_ne.2.symm, ht2_ne.2.symm, ht3_ne.2.symm]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, ht₁₂, ht1t3.symm]),
          Finset.card_pair (by simp [Subtype.ext_iff, ht2t3.symm])]
    · rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, ht1_ne.2.symm, ht2_ne.2.symm]),
          Finset.card_pair (by simp [Subtype.ext_iff, ht₁₂])]
  have hdeg_H_v : H.degree ⟨v, hvS⟩ = if G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c_12 then 4 else 3 := by
    have hNv_H : H.neighborFinset ⟨v, hvS⟩ =
        if hw3c : G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c_12 then
          {⟨u, huS⟩, ⟨w₁, hw1S⟩, ⟨w₂, hw2S⟩, ⟨w₃, Or.inr (Or.inr ⟨hw3_ne, hw3c⟩)⟩}
        else {⟨u, huS⟩, ⟨w₁, hw1S⟩, ⟨w₂, hw2S⟩} := by
      split_ifs with hw3c
      · ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
        change G.Adj v y.1 ↔ _; rw [hG_v y.1 y.2]; dsimp [w3_opt]; rw [if_pos hw3c]
        simp [eq_comm]
      · ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
        change G.Adj v y.1 ↔ _; rw [hG_v y.1 y.2]; dsimp [w3_opt]; rw [if_neg hw3c]
        simp
    rw [← H.card_neighborFinset_eq_degree, hNv_H]
    split_ifs with hw3c
    · rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hw1_ne.1.symm, hw2_ne.1.symm, hw3_ne.1.symm]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hw₁₂, hw1w3.symm]),
          Finset.card_pair (by simp [Subtype.ext_iff, hw2w3.symm])]
    · rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hw1_ne.1.symm, hw2_ne.1.symm]),
          Finset.card_pair (by simp [Subtype.ext_iff, hw₁₂])]
  -- Crossing edges leaving `S` can ONLY be `u - t₃` (if `t₃ ∉ c_12`) or `v - w₃` (if `w₃ ∉ c_12`)!
  have hcross_S : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S →
      (a = u ∧ b = t₃ ∧ G'.connectedComponentMk ⟨t₃, ht3_ne⟩ ≠ c_12) ∨
      (a = v ∧ b = w₃ ∧ G'.connectedComponentMk ⟨w₃, hw3_ne⟩ ≠ c_12) := by
    intro a b hab haS hbS
    by_cases hau : a = u
    · left
      have hb : b ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u b).mpr (hau ▸ hab)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact absurd hvS hbS
      · exact absurd ht1S hbS
      · exact absurd ht2S hbS
      · exact ⟨hau, rfl, fun hc => hbS (Or.inr (Or.inr ⟨ht3_ne, hc⟩))⟩
    by_cases hav : a = v
    · right
      have hb : b ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v b).mpr (hav ▸ hab)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact absurd huS hbS
      · exact absurd hw1S hbS
      · exact absurd hw2S hbS
      · exact ⟨hav, rfl, fun hc => hbS (Or.inr (Or.inr ⟨hw3_ne, hc⟩))⟩
    · exfalso
      have hbu : b ≠ u := fun h => hbS (h ▸ huS)
      have hbv : b ≠ v := fun h => hbS (h ▸ hvS)
      rcases haS with h | h | ⟨_, hac⟩
      · exact hau h
      · exact hav h
      · exact hbS (Or.inr (Or.inr ⟨⟨hbu, hbv⟩,
          (ConnectedComponent.sound (show G'.Adj ⟨a, hau, hav⟩ ⟨b, hbu, hbv⟩ from Or.inl hab).reachable).symm.trans hac⟩))
  -- KEY PROPERTY: EVERY even vertex of `H` is in `B₀`!
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  have hevH_B0 : ∀ x : S, Even (H.degree x) → x.1 ∈ B₀ := by
    intro x hx
    by_cases hxu : x.1 = u
    · have hxeq : x = ⟨u, huS⟩ := Subtype.ext hxu
      rw [hxeq, hdeg_H_u] at hx
      split_ifs at hx with ht3c
      · by_cases ht3_ev : Even (G.degree t₃)
        · rw [hxu]; by_contra huB; exact hR2_u ⟨huB, ht3_ev⟩
        · have ht3_odd : Odd (G.degree t₃) := Nat.not_even_iff_odd.mp ht3_ev
          have hd := hdeg_G' ⟨t₃, ht3_ne⟩
          change ((G'.degree ⟨t₃, ht3_ne⟩ + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at hd
          rw [if_pos rfl, if_neg htw, add_zero, ← degree_induce_component c_12 ⟨⟨t₃, ht3_ne⟩, ht3c⟩] at hd
          have hEvH : Even (Hc.degree ⟨⟨t₃, ht3_ne⟩, ht3c⟩) := by
            obtain ⟨k, hk⟩ := ht3_odd
            have hEq : (G'.induce {z | G'.connectedComponentMk z = c_12}).degree ⟨⟨t₃, ht3_ne⟩, ht3c⟩ =
                Hc.degree ⟨⟨t₃, ht3_ne⟩, ht3c⟩ := degree_eq_fintype Hc ⟨⟨t₃, ht3_ne⟩, ht3c⟩ _ _
            rw [hEq] at hd
            exact ⟨k, by omega⟩
          have hmem := hc12_full ⟨⟨t₃, ht3_ne⟩, ht3c⟩ hEvH
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [hxu]; exact hmem.2
      · rcases hx with ⟨k, hk⟩; omega
    by_cases hxv : x.1 = v
    · have hxeq : x = ⟨v, hvS⟩ := Subtype.ext hxv
      rw [hxeq, hdeg_H_v] at hx
      split_ifs at hx with hw3c
      · by_cases hw3_ev : Even (G.degree w₃)
        · rw [hxv]; by_contra hvB; exact hR2_v ⟨hvB, hw3_ev⟩
        · have hw3_odd : Odd (G.degree w₃) := Nat.not_even_iff_odd.mp hw3_ev
          have hd := hdeg_G' ⟨w₃, hw3_ne⟩
          change ((G'.degree ⟨w₃, hw3_ne⟩ + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at hd
          rw [if_neg htw.symm, if_pos rfl, add_zero, ← degree_induce_component c_12 ⟨⟨w₃, hw3_ne⟩, hw3c⟩] at hd
          have hEvH : Even (Hc.degree ⟨⟨w₃, hw3_ne⟩, hw3c⟩) := by
            obtain ⟨k, hk⟩ := hw3_odd
            have hEq : (G'.induce {z | G'.connectedComponentMk z = c_12}).degree ⟨⟨w₃, hw3_ne⟩, hw3c⟩ =
                Hc.degree ⟨⟨w₃, hw3_ne⟩, hw3c⟩ := degree_eq_fintype Hc ⟨⟨w₃, hw3_ne⟩, hw3c⟩ _ _
            rw [hEq] at hd
            exact ⟨k, by omega⟩
          have hmem := hc12_full ⟨⟨w₃, hw3_ne⟩, hw3c⟩ hEvH
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg htw.symm] at hmem
          rw [hxv]; exact hmem.2
      · rcases hx with ⟨k, hk⟩; omega
    · rw [hdeg_H_nonuv x hxu hxv] at hx
      by_cases hxt3 : x.1 = t₃
      · rw [hxt3] at hx ⊢
        have huB : u ∈ B₀ := by by_contra h; exact hR2_u ⟨h, hx⟩
        by_contra h; exact hno_slack_u ⟨huB, hx, h⟩
      by_cases hxw3 : x.1 = w₃
      · rw [hxw3] at hx ⊢
        have hvB : v ∈ B₀ := by by_contra h; exact hR2_v ⟨h, hx⟩
        by_contra h; exact hno_slack_v ⟨hvB, hx, h⟩
      · have hxc : G'.connectedComponentMk ⟨x.1, hxu, hxv⟩ = c_12 := by
          rcases x.2 with h | h | ⟨_, hc⟩
          · exact absurd h hxu
          · exact absurd h hxv
          · exact hc
        have hd := hdeg_G' ⟨x.1, hxu, hxv⟩
        change ((G'.degree ⟨x.1, hxu, hxv⟩ + if x.1 = t₃ then 1 else 0) + if x.1 = w₃ then 1 else 0) = G.degree x.1 at hd
        rw [if_neg hxt3, if_neg hxw3, add_zero, add_zero, ← degree_induce_component c_12 ⟨⟨x.1, hxu, hxv⟩, hxc⟩] at hd
        have hEvH : Even (Hc.degree ⟨⟨x.1, hxu, hxv⟩, hxc⟩) :=
          even_degree_of_eq Hc ⟨⟨x.1, hxu, hxv⟩, hxc⟩ hd hx
        have hmem := hc12_full ⟨⟨x.1, hxu, hxv⟩, hxc⟩ hEvH
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg hxt3, if_neg hxw3] at hmem
        exact hmem
  -- Split into Case A2, Case A1, Case A0!
  by_cases ht3c : G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c_12
  · by_cases hw3c : G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c_12
    · -- **CASE A2 (`t₃, w₃ ∈ c_12`):** `S = Set.univ` by `hconn`, transport `L_H` directly!
      have hallS : ∀ z : V, z ∈ S := fun z => by
        obtain ⟨w⟩ := hconn u z
        have hstay : ∀ {p q : V} (wp : G.Walk p q), p ∈ S → q ∈ S := by
          intro p q wp; induction wp with
          | nil => exact id
          | @cons p y q hpy _ ih =>
            intro hpS; apply ih; by_contra hyS
            rcases hcross_S p y hpy hpS hyS with ⟨_, _, h⟩ | ⟨_, _, h⟩
            · exact h ht3c
            · exact h hw3c
        exact hstay w huS
      let iso : H ≃g G :=
        { toEquiv :=
            { toFun := Subtype.val
              invFun := fun z => ⟨z, hallS z⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => rfl }
          map_rel_iff' := Iff.rfl }
      let g : PathPiece H → PathPiece G := PathPiece.map iso.toHom iso.injective
      let L : List (PathPiece G) := L_H.map g
      have hmap_edge : ∀ P : PathPiece H,
          (g P).walk.toSubgraph.edgeSet = Sym2.map iso '' P.walk.toSubgraph.edgeSet := by
        intro P; ext x
        simp only [g, PathPiece.map, SimpleGraph.Walk.mem_edges_toSubgraph,
          SimpleGraph.Walk.edges_map, List.mem_map, Set.mem_image]; rfl
      have hec_eq : ∀ z : V, endCount L z = endCount L_H (iso.symm z) := by
        have hgen : ∀ (M : List (PathPiece H)) (z : V), endCount (M.map g) z = endCount M (iso.symm z) := by
          intro M z; induction M with
          | nil => rfl
          | cons P rest ih =>
            simp only [List.map_cons, endCount_cons]
            have h1 : (z = (g P).fst ∨ z = (g P).snd) ↔
                (iso.symm z = P.fst ∨ iso.symm z = P.snd) := by
              simp only [g, PathPiece.map, Subtype.ext_iff, iso]; exact Iff.rfl
            simp [h1, ih]
        exact hgen L_H
      have hcl_L : IsCleanDecomp G L := by
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_map]
          exact hcl_H.1.1.imp_of_mem (fun {A B} _ _ hAB => by
            rw [hmap_edge A, hmap_edge B]
            exact Set.disjoint_image_of_injective (Sym2.map.injective iso.injective) hAB)
        · ext e; induction e using Sym2.ind with | _ a b =>
          simp only [edgeUnion, L, Set.mem_iUnion, List.mem_map]
          constructor
          · rintro ⟨_, ⟨P, _, rfl⟩, hx⟩; exact (g P).walk.toSubgraph.edgeSet_subset hx
          · intro hx
            have h1' : s(iso.symm a, iso.symm b) ∈ edgeUnion L_H := by rw [hcl_H.1.2]; exact hx
            rcases Set.mem_iUnion₂.mp h1' with ⟨P, hPL, hPx⟩
            refine ⟨g P, ⟨P, hPL, rfl⟩, ?_⟩
            rw [hmap_edge P]; exact ⟨s(iso.symm a, iso.symm b), hPx, by simp [Sym2.map_mk, iso]⟩
        · intro z hz
          rw [hec_eq z]
          exact hcl_H.2.1 (iso.symm z) (by rw [SimpleGraph.Iso.degree_eq iso.symm]; exact hz)
        · intro z hz
          rw [hec_eq z]
          exact hcl_H.2.2 (iso.symm z) (by rw [SimpleGraph.Iso.degree_eq iso.symm]; exact hz)
      have hB0_eq : B₀.card = (C3HalfCleanMasterSkeleton.evenVerts H).card := by
        refine Finset.card_bij (fun z _ => iso.symm z) ?_ ?_ ?_
        · intro z hz
          simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [SimpleGraph.Iso.degree_eq iso.symm]; exact hB₀ z hz
        · intro z₁ _ z₂ _ h; exact iso.symm.injective h
        · intro x hx
          simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨x.1, hevH_B0 x hx, Subtype.ext rfl⟩
      have hhit_le : (B₀ ∩ evenSupport G L).card ≤ (evenSupport H L_H).card := by
        refine Finset.card_le_card_of_injOn (fun z => iso.symm z) ?_ (fun _ _ _ _ h => iso.symm.injective h)
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_inter, mem_evenSupport] at hz ⊢
        rw [SimpleGraph.Iso.degree_eq iso.symm, ← hec_eq z]; exact hz.2
      have hbud_H' : 2 * (evenSupport H L_H).card ≤ (C3HalfCleanMasterSkeleton.evenVerts H).card := hbud_H
      exact ⟨L, hcl_L, by omega⟩
    · -- **CASE A1 (`t₃ ∈ c_12`, `w₃ ∉ c_12`):** `glue_one_cut_edge` at `v - w₃`!
      obtain ⟨L_R, hcl_R, hbud_R⟩ :=
        c4_caseA_get_LR huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀ c_12 he1 he2 hcomp_hc hother_not_full
      have hw3S : w₃ ∉ S := by
        rintro (h | h | ⟨_, hc⟩)
        · exact hw3_ne.1 h
        · exact hw3_ne.2 h
        · exact hw3c hc
      have hv_oddH : Odd (H.degree ⟨v, hvS⟩) := by rw [hdeg_H_v, if_neg hw3c]; exact ⟨1, rfl⟩
      have hcross_1 : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → a = v ∧ b = w₃ := by
        intro a b hab haS hbS
        rcases hcross_S a b hab haS hbS with ⟨_, _, h⟩ | ⟨rfl, rfl, _⟩
        · exact absurd ht3c h
        · exact ⟨rfl, rfl⟩
      obtain ⟨L, hcl_L, hec_v, hec_w3, hec_other⟩ :=
        glue_one_cut_edge hvS hw3S hvw₃ hcross_1 hcl_H hv_oddH hcl_R
      -- Budget accounting on `B₀` vs `evenVerts H` + `B₀_R`!
      let R := G.induce Sᶜ
      let B₀_R : Finset ↥(Sᶜ) := Finset.univ.filter (fun x : ↥(Sᶜ) =>
        if x.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if x.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else x.1 ∈ B₀)
      have ht3S : t₃ ∈ S := Or.inr (Or.inr ⟨ht3_ne, ht3c⟩)
      -- Count `B₀` by splitting into `S \ {v}`, `Sᶜ \ {w₃}`, and `{v, w₃}`:
      have hB0_split : B₀.card = (C3HalfCleanMasterSkeleton.evenVerts H).card + B₀_R.card +
          (if Even (G.degree w₃) then 2 else 0) := by
        -- Biject `(B₀ \ {v, w₃})` with `evenVerts H ⊕ (B₀_R \ {w₃})`!
        have h1 : (B₀.filter (fun z => z ∈ S ∧ z ≠ v)).card = (C3HalfCleanMasterSkeleton.evenVerts H).card := by
          refine Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩) ?_ ?_ ?_
          · intro z hz
            simp only [Finset.mem_filter] at hz
            simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hzu : z = u
            · have : (⟨z, hz.2.1⟩ : S) = ⟨u, huS⟩ := Subtype.ext hzu
              rw [this, hdeg_H_u, if_pos ht3c]; exact ⟨2, rfl⟩
            · rw [hdeg_H_nonuv ⟨z, hz.2.1⟩ hzu hz.2.2]; exact hB₀ z hz.1
          · intro z₁ _ z₂ _ h; exact congrArg Subtype.val h
          · intro x hx
            simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hxv : x.1 ≠ v := fun h => by
              have : x = ⟨v, hvS⟩ := Subtype.ext h
              rw [this] at hx; exact Nat.not_even_iff_odd.mpr hv_oddH hx
            exact ⟨x.1, Finset.mem_filter.mpr ⟨hevH_B0 x hx, x.2, hxv⟩, Subtype.ext rfl⟩
        have h2 : (B₀.filter (fun z => z ∉ S ∧ z ≠ w₃)).card =
            (B₀_R.filter (fun x : ↥(Sᶜ) => x.1 ≠ w₃)).card := by
          refine Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩) ?_ ?_ ?_
          · intro z hz
            simp only [Finset.mem_filter] at hz
            have hzt3 : z ≠ t₃ := fun h => hz.2.1 (h ▸ ht3S)
            simp only [B₀_R, Finset.mem_filter, Finset.mem_univ, true_and, if_neg hzt3, if_neg hz.2.2]
            exact ⟨hz.1, hz.2.2⟩
          · intro z₁ _ z₂ _ h; exact congrArg Subtype.val h
          · intro x hx
            simp only [B₀_R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hxt3 : x.1 ≠ t₃ := fun h => x.2 (h ▸ ht3S)
            rw [if_neg hxt3, if_neg hx.2] at hx
            exact ⟨x.1, Finset.mem_filter.mpr ⟨hx.1, x.2, hx.2⟩, Subtype.ext rfl⟩
        have hB0_part : B₀.card = (B₀.filter (fun z => z ∈ S ∧ z ≠ v)).card +
            (B₀.filter (fun z => z ∉ S ∧ z ≠ w₃)).card +
            (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
          have hdisj1 : Disjoint (B₀.filter (fun z => z ∈ S ∧ z ≠ v)) (B₀.filter (fun z => z ∉ S ∧ z ≠ w₃)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1 h1.1)
          have hu1 : B₀.filter (fun z => z ∈ S ∧ z ≠ v) ∪ B₀.filter (fun z => z ∉ S ∧ z ≠ w₃) =
              B₀.filter (fun z => z ≠ v ∧ z ≠ w₃) := by
            ext z; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hB, hS, hnv⟩ | ⟨hB, hnS, hnw⟩)
              · exact ⟨hB, hnv, fun h => hw3S (h ▸ hS)⟩
              · exact ⟨hB, fun h => hnS (h ▸ hvS), hnw⟩
            · rintro ⟨hB, hnv, hnw⟩
              by_cases hS : z ∈ S
              · exact Or.inl ⟨hB, hS, hnv⟩
              · exact Or.inr ⟨hB, hS, hnw⟩
          -- Cleanly split `B₀` on `z = v` and `z = w₃`:
          have hvw_ne : v ≠ w₃ := hw3_ne.2.symm
          have hsp1 : B₀.card = (B₀.filter (fun z => z ≠ v)).card + (if v ∈ B₀ then 1 else 0) := by
            rw [← Finset.card_filter_add_card_filter_not (s := B₀) (p := fun z => z ≠ v)]
            congr 1; by_cases hvB : v ∈ B₀
            · rw [if_pos hvB]
              have heq : B₀.filter (fun z => ¬ z ≠ v) = {v} := by
                ext z; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
                exact ⟨fun h => h.2, fun h => ⟨h ▸ hvB, h⟩⟩
              rw [heq, Finset.card_singleton]
            · rw [if_neg hvB]
              have heq : B₀.filter (fun z => ¬ z ≠ v) = ∅ := by
                ext z; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
                intro hz h; exact hvB (h ▸ hz)
              rw [heq, Finset.card_empty]
          have hsp2 : (B₀.filter (fun z => z ≠ v)).card =
              (B₀.filter (fun z => z ≠ v ∧ z ≠ w₃)).card + (if w₃ ∈ B₀ then 1 else 0) := by
            rw [← Finset.card_filter_add_card_filter_not (s := B₀.filter (fun z => z ≠ v)) (p := fun z => z ≠ w₃)]
            congr 1
            · rw [Finset.filter_filter]
            · by_cases hwB : w₃ ∈ B₀
              · rw [if_pos hwB]
                have heq : (B₀.filter (fun z => z ≠ v)).filter (fun z => ¬ z ≠ w₃) = {w₃} := by
                  ext z; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
                  exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ hwB, h ▸ hvw_ne.symm⟩, h⟩⟩
                rw [heq, Finset.card_singleton]
              · rw [if_neg hwB]
                have heq : (B₀.filter (fun z => z ≠ v)).filter (fun z => ¬ z ≠ w₃) = ∅ := by
                  ext z; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
                  intro hz h; exact hwB (h ▸ hz.1)
                rw [heq, Finset.card_empty]
          rw [hsp1, hsp2, ← hu1, Finset.card_union_of_disjoint hdisj1]
          omega
        have hB0R_part : B₀_R.card = (B₀_R.filter (fun x : ↥(Sᶜ) => x.1 ≠ w₃)).card +
            (if Odd (G.degree w₃) ∧ v ∈ B₀ then 1 else 0) := by
          rw [← Finset.card_filter_add_card_filter_not (s := B₀_R) (p := fun x : ↥(Sᶜ) => x.1 ≠ w₃)]
          congr 1
          have hw3_mem : (⟨w₃, hw3S⟩ : ↥(Sᶜ)) ∈ B₀_R ↔ Odd (G.degree w₃) ∧ v ∈ B₀ := by
            simp [B₀_R, htw.symm]
          by_cases h : Odd (G.degree w₃) ∧ v ∈ B₀
          · rw [if_pos h]
            have heq : B₀_R.filter (fun x : ↥(Sᶜ) => ¬ x.1 ≠ w₃) = {⟨w₃, hw3S⟩} := by
              ext x; simp only [Finset.mem_filter, not_not, Finset.mem_singleton, Subtype.ext_iff]
              exact ⟨fun hx => hx.2, fun hx => ⟨(Subtype.ext hx : x = ⟨w₃, hw3S⟩) ▸ hw3_mem.mpr h, hx⟩⟩
            rw [heq, Finset.card_singleton]
          · rw [if_neg h]
            have heq : B₀_R.filter (fun x : ↥(Sᶜ) => ¬ x.1 ≠ w₃) = ∅ := by
              ext x; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
              intro hx hxw; exact h (hw3_mem.mp ((Subtype.ext hxw : x = ⟨w₃, hw3S⟩) ▸ hx))
            rw [heq, Finset.card_empty]
        rw [hB0_part, h1, h2, hB0R_part]
        by_cases hw3_ev : Even (G.degree w₃)
        · have hvB : v ∈ B₀ := by by_contra h; exact hR2_v ⟨h, hw3_ev⟩
          have hwB : w₃ ∈ B₀ := by by_contra h; exact hno_slack_v ⟨hvB, hw3_ev, h⟩
          have hno : ¬ (Odd (G.degree w₃) ∧ v ∈ B₀) := fun h => Nat.not_even_iff_odd.mpr h.1 hw3_ev
          rw [if_pos hw3_ev, if_pos hvB, if_pos hwB, if_neg hno]; omega
        · have hw3_odd : Odd (G.degree w₃) := Nat.not_even_iff_odd.mp hw3_ev
          have hwB : w₃ ∉ B₀ := fun h => hw3_ev (hB₀ w₃ h)
          rw [if_neg hw3_ev, if_neg hwB]
          by_cases hvB : v ∈ B₀
          · rw [if_pos hvB, if_pos ⟨hw3_odd, hvB⟩]; omega
          · rw [if_neg hvB, if_neg (fun h => hvB h.2)]; omega
      -- Now bound `(B₀ ∩ evenSupport G L).card`!
      have hhit_bound : (B₀ ∩ evenSupport G L).card ≤
          (evenSupport H L_H).card + (B₀_R ∩ evenSupport R L_R).card +
          (if Even (G.degree w₃) then 1 else 0) := by
        let A := B₀ ∩ evenSupport G L
        have hvA : v ∉ A := fun h => by
          have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
        have hA_split : A.card = (A.filter (fun z => z ∈ S)).card +
            (A.filter (fun z => z ∉ S ∧ z ≠ w₃)).card + (if w₃ ∈ A then 1 else 0) := by
          rw [← Finset.card_filter_add_card_filter_not (s := A) (p := fun z => z ∈ S)]
          have hsp : (A.filter (fun z => ¬ z ∈ S)).card =
              (A.filter (fun z => z ∉ S ∧ z ≠ w₃)).card + (if w₃ ∈ A then 1 else 0) := by
            rw [← Finset.card_filter_add_card_filter_not (s := A.filter (fun z => ¬ z ∈ S)) (p := fun z => z ≠ w₃)]
            congr 1
            · rw [Finset.filter_filter]
            · by_cases hwA : w₃ ∈ A
              · rw [if_pos hwA]
                have heq : (A.filter (fun z => ¬ z ∈ S)).filter (fun z => ¬ z ≠ w₃) = {w₃} := by
                  ext z; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
                  exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ hwA, h ▸ hw3S⟩, h⟩⟩
                rw [heq, Finset.card_singleton]
              · rw [if_neg hwA]
                have heq : (A.filter (fun z => ¬ z ∈ S)).filter (fun z => ¬ z ≠ w₃) = ∅ := by
                  ext z; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
                  intro hz h; exact hwA (h ▸ hz.1)
                rw [heq, Finset.card_empty]
          omega
        have hA_S : (A.filter (fun z => z ∈ S)).card ≤ (evenSupport H L_H).card := by
          refine Finset.card_le_card_of_injOn (fun z => if hz : z ∈ S then ⟨z, hz⟩ else ⟨u, huS⟩) ?_ ?_
          · intro z hz
            simp only [Finset.mem_coe, Finset.mem_filter, A, Finset.mem_inter, mem_evenSupport] at hz
            dsimp only; rw [dif_pos hz.2]
            have hzv : z ≠ v := fun h => hvA (h ▸ Finset.mem_inter.mpr ⟨hz.1.1, mem_evenSupport.mpr hz.1.2⟩)
            have hzw : z ≠ w₃ := fun h => hw3S (h ▸ hz.2)
            rw [Finset.mem_coe, mem_evenSupport]
            refine ⟨?_, ?_⟩
            · by_cases hzu : z = u
              · have : (⟨z, hz.2⟩ : S) = ⟨u, huS⟩ := Subtype.ext hzu
                rw [this, hdeg_H_u, if_pos ht3c]; exact ⟨2, rfl⟩
              · rw [hdeg_H_nonuv ⟨z, hz.2⟩ hzu hzv]; exact hz.1.2.1
            · have := hec_other z hzv hzw; rw [dif_pos hz.2] at this; rw [← this]; exact hz.1.2.2
          · intro z₁ hz₁ z₂ hz₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
            dsimp only at heq; rw [dif_pos hz₁.2, dif_pos hz₂.2] at heq
            exact congrArg Subtype.val heq
        have hA_R : (A.filter (fun z => z ∉ S ∧ z ≠ w₃)).card ≤ (B₀_R ∩ evenSupport R L_R).card := by
          refine Finset.card_le_card_of_injOn (fun z => if hz : z ∈ Sᶜ then ⟨z, hz⟩ else ⟨w₃, hw3S⟩) ?_ ?_
          · intro z hz
            simp only [Finset.mem_coe, Finset.mem_filter, A, Finset.mem_inter, mem_evenSupport] at hz
            dsimp only; rw [dif_pos (show z ∈ Sᶜ from hz.2.1)]
            have hzv : z ≠ v := fun h => hz.2.1 (h ▸ hvS)
            have hzt : z ≠ t₃ := fun h => hz.2.1 (h ▸ ht3S)
            simp only [Finset.mem_coe, Finset.mem_inter, B₀_R, Finset.mem_filter, Finset.mem_univ,
              true_and, if_neg hzt, if_neg hz.2.2, mem_evenSupport]
            refine ⟨hz.1.1, ?_, ?_⟩
            · -- `R.degree ⟨z, _⟩ = G.degree z` since `z ≠ w₃` has no neighbors in `S`!
              have hdegR : R.degree ⟨z, hz.2.1⟩ = G.degree z := by
                simp only [SimpleGraph.degree]
                refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
                · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
                · intro y₁ _ y₂ _ h; exact Subtype.ext h
                · intro y hy; rw [mem_neighborFinset] at hy
                  have hyS : y ∈ Sᶜ := fun hy' => hz.2.2 (hcross_1 y z hy.symm hy' hz.2.1).2
                  exact ⟨⟨y, hyS⟩, (mem_neighborFinset R ⟨z, hz.2.1⟩ ⟨y, hyS⟩).mpr hy, rfl⟩
              rw [hdegR]; exact hz.1.2.1
            · have := hec_other z hzv hz.2.2; rw [dif_neg hz.2.1] at this; rw [← this]; exact hz.1.2.2
          · intro z₁ hz₁ z₂ hz₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
            dsimp only at heq
            rw [dif_pos (show z₁ ∈ Sᶜ from hz₁.2.1), dif_pos (show z₂ ∈ Sᶜ from hz₂.2.1)] at heq
            exact congrArg Subtype.val heq
        have hw3A_le : (if w₃ ∈ A then 1 else 0) ≤ if Even (G.degree w₃) then 1 else 0 := by
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (hB₀ w₃ (Finset.mem_inter.mp h1).1) h2
          · exact Nat.zero_le _
          · exact le_rfl
        change A.card ≤ _
        omega
      have hbud_H' : 2 * (evenSupport H L_H).card ≤ (C3HalfCleanMasterSkeleton.evenVerts H).card := hbud_H
      have hbud_R' : 2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card := hbud_R
      refine ⟨L, hcl_L, ?_⟩
      by_cases hw3_ev : Even (G.degree w₃) <;> simp only [hw3_ev, ↓reduceIte] at hB0_split hhit_bound <;> omega
  · -- **CASE A0 (`t₃ ∉ c_12`, `w₃ ∉ c_12`):** `glue_two_cut_edges` at `u - t₃` and `v - w₃`!
    have hw3c : G'.connectedComponentMk ⟨w₃, hw3_ne⟩ ≠ c_12 := by
      rcases hord with h1 | h2
      · exact absurd (h1 ht3_ne) ht3c
      · exact h2 hw3_ne
    obtain ⟨L_R, hcl_R, hbud_R⟩ :=
      c4_caseA_get_LR huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀ c_12 he1 he2 hcomp_hc hother_not_full
    have ht3S : t₃ ∉ S := by rintro (h | h | ⟨_, hc⟩); exact ht3_ne.1 h; exact ht3_ne.2 h; exact ht3c hc
    have hw3S : w₃ ∉ S := by rintro (h | h | ⟨_, hc⟩); exact hw3_ne.1 h; exact hw3_ne.2 h; exact hw3c hc
    have hu_oddH : Odd (H.degree ⟨u, huS⟩) := by rw [hdeg_H_u, if_neg ht3c]; exact ⟨1, rfl⟩
    have hv_oddH : Odd (H.degree ⟨v, hvS⟩) := by rw [hdeg_H_v, if_neg hw3c]; exact ⟨1, rfl⟩
    have hcross_2 : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → (a = u ∧ b = t₃) ∨ (a = v ∧ b = w₃) := by
      intro a b hab haS hbS
      rcases hcross_S a b hab haS hbS with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hdiff := hdiff_uv ⟨by dsimp [t3_opt]; rw [if_neg ht3c], by dsimp [w3_opt]; rw [if_neg hw3c]⟩
    obtain ⟨L, hcl_L, hec_u, hec_v, hec_t3, hec_w3, hec_other⟩ :=
      glue_two_cut_edges huS hvS huv.ne ht3S hw3S htw hut₃ hvw₃ hcross_2 hcl_H hu_oddH hv_oddH hdiff hcl_R
    let R := G.induce Sᶜ
    let B₀_R : Finset ↥(Sᶜ) := Finset.univ.filter (fun x : ↥(Sᶜ) =>
      if x.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
      else if x.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
      else x.1 ∈ B₀)
    -- Count `B₀` vs `evenVerts H` + `B₀_R` + `2*(if Even t₃) + 2*(if Even w₃)`:
    have hB0_split : B₀.card = (C3HalfCleanMasterSkeleton.evenVerts H).card + B₀_R.card +
        (if Even (G.degree t₃) then 2 else 0) + (if Even (G.degree w₃) then 2 else 0) := by
      have h1 : (B₀.filter (fun z => z ∈ S ∧ z ≠ u ∧ z ≠ v)).card =
          (C3HalfCleanMasterSkeleton.evenVerts H).card := by
        refine Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter] at hz
          simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hdeg_H_nonuv ⟨z, hz.2.1⟩ hz.2.2.1 hz.2.2.2]; exact hB₀ z hz.1
        · intro z₁ _ z₂ _ h; exact congrArg Subtype.val h
        · intro x hx
          simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxu : x.1 ≠ u := fun h => Nat.not_even_iff_odd.mpr hu_oddH (by have : x = ⟨u, huS⟩ := Subtype.ext h; rwa [← this])
          have hxv : x.1 ≠ v := fun h => Nat.not_even_iff_odd.mpr hv_oddH (by have : x = ⟨v, hvS⟩ := Subtype.ext h; rwa [← this])
          exact ⟨x.1, Finset.mem_filter.mpr ⟨hevH_B0 x hx, x.2, hxu, hxv⟩, Subtype.ext rfl⟩
      have h2 : (B₀.filter (fun z => z ∉ S ∧ z ≠ t₃ ∧ z ≠ w₃)).card =
          (B₀_R.filter (fun x : ↥(Sᶜ) => x.1 ≠ t₃ ∧ x.1 ≠ w₃)).card := by
        refine Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter] at hz
          simp only [B₀_R, Finset.mem_filter, Finset.mem_univ, true_and, if_neg hz.2.2.1, if_neg hz.2.2.2]
          exact ⟨hz.1, hz.2.2.1, hz.2.2.2⟩
        · intro z₁ _ z₂ _ h; exact congrArg Subtype.val h
        · intro x hx
          simp only [B₀_R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [if_neg hx.2.1, if_neg hx.2.2] at hx
          exact ⟨x.1, Finset.mem_filter.mpr ⟨hx.1, x.2, hx.2.1, hx.2.2⟩, Subtype.ext rfl⟩
      have hB0_part : B₀.card = (B₀.filter (fun z => z ∈ S ∧ z ≠ u ∧ z ≠ v)).card +
          (B₀.filter (fun z => z ∉ S ∧ z ≠ t₃ ∧ z ≠ w₃)).card +
          (if u ∈ B₀ then 1 else 0) + (if v ∈ B₀ then 1 else 0) +
          (if t₃ ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
        have hdisj : Disjoint (B₀.filter (fun z => z ∈ S ∧ z ≠ u ∧ z ≠ v))
            (B₀.filter (fun z => z ∉ S ∧ z ≠ t₃ ∧ z ≠ w₃)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1 h1.1)
        have hun : B₀.filter (fun z => z ∈ S ∧ z ≠ u ∧ z ≠ v) ∪
            B₀.filter (fun z => z ∉ S ∧ z ≠ t₃ ∧ z ≠ w₃) =
            B₀.filter (fun z => z ≠ u ∧ z ≠ v ∧ z ≠ t₃ ∧ z ≠ w₃) := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hB, hS, hnu, hnv⟩ | ⟨hB, hnS, hnt3, hnw3⟩)
            · exact ⟨hB, hnu, hnv, fun h => ht3S (h ▸ hS), fun h => hw3S (h ▸ hS)⟩
            · exact ⟨hB, fun h => hnS (h ▸ huS), fun h => hnS (h ▸ hvS), hnt3, hnw3⟩
          · rintro ⟨hB, hnu, hnv, hnt3, hnw3⟩
            by_cases hS : z ∈ S
            · exact Or.inl ⟨hB, hS, hnu, hnv⟩
            · exact Or.inr ⟨hB, hS, hnt3, hnw3⟩
        -- Split `B₀` against the 4 pairwise distinct elements `{u, v, t₃, w₃}`!
        let Q4 : Finset V := {u, v, t₃, w₃}
        have hsp : B₀.card = (B₀.filter (fun z => z ∈ Q4)).card + (B₀.filter (fun z => z ∉ Q4)).card :=
          (Finset.card_filter_add_card_filter_not (s := B₀) (p := fun z => z ∈ Q4)).symm
        have hf1 : B₀.filter (fun z => z ∉ Q4) = B₀.filter (fun z => z ≠ u ∧ z ≠ v ∧ z ≠ t₃ ∧ z ≠ w₃) := by
          ext z; simp [Q4, not_or]
        have hf2 : (B₀.filter (fun z => z ∈ Q4)).card =
            (if u ∈ B₀ then 1 else 0) + (if v ∈ B₀ then 1 else 0) +
            (if t₃ ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
          have hsub : B₀.filter (fun z => z ∈ Q4) = Q4.filter (fun z => z ∈ B₀) := by
            ext z; simp [and_comm]
          have hsb : (∑ z ∈ Q4, if z ∈ B₀ then (1 : ℕ) else 0) = (Q4.filter (fun z => z ∈ B₀)).card := by
            rw [Finset.sum_boole, Nat.cast_id]
          rw [hsub, ← hsb]
          simp only [Q4]
          rw [Finset.sum_insert (by simp [huv.ne, ht3_ne.1.symm, hw3_ne.1.symm]),
              Finset.sum_insert (by simp [ht3_ne.2.symm, hw3_ne.2.symm]),
              Finset.sum_pair htw]
          omega
        rw [hsp, hf1, ← hun, Finset.card_union_of_disjoint hdisj, hf2]; omega
      have hB0R_part : B₀_R.card = (B₀_R.filter (fun x : ↥(Sᶜ) => x.1 ≠ t₃ ∧ x.1 ≠ w₃)).card +
          (if Odd (G.degree t₃) ∧ u ∈ B₀ then 1 else 0) +
          (if Odd (G.degree w₃) ∧ v ∈ B₀ then 1 else 0) := by
        let Q2 : Finset ↥(Sᶜ) := {⟨t₃, ht3S⟩, ⟨w₃, hw3S⟩}
        have hsp : B₀_R.card = (B₀_R.filter (fun x => x ∈ Q2)).card + (B₀_R.filter (fun x => x ∉ Q2)).card :=
          (Finset.card_filter_add_card_filter_not (s := B₀_R) (p := fun x => x ∈ Q2)).symm
        have hf1 : B₀_R.filter (fun x => x ∉ Q2) = B₀_R.filter (fun x : ↥(Sᶜ) => x.1 ≠ t₃ ∧ x.1 ≠ w₃) := by
          ext x; simp [Q2, Subtype.ext_iff, not_or]
        have hf2 : (B₀_R.filter (fun x => x ∈ Q2)).card =
            (if Odd (G.degree t₃) ∧ u ∈ B₀ then 1 else 0) +
            (if Odd (G.degree w₃) ∧ v ∈ B₀ then 1 else 0) := by
          have hsub : B₀_R.filter (fun x => x ∈ Q2) = Q2.filter (fun x => x ∈ B₀_R) := by
            ext x; simp [and_comm]
          have hsb : (∑ x ∈ Q2, if x ∈ B₀_R then (1 : ℕ) else 0) = (Q2.filter (fun x => x ∈ B₀_R)).card := by
            rw [Finset.sum_boole, Nat.cast_id]
          rw [hsub, ← hsb]
          simp only [Q2]
          rw [Finset.sum_pair (by simp [Subtype.ext_iff, htw])]
          simp [B₀_R, htw.symm]
        rw [hsp, hf1, hf2]; omega
      rw [hB0_part, h1, h2, hB0R_part]
      -- Handle `{u, t₃}` and `{v, w₃}` independently!
      have hpair_u : (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) =
          (if Odd (G.degree t₃) ∧ u ∈ B₀ then 1 else 0) + (if Even (G.degree t₃) then 2 else 0) := by
        by_cases ht3_ev : Even (G.degree t₃)
        · have huB : u ∈ B₀ := by by_contra h; exact hR2_u ⟨h, ht3_ev⟩
          have htB : t₃ ∈ B₀ := by by_contra h; exact hno_slack_u ⟨huB, ht3_ev, h⟩
          have hno : ¬ (Odd (G.degree t₃) ∧ u ∈ B₀) := fun h => Nat.not_even_iff_odd.mpr h.1 ht3_ev
          rw [if_pos huB, if_pos htB, if_neg hno, if_pos ht3_ev]
        · have ht3_odd : Odd (G.degree t₃) := Nat.not_even_iff_odd.mp ht3_ev
          have htB : t₃ ∉ B₀ := fun h => ht3_ev (hB₀ t₃ h)
          rw [if_neg htB, if_neg ht3_ev]
          by_cases huB : u ∈ B₀
          · rw [if_pos huB, if_pos ⟨ht3_odd, huB⟩]
          · rw [if_neg huB, if_neg (fun h => huB h.2)]
      have hpair_v : (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) =
          (if Odd (G.degree w₃) ∧ v ∈ B₀ then 1 else 0) + (if Even (G.degree w₃) then 2 else 0) := by
        by_cases hw3_ev : Even (G.degree w₃)
        · have hvB : v ∈ B₀ := by by_contra h; exact hR2_v ⟨h, hw3_ev⟩
          have hwB : w₃ ∈ B₀ := by by_contra h; exact hno_slack_v ⟨hvB, hw3_ev, h⟩
          have hno : ¬ (Odd (G.degree w₃) ∧ v ∈ B₀) := fun h => Nat.not_even_iff_odd.mpr h.1 hw3_ev
          rw [if_pos hvB, if_pos hwB, if_neg hno, if_pos hw3_ev]
        · have hw3_odd : Odd (G.degree w₃) := Nat.not_even_iff_odd.mp hw3_ev
          have hwB : w₃ ∉ B₀ := fun h => hw3_ev (hB₀ w₃ h)
          rw [if_neg hwB, if_neg hw3_ev]
          by_cases hvB : v ∈ B₀
          · rw [if_pos hvB, if_pos ⟨hw3_odd, hvB⟩]
          · rw [if_neg hvB, if_neg (fun h => hvB h.2)]
      omega
    -- Bound `(B₀ ∩ evenSupport G L).card`!
    have hhit_bound : (B₀ ∩ evenSupport G L).card ≤
        (evenSupport H L_H).card + (B₀_R ∩ evenSupport R L_R).card +
        (if Even (G.degree t₃) then 1 else 0) + (if Even (G.degree w₃) then 1 else 0) := by
      let A := B₀ ∩ evenSupport G L
      have huA : u ∉ A := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
      have hvA : v ∉ A := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
      let Q2 : Finset V := {t₃, w₃}
      have hA_split : A.card = (A.filter (fun z => z ∈ S)).card +
          (A.filter (fun z => z ∉ S ∧ z ≠ t₃ ∧ z ≠ w₃)).card +
          (if t₃ ∈ A then 1 else 0) + (if w₃ ∈ A then 1 else 0) := by
        rw [← Finset.card_filter_add_card_filter_not (s := A) (p := fun z => z ∈ S)]
        have hsp : (A.filter (fun z => ¬ z ∈ S)).card =
            (A.filter (fun z => z ∉ S ∧ z ≠ t₃ ∧ z ≠ w₃)).card +
            (if t₃ ∈ A then 1 else 0) + (if w₃ ∈ A then 1 else 0) := by
          rw [← Finset.card_filter_add_card_filter_not (s := A.filter (fun z => ¬ z ∈ S)) (p := fun z => z ∉ Q2)]
          have hf1 : (A.filter (fun z => ¬ z ∈ S)).filter (fun z => z ∉ Q2) =
              A.filter (fun z => z ∉ S ∧ z ≠ t₃ ∧ z ≠ w₃) := by
            ext z; simp [Q2, not_or, and_assoc]
          have hf2 : ((A.filter (fun z => ¬ z ∈ S)).filter (fun z => ¬ z ∉ Q2)).card =
              (if t₃ ∈ A then 1 else 0) + (if w₃ ∈ A then 1 else 0) := by
            have hsub : (A.filter (fun z => ¬ z ∈ S)).filter (fun z => ¬ z ∉ Q2) =
                Q2.filter (fun z => z ∈ A) := by
              ext z; simp only [Finset.mem_filter, not_not, Q2, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hzA, _⟩, hQ⟩; exact ⟨hQ, hzA⟩
              · rintro ⟨rfl | rfl, hzA⟩
                · exact ⟨⟨hzA, ht3S⟩, Or.inl rfl⟩
                · exact ⟨⟨hzA, hw3S⟩, Or.inr rfl⟩
            have hsb : (∑ z ∈ Q2, if z ∈ A then (1 : ℕ) else 0) = (Q2.filter (fun z => z ∈ A)).card := by
              rw [Finset.sum_boole, Nat.cast_id]
            rw [hsub, ← hsb]
            simp only [Q2]; rw [Finset.sum_pair htw]
          rw [hf1, hf2]; omega
        omega
      have hA_S : (A.filter (fun z => z ∈ S)).card ≤ (evenSupport H L_H).card := by
        refine Finset.card_le_card_of_injOn (fun z => if hz : z ∈ S then ⟨z, hz⟩ else ⟨u, huS⟩) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, A, Finset.mem_inter, mem_evenSupport] at hz
          dsimp only; rw [dif_pos hz.2]
          have hzu : z ≠ u := fun h => huA (h ▸ Finset.mem_inter.mpr ⟨hz.1.1, mem_evenSupport.mpr hz.1.2⟩)
          have hzv : z ≠ v := fun h => hvA (h ▸ Finset.mem_inter.mpr ⟨hz.1.1, mem_evenSupport.mpr hz.1.2⟩)
          have hzt : z ≠ t₃ := fun h => ht3S (h ▸ hz.2)
          have hzw : z ≠ w₃ := fun h => hw3S (h ▸ hz.2)
          rw [Finset.mem_coe, mem_evenSupport]
          refine ⟨by rw [hdeg_H_nonuv ⟨z, hz.2⟩ hzu hzv]; exact hz.1.2.1, ?_⟩
          have := hec_other z hzu hzv hzt hzw; rw [dif_pos hz.2] at this; rw [← this]; exact hz.1.2.2
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          dsimp only at heq; rw [dif_pos hz₁.2, dif_pos hz₂.2] at heq
          exact congrArg Subtype.val heq
      have hA_R : (A.filter (fun z => z ∉ S ∧ z ≠ t₃ ∧ z ≠ w₃)).card ≤ (B₀_R ∩ evenSupport R L_R).card := by
        refine Finset.card_le_card_of_injOn (fun z => if hz : z ∈ Sᶜ then ⟨z, hz⟩ else ⟨t₃, ht3S⟩) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, A, Finset.mem_inter, mem_evenSupport] at hz
          dsimp only; rw [dif_pos (show z ∈ Sᶜ from hz.2.1)]
          have hzu : z ≠ u := fun h => hz.2.1 (h ▸ huS)
          have hzv : z ≠ v := fun h => hz.2.1 (h ▸ hvS)
          simp only [Finset.mem_coe, Finset.mem_inter, B₀_R, Finset.mem_filter, Finset.mem_univ,
            true_and, if_neg hz.2.2.1, if_neg hz.2.2.2, mem_evenSupport]
          refine ⟨hz.1.1, ?_, ?_⟩
          · have hdegR : R.degree ⟨z, hz.2.1⟩ = G.degree z := by
              simp only [SimpleGraph.degree]
              refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
              · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
              · intro y₁ _ y₂ _ h; exact Subtype.ext h
              · intro y hy; rw [mem_neighborFinset] at hy
                have hyS : y ∈ Sᶜ := fun hy' => by
                  rcases hcross_2 y z hy.symm hy' hz.2.1 with ⟨_, h⟩ | ⟨_, h⟩
                  · exact hz.2.2.1 h
                  · exact hz.2.2.2 h
                exact ⟨⟨y, hyS⟩, (mem_neighborFinset R ⟨z, hz.2.1⟩ ⟨y, hyS⟩).mpr hy, rfl⟩
            rw [hdegR]; exact hz.1.2.1
          · have := hec_other z hzu hzv hz.2.2.1 hz.2.2.2
            rw [dif_neg hz.2.1] at this; rw [← this]; exact hz.1.2.2
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          dsimp only at heq
          rw [dif_pos (show z₁ ∈ Sᶜ from hz₁.2.1), dif_pos (show z₂ ∈ Sᶜ from hz₂.2.1)] at heq
          exact congrArg Subtype.val heq
      have ht3A_le : (if t₃ ∈ A then 1 else 0) ≤ if Even (G.degree t₃) then 1 else 0 := by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hB₀ t₃ (Finset.mem_inter.mp h1).1) h2
        · exact Nat.zero_le _
        · exact le_rfl
      have hw3A_le : (if w₃ ∈ A then 1 else 0) ≤ if Even (G.degree w₃) then 1 else 0 := by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hB₀ w₃ (Finset.mem_inter.mp h1).1) h2
        · exact Nat.zero_le _
        · exact le_rfl
      change A.card ≤ _
      omega
    have hbud_H' : 2 * (evenSupport H L_H).card ≤ (C3HalfCleanMasterSkeleton.evenVerts H).card := hbud_H
    have hbud_R' : 2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card := hbud_R
    refine ⟨L, hcl_L, ?_⟩
    by_cases ht3_ev : Even (G.degree t₃) <;> by_cases hw3_ev : Even (G.degree w₃) <;>
      simp only [ht3_ev, hw3_ev, ↓reduceIte] at hB0_split hhit_bound <;> omega

/- ### Helper 4: Unordered Case A Solver (via `u ↔ v` symmetry if `t₃ ∉ c_12 ∧ w₃ ∈ c_12`) -/

lemma c4_caseA_solve {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hR2_u : ¬ (u ∉ B₀ ∧ Even (G.degree t₃)))
    (hR2_v : ¬ (v ∉ B₀ ∧ Even (G.degree w₃)))
    (hno_slack_u : ¬ (u ∈ B₀ ∧ Even (G.degree t₃) ∧ t₃ ∉ B₀))
    (hno_slack_v : ¬ (v ∈ B₀ ∧ Even (G.degree w₃) ∧ w₃ ∉ B₀))
    (c_12 : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (he1 : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c_12)
    (he2 : ∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ = c_12)
    (hK5_or : C5HalfCleanCore.IsK5 ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
                {x | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c_12}) ∨
              C5HalfCleanCore.IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
                {x | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c_12}))
    (hc12_full :
      let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
      let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
      ∀ x : {x | G'.connectedComponentMk x = c_12},
        Even ((G'.induce {x | G'.connectedComponentMk x = c_12}).degree x) → x.1 ∈ B₀')
    (hcomp_hc : ∀ c' : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent, c' ≠ c_12 →
      C3HalfCleanMasterSkeleton.HalfCleanExc ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
        {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c'}))
    (hother_not_full : ∀ c' : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent, c' ≠ c_12 →
      let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
      let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
      ¬ C3HalfCleanMasterSkeleton.IsExcFull
          (G'.induce {x | G'.connectedComponentMk x = c'})
          (Finset.univ.filter (fun x : {x | G'.connectedComponentMk x = c'} => x.1 ∈ B₀'))) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  obtain ⟨_, _, _, _, _, _, ht1_ne, _, ht3_ne, hw1_ne, _, hw3_ne, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  by_cases hord : G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c_12 ∨ G'.connectedComponentMk ⟨w₃, hw3_ne⟩ ≠ c_12
  · exact c4_caseA_solve_ord hconn huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀
      hR2_u hR2_v hno_slack_u hno_slack_v c_12 he1 he2
      (by rcases hord with h | h; exact Or.inl (fun _ => h); exact Or.inr (fun _ => h))
      hK5_or hc12_full hcomp_hc hother_not_full
  · -- `t₃ ∉ c_12 ∧ w₃ ∈ c_12`: swap `(u, t₁, t₂, t₃) ↔ (v, w₁, w₂, w₃)`!
    push Not at hord
    let G'_sw := bpC4Graph G v u w₁ w₂ t₁ t₂ hw₁₂ ht₁₂
    let hSw_iso : G' ≃g G'_sw :=
      { toEquiv :=
          { toFun := fun z => ⟨z.1, z.2.2, z.2.1⟩
            invFun := fun z => ⟨z.1, z.2.2, z.2.1⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        map_rel_iff' := fun {a b} => by
          change (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(w₁, w₂) ∨ s(a.1, b.1) = s(t₁, t₂)) ↔
            (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(t₁, t₂) ∨ s(a.1, b.1) = s(w₁, w₂))
          exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
            fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩ }
    let c_sw : G'_sw.ConnectedComponent := G'_sw.connectedComponentMk (hSw_iso ⟨w₁, hw1_ne⟩)
    have hcomp_iff : ∀ x : {z : V // z ≠ u ∧ z ≠ v},
        G'_sw.connectedComponentMk (hSw_iso x) = c_sw ↔ G'.connectedComponentMk x = c_12 := fun x => by
      rw [← he2 hw1_ne]
      exact ⟨fun h => ConnectedComponent.sound (hSw_iso.reachable_iff.mp (ConnectedComponent.exact h)),
        fun h => ConnectedComponent.sound (hSw_iso.reachable_iff.mpr (ConnectedComponent.exact h))⟩
    let c0_of (c' : G'_sw.ConnectedComponent) : G'.ConnectedComponent :=
      G'.connectedComponentMk (hSw_iso.symm c'.exists_rep.choose)
    have hiff_of : ∀ (c' : G'_sw.ConnectedComponent) (y : {z : V // z ≠ v ∧ z ≠ u}),
        G'_sw.connectedComponentMk y = c' ↔ G'.connectedComponentMk (hSw_iso.symm y) = c0_of c' := fun c' y => by
      have hy0 : G'_sw.connectedComponentMk c'.exists_rep.choose = c' := c'.exists_rep.choose_spec
      constructor
      · intro h
        have h1 : G'_sw.connectedComponentMk y = G'_sw.connectedComponentMk c'.exists_rep.choose := h.trans hy0.symm
        exact ConnectedComponent.sound (hSw_iso.symm.reachable_iff.mpr (ConnectedComponent.exact h1))
      · intro h
        have h1 : G'.connectedComponentMk (hSw_iso.symm y) = G'.connectedComponentMk (hSw_iso.symm c'.exists_rep.choose) := h
        exact (ConnectedComponent.sound (hSw_iso.symm.reachable_iff.mp (ConnectedComponent.exact h1))).trans hy0
    have hc0_eq_iff : ∀ c' : G'_sw.ConnectedComponent, c' = c_sw ↔ c0_of c' = c_12 := fun c' => by
      have hy0 : G'_sw.connectedComponentMk c'.exists_rep.choose = c' := c'.exists_rep.choose_spec
      exact ⟨fun h => by rw [← hcomp_iff (hSw_iso.symm c'.exists_rep.choose), hSw_iso.apply_symm_apply, hy0, h],
        fun h => by rw [← hy0, ← hSw_iso.apply_symm_apply c'.exists_rep.choose, hcomp_iff]; exact h⟩
    let iso_of (c' : G'_sw.ConnectedComponent) :
        G'_sw.induce {x | G'_sw.connectedComponentMk x = c'} ≃g
        G'.induce {x | G'.connectedComponentMk x = c0_of c'} :=
      { toEquiv :=
          { toFun := fun y => ⟨hSw_iso.symm y.1, (hiff_of c' y.1).mp y.2⟩
            invFun := fun x => ⟨hSw_iso x.1, (hiff_of c' (hSw_iso x.1)).mpr (by rw [hSw_iso.symm_apply_apply]; exact x.2)⟩
            left_inv := fun _ => Subtype.ext (hSw_iso.apply_symm_apply _)
            right_inv := fun _ => Subtype.ext (hSw_iso.symm_apply_apply _) }
        map_rel_iff' := fun {a b} => hSw_iso.symm.map_rel_iff }
    let iso12 : G'.induce {x | G'.connectedComponentMk x = c_12} ≃g
        G'_sw.induce {x | G'_sw.connectedComponentMk x = c_sw} :=
      { toEquiv :=
          { toFun := fun x => ⟨hSw_iso x.1, (hcomp_iff x.1).mpr x.2⟩
            invFun := fun y => ⟨hSw_iso.symm y.1, (hcomp_iff (hSw_iso.symm y.1)).mp (by
              have h1 : hSw_iso (hSw_iso.symm y.1) = y.1 := hSw_iso.apply_symm_apply y.1
              rw [h1]; exact y.2)⟩
            left_inv := fun _ => Subtype.ext (hSw_iso.symm_apply_apply _)
            right_inv := fun _ => Subtype.ext (hSw_iso.apply_symm_apply _) }
        map_rel_iff' := fun {a b} => hSw_iso.map_rel_iff (a := a.1) (b := b.1) }
    have hK5_sw : C5HalfCleanCore.IsK5 (G'_sw.induce {x | G'_sw.connectedComponentMk x = c_sw}) ∨
        C5HalfCleanCore.IsK5MinusE (G'_sw.induce {x | G'_sw.connectedComponentMk x = c_sw}) := by
      rcases hK5_or with hK5 | ⟨hc5, a, b, hab, hadj⟩
      · exact Or.inl ⟨by rw [← Fintype.card_congr iso12.toEquiv]; exact hK5.1,
          fun x y hxy => iso12.symm.map_rel_iff.mp (hK5.2 _ _ (fun h => hxy (iso12.symm.injective h)))⟩
      · right
        refine ⟨by rw [← Fintype.card_congr iso12.toEquiv]; exact hc5,
          iso12 a, iso12 b, fun h => hab (iso12.injective h), fun x y hxy => ?_⟩
        rw [← iso12.symm.map_rel_iff, hadj _ _ (fun h => hxy (iso12.symm.injective h))]
        constructor <;> (intro h heq; apply h; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inl ⟨by simpa using congrArg iso12.symm h1, by simpa using congrArg iso12.symm h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨by simpa using congrArg iso12.symm h1, by simpa using congrArg iso12.symm h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inl ⟨by simpa using congrArg iso12 h1, by simpa using congrArg iso12 h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨by simpa using congrArg iso12 h1, by simpa using congrArg iso12 h2⟩)
    refine c4_caseA_solve_ord hconn huv.symm hdeg_v hdeg_u hNv hNu hnw hnt htw.symm he12.symm hw₁₂ ht₁₂ hB₀
      hR2_v hR2_u hno_slack_v hno_slack_u c_sw
      (fun _ => rfl)
      (fun _ => (hcomp_iff ⟨t₁, ht1_ne⟩).mpr (he1 ht1_ne))
      (Or.inl (fun _ => (hcomp_iff ⟨w₃, hw3_ne⟩).mpr hord.2))
      hK5_sw
      (fun y hy => by
        have hx_ev : Even ((G'.induce {x | G'.connectedComponentMk x = c_12}).degree (iso12.symm y)) := by
          rw [SimpleGraph.Iso.degree_eq iso12.symm]; exact hy
        have hmem := hc12_full (iso12.symm y) hx_ev
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        change (if y.1.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀ else if y.1.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀ else y.1.1 ∈ B₀) at hmem
        by_cases h1 : y.1.1 = w₃
        · rw [if_pos h1]; rw [if_neg (h1 ▸ htw.symm), if_pos h1] at hmem; exact hmem
        · rw [if_neg h1]; by_cases h2 : y.1.1 = t₃
          · rw [if_pos h2]; rw [if_pos h2] at hmem; exact hmem
          · rw [if_neg h2]; rw [if_neg h2, if_neg h1] at hmem; exact hmem)
      (fun c' hc' =>
        C3HalfCleanMasterSkeleton.halfCleanExc_of_iso (iso_of c').symm
          (hcomp_hc (c0_of c') (fun h => hc' ((hc0_eq_iff c').mpr h))))
      (fun c' hc' hfull => by
        apply hother_not_full (c0_of c') (fun h => hc' ((hc0_eq_iff c').mpr h))
        refine ⟨(isBPException_iff_of_iso (iso_of c')).mp hfull.1, ?_⟩
        ext x
        simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdeg_x : (G'.induce {x | G'.connectedComponentMk x = c0_of c'}).degree x =
            (G'_sw.induce {x | G'_sw.connectedComponentMk x = c'}).degree ((iso_of c').symm x) := by
          rw [← SimpleGraph.Iso.degree_eq (iso_of c').symm]
        have hmem := hfull.2
        have hm : (iso_of c').symm x ∈ Finset.univ.filter (fun y : {x | G'_sw.connectedComponentMk x = c'} =>
            y.1 ∈ Finset.univ.filter (fun z : {z : V // z ≠ v ∧ z ≠ u} =>
              if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
              else if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
              else z.1 ∈ B₀)) ↔
            (iso_of c').symm x ∈ C3HalfCleanMasterSkeleton.evenVerts (G'_sw.induce {x | G'_sw.connectedComponentMk x = c'}) := by
          rw [hmem]
        simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [hdeg_x, ← hm]
        have hval : ((iso_of c').symm x).1.1 = x.1.1 := rfl
        rw [hval]
        by_cases h1 : x.1.1 = t₃
        · rw [if_pos h1, if_neg (h1 ▸ htw), if_pos h1]
        · rw [if_neg h1]; by_cases h2 : x.1.1 = w₃
          · rw [if_pos h2, if_pos h2]
          · rw [if_neg h2, if_neg h2, if_neg h1])

/- ### Helper 5: Type-1 Component Solver (Subcases 4a, 4b, 4c) -/

/-- Handles `1 ≤ E_full.card ≤ 2` when `c_t3 ∈ E_full` with `Odd (G.degree t₃)`,
`¬(c_t1 = c_t3 ∧ c_w1 = c_t3)`, and `(c_w3 = c_t3 ∧ Odd (G.degree w₃)) → c_w1 ≠ c_t3`! -/
lemma c4_step_type1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hR2_u : ¬ (u ∉ B₀ ∧ Even (G.degree t₃)))
    (hR2_v : ¬ (v ∉ B₀ ∧ Even (G.degree w₃)))
    (hcomp_hc : ∀ c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent,
      C3HalfCleanMasterSkeleton.HalfCleanExc ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
        {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (ht3_odd : Odd (G.degree t₃))
    (hct_full :
      let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
      let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
      ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v,
        let c_t := G'.connectedComponentMk ⟨t₃, ht3⟩
        C3HalfCleanMasterSkeleton.IsExcFull
          (G'.induce {x | G'.connectedComponentMk x = c_t})
          (Finset.univ.filter (fun x : {x | G'.connectedComponentMk x = c_t} => x.1 ∈ B₀')))
    (hE_le :
      let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
      let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
      (Finset.univ.filter (fun c : G'.ConnectedComponent =>
        C3HalfCleanMasterSkeleton.IsExcFull
          (G'.induce {x | G'.connectedComponentMk x = c})
          (Finset.univ.filter (fun x : {x | G'.connectedComponentMk x = c} => x.1 ∈ B₀')))).card ≤ 2)
    (hnot_both : ∀ (ht1 : t₁ ≠ u ∧ t₁ ≠ v) (hw1 : w₁ ≠ u ∧ w₁ ≠ v) (ht3 : t₃ ≠ u ∧ t₃ ≠ v),
      ¬ ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ =
           (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ ∧
         (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ =
           (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩))
    (hno_4a_e2 : ∀ (hw1 : w₁ ≠ u ∧ w₁ ≠ v) (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v),
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ =
        (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ →
      Odd (G.degree w₃) →
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ ≠
        (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
    if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
    else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
    else z.1 ∈ B₀)
  let S_of (c : G'.ConnectedComponent) : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let H_of (c : G'.ConnectedComponent) := G'.induce (S_of c)
  let B₀_of (c : G'.ConnectedComponent) : Finset (S_of c) := Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀')
  obtain ⟨_, _, _, _, _, _, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  let c_t : G'.ConnectedComponent := G'.connectedComponentMk ⟨t₃, ht3_ne⟩
  let c_w : G'.ConnectedComponent := G'.connectedComponentMk ⟨w₃, hw3_ne⟩
  let c_t1 : G'.ConnectedComponent := G'.connectedComponentMk ⟨t₁, ht1_ne⟩
  let c_w1 : G'.ConnectedComponent := G'.connectedComponentMk ⟨w₁, hw1_ne⟩
  have h1_c_iff : ∀ c, G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c → G'.connectedComponentMk ⟨t₂, ht2_ne⟩ = c := fun c h =>
    (ConnectedComponent.sound (show G'.Adj ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ from Or.inr (Or.inl rfl)).reachable).symm.trans h
  have h2_c_iff : ∀ c, G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c → G'.connectedComponentMk ⟨w₂, hw2_ne⟩ = c := fun c h =>
    (ConnectedComponent.sound (show G'.Adj ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ from Or.inr (Or.inr rfl)).reachable).symm.trans h
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := by
    intro z hz
    simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hd := hdeg_G' z
    change ((G'.degree z + if z.1 = t₃ then 1 else 0) + if z.1 = w₃ then 1 else 0) = G.degree z.1 at hd
    by_cases h1 : z.1 = t₃
    · rw [if_pos h1] at hz hd; rw [if_neg (h1 ▸ htw), add_zero] at hd; rw [h1] at hd
      obtain ⟨k, hk⟩ := hz.1; exact ⟨k, by omega⟩
    · rw [if_neg h1] at hz hd; rw [add_zero] at hd
      by_cases h2 : z.1 = w₃
      · rw [if_pos h2] at hz hd; rw [h2] at hd
        obtain ⟨k, hk⟩ := hz.1; exact ⟨k, by omega⟩
      · rw [if_neg h2] at hz hd; rw [add_zero] at hd; rw [hd]; exact hB₀ z.1 hz
  have hct_f := hct_full ht3_ne
  have hct_exc : C5HalfCleanCore.IsExcGraph (H_of c_t) := isBPException_iff_c5IsExcGraph.mp hct_f.1
  let t3c : S_of c_t := ⟨⟨t₃, ht3_ne⟩, rfl⟩
  have ht3c_ev : Even ((H_of c_t).degree t3c) := by
    have hd := hdeg_G' ⟨t₃, ht3_ne⟩
    change ((G'.degree ⟨t₃, ht3_ne⟩ + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at hd
    rw [if_pos rfl, if_neg htw, add_zero, ← degree_induce_component c_t t3c] at hd
    obtain ⟨k, hk⟩ := ht3_odd
    exact even_degree_of_eq (H_of c_t) t3c (by omega : (G'.induce {x | G'.connectedComponentMk x = c_t}).degree t3c = 2 * k) ⟨k, by omega⟩
  have hct_Beq : B₀_of c_t = C3HalfCleanMasterSkeleton.evenVerts (H_of c_t) := hct_f.2
  have huB : u ∈ B₀ := by
    have hmem : t3c ∈ B₀_of c_t := by
      rw [hct_Beq]; simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht3c_ev
    simp only [B₀_of, B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    change (if t₃ = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀ else if t₃ = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀ else t₃ ∈ B₀) at hmem
    rw [if_pos rfl] at hmem
    exact hmem.2
  -- Helper: lifting a piece `P` from `H_of c` preserves edge-avoidance of `e₁ = s(t₁, t₂)` and `e₂ = s(w₁, w₂)`!
  have havoid_e : ∀ (c : G'.ConnectedComponent) (P : PathPiece (H_of c)) (a b : {z : V // z ≠ u ∧ z ≠ v})
      (h : ∀ (ha : G'.connectedComponentMk a = c) (hb : G'.connectedComponentMk b = c),
        s(⟨a, ha⟩, ⟨b, hb⟩) ∉ P.walk.toSubgraph.edgeSet),
      s(a.1, b.1) ∉ Sym2.map Subtype.val '' (liftInduce P).walk.toSubgraph.edgeSet := by
    intro c P a b h hmem
    rcases hmem with ⟨e', he', heq⟩
    induction e' using Sym2.ind with | _ x y =>
    have hmemP : ∃ (x0 y0 : S_of c), x0.1 = x ∧ y0.1 = y ∧ s(x0, y0) ∈ P.walk.toSubgraph.edgeSet := by
      have h1 : s(x, y) ∈ (liftInduce P).walk.edges := by rwa [SimpleGraph.Walk.mem_edges_toSubgraph] at he'
      simp only [liftInduce, PathPiece.map, SimpleGraph.Walk.edges_map, List.mem_map] at h1
      rcases h1 with ⟨e0, he0, he0eq⟩
      induction e0 using Sym2.ind with | _ x0 y0 =>
      rcases Sym2.eq_iff.mp he0eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨x0, y0, h1, h2, by rwa [SimpleGraph.Walk.mem_edges_toSubgraph]⟩
      · exact ⟨y0, x0, h2, h1, by rw [Sym2.eq_swap]; rwa [SimpleGraph.Walk.mem_edges_toSubgraph]⟩
    rcases hmemP with ⟨x0, y0, rfl, rfl, hxy0⟩
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a = x0.1 := Subtype.ext h1.symm
      have hb : b = y0.1 := Subtype.ext h2.symm
      subst ha; subst hb
      exact h x0.2 y0.2 hxy0
    · have ha : a = y0.1 := Subtype.ext h2.symm
      have hb : b = x0.1 := Subtype.ext h1.symm
      subst ha; subst hb
      rw [Sym2.eq_swap] at hxy0
      exact h y0.2 x0.2 hxy0
  -- Helper: standard `L_of c` for any `c`:
  have hL_other : ∀ c : G'.ConnectedComponent,
      ∃ Lc : List (PathPiece (H_of c)),
        IsCleanDecomp (H_of c) Lc ∧
        2 * (B₀_of c ∩ evenSupport (H_of c) Lc).card ≤
          (B₀_of c).card + (if C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c) then 1 else 0) := by
    intro c
    exact hcomp_hc c (B₀_of c) (fun x hx => by
      simp only [B₀_of, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [degree_induce_component c x]; exact hB0'_ev x.1 hx)
  -- Helper: assemble `L'` overriding ONLY component `c_t` with `L_ct`!
  have hassemble_ov : ∀ (L_ct : List (PathPiece (H_of c_t)))
      (hcl_ct : IsCleanDecomp (H_of c_t) L_ct)
      (hbud_ct : 2 * (evenSupport (H_of c_t) L_ct).card ≤ (C3HalfCleanMasterSkeleton.evenVerts (H_of c_t)).card + 1),
      ∃ (L_of : ∀ c : G'.ConnectedComponent, List (PathPiece (H_of c))) (L' : List (PathPiece G')),
        (∀ c, IsCleanDecomp (H_of c) (L_of c)) ∧
        L_of c_t = L_ct ∧
        IsCleanDecomp G' L' ∧
        (∀ (c : G'.ConnectedComponent) (x : S_of c), endCount L' x.1 = endCount (L_of c) x) ∧
        (∀ (c : G'.ConnectedComponent) (P : PathPiece (H_of c)), P ∈ L_of c → liftInduce P ∈ L') ∧
        2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + 2 := by
    intro L_ct hcl_ct hbud_ct
    choose L_def hL_def_cl hL_def_bud using hL_other
    let L_of : ∀ c : G'.ConnectedComponent, List (PathPiece (H_of c)) := fun c =>
      if h : c = c_t then h ▸ L_ct else L_def c
    have hL_cl : ∀ c, IsCleanDecomp (H_of c) (L_of c) := fun c => by
      by_cases h : c = c_t
      · subst h; dsimp only [L_of]; rw [dif_pos rfl]; exact hcl_ct
      · dsimp only [L_of]; rw [dif_neg h]; exact hL_def_cl c
    have hL_bud : ∀ c, 2 * (B₀_of c ∩ evenSupport (H_of c) (L_of c)).card ≤
        (B₀_of c).card + (if C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c) then 1 else 0) := fun c => by
      by_cases h : c = c_t
      · subst h
        have hfull : C3HalfCleanMasterSkeleton.IsExcFull (H_of c_t) (B₀_of c_t) := hct_f
        dsimp only [L_of]; rw [dif_pos rfl, if_pos hfull, hct_Beq]
        have hsub : (C3HalfCleanMasterSkeleton.evenVerts (H_of c_t) ∩ evenSupport (H_of c_t) L_ct).card ≤
            (evenSupport (H_of c_t) L_ct).card := Finset.card_le_card Finset.inter_subset_right
        omega
      · dsimp only [L_of]; rw [dif_neg h]; exact hL_def_bud c
    obtain ⟨L', hcl', hend', hmem', hbud'⟩ := c4_assemble_from_lists G' B₀' hB0'_ev L_of hL_cl hL_bud
    have hbud'' : 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card +
        (Finset.univ.filter (fun c : G'.ConnectedComponent =>
          C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c))).card := hbud'
    have hE_le' : (Finset.univ.filter (fun c : G'.ConnectedComponent =>
        C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c))).card ≤ 2 := hE_le
    exact ⟨L_of, L', hL_cl, by dsimp only [L_of]; rw [dif_pos rfl], hcl', hend', hmem', by omega⟩
  -- Helper: budget wrapper from `c4_budget_general` whenever `endCount L u = 0` and `endCount L' t₃ = 2`:
  have hfinish_merge_u : ∀ (L' : List (PathPiece G')) (hcl' : IsCleanDecomp G' L')
      (hbud' : 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + 2)
      (ht3_ec : endCount L' ⟨t₃, ht3_ne⟩ = 2)
      (L : List (PathPiece G)) (hcl : IsCleanDecomp G L)
      (hu0 : endCount L u = 0)
      (hv_ok : endCount L v = 0 ∨ (Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3_ne⟩ = 2 ∧ endCount L v = 2))
      (hz_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
          else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
          else endCount L' z),
      ∃ L_out : List (PathPiece G), IsCleanDecomp G L_out ∧ 2 * (B₀ ∩ evenSupport G L_out).card ≤ B₀.card := by
    intro L' hcl' hbud' ht3_ec L hcl hu0 hv_ok hz_ec
    have hbg := (c4_budget_general huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀ hR2_u hR2_v hcl'
      (fun _ => Or.inl hu0) (fun _ => hv_ok) hz_ec).2 ht3_ne hw3_ne
    change 2 * (B₀ ∩ evenSupport G L).card + B₀'.card + _ + _ + _ + _ ≤ 2 * (B₀' ∩ evenSupport G' L').card + B₀.card at hbg
    rw [if_pos ⟨huB, ht3_odd, ht3_ec, hu0⟩] at hbg
    exact ⟨L, hcl, by omega⟩
  -- Helper: extract 1 or 2 distinct elements from `L'` into a permutation (zero `BEq` needed)!
  have hperm1_of_mem : ∀ {L' : List (PathPiece G')} {a : PathPiece G'}, a ∈ L' →
      ∃ L_rest, L'.Perm (a :: L_rest) := by
    intro L' a ha
    induction L' with
    | nil => cases ha
    | cons x xs ih =>
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨xs, List.Perm.refl _⟩
      · obtain ⟨rest, hp⟩ := ih hmem
        exact ⟨x :: rest, (List.Perm.cons x hp).trans (List.Perm.swap a x rest)⟩
  have hperm2_of_mem : ∀ {L' : List (PathPiece G')} {a b : PathPiece G'}, a ∈ L' → b ∈ L' → a ≠ b →
      ∃ L_rest, L'.Perm (a :: b :: L_rest) := fun {L' a b} ha hb hab => by
    obtain ⟨L1, hp1⟩ := hperm1_of_mem ha
    have hb1 : b ∈ L1 := by
      rcases List.mem_cons.mp (hp1.mem_iff.mp hb) with rfl | h
      · exact absurd rfl hab
      · exact h
    obtain ⟨L2, hp2⟩ := hperm1_of_mem hb1
    exact ⟨L2, hp1.trans (List.Perm.cons a hp2)⟩
  -- Split into Subcases 4a, 4b, 4c!
  by_cases hcw : c_w = c_t
  · let w3c : S_of c_t := ⟨⟨w₃, hw3_ne⟩, hcw⟩
    by_cases hw3_odd : Odd (G.degree w₃)
    · -- **SUBCASE 4a (`w₃ ∈ c_t`, `Odd w₃`, `e₂ ∉ c_t` by `hno_4a_e2`):**
      have hne2 : c_w1 ≠ c_t := hno_4a_e2 hw1_ne ht3_ne hw3_ne hcw hw3_odd
      have hw3c_ev : Even ((H_of c_t).degree w3c) := by
        have hd := hdeg_G' ⟨w₃, hw3_ne⟩
        change ((G'.degree ⟨w₃, hw3_ne⟩ + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at hd
        rw [if_neg htw.symm, if_pos rfl, add_zero, ← degree_induce_component c_t w3c] at hd
        obtain ⟨k, hk⟩ := hw3_odd
        exact even_degree_of_eq (H_of c_t) w3c (by omega : (G'.induce {x | G'.connectedComponentMk x = c_t}).degree w3c = 2 * k) ⟨k, by omega⟩
      obtain ⟨L_ct, hcl_ct, hec_t, hec_w_all, hbud_ct⟩ :=
        exc_c4_pick_even_hit hct_exc ht3c_ev (some w3c) (fun w hw => by
          cases hw; exact ⟨fun h => htw.symm (congrArg (fun p : S_of c_t => p.1.1) h), hw3c_ev⟩)
      have hec_w : endCount L_ct w3c = 2 := hec_w_all w3c rfl
      -- Pick `P_t0` in `L_ct` ending at `t3c` avoiding `e₁` (if `e₁ ∈ c_t`)!
      let e_forb : Option (Sym2 (S_of c_t)) :=
        if h1 : c_t1 = c_t then some s(⟨⟨t₁, ht1_ne⟩, h1⟩, ⟨⟨t₂, ht2_ne⟩, h1_c_iff c_t h1⟩) else none
      obtain ⟨P_t0, L_rest0, hperm0, hPt0_end, hPt0_av⟩ := c4_two_pieces_avoid_one hcl_ct hec_t e_forb
      -- Extract `P_w0` from `L_rest0` ending at `w3c`!
      have hec_rest_w : 0 < endCount L_rest0 w3c := by
        have h1 : endCount (P_t0 :: L_rest0) w3c = 2 := by rw [← perm_endCount hperm0]; exact hec_w
        rw [endCount_cons] at h1
        split_ifs at h1 <;> omega
      obtain ⟨P_w0, L_rest1, hPw0_end, hperm1⟩ := extract_piece_ending_at (L := L_rest0) (w := w3c) hec_rest_w
      have hPt0_mem : P_t0 ∈ L_ct := hperm0.mem_iff.mpr (List.mem_cons_self ..)
      have hPw0_mem : P_w0 ∈ L_ct := hperm0.mem_iff.mpr (List.mem_cons_of_mem _ (hperm1.mem_iff.mpr (List.mem_cons_self ..)))
      have hPt0_ne_Pw0 : liftInduce P_t0 ≠ liftInduce P_w0 := by
        intro heq
        have hperm12 : L_ct.Perm (P_t0 :: P_w0 :: L_rest1) := hperm0.trans (List.Perm.cons P_t0 hperm1)
        have hdisj : Disjoint P_t0.walk.toSubgraph.edgeSet P_w0.walk.toSubgraph.edgeSet :=
          (List.pairwise_cons.mp (perm_pairwiseEdgeDisj hperm12 hcl_ct.1.1)).1 P_w0 (List.mem_cons_self ..)
        have hne_nil : P_t0.walk.edges ≠ [] := by
          intro h
          have hlen : P_t0.walk.length = 0 := by rw [← SimpleGraph.Walk.length_edges, h]; rfl
          exact P_t0.ne_ends (SimpleGraph.Walk.eq_of_length_eq_zero hlen)
        rcases List.exists_mem_of_ne_nil _ hne_nil with ⟨e0, he0⟩
        have he0_sub : e0 ∈ P_t0.walk.toSubgraph.edgeSet := by rwa [SimpleGraph.Walk.mem_edges_toSubgraph]
        have he0_l : Sym2.map Subtype.val e0 ∈ (liftInduce P_t0).walk.toSubgraph.edgeSet := by
          rw [SimpleGraph.Walk.mem_edges_toSubgraph]
          simp only [liftInduce, PathPiece.map, SimpleGraph.Walk.edges_map, List.mem_map]
          exact ⟨e0, he0, rfl⟩
        rw [heq] at he0_l
        rw [SimpleGraph.Walk.mem_edges_toSubgraph] at he0_l
        simp only [liftInduce, PathPiece.map, SimpleGraph.Walk.edges_map, List.mem_map] at he0_l
        rcases he0_l with ⟨e1, he1, he1eq⟩
        have : e1 = e0 := Sym2.map.injective Subtype.val_injective he1eq
        have he1_sub : e1 ∈ P_w0.walk.toSubgraph.edgeSet := by rwa [SimpleGraph.Walk.mem_edges_toSubgraph]
        exact Set.disjoint_left.mp hdisj he0_sub (this ▸ he1_sub)
      obtain ⟨L_of, L', _, hL_ct_eq, hcl', hend', hmem', hbud'⟩ := hassemble_ov L_ct hcl_ct hbud_ct
      have hPt_mem' : liftInduce P_t0 ∈ L' := hmem' c_t P_t0 (hL_ct_eq ▸ hPt0_mem)
      have hPw_mem' : liftInduce P_w0 ∈ L' := hmem' c_t P_w0 (hL_ct_eq ▸ hPw0_mem)
      obtain ⟨L_rest', hperm'⟩ := hperm2_of_mem hPt_mem' hPw_mem' hPt0_ne_Pw0
      have ht3_ec' : endCount L' ⟨t₃, ht3_ne⟩ = 2 := by rw [hend' c_t t3c, hL_ct_eq]; exact hec_t
      have hw3_ec' : endCount L' ⟨w₃, hw3_ne⟩ = 2 := by rw [hend' c_t w3c, hL_ct_eq]; exact hec_w
      have hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' (liftInduce P_t0).walk.toSubgraph.edgeSet :=
        havoid_e c_t P_t0 ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ (fun ha _ =>
          hPt0_av _ (by dsimp only [e_forb]; rw [dif_pos ha]))
      have hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' (liftInduce P_t0).walk.toSubgraph.edgeSet :=
        havoid_e c_t P_t0 ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ (fun ha _ => absurd ha hne2)
      have hPw_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' (liftInduce P_w0).walk.toSubgraph.edgeSet :=
        havoid_e c_t P_w0 ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ (fun ha _ => absurd ha hne2)
      obtain ⟨L, hcl_L, hu0, hv2, hz_ec⟩ :=
        c4_subdivide_lift_merge_u_B huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
          ht3_ne hw3_ne ht3_odd hw3_odd hcl' ht3_ec' hw3_ec' (liftInduce P_t0) (liftInduce P_w0) L_rest' hperm'
          (by rcases hPt0_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h))
          (by rcases hPw0_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h))
          hPt_no_e1 hPt_no_e2 hPw_no_e2
      exact hfinish_merge_u L' hcl' hbud' ht3_ec' L hcl_L hu0 (Or.inr ⟨hw3_odd, hw3_ec', hv2⟩) hz_ec
    · -- **SUBCASE 4b (`w₃ ∈ c_t`, `Even w₃`):** `H_of c_t` MUST be `K₅ - e` → `exc_c4_pick_k5e_avoid` + `merge_u_A`!
      have hw3_ev : Even (G.degree w₃) := Nat.not_odd_iff_even.mp hw3_odd
      have hw3c_odd : Odd ((H_of c_t).degree w3c) := by
        have hd := hdeg_G' ⟨w₃, hw3_ne⟩
        change ((G'.degree ⟨w₃, hw3_ne⟩ + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at hd
        rw [if_neg htw.symm, if_pos rfl, add_zero, ← degree_induce_component c_t w3c] at hd
        have hEq : (G'.induce {x | G'.connectedComponentMk x = c_t}).degree w3c = (H_of c_t).degree w3c :=
          degree_eq_fintype (H_of c_t) w3c _ _
        rw [hEq] at hd
        obtain ⟨k, hk⟩ := hw3_ev
        exact ⟨k - 1, by omega⟩
      have hK5e : C5HalfCleanCore.IsK5MinusE (H_of c_t) := by
        rcases hct_exc with hK3 | hK5 | hK5e
        · exfalso
          have hev : Even ((H_of c_t).degree w3c) :=
            even_degree_of_eq (H_of c_t) w3c ((degree_ge_of_isBPException (Or.inl ⟨hK3.1, hK3.2⟩) w3c).1 ⟨hK3.1, hK3.2⟩) ⟨1, rfl⟩
          exact Nat.not_even_iff_odd.mpr hw3c_odd hev
        · exfalso
          have hev : Even ((H_of c_t).degree w3c) :=
            even_degree_of_eq (H_of c_t) w3c ((degree_ge_of_isBPException (Or.inr (Or.inl ⟨hK5.1, hK5.2⟩)) w3c).2.1 ⟨hK5.1, hK5.2⟩) ⟨2, rfl⟩
          exact Nat.not_even_iff_odd.mpr hw3c_odd hev
        · exact hK5e
      let e_forb : Option (Sym2 (S_of c_t)) :=
        if h1 : c_t1 = c_t then some s(⟨⟨t₁, ht1_ne⟩, h1⟩, ⟨⟨t₂, ht2_ne⟩, h1_c_iff c_t h1⟩)
        else if h2 : c_w1 = c_t then some s(⟨⟨w₁, hw1_ne⟩, h2⟩, ⟨⟨w₂, hw2_ne⟩, h2_c_iff c_t h2⟩)
        else none
      obtain ⟨P_t0, L_ct, hcl_ct, hPt0_mem, hPt0_end, hPt0_not_w, hPt0_av, hec_t, hbud_ct⟩ :=
        exc_c4_pick_k5e_avoid hK5e ht3c_ev hw3c_odd e_forb
      obtain ⟨L_of, L', _, hL_ct_eq, hcl', hend', hmem', hbud'⟩ := hassemble_ov L_ct hcl_ct hbud_ct
      have hPt_mem' : liftInduce P_t0 ∈ L' := hmem' c_t P_t0 (hL_ct_eq ▸ hPt0_mem)
      obtain ⟨L_rest', hperm'⟩ := hperm1_of_mem hPt_mem'
      have ht3_ec' : endCount L' ⟨t₃, ht3_ne⟩ = 2 := by rw [hend' c_t t3c, hL_ct_eq]; exact hec_t
      have hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' (liftInduce P_t0).walk.toSubgraph.edgeSet :=
        havoid_e c_t P_t0 ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ (fun ha _ =>
          hPt0_av _ (by dsimp only [e_forb]; rw [dif_pos ha]))
      have hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' (liftInduce P_t0).walk.toSubgraph.edgeSet :=
        havoid_e c_t P_t0 ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ (fun ha _ => by
          have hne1 : c_t1 ≠ c_t := fun h1 => hnot_both ht1_ne hw1_ne ht3_ne ⟨h1, ha⟩
          exact hPt0_av _ (by dsimp only [e_forb]; rw [dif_neg hne1, dif_pos ha]))
      have hPt_not_w3 : ⟨w₃, hw3_ne⟩ ∉ (liftInduce P_t0).walk.support := by
        intro hm
        simp only [liftInduce, PathPiece.map, SimpleGraph.Walk.support_map, List.mem_map] at hm
        rcases hm with ⟨z, hz, hzeq⟩
        exact hPt0_not_w (by convert hz using 1; exact Subtype.ext hzeq.symm)
      obtain ⟨L, hcl_L, hu0, hv0, hz_ec⟩ :=
        c4_subdivide_lift_merge_u_A huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
          ht3_ne hw3_ne ht3_odd hcl' ht3_ec' (liftInduce P_t0) L_rest' hperm'
          (by rcases hPt0_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h))
          hPt_no_e1 hPt_no_e2 (Or.inl hw3_ev) hPt_not_w3
      exact hfinish_merge_u L' hcl' hbud' ht3_ec' L hcl_L hu0 (Or.inl hv0) hz_ec
  · -- **SUBCASE 4c (`w₃ ∉ c_t`):**
    obtain ⟨L_ct, hcl_ct, hec_t, _, hbud_ct⟩ :=
      exc_c4_pick_even_hit hct_exc ht3c_ev none (fun _ h => by cases h)
    let e_forb : Option (Sym2 (S_of c_t)) :=
      if h1 : c_t1 = c_t then some s(⟨⟨t₁, ht1_ne⟩, h1⟩, ⟨⟨t₂, ht2_ne⟩, h1_c_iff c_t h1⟩)
      else if h2 : c_w1 = c_t then some s(⟨⟨w₁, hw1_ne⟩, h2⟩, ⟨⟨w₂, hw2_ne⟩, h2_c_iff c_t h2⟩)
      else none
    obtain ⟨P_t0, _, hperm0, hPt0_end, hPt0_av⟩ := c4_two_pieces_avoid_one hcl_ct hec_t e_forb
    have hPt0_mem : P_t0 ∈ L_ct := hperm0.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨L_of, L', hL_cl, hL_ct_eq, hcl', hend', hmem', hbud'⟩ := hassemble_ov L_ct hcl_ct hbud_ct
    have hPt_mem' : liftInduce P_t0 ∈ L' := hmem' c_t P_t0 (hL_ct_eq ▸ hPt0_mem)
    have ht3_ec' : endCount L' ⟨t₃, ht3_ne⟩ = 2 := by rw [hend' c_t t3c, hL_ct_eq]; exact hec_t
    have hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' (liftInduce P_t0).walk.toSubgraph.edgeSet :=
      havoid_e c_t P_t0 ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ (fun ha _ =>
        hPt0_av _ (by dsimp only [e_forb]; rw [dif_pos ha]))
    have hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' (liftInduce P_t0).walk.toSubgraph.edgeSet :=
      havoid_e c_t P_t0 ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ (fun ha _ => by
        have hne1 : c_t1 ≠ c_t := fun h1 => hnot_both ht1_ne hw1_ne ht3_ne ⟨h1, ha⟩
        exact hPt0_av _ (by dsimp only [e_forb]; rw [dif_neg hne1, dif_pos ha]))
    have hPt_not_w3 : ⟨w₃, hw3_ne⟩ ∉ (liftInduce P_t0).walk.support := by
      intro hm
      simp only [liftInduce, PathPiece.map, SimpleGraph.Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨z, _, hzeq⟩
      have h1 : z.1 = ⟨w₃, hw3_ne⟩ := hzeq
      exact hcw (by change G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c_t; rw [← h1]; exact z.2)
    by_cases hw_or : Even (G.degree w₃) ∨ endCount L' ⟨w₃, hw3_ne⟩ = 0
    · obtain ⟨L_rest', hperm'⟩ := hperm1_of_mem hPt_mem'
      obtain ⟨L, hcl_L, hu0, hv0, hz_ec⟩ :=
        c4_subdivide_lift_merge_u_A huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
          ht3_ne hw3_ne ht3_odd hcl' ht3_ec' (liftInduce P_t0) L_rest' hperm'
          (by rcases hPt0_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h))
          hPt_no_e1 hPt_no_e2 hw_or hPt_not_w3
      exact hfinish_merge_u L' hcl' hbud' ht3_ec' L hcl_L hu0 (Or.inl hv0) hz_ec
    · push Not at hw_or
      have hw3_odd : Odd (G.degree w₃) := Nat.not_even_iff_odd.mp hw_or.1
      have hw3_evG' : Even (G'.degree ⟨w₃, hw3_ne⟩) := by
        have hd := hdeg_G' ⟨w₃, hw3_ne⟩
        change ((G'.degree ⟨w₃, hw3_ne⟩ + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at hd
        rw [if_neg htw.symm, if_pos rfl, add_zero] at hd
        obtain ⟨k, hk⟩ := hw3_odd; exact ⟨k, by omega⟩
      have hw3_ec' : endCount L' ⟨w₃, hw3_ne⟩ = 2 := by
        rcases hcl'.2.2 ⟨w₃, hw3_ne⟩ hw3_evG' with h0 | h2
        · exact absurd h0 hw_or.2
        · exact h2
      have hec_cw : endCount (L_of c_w) ⟨⟨w₃, hw3_ne⟩, rfl⟩ = 2 := by
        rw [← hend' c_w ⟨⟨w₃, hw3_ne⟩, rfl⟩]; exact hw3_ec'
      let e_forb_w : Option (Sym2 (S_of c_w)) :=
        if h2 : c_w1 = c_w then some s(⟨⟨w₁, hw1_ne⟩, h2⟩, ⟨⟨w₂, hw2_ne⟩, h2_c_iff c_w h2⟩) else none
      obtain ⟨P_w0, _, hperm_w, hPw0_end, hPw0_av⟩ := c4_two_pieces_avoid_one (hL_cl c_w) hec_cw e_forb_w
      have hPw0_mem : P_w0 ∈ L_of c_w := hperm_w.mem_iff.mpr (List.mem_cons_self ..)
      have hPw_mem' : liftInduce P_w0 ∈ L' := hmem' c_w P_w0 hPw0_mem
      have hPt_ne_Pw : liftInduce P_t0 ≠ liftInduce P_w0 := fun heq => by
        have hfst : P_t0.fst.1 = P_w0.fst.1 := congrArg PathPiece.fst heq
        exact hcw (P_w0.fst.2.symm.trans (by rw [← hfst]; exact P_t0.fst.2))
      obtain ⟨L_rest', hperm'⟩ := hperm2_of_mem hPt_mem' hPw_mem' hPt_ne_Pw
      have hPw_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' (liftInduce P_w0).walk.toSubgraph.edgeSet :=
        havoid_e c_w P_w0 ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ (fun ha _ =>
          hPw0_av _ (by dsimp only [e_forb_w]; rw [dif_pos ha]))
      obtain ⟨L, hcl_L, hu0, hv2, hz_ec⟩ :=
        c4_subdivide_lift_merge_u_B huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
          ht3_ne hw3_ne ht3_odd hw3_odd hcl' ht3_ec' hw3_ec' (liftInduce P_t0) (liftInduce P_w0) L_rest' hperm'
          (by rcases hPt0_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h))
          (by rcases hPw0_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h))
          hPt_no_e1 hPt_no_e2 hPw_no_e2
      exact hfinish_merge_u L' hcl' hbud' ht3_ec' L hcl_L hu0 (Or.inr ⟨hw3_odd, hw3_ec', hv2⟩) hz_ec

/- ### Helper 6: Full `HCC4StepHyp` Proof & `erdos_583_R2_H1_of_C3_C5` -/

/-- **Unconditional Proof of `HCC4StepHyp` (`hcC4StepHyp_proved`):**
Discharges ALL 5 branches of `bpC4Graph` (`E_full.card = 0`, `E_full.card = 1` slack, `E_full.card = 3`
double-merge, `E_full = {c_12}` Case A2/A1/A0, and `1 ≤ E_full.card ≤ 2` Type 1/2 single-merge)
strictly from `hconn, hΔ, hnC1, hnC2, hnC5d2, hnC3, hC4, hnR2, hIH`! -/
theorem hcC4StepHyp_proved : C3HalfCleanMasterSkeleton.HCC4StepHyp := by
  classical
  intro n G _ hconn hΔ _ _ hnC1 hnC2 hnC5d2 hnC3 hC4 B₀ hB₀ hnR2 hIH
  obtain ⟨u, v, t₁, t₂, t₃, w₁, w₂, w₃, huv, hdeg_u, hdeg_v, hNu, hNv, hnt, hnw, htw, he12⟩ := hC4
  -- Deduce `t₁ ≠ t₂`, `w₁ ≠ w₂`, and distinctness facts:
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne,
    ht1t3, ht2t3, hw1w3, hw2w3⟩ := c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have ht₁₂ : t₁ ≠ t₂ := by
    intro h; subst h
    have hc := G.card_neighborFinset_eq_degree u
    rw [hNu, hdeg_u] at hc
    have hle : ({v, t₁, t₁, t₃} : Finset (Fin n)).card ≤ 3 := by
      have : ({v, t₁, t₁, t₃} : Finset (Fin n)) = {v, t₁, t₃} := by ext x; simp
      rw [this]
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
    omega
  have hw₁₂ : w₁ ≠ w₂ := by
    intro h; subst h
    have hc := G.card_neighborFinset_eq_degree v
    rw [hNv, hdeg_v] at hc
    have hle : ({u, w₁, w₁, w₃} : Finset (Fin n)).card ≤ 3 := by
      have : ({u, w₁, w₁, w₃} : Finset (Fin n)) = {u, w₁, w₃} := by ext x; simp
      rw [this]
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
    omega
  -- Deduce `hR2_u` and `hR2_v` from `hnR2 : ¬ HasRule2 G B₀`!
  have hR2_u : ¬ (u ∉ B₀ ∧ Even (G.degree t₃)) := by
    rintro ⟨huB, ht3_ev⟩
    apply hnR2
    refine ⟨u, hdeg_u, huB, ?_⟩
    have hsub : ({v, t₃} : Finset (Fin n)) ⊆ (G.neighborFinset u).filter (fun w => Even (G.degree w)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact ⟨huv, by rw [hdeg_v]; exact ⟨2, rfl⟩⟩
      · exact ⟨hut₃, ht3_ev⟩
    calc 2 = ({v, t₃} : Finset (Fin n)).card := (Finset.card_pair ht3_ne.2.symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hR2_v : ¬ (v ∉ B₀ ∧ Even (G.degree w₃)) := by
    rintro ⟨hvB, hw3_ev⟩
    apply hnR2
    refine ⟨v, hdeg_v, hvB, ?_⟩
    have hsub : ({u, w₃} : Finset (Fin n)) ⊆ (G.neighborFinset v).filter (fun w => Even (G.degree w)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact ⟨huv.symm, by rw [hdeg_u]; exact ⟨2, rfl⟩⟩
      · exact ⟨hvw₃, hw3_ev⟩
    calc 2 = ({u, w₃} : Finset (Fin n)).card := (Finset.card_pair hw3_ne.1.symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  -- Helper: given ANY valid `bpC4Graph` orientation `(u', v', ...)`, every component satisfies `HalfCleanExc`!
  have hcomp_hc_of_bp : ∀ {u' v' t1' t2' t3' w1' w2' w3' : Fin n}
      (huv' : G.Adj u' v') (hdu' : G.degree u' = 4) (hdv' : G.degree v' = 4)
      (hNu' : G.neighborFinset u' = {v', t1', t2', t3'}) (hNv' : G.neighborFinset v' = {u', w1', w2', w3'})
      (hnt' : ¬ G.Adj t1' t2') (hnw' : ¬ G.Adj w1' w2')
      (htw' : t3' ≠ w3') (he12' : s(t1', t2') ≠ s(w1', w2')) (ht12' : t1' ≠ t2') (hw12' : w1' ≠ w2')
      (c : (bpC4Graph G u' v' t1' t2' w1' w2' ht12' hw12').ConnectedComponent),
      C3HalfCleanMasterSkeleton.HalfCleanExc ((bpC4Graph G u' v' t1' t2' w1' w2' ht12' hw12').induce
        {x | (bpC4Graph G u' v' t1' t2' w1' w2' ht12' hw12').connectedComponentMk x = c}) := by
    intro u' v' t1' t2' t3' w1' w2' w3' huv' hdu' hdv' hNu' hNv' hnt' hnw' htw' he12' ht12' hw12' c
    let G1 := bpC4Graph G u' v' t1' t2' w1' w2' ht12' hw12'
    let Sc := {x : {z : Fin n // z ≠ u' ∧ z ≠ v'} | G1.connectedComponentMk x = c}
    let Hc := G1.induce Sc
    let m := Fintype.card Sc
    have hm_lt : m < n := by
      have h1 : Fintype.card Sc ≤ Fintype.card {z : Fin n // z ≠ u' ∧ z ≠ v'} :=
        Fintype.card_subtype_le _
      have h2 : Fintype.card {z : Fin n // z ≠ u' ∧ z ≠ v'} < Fintype.card (Fin n) :=
        Fintype.card_subtype_lt (x := u') (fun h => h.1 rfl)
      rw [Fintype.card_fin] at h2; omega
    let e := Fintype.equivFin Sc
    let Hfin : SimpleGraph (Fin m) := SimpleGraph.comap e.symm Hc
    let iso : Hfin ≃g Hc := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
    have hHc_conn : Hc.Connected := connected_induce_component c
    have hHfin_conn : Hfin.Connected := by
      obtain ⟨x0, hx0⟩ := c.exists_rep
      have : Nonempty (Fin m) := ⟨iso.symm ⟨x0, hx0⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := hHc_conn (iso a) (iso b)
      exact iso.reachable_iff.mp w.reachable
    have hdeg_G1 := bpC4Graph_degree_eq huv' hdu' hdv' hNu' hNv' hnt' hnw' htw' he12' ht12' hw12'
    have hHc_Δ : ∀ x : Sc, Hc.degree x ≤ 5 := fun x => by
      rw [degree_induce_component c x]
      have hd := hdeg_G1 x.1
      have h5 := hΔ x.1.1
      omega
    have hHfin_Δ : ∀ x : Fin m, Hfin.degree x ≤ 5 := fun x => by
      rw [← iso.degree_eq x]; exact hHc_Δ (iso x)
    exact C3HalfCleanMasterSkeleton.halfCleanExc_of_iso iso (hIH m hm_lt Hfin hHfin_conn hHfin_Δ)
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let B₀' : Finset {z : Fin n // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z =>
    if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
    else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
    else z.1 ∈ B₀)
  let S_of (c : G'.ConnectedComponent) : Set {z : Fin n // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let H_of (c : G'.ConnectedComponent) := G'.induce (S_of c)
  let B₀_of (c : G'.ConnectedComponent) : Finset (S_of c) := Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀')
  let E_full : Finset G'.ConnectedComponent :=
    Finset.univ.filter (fun c => C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c))
  have hcomp_hc : ∀ c : G'.ConnectedComponent, C3HalfCleanMasterSkeleton.HalfCleanExc (H_of c) :=
    hcomp_hc_of_bp huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  let c_t : G'.ConnectedComponent := G'.connectedComponentMk ⟨t₃, ht3_ne⟩
  let c_w : G'.ConnectedComponent := G'.connectedComponentMk ⟨w₃, hw3_ne⟩
  let c_t1 : G'.ConnectedComponent := G'.connectedComponentMk ⟨t₁, ht1_ne⟩
  let c_w1 : G'.ConnectedComponent := G'.connectedComponentMk ⟨w₁, hw1_ne⟩
  -- Every `c ∈ E_full` belongs to `{c_t, c_w, c_t1}` (by `c4_exc_comp_class`), so `E_full.card ≤ 3`!
  have hE_class : ∀ c ∈ E_full,
      (c = c_t ∧ Odd (G.degree t₃)) ∨ (c = c_w ∧ Odd (G.degree w₃)) ∨
      (c = c_t1 ∧ c = c_w1 ∧ ¬ C3BPReductions.IsK3 (H_of c)) := by
    intro c hc
    simp only [E_full, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases c4_exc_comp_class hconn hnC1 hnC2 hnC5d2 hnC3 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ c hc.1 with
      h1 | h2 | ⟨h3a, h3b, h3c⟩
    · exact Or.inl ⟨(h1 ht3_ne).1.symm, (h1 ht3_ne).2⟩
    · exact Or.inr (Or.inl ⟨(h2 hw3_ne).1.symm, (h2 hw3_ne).2⟩)
    · exact Or.inr (Or.inr ⟨(h3a ht1_ne).symm, (h3b hw1_ne).symm, h3c⟩)
  have hE_sub : E_full ⊆ {c_t, c_w, c_t1} := fun c hc => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hE_class c hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hE_le3 : E_full.card ≤ 3 :=
    (Finset.card_le_card hE_sub).trans
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp))))
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := by
    intro z hz
    simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hd := hdeg_G' z
    change ((G'.degree z + if z.1 = t₃ then 1 else 0) + if z.1 = w₃ then 1 else 0) = G.degree z.1 at hd
    by_cases h1 : z.1 = t₃
    · rw [if_pos h1] at hz hd; rw [if_neg (h1 ▸ htw), add_zero] at hd; rw [h1] at hd
      obtain ⟨k, hk⟩ := hz.1; exact ⟨k, by omega⟩
    · rw [if_neg h1] at hz hd; rw [add_zero] at hd
      by_cases h2 : z.1 = w₃
      · rw [if_pos h2] at hz hd; rw [h2] at hd
        obtain ⟨k, hk⟩ := hz.1; exact ⟨k, by omega⟩
      · rw [if_neg h2] at hz hd; rw [add_zero] at hd; rw [hd]; exact hB₀ z.1 hz
  -- **BRANCH 1 (`E_full.card = 0`):**
  by_cases hE0 : E_full.card = 0
  · have hL_ex : ∀ c : G'.ConnectedComponent, ∃ Lc, IsCleanDecomp (H_of c) Lc ∧
        2 * (B₀_of c ∩ evenSupport (H_of c) Lc).card ≤
          (B₀_of c).card + (if C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c) then 1 else 0) := fun c =>
      hcomp_hc c (B₀_of c) (fun x hx => by
        simp only [B₀_of, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [degree_induce_component c x]; exact hB0'_ev x.1 hx)
    choose L_of hL_cl hL_bud using hL_ex
    obtain ⟨L', hcl', _, _, hbud'⟩ := c4_assemble_from_lists G' B₀' hB0'_ev L_of hL_cl hL_bud
    have hbud'' : 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + E_full.card := hbud'
    rw [hE0, add_zero] at hbud''
    exact C5HalfCleanCore.halfClean_C4_lift huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀ hR2_u hR2_v hcl' hbud''
  -- **BRANCH 2 (`E_full.card = 1` AND slack):**
  by_cases hslack1 : E_full.card = 1 ∧ ((u ∈ B₀ ∧ Even (G.degree t₃) ∧ t₃ ∉ B₀) ∨ (v ∈ B₀ ∧ Even (G.degree w₃) ∧ w₃ ∉ B₀))
  · have hL_ex : ∀ c : G'.ConnectedComponent, ∃ Lc, IsCleanDecomp (H_of c) Lc ∧
        2 * (B₀_of c ∩ evenSupport (H_of c) Lc).card ≤
          (B₀_of c).card + (if C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c) then 1 else 0) := fun c =>
      hcomp_hc c (B₀_of c) (fun x hx => by
        simp only [B₀_of, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [degree_induce_component c x]; exact hB0'_ev x.1 hx)
    choose L_of hL_cl hL_bud using hL_ex
    obtain ⟨L', hcl', _, _, hbud'⟩ := c4_assemble_from_lists G' B₀' hB0'_ev L_of hL_cl hL_bud
    have hbud'' : 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + E_full.card := hbud'
    obtain ⟨Q, L₂, hcl, _, _, _, hu_ec, hv_ec, hz_ec⟩ :=
      C5HalfCleanCore.bp_C4_clean_lift huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hcl'
    have hbg := (c4_budget_general huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀ hR2_u hR2_v hcl'
      (fun ht3 => by
        have h := hu_ec ht3
        by_cases hp : Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2
        · rw [if_pos hp] at h; exact Or.inr ⟨hp.1, hp.2, h⟩
        · rw [if_neg hp] at h; exact Or.inl h)
      (fun hw3 => by
        have h := hv_ec hw3
        by_cases hp : Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2
        · rw [if_pos hp] at h; exact Or.inr ⟨hp.1, hp.2, h⟩
        · rw [if_neg hp] at h; exact Or.inl h)
      hz_ec).2 ht3_ne hw3_ne
    change 2 * (B₀ ∩ evenSupport G (Q :: L₂)).card + B₀'.card + _ + _ + _ + _ ≤ 2 * (B₀' ∩ evenSupport G' L').card + B₀.card at hbg
    rcases hslack1.2 with hs | hs
    · rw [if_pos hs] at hbg; exact ⟨Q :: L₂, hcl, by omega⟩
    · rw [if_pos hs] at hbg; exact ⟨Q :: L₂, hcl, by omega⟩
  -- **BRANCH 3 (`E_full.card = 3`):** Double-merge (`c_t`, `c_w`, `c_t1` pairwise distinct!)
  by_cases hE3 : E_full.card = 3
  · have hE_eq : E_full = {c_t, c_w, c_t1} := by
      have hle : ({c_t, c_w, c_t1} : Finset G'.ConnectedComponent).card ≤ 3 :=
        (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
      exact Finset.eq_of_subset_of_card_le hE_sub (by omega)
    have h3_card : ({c_t, c_w, c_t1} : Finset G'.ConnectedComponent).card = 3 := by rw [← hE_eq]; exact hE3
    have hct_ne_cw : c_t ≠ c_w := fun h => by
      rw [h] at h3_card
      have : ({c_w, c_w, c_t1} : Finset G'.ConnectedComponent).card ≤ 2 := by
        have : ({c_w, c_w, c_t1} : Finset G'.ConnectedComponent) = {c_w, c_t1} := by ext x; simp
        rw [this]; exact (Finset.card_insert_le ..).trans (by simp)
      omega
    have hct_ne_ct1 : c_t ≠ c_t1 := fun h => by
      rw [h] at h3_card
      have : ({c_t1, c_w, c_t1} : Finset G'.ConnectedComponent).card ≤ 2 := by
        have : ({c_t1, c_w, c_t1} : Finset G'.ConnectedComponent) = {c_w, c_t1} := by ext x; simp [or_comm]
        rw [this]; exact (Finset.card_insert_le ..).trans (by simp)
      omega
    have hcw_ne_ct1 : c_w ≠ c_t1 := fun h => by
      rw [h] at h3_card
      have : ({c_t, c_t1, c_t1} : Finset G'.ConnectedComponent).card ≤ 2 := by
        have : ({c_t, c_t1, c_t1} : Finset G'.ConnectedComponent) = {c_t, c_t1} := by ext x; simp
        rw [this]; exact (Finset.card_insert_le ..).trans (by simp)
      omega
    have hct_mem : c_t ∈ E_full := by rw [hE_eq]; simp
    have hcw_mem : c_w ∈ E_full := by rw [hE_eq]; simp
    have hct1_mem : c_t1 ∈ E_full := by rw [hE_eq]; simp
    have ht3_odd : Odd (G.degree t₃) := by
      rcases hE_class c_t hct_mem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
      · exact h
      · exact absurd h hct_ne_cw
      · exact absurd h hct_ne_ct1
    have hw3_odd : Odd (G.degree w₃) := by
      rcases hE_class c_w hcw_mem with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩
      · exact absurd h.symm hct_ne_cw
      · exact h
      · exact absurd h hcw_ne_ct1
    have hcw1_eq : c_t1 = c_w1 := by
      rcases hE_class c_t1 hct1_mem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
      · exact absurd h.symm hct_ne_ct1
      · exact absurd h.symm hcw_ne_ct1
      · exact h
    have hct_f : C3HalfCleanMasterSkeleton.IsExcFull (H_of c_t) (B₀_of c_t) := (Finset.mem_filter.mp hct_mem).2
    have hcw_f : C3HalfCleanMasterSkeleton.IsExcFull (H_of c_w) (B₀_of c_w) := (Finset.mem_filter.mp hcw_mem).2
    let t3c : S_of c_t := ⟨⟨t₃, ht3_ne⟩, rfl⟩
    let w3c : S_of c_w := ⟨⟨w₃, hw3_ne⟩, rfl⟩
    have ht3c_ev : Even ((H_of c_t).degree t3c) := by
      have hd := hdeg_G' ⟨t₃, ht3_ne⟩
      change ((G'.degree ⟨t₃, ht3_ne⟩ + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at hd
      rw [if_pos rfl, if_neg htw, add_zero, ← degree_induce_component c_t t3c] at hd
      obtain ⟨k, hk⟩ := ht3_odd
      exact even_degree_of_eq (H_of c_t) t3c (by omega : (G'.induce {x | G'.connectedComponentMk x = c_t}).degree t3c = 2 * k) ⟨k, by omega⟩
    have hw3c_ev : Even ((H_of c_w).degree w3c) := by
      have hd := hdeg_G' ⟨w₃, hw3_ne⟩
      change ((G'.degree ⟨w₃, hw3_ne⟩ + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at hd
      rw [if_neg htw.symm, if_pos rfl, add_zero, ← degree_induce_component c_w w3c] at hd
      obtain ⟨k, hk⟩ := hw3_odd
      exact even_degree_of_eq (H_of c_w) w3c (by omega : (G'.induce {x | G'.connectedComponentMk x = c_w}).degree w3c = 2 * k) ⟨k, by omega⟩
    have huB : u ∈ B₀ := by
      have hm : t3c ∈ B₀_of c_t := by rw [hct_f.2]; simp [C3HalfCleanMasterSkeleton.evenVerts, ht3c_ev]
      simp only [B₀_of, B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hm
      change (if t₃ = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀ else if t₃ = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀ else t₃ ∈ B₀) at hm
      rw [if_pos rfl] at hm; exact hm.2
    have hvB : v ∈ B₀ := by
      have hm : w3c ∈ B₀_of c_w := by rw [hcw_f.2]; simp [C3HalfCleanMasterSkeleton.evenVerts, hw3c_ev]
      simp only [B₀_of, B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hm
      change (if w₃ = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀ else if w₃ = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀ else w₃ ∈ B₀) at hm
      rw [if_neg htw.symm, if_pos rfl] at hm; exact hm.2
    obtain ⟨L_ct, hcl_ct, hec_t, _, hbud_ct⟩ :=
      exc_c4_pick_even_hit (isBPException_iff_c5IsExcGraph.mp hct_f.1) ht3c_ev none (fun _ h => by cases h)
    obtain ⟨L_cw, hcl_cw, hec_w, _, hbud_cw⟩ :=
      exc_c4_pick_even_hit (isBPException_iff_c5IsExcGraph.mp hcw_f.1) hw3c_ev none (fun _ h => by cases h)
    obtain ⟨P_t0, _, hPt0_end, hperm_t⟩ := extract_piece_ending_at (L := L_ct) (w := t3c) (by omega)
    obtain ⟨P_w0, _, hPw0_end, hperm_w⟩ := extract_piece_ending_at (L := L_cw) (w := w3c) (by omega)
    have hL_def_ex : ∀ c : G'.ConnectedComponent, ∃ Lc, IsCleanDecomp (H_of c) Lc ∧
        2 * (B₀_of c ∩ evenSupport (H_of c) Lc).card ≤
          (B₀_of c).card + (if C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c) then 1 else 0) := fun c =>
      hcomp_hc c (B₀_of c) (fun x hx => by
        simp only [B₀_of, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [degree_induce_component c x]; exact hB0'_ev x.1 hx)
    choose L_def hL_def_cl hL_def_bud using hL_def_ex
    let L_of : ∀ c : G'.ConnectedComponent, List (PathPiece (H_of c)) := fun c =>
      if h1 : c = c_t then h1 ▸ L_ct
      else if h2 : c = c_w then h2 ▸ L_cw
      else L_def c
    have hL_cl : ∀ c, IsCleanDecomp (H_of c) (L_of c) := fun c => by
      by_cases h1 : c = c_t
      · subst h1; dsimp only [L_of]; rw [dif_pos rfl]; exact hcl_ct
      · by_cases h2 : c = c_w
        · subst h2; dsimp only [L_of]; rw [dif_neg h1, dif_pos rfl]; exact hcl_cw
        · dsimp only [L_of]; rw [dif_neg h1, dif_neg h2]; exact hL_def_cl c
    have hL_bud : ∀ c, 2 * (B₀_of c ∩ evenSupport (H_of c) (L_of c)).card ≤
        (B₀_of c).card + (if C3HalfCleanMasterSkeleton.IsExcFull (H_of c) (B₀_of c) then 1 else 0) := fun c => by
      by_cases h1 : c = c_t
      · subst h1; dsimp only [L_of]; rw [dif_pos rfl, if_pos hct_f, hct_f.2]
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C3HalfCleanMasterSkeleton.evenVerts (H_of c_t)) (s₂ := evenSupport (H_of c_t) L_ct))
        omega
      · by_cases h2 : c = c_w
        · subst h2; dsimp only [L_of]; rw [dif_neg h1, dif_pos rfl, if_pos hcw_f, hcw_f.2]
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C3HalfCleanMasterSkeleton.evenVerts (H_of c_w)) (s₂ := evenSupport (H_of c_w) L_cw))
          omega
        · dsimp only [L_of]; rw [dif_neg h1, dif_neg h2]; exact hL_def_bud c
    obtain ⟨L', hcl', hend', hmem', hbud'⟩ := c4_assemble_from_lists G' B₀' hB0'_ev L_of hL_cl hL_bud
    have hbud'' : 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + E_full.card := hbud'
    have hPt_mem' : liftInduce P_t0 ∈ L' := hmem' c_t P_t0 (by
      dsimp only [L_of]; rw [dif_pos rfl]; exact hperm_t.mem_iff.mpr (List.mem_cons_self ..))
    have hPw_mem' : liftInduce P_w0 ∈ L' := hmem' c_w P_w0 (by
      dsimp only [L_of]; rw [dif_neg hct_ne_cw.symm, dif_pos rfl]; exact hperm_w.mem_iff.mpr (List.mem_cons_self ..))
    have hPt_ne_Pw : liftInduce P_t0 ≠ liftInduce P_w0 := fun heq => by
      have hfst : P_t0.fst.1 = P_w0.fst.1 := congrArg PathPiece.fst heq
      exact hct_ne_cw (P_t0.fst.2.symm.trans (by rw [hfst]; exact P_w0.fst.2))
    have hperm_extract : ∀ {M : List (PathPiece G')} {a : PathPiece G'}, a ∈ M → ∃ R, M.Perm (a :: R) := by
      intro M a ha; induction M with
      | nil => cases ha
      | cons x xs ih =>
        rcases List.mem_cons.mp ha with rfl | hm
        · exact ⟨xs, List.Perm.refl _⟩
        · obtain ⟨R, hR⟩ := ih hm; exact ⟨x :: R, (List.Perm.cons x hR).trans (List.Perm.swap a x R)⟩
    obtain ⟨L1, hp1⟩ := hperm_extract hPt_mem'
    have hPw_in1 : liftInduce P_w0 ∈ L1 := by
      rcases List.mem_cons.mp (hp1.mem_iff.mp hPw_mem') with h | h
      · exact absurd h.symm hPt_ne_Pw
      · exact h
    obtain ⟨L_rest', hp2⟩ := hperm_extract hPw_in1
    have hperm' : L'.Perm (liftInduce P_t0 :: liftInduce P_w0 :: L_rest') := hp1.trans (List.Perm.cons _ hp2)
    have ht3_ec' : endCount L' ⟨t₃, ht3_ne⟩ = 2 := by
      rw [hend' c_t t3c]; dsimp only [L_of]; rw [dif_pos rfl]; exact hec_t
    have hw3_ec' : endCount L' ⟨w₃, hw3_ne⟩ = 2 := by
      rw [hend' c_w w3c]; dsimp only [L_of]; rw [dif_neg hct_ne_cw.symm, dif_pos rfl]; exact hec_w
    have havoid_comp : ∀ (c : G'.ConnectedComponent) (P : PathPiece (H_of c)) (a b : {z : Fin n // z ≠ u ∧ z ≠ v}),
        G'.connectedComponentMk a ≠ c →
        s(a.1, b.1) ∉ Sym2.map Subtype.val '' (liftInduce P).walk.toSubgraph.edgeSet := by
      intro c P a b hne hmem
      rcases hmem with ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      have h1 : s(x, y) ∈ (liftInduce P).walk.edges := by rwa [SimpleGraph.Walk.mem_edges_toSubgraph] at he'
      simp only [liftInduce, PathPiece.map, SimpleGraph.Walk.edges_map, List.mem_map] at h1
      rcases h1 with ⟨e0, _, he0eq⟩
      induction e0 using Sym2.ind with | _ x0 y0 =>
      simp only [Sym2.map_mk] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨_, hy⟩
      · rcases Sym2.eq_iff.mp he0eq with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact hne (by have : a = x0.1 := Subtype.ext (hx.symm.trans (congrArg Subtype.val h1'.symm)); rw [this]; exact x0.2)
        · exact hne (by have : a = y0.1 := Subtype.ext (hx.symm.trans (congrArg Subtype.val h2'.symm)); rw [this]; exact y0.2)
      · rcases Sym2.eq_iff.mp he0eq with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact hne (by have : a = y0.1 := Subtype.ext (hy.symm.trans (congrArg Subtype.val h2'.symm)); rw [this]; exact y0.2)
        · exact hne (by have : a = x0.1 := Subtype.ext (hy.symm.trans (congrArg Subtype.val h1'.symm)); rw [this]; exact x0.2)
    have hvdisj : ∀ z, z ∈ (liftInduce P_t0).walk.support → z ∉ (liftInduce P_w0).walk.support := by
      intro z hzt hzw
      simp only [liftInduce, PathPiece.map, SimpleGraph.Walk.support_map, List.mem_map] at hzt hzw
      rcases hzt with ⟨zt, _, rfl⟩; rcases hzw with ⟨zw, _, hzeq⟩
      have h1 : zw.1 = zt.1 := hzeq
      exact hct_ne_cw (zt.2.symm.trans (by rw [← h1]; exact zw.2))
    obtain ⟨L, hcl_L, hu0, hv0, hz_ec⟩ :=
      c4_subdivide_lift_double_merge huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
        ht3_ne hw3_ne ht3_odd hw3_odd hcl' ht3_ec' hw3_ec' (liftInduce P_t0) (liftInduce P_w0) L_rest' hperm'
        (by rcases hPt0_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h))
        (by rcases hPw0_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h))
        (havoid_comp c_t P_t0 ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ hct_ne_ct1.symm)
        (havoid_comp c_t P_t0 ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ (by change c_w1 ≠ c_t; rw [← hcw1_eq]; exact hct_ne_ct1.symm))
        (havoid_comp c_w P_w0 ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ hcw_ne_ct1.symm)
        (havoid_comp c_w P_w0 ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ (by change c_w1 ≠ c_w; rw [← hcw1_eq]; exact hcw_ne_ct1.symm))
        hvdisj
    have hbg := (c4_budget_general huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀ hR2_u hR2_v hcl'
      (fun _ => Or.inl hu0) (fun _ => Or.inl hv0) hz_ec).2 ht3_ne hw3_ne
    change 2 * (B₀ ∩ evenSupport G L).card + B₀'.card + _ + _ + _ + _ ≤ 2 * (B₀' ∩ evenSupport G' L').card + B₀.card at hbg
    rw [if_pos ⟨huB, ht3_odd, ht3_ec', hu0⟩, if_pos ⟨hvB, hw3_odd, hw3_ec', hv0⟩] at hbg
    exact ⟨L, hcl_L, by omega⟩
  -- **NOW `1 ≤ E_full.card ≤ 2`!**
  have hE_le2 : E_full.card ≤ 2 := by omega
  have hE_pos : 0 < E_full.card := by omega
  -- **BRANCH 4 (`E_full = {c_t1}` AND `c_w1 = c_t1`):** Case A2/A1/A0!
  by_cases hCaseA : E_full = {c_t1} ∧ c_w1 = c_t1
  · have hE1 : E_full.card = 1 := by rw [hCaseA.1, Finset.card_singleton]
    have hno_slack_u : ¬ (u ∈ B₀ ∧ Even (G.degree t₃) ∧ t₃ ∉ B₀) := fun h => hslack1 ⟨hE1, Or.inl h⟩
    have hno_slack_v : ¬ (v ∈ B₀ ∧ Even (G.degree w₃) ∧ w₃ ∉ B₀) := fun h => hslack1 ⟨hE1, Or.inr h⟩
    have hct1_mem : c_t1 ∈ E_full := by rw [hCaseA.1]; simp
    have hct1_f : C3HalfCleanMasterSkeleton.IsExcFull (H_of c_t1) (B₀_of c_t1) := (Finset.mem_filter.mp hct1_mem).2
    have hK5_or : C5HalfCleanCore.IsK5 (H_of c_t1) ∨ C5HalfCleanCore.IsK5MinusE (H_of c_t1) := by
      rcases isBPException_iff_c5IsExcGraph.mp hct1_f.1 with hK3 | hK5 | hK5e
      · exfalso
        exact c4_k3_not_both_ve hnC5d2 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ c_t1
          ⟨hK3.1, hK3.2⟩ (fun _ => rfl) (fun _ => hCaseA.2)
      · exact Or.inl hK5
      · exact Or.inr hK5e
    exact c4_caseA_solve hconn huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀
      hR2_u hR2_v hno_slack_u hno_slack_v c_t1 (fun _ => rfl) (fun _ => hCaseA.2) hK5_or
      (fun x hx => by
        have hx' : Even ((H_of c_t1).degree x) := by
          have hEq : (G'.induce {z | G'.connectedComponentMk z = c_t1}).degree x = (H_of c_t1).degree x :=
            degree_eq_fintype (H_of c_t1) x _ _
          rw [← hEq]; exact hx
        have hm : x ∈ B₀_of c_t1 := by rw [hct1_f.2]; simp [C3HalfCleanMasterSkeleton.evenVerts, hx']
        exact (Finset.mem_filter.mp hm).2)
      (fun c' _ => hcomp_hc c')
      (fun c' hc' hfull => hc' (Finset.mem_singleton.mp (hCaseA.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c', hfull⟩)))
  -- **BRANCH 5 (`1 ≤ E_full.card ≤ 2`, NOT Case A):** Find Type 1 or Type 2 component NOT containing both `e₁, e₂`!
  · have hex_T12 : ∃ c ∈ E_full,
        ((c = c_t ∧ Odd (G.degree t₃)) ∨ (c = c_w ∧ Odd (G.degree w₃))) ∧ ¬ (c_t1 = c ∧ c_w1 = c) := by
      obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hE_pos
      by_cases hboth : c_t1 = c0 ∧ c_w1 = c0
      · have hne_sing : E_full ≠ {c0} := fun h => hCaseA ⟨by rw [h, hboth.1], hboth.2.trans hboth.1.symm⟩
        have hgt1 : 1 < E_full.card := by
          by_contra hle1
          have h1 : E_full.card = 1 := by omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
          have : c0 = a := Finset.mem_singleton.mp (ha ▸ hc0)
          exact hne_sing (this ▸ ha)
        obtain ⟨c1, hc1, hne10⟩ := Finset.exists_mem_ne hgt1 c0
        have hnotb1 : ¬ (c_t1 = c1 ∧ c_w1 = c1) := fun h => hne10 (h.1.symm.trans hboth.1)
        rcases hE_class c1 hc1 with h1 | h2 | ⟨h3a, h3b, _⟩
        · exact ⟨c1, hc1, Or.inl h1, hnotb1⟩
        · exact ⟨c1, hc1, Or.inr h2, hnotb1⟩
        · exact absurd ⟨h3a.symm, h3b.symm⟩ hnotb1
      · rcases hE_class c0 hc0 with h1 | h2 | ⟨h3a, h3b, _⟩
        · exact ⟨c0, hc0, Or.inl h1, hboth⟩
        · exact ⟨c0, hc0, Or.inr h2, hboth⟩
        · exact absurd ⟨h3a.symm, h3b.symm⟩ hboth
    -- Helper: invoke `c4_step_type1` in the swapped `(v, u, w₁, w₂, w₃, t₁, t₂, t₃)` orientation!
    have hrun_swapped : ∀ (hcw_mem : c_w ∈ E_full) (hw3_odd : Odd (G.degree w₃))
        (hnot_b : ¬ (c_t1 = c_w ∧ c_w1 = c_w))
        (hno_e1 : c_t = c_w ∧ Odd (G.degree t₃) → c_t1 ≠ c_w),
        ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
      intro hcw_mem hw3_odd hnot_b hno_e1
      let G'_sw := bpC4Graph G v u w₁ w₂ t₁ t₂ hw₁₂ ht₁₂
      let hSw_iso : G' ≃g G'_sw :=
        { toEquiv :=
            { toFun := fun z => ⟨z.1, z.2.2, z.2.1⟩
              invFun := fun z => ⟨z.1, z.2.2, z.2.1⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
          map_rel_iff' := fun {a b} => by
            change (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(w₁, w₂) ∨ s(a.1, b.1) = s(t₁, t₂)) ↔
              (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(t₁, t₂) ∨ s(a.1, b.1) = s(w₁, w₂))
            exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
              fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩ }
      have hmk_iff : ∀ a b : {z : Fin n // z ≠ u ∧ z ≠ v},
          G'_sw.connectedComponentMk (hSw_iso a) = G'_sw.connectedComponentMk (hSw_iso b) ↔
          G'.connectedComponentMk a = G'.connectedComponentMk b := fun a b =>
        ⟨fun h => ConnectedComponent.sound (hSw_iso.reachable_iff.mp (ConnectedComponent.exact h)),
         fun h => ConnectedComponent.sound (hSw_iso.reachable_iff.mpr (ConnectedComponent.exact h))⟩
      -- Map `G'_sw.ConnectedComponent ≃ G'.ConnectedComponent` preserving `IsExcFull`!
      let B₀'_sw : Finset {z : Fin n // z ≠ v ∧ z ≠ u} := Finset.univ.filter (fun z =>
        if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else z.1 ∈ B₀)
      have hexc_sw_iff : ∀ c' : G'_sw.ConnectedComponent,
          ∃ c0 : G'.ConnectedComponent,
            (∀ y : {z : Fin n // z ≠ v ∧ z ≠ u}, G'_sw.connectedComponentMk y = c' ↔ G'.connectedComponentMk (hSw_iso.symm y) = c0) ∧
            (C3HalfCleanMasterSkeleton.IsExcFull
              (G'_sw.induce {x | G'_sw.connectedComponentMk x = c'})
              (Finset.univ.filter (fun x : {x | G'_sw.connectedComponentMk x = c'} => x.1 ∈ B₀'_sw)) ↔
             C3HalfCleanMasterSkeleton.IsExcFull (H_of c0) (B₀_of c0)) := by
        intro c'
        obtain ⟨y0, hy0⟩ := c'.exists_rep
        let c0 := G'.connectedComponentMk (hSw_iso.symm y0)
        have hiff : ∀ y : {z : Fin n // z ≠ v ∧ z ≠ u},
            G'_sw.connectedComponentMk y = c' ↔ G'.connectedComponentMk (hSw_iso.symm y) = c0 := fun y => by
          rw [← hy0]
          exact ⟨fun h => ConnectedComponent.sound (hSw_iso.symm.reachable_iff.mpr (ConnectedComponent.exact h)),
            fun h => ConnectedComponent.sound (hSw_iso.symm.reachable_iff.mp (ConnectedComponent.exact h))⟩
        let iso' : G'_sw.induce {x | G'_sw.connectedComponentMk x = c'} ≃g H_of c0 :=
          { toEquiv :=
              { toFun := fun y => ⟨hSw_iso.symm y.1, (hiff y.1).mp y.2⟩
                invFun := fun x => ⟨hSw_iso x.1, (hiff (hSw_iso x.1)).mpr (by rw [hSw_iso.symm_apply_apply]; exact x.2)⟩
                left_inv := fun _ => Subtype.ext (hSw_iso.apply_symm_apply _)
                right_inv := fun _ => Subtype.ext (hSw_iso.symm_apply_apply _) }
            map_rel_iff' := fun {a b} => hSw_iso.symm.map_rel_iff }
        refine ⟨c0, hiff, ?_⟩
        constructor <;> rintro ⟨hexc, hBeq⟩
        · refine ⟨(isBPException_iff_of_iso iso').mp hexc, ?_⟩
          ext x
          have hdeg_x : (H_of c0).degree x =
              (G'_sw.induce {x | G'_sw.connectedComponentMk x = c'}).degree (iso'.symm x) := by
            rw [← SimpleGraph.Iso.degree_eq iso'.symm]
          have hm : iso'.symm x ∈ Finset.univ.filter (fun y : {x | G'_sw.connectedComponentMk x = c'} => y.1 ∈ B₀'_sw) ↔
              iso'.symm x ∈ C3HalfCleanMasterSkeleton.evenVerts (G'_sw.induce {x | G'_sw.connectedComponentMk x = c'}) := by
            rw [hBeq]
          simp only [B₀_of, B₀', B₀'_sw, C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          rw [hdeg_x, ← hm]
          have hv : (iso'.symm x).1.1 = x.1.1 := rfl; rw [hv]
          by_cases h1 : x.1.1 = t₃
          · rw [if_pos h1, if_neg (h1 ▸ htw), if_pos h1]
          · rw [if_neg h1]; by_cases h2 : x.1.1 = w₃
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2, if_neg h1]
        · refine ⟨(isBPException_iff_of_iso iso'.symm).mp hexc, ?_⟩
          ext y
          have hdeg_y : (G'_sw.induce {x | G'_sw.connectedComponentMk x = c'}).degree y = (H_of c0).degree (iso' y) := by
            rw [← SimpleGraph.Iso.degree_eq iso']
          have hm : iso' y ∈ B₀_of c0 ↔ iso' y ∈ C3HalfCleanMasterSkeleton.evenVerts (H_of c0) := by rw [hBeq]
          simp only [B₀_of, B₀', B₀'_sw, C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          rw [hdeg_y, ← hm]
          have hv : (iso' y).1.1 = y.1.1 := rfl; rw [hv]
          by_cases h1 : y.1.1 = w₃
          · rw [if_pos h1, if_neg (h1 ▸ htw.symm), if_pos h1]
          · rw [if_neg h1]; by_cases h2 : y.1.1 = t₃
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2, if_neg h1]
      have hE_sw_le : (Finset.univ.filter (fun c' : G'_sw.ConnectedComponent =>
          C3HalfCleanMasterSkeleton.IsExcFull
            (G'_sw.induce {x | G'_sw.connectedComponentMk x = c'})
            (Finset.univ.filter (fun x : {x | G'_sw.connectedComponentMk x = c'} => x.1 ∈ B₀'_sw)))).card ≤ 2 := by
        have hle_eq : (Finset.univ.filter (fun c' : G'_sw.ConnectedComponent =>
            C3HalfCleanMasterSkeleton.IsExcFull
              (G'_sw.induce {x | G'_sw.connectedComponentMk x = c'})
              (Finset.univ.filter (fun x : {x | G'_sw.connectedComponentMk x = c'} => x.1 ∈ B₀'_sw)))).card ≤ E_full.card := by
          refine Finset.card_le_card_of_injOn (fun c' => (hexc_sw_iff c').choose) ?_ ?_
          · intro c' hc'
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hexc_sw_iff c').choose_spec.2.mp hc'⟩)
          · intro c1 _ c2 _ heq
            dsimp only at heq
            obtain ⟨y1, hy1⟩ := c1.exists_rep
            have hy1' : G'_sw.connectedComponentMk y1 = c1 := hy1
            have h1 := ((hexc_sw_iff c1).choose_spec.1 y1).mp hy1'
            rw [heq] at h1
            have h2 := ((hexc_sw_iff c2).choose_spec.1 y1).mpr h1
            exact hy1'.symm.trans h2
        omega
      refine c4_step_type1 huv.symm hdeg_v hdeg_u hNv hNu hnw hnt htw.symm he12.symm hw₁₂ ht₁₂ hB₀ hR2_v hR2_u
        (hcomp_hc_of_bp huv.symm hdeg_v hdeg_u hNv hNu hnw hnt htw.symm he12.symm hw₁₂ ht₁₂) hw3_odd
        (fun _ => by
          let c' := G'_sw.connectedComponentMk (hSw_iso ⟨w₃, hw3_ne⟩)
          have hspec := (hexc_sw_iff c').choose_spec
          have hc0_eq : (hexc_sw_iff c').choose = c_w := by
            have h1 := (hspec.1 (hSw_iso ⟨w₃, hw3_ne⟩)).mp rfl
            rw [hSw_iso.symm_apply_apply] at h1
            exact h1.symm
          exact hspec.2.mpr (hc0_eq ▸ (Finset.mem_filter.mp hcw_mem).2))
        hE_sw_le
        (fun _ _ _ ⟨h1, h2⟩ => hnot_b ⟨(hmk_iff ⟨t₁, ht1_ne⟩ ⟨w₃, hw3_ne⟩).mp h2, (hmk_iff ⟨w₁, hw1_ne⟩ ⟨w₃, hw3_ne⟩).mp h1⟩)
        (fun _ _ _ htw_eq ht3_o he1_eq =>
          hno_e1 ⟨(hmk_iff ⟨t₃, ht3_ne⟩ ⟨w₃, hw3_ne⟩).mp htw_eq, ht3_o⟩ ((hmk_iff ⟨t₁, ht1_ne⟩ ⟨w₃, hw3_ne⟩).mp he1_eq))
    rcases hex_T12 with ⟨c, hc_mem, ⟨rfl, ht3_odd⟩ | ⟨rfl, hw3_odd⟩, hnot_b⟩
    · -- `c = c_t ∧ Odd t₃`: check if Subcase 4a has `e₂ ∈ c_t` (if so, swap `u ↔ v`!)
      by_cases hbad : c_w = c_t ∧ Odd (G.degree w₃) ∧ c_w1 = c_t
      · exact hrun_swapped (hbad.1.symm ▸ hc_mem) hbad.2.1 (hbad.1.symm ▸ hnot_b)
          (fun _ h => hnot_b ⟨hbad.1 ▸ h, hbad.2.2⟩)
      · refine c4_step_type1 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀ hR2_u hR2_v
          hcomp_hc ht3_odd (fun _ => (Finset.mem_filter.mp hc_mem).2) hE_le2
          (fun _ _ _ h => hnot_b h)
          (fun _ _ _ hcw_eq hw3_o hcw1_eq => hbad ⟨hcw_eq, hw3_o, hcw1_eq⟩)
    · -- `c = c_w ∧ Odd w₃`: check if `c_t = c_w ∧ Odd t₃ ∧ c_t1 = c_w` (if so, run direct!)
      by_cases hbad : c_t = c_w ∧ Odd (G.degree t₃) ∧ c_t1 = c_w
      · have hct_mem' : c_t ∈ E_full := hbad.1.symm ▸ hc_mem
        refine c4_step_type1 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hB₀ hR2_u hR2_v
          hcomp_hc hbad.2.1 (fun _ => (Finset.mem_filter.mp hct_mem').2) hE_le2
          (fun _ _ _ h => hnot_b ⟨hbad.1 ▸ h.1, hbad.1 ▸ h.2⟩)
          (fun _ _ _ _ _ hcw1_eq => hnot_b ⟨hbad.2.2, hbad.1 ▸ hcw1_eq⟩)
      · exact hrun_swapped hc_mem hw3_odd hnot_b (fun h h1 => hbad ⟨h.1, h.2, h1⟩)

/-- **Master `Erdos583.erdos_583.R2.H1` Bridge (`erdos_583_R2_H1_of_C3_C5`):**
Unconditionally discharges **5 of the 8** contracts of `C3HalfCleanMasterSkeleton.erdos_583_R2_H1_of_steps`
(`HCBaseLeFiveHyp`, `HCRule2StepHyp`, `HCC1StepHyp`, `HCC2StepHyp`, and FULL `HCC4StepHyp`), leaving ONLY
Coworker 1's 3 hooks `(HCC5Deg2StepHyp, HCC3StepHyp, HCC5444StepHyp)` to close `Erdos583.erdos_583.R2.H1`! -/
theorem erdos_583_R2_H1_of_C3_C5
    (hC5d2 : C3HalfCleanMasterSkeleton.HCC5Deg2StepHyp)
    (hC3 : C3HalfCleanMasterSkeleton.HCC3StepHyp)
    (hC5_444 : C3HalfCleanMasterSkeleton.HCC5444StepHyp)
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hΔ : ∀ v : V, B.degree v ≤ 5) :
    PTree B :=
  C3HalfCleanMasterSkeleton.erdos_583_R2_H1_of_steps
    hcBaseLeFiveHyp_proved
    hcRule2StepHyp_proved
    hcC1StepHyp_proved
    hcC2StepHyp_proved
    hC5d2
    hC3
    hcC4StepHyp_proved
    hC5_444
    B h2c hΔ

end Erdos583.C5R2H1Bridge
