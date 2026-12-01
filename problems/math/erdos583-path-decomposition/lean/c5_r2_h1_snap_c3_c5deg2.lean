import C5R2H1Bridge
import C1HCC3
import C1HCC5Deg2

/-!
# Erdős Problem 583 — `R2.H1` Snap-In for `C3` and `C5_deg2` (`C5R2H1SnapC3C5Deg2`)

Imports:
- `C5R2H1Bridge` (discharging `HCBaseLeFiveHyp`, `HCRule2StepHyp`, `HCC1StepHyp`, `HCC2StepHyp`, `HCC4StepHyp`),
- `C1HCC3` (read-only: `Erdos583.C1HCC3.halfClean_C3_lift`),
- `C1HCC5Deg2` (read-only: `Erdos583.C1HCC5.halfClean_C5_deg2_lift`).

Discharges BOTH:
- `hcC3StepHyp_proved : Erdos583.C3HalfCleanMasterSkeleton.HCC3StepHyp`
- `hcC5Deg2StepHyp_proved : Erdos583.C3HalfCleanMasterSkeleton.HCC5Deg2StepHyp`

and exports `erdos_583_R2_H1_of_C5_444`, reducing ALL of `Erdos583.erdos_583.R2.H1`
(`∀ B, IsTwoConnected B → Δ(B) ≤ 5 → PTree B`) to the single remaining hook
`Erdos583.C3HalfCleanMasterSkeleton.HCC5444StepHyp`!
-/

namespace Erdos583.C5R2H1SnapC3C5Deg2

open SimpleGraph
open scoped Classical
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C5R2H1Bridge

/- ### 1. Clean Predicate Bridges (`C3HalfCleanMasterSkeleton` ↔ `C1HCBase`) -/

lemma noRule2_of_not_hasRule2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B₀ : Finset V}
    (hnR2 : ¬ HasRule2 G B₀) :
    Erdos583.C1HCBase.NoRule2 G B₀ := by
  intro v hdv hvB
  by_contra h
  exact hnR2 ⟨v, hdv, hvB, by omega⟩

lemma isExcGraph_iff_isBPException {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] :
    Erdos583.C1HCBase.IsExcGraph H ↔ Erdos583.C3BPComponentAssembly.IsBPException H := by
  rw [isBPException_iff_c5IsExcGraph]
  constructor
  · rintro (hK3 | hK5 | ⟨hc5, o₁, o₂, ho, hnadj, hfull⟩)
    · exact Or.inl ⟨hK3.1, hK3.2⟩
    · exact Or.inr (Or.inl ⟨hK5.1, hK5.2⟩)
    · refine Or.inr (Or.inr ⟨hc5, o₁, o₂, ho, fun u v huv => ?_⟩)
      constructor
      · intro hadj heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnadj hadj
        · exact hnadj hadj.symm
      · exact hfull u v huv
  · rintro (hK3 | hK5 | ⟨hc5, o₁, o₂, ho, hadj⟩)
    · exact Or.inl ⟨hK3.1, hK3.2⟩
    · exact Or.inr (Or.inl ⟨hK5.1, hK5.2⟩)
    · refine Or.inr (Or.inr ⟨hc5, o₁, o₂, ho, fun h => (hadj o₁ o₂ ho).mp h rfl,
        fun u v huv hne => (hadj u v huv).mpr hne⟩)

lemma c1HalfCleanExc_of_c3HalfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (h : HalfCleanExc H) :
    Erdos583.C1HCBase.HalfCleanExc H := by
  intro B₀ hB₀
  obtain ⟨L, hcl, hbud⟩ := h B₀ hB₀
  refine ⟨fun hnot => ?_, ⟨L, hcl, ?_⟩⟩
  · have hnf : ¬ IsExcFull H B₀ := by
      rintro ⟨hexc, hBeq⟩
      apply hnot
      refine ⟨isExcGraph_iff_isBPException.mpr hexc, fun v hv => ?_⟩
      rw [hBeq]
      simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv
    rw [if_neg hnf, add_zero] at hbud
    exact ⟨L, hcl, hbud⟩
  · split_ifs at hbud <;> omega

lemma c1HalfCleanExc_of_hcIH {n : ℕ} (hIH : HC_IH n)
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hlt : Fintype.card W < n)
    (hconn : H.Connected) (hΔ : ∀ w : W, H.degree w ≤ 5) :
    Erdos583.C1HCBase.HalfCleanExc H := by
  let m := Fintype.card W
  let e : W ≃ Fin m := Fintype.equivFin W
  let Hfin : SimpleGraph (Fin m) := SimpleGraph.comap e.symm H
  let iso : Hfin ≃g H := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  have hHfin_conn : Hfin.Connected := by
    obtain ⟨w0⟩ := hconn.nonempty
    have : Nonempty (Fin m) := ⟨iso.symm w0⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hconn (iso a) (iso b)
    exact iso.reachable_iff.mp w.reachable
  have hHfin_Δ : ∀ x : Fin m, Hfin.degree x ≤ 5 := fun x => by
    rw [← iso.degree_eq x]; exact hΔ (iso x)
  exact c1HalfCleanExc_of_c3HalfCleanExc
    (halfCleanExc_of_iso iso (hIH m hlt Hfin hHfin_conn hHfin_Δ))

/- ### 2. Unconditional Proof of `HCC3StepHyp` (from `C1HCC3.halfClean_C3_lift`) -/

theorem hcC3StepHyp_proved : HCC3StepHyp := by
  intro n G _ hconn hΔ _ _ _ _ _ hC3 B₀ hB₀ hnR2 hIH
  obtain ⟨u, v, c₁, c₂, t₃, w₃, huv, hdu, hdv, _, htw, hNu, hNv⟩ := hC3
  have ht₃c₂ : t₃ ≠ c₂ := by
    intro h; subst h
    have hc := G.card_neighborFinset_eq_degree u
    rw [hNu, hdu] at hc
    have hle : ({v, c₁, t₃, t₃} : Finset (Fin n)).card ≤ 3 := by
      have : ({v, c₁, t₃, t₃} : Finset (Fin n)) = {v, c₁, t₃} := by ext x; simp
      rw [this]
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
    omega
  have hc₁w₃ : c₁ ≠ w₃ := by
    intro h; subst h
    have hc := G.card_neighborFinset_eq_degree v
    rw [hNv, hdv] at hc
    have hle : ({u, c₁, c₂, c₁} : Finset (Fin n)).card ≤ 3 := by
      have : ({u, c₁, c₂, c₁} : Finset (Fin n)) = {u, c₁, c₂} := by ext x; simp [or_comm]
      rw [this]
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
    omega
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  have hcomp : ∀ C : G'.ConnectedComponent,
      Erdos583.C1HCBase.HalfCleanExc (G'.induce C.supp) := by
    intro C
    have hlt : Fintype.card C.supp < n := by
      have h1 : Fintype.card C.supp ≤ Fintype.card {z : Fin n // z ≠ u ∧ z ≠ v} :=
        Fintype.card_subtype_le _
      have h2 : Fintype.card {z : Fin n // z ≠ u ∧ z ≠ v} < Fintype.card (Fin n) :=
        Fintype.card_subtype_lt (x := u) (fun h => h.1 rfl)
      rw [Fintype.card_fin] at h2; omega
    have hC_conn : (G'.induce C.supp).Connected := connected_induce_component C
    have hC_Δ : ∀ x : C.supp, (G'.induce C.supp).degree x ≤ 5 := fun x => by
      have hdeg_ind : (G'.induce C.supp).degree x = G'.degree x.1 :=
        (degree_eq_fintype (G'.induce C.supp) x _ _).trans (degree_induce_component C x)
      have hdeg_le : G'.degree x.1 ≤ G.degree x.1.1 :=
        bpC3Graph_degree_le huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ x.1
      have h5 : G.degree x.1.1 ≤ 5 := hΔ x.1.1
      omega
    exact c1HalfCleanExc_of_hcIH hIH (G'.induce C.supp) hlt hC_conn hC_Δ
  exact Erdos583.C1HCC3.halfClean_C3_lift hconn hΔ hB₀ (noRule2_of_not_hasRule2 hnR2)
    huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcomp

/- ### 3. Unconditional Proof of `HCC5Deg2StepHyp` (from `C1HCC5Deg2.halfClean_C5_deg2_lift`) -/

theorem hcC5Deg2StepHyp_proved : HCC5Deg2StepHyp := by
  intro n G _ hconn hΔ h6 _ _ _ hC5d2 B₀ hB₀ hnR2 hIH
  obtain ⟨a, b, c, hab, hbc, hca, hda, hdb, hdc⟩ := hC5d2
  have hcard : 6 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact h6
  have hIH_sub : ∀ (S : Finset (Fin n)) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card (Fin n) → (∀ w, H.degree w ≤ 5) → H.Connected →
      Erdos583.C1HCBase.HalfCleanExc H := by
    intro S H _ hlt hHΔ hHconn
    rw [Fintype.card_fin] at hlt
    exact c1HalfCleanExc_of_hcIH hIH H (by rw [Fintype.card_coe]; exact hlt) hHconn hHΔ
  exact Erdos583.C1HCC5.halfClean_C5_deg2_lift hconn hcard hΔ hB₀ (noRule2_of_not_hasRule2 hnR2)
    hab hca.symm hbc hda hdb hdc hIH_sub

/- ### 4. Master `R2.H1` Theorem Reduced to the Single Remaining Hook `HCC5444StepHyp` -/

/-- **7 of 8 Master `R2.H1` Contracts Discharged (`erdos_583_R2_H1_of_C5_444`):**
Reduces ALL of `Erdos583.erdos_583.R2.H1` (`∀ B, IsTwoConnected B → Δ(B) ≤ 5 → PTree B`)
to the SINGLE remaining hook `Erdos583.C3HalfCleanMasterSkeleton.HCC5444StepHyp`! -/
theorem erdos_583_R2_H1_of_C5_444
    (hC5_444 : HCC5444StepHyp)
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hΔ : ∀ v : V, B.degree v ≤ 5) :
    PTree B :=
  erdos_583_R2_H1_of_C3_C5 hcC5Deg2StepHyp_proved hcC3StepHyp_proved hC5_444 B h2c hΔ

end Erdos583.C5R2H1SnapC3C5Deg2
