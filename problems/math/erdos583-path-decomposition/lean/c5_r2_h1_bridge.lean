import C3HalfCleanMasterSkeleton
import C5HalfCleanCore
import C1HCBase

/-!
# Erdős Problem 583 — `R2.H1` Bridge & Snap-Together (`C5R2H1Bridge`)

Discharges **5 of the 8** abstract step contracts of
`C3HalfCleanMasterSkeleton.erdos_583_R2_H1_of_steps` unconditionally (zero `sorry`, zero warnings,
zero `native_decide`, zero `maxHeartbeats`, strictly `[propext, Classical.choice, Quot.sound]`):

1. **`hcBaseLeFiveHyp_proved : HCBaseLeFiveHyp`** (from `C1HCBase.halfCleanExc_of_card_le_five`).
2. **`hcRule2StepHyp_proved : HCRule2StepHyp`** (from `C5HalfCleanCore.halfClean_deg4_notB0_universal`).
3. **`hcC1StepHyp_proved : HCC1StepHyp`** (from `C5HalfCleanCore.halfClean_C1_series`).
4. **`hcC2StepHyp_proved : HCC2StepHyp`** (from `C5HalfCleanCore.halfClean_C2_bridge`).
5. **`hcC4StepHyp_proved : HCC4StepHyp`** (from `C5HalfCleanCore.halfClean_C4_lift` + full `exc_full`
   Case A / Case B closure covering ALL `k ∈ {0, 1, 2, 3}` `exc_full` components of `(G', B₀')`).

Exports **`erdos_583_R2_H1_of_C3_C5`**, reducing **FULL `Erdos583.erdos_583.R2.H1`**
(`∀ B, IsTwoConnected B → Δ(B) ≤ 5 → PTree B`) to ONLY the remaining 3 `C3`/`C5` contracts
(`HCC5Deg2StepHyp`, `HCC3StepHyp`, `HCC5444StepHyp`).
-/

namespace Erdos583.C5R2H1Bridge

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C3HalfCleanMasterSkeleton

/- ## Section 1: Equivalence Glue (`C3HalfCleanMasterSkeleton` ↔ `C5HalfCleanCore` ↔ `C1HCBase`) -/

private lemma card_top_edgeFinset_five {V : Type*} [Fintype V] [DecidableEq V]
    (h5 : Fintype.card V = 5) :
    (⊤ : SimpleGraph V).edgeFinset.card = 10 := by
  have hhs := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = 4 := by
    intro v
    rw [← (⊤ : SimpleGraph V).card_neighborFinset_eq_degree]
    have heq : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h5]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, h5, smul_eq_mul] at hhs
  omega

/-- Equivalence between `C3BPComponentAssembly.IsK5MinusE` (`|E| = 9`) and
`C5HalfCleanCore.IsK5MinusE` (missing precisely one edge `s(a, b)`). -/
lemma c3IsK5MinusE_iff_c5IsK5MinusE {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    C3BPComponentAssembly.IsK5MinusE G ↔ C5HalfCleanCore.IsK5MinusE G := by
  constructor
  · rintro ⟨h5, he9⟩
    refine ⟨h5, ?_⟩
    have htop : (⊤ : SimpleGraph V).edgeFinset.card = 10 := card_top_edgeFinset_five h5
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact he.ne
    have hsdiff_card : ((⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have he₀_mem : e₀ ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset :=
      he₀_eq ▸ Finset.mem_singleton_self e₀
    induction e₀ using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by
      have := (Finset.mem_sdiff.mp he₀_mem).1
      rw [SimpleGraph.mem_edgeFinset] at this
      exact this
    refine ⟨a, b, hab, fun u v huv => ?_⟩
    constructor
    · intro hadj heq
      have hnot : s(a, b) ∉ G.edgeFinset := (Finset.mem_sdiff.mp he₀_mem).2
      exact hnot (heq ▸ G.mem_edgeFinset.mpr hadj)
    · intro hne
      by_contra hnot
      have hmem : s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
        exact ⟨huv, hnot⟩
      rw [he₀_eq, Finset.mem_singleton] at hmem
      exact hne hmem
  · rintro ⟨h5, a, b, hab, hadj⟩
    refine ⟨h5, ?_⟩
    have htop : (⊤ : SimpleGraph V).edgeFinset.card = 10 := card_top_edgeFinset_five h5
    have hG_eq : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset.erase s(a, b) := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase]
      constructor
      · intro h; exact ⟨((hadj u v h.ne).mp h), h.ne⟩
      · rintro ⟨hne, huv⟩; exact (hadj u v huv).mpr hne
    rw [hG_eq, Finset.card_erase_of_mem, htop]
    rw [SimpleGraph.mem_edgeFinset]; exact hab

lemma isBPException_iff_c5IsExcGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsBPException G ↔ C5HalfCleanCore.IsExcGraph G := by
  constructor
  · rintro (h3 | h5 | h5e)
    · exact Or.inl h3
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr (c3IsK5MinusE_iff_c5IsK5MinusE.mp h5e))
  · rintro (h3 | h5 | h5e)
    · exact Or.inl h3
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr (c3IsK5MinusE_iff_c5IsK5MinusE.mpr h5e))

lemma c5IsExcGraph_iff_c1IsExcGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    C5HalfCleanCore.IsExcGraph G ↔ C1HCBase.IsExcGraph G := by
  constructor
  · rintro (h3 | h5 | ⟨h5, a, b, hab, hadj⟩)
    · exact Or.inl h3
    · exact Or.inr (Or.inl h5)
    · refine Or.inr (Or.inr ⟨h5, a, b, hab, ?_, fun u v huv hne => (hadj u v huv).mpr hne⟩)
      intro h; exact (hadj a b hab).mp h rfl
  · rintro (h3 | h5 | ⟨h5, a, b, hab, hnadj, hadj⟩)
    · exact Or.inl h3
    · exact Or.inr (Or.inl h5)
    · refine Or.inr (Or.inr ⟨h5, a, b, hab, fun u v huv => ⟨fun h heq => ?_, hadj u v huv⟩⟩)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj h
      · exact hnadj h.symm

lemma c3EvenVerts_eq_c1EvenVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    C3HalfCleanMasterSkeleton.evenVerts G = C1OrderedEvenMatching.evenVerts G := by
  ext v
  simp [C3HalfCleanMasterSkeleton.evenVerts, C1OrderedEvenMatching.evenVerts]

/-- Exact equivalence between `C3HalfCleanMasterSkeleton.HalfCleanExc` and `C5HalfCleanCore.HalfCleanExc`. -/
theorem c3HalfCleanExc_iff_c5HalfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    C3HalfCleanMasterSkeleton.HalfCleanExc G ↔ C5HalfCleanCore.HalfCleanExc G := by
  classical
  constructor <;> intro h B₀ hB₀
  · obtain ⟨L, hcl, hle⟩ := h B₀ hB₀
    refine ⟨L, hcl, ?_⟩
    have hiff : IsExcFull G B₀ ↔ C5HalfCleanCore.IsExcGraph G ∧ B₀ = C1OrderedEvenMatching.evenVerts G := by
      simp only [IsExcFull, isBPException_iff_c5IsExcGraph, c3EvenVerts_eq_c1EvenVerts]
    by_cases h1 : IsExcFull G B₀
    · rw [if_pos h1] at hle; rw [if_pos (hiff.mp h1)]; exact hle
    · rw [if_neg h1] at hle; rw [if_neg (fun h2 => h1 (hiff.mpr h2))]; exact hle
  · obtain ⟨L, hcl, hle⟩ := h B₀ hB₀
    refine ⟨L, hcl, ?_⟩
    have hiff : IsExcFull G B₀ ↔ C5HalfCleanCore.IsExcGraph G ∧ B₀ = C1OrderedEvenMatching.evenVerts G := by
      simp only [IsExcFull, isBPException_iff_c5IsExcGraph, c3EvenVerts_eq_c1EvenVerts]
    by_cases h1 : IsExcFull G B₀
    · rw [if_pos (hiff.mp h1)] at hle; rw [if_pos h1]; exact hle
    · rw [if_neg (fun h2 => h1 (hiff.mpr h2))] at hle; rw [if_neg h1]; exact hle

/-- `C1HCBase.HalfCleanExc G` implies `C3HalfCleanMasterSkeleton.HalfCleanExc G`. -/
theorem c1HalfCleanExc_implies_c3HalfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : C1HCBase.HalfCleanExc G) :
    C3HalfCleanMasterSkeleton.HalfCleanExc G := by
  classical
  intro B₀ hB₀
  obtain ⟨hnormal, hexc⟩ := h B₀ hB₀
  by_cases hef : IsExcFull G B₀
  · rw [if_pos hef]
    exact hexc
  · rw [if_neg hef, Nat.add_zero]
    apply hnormal
    rintro ⟨he1, hall⟩
    apply hef
    refine ⟨isBPException_iff_c5IsExcGraph.mpr (c5IsExcGraph_iff_c1IsExcGraph.mpr he1), ?_⟩
    ext v
    simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hB₀ v, hall v⟩

/-- Transport `HC_IH n` (strong IH on `Fin m`, `m < n`) to ANY finite type `W` with `Fintype.card W < n`. -/
theorem hcIH_to_c3 {n : ℕ} (ih : HC_IH n) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W < n) (hconn : H.Connected) (hΔ : ∀ w : W, H.degree w ≤ 5) :
    C3HalfCleanMasterSkeleton.HalfCleanExc H := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := SimpleGraph.comap e.symm H
  let iso : H ≃g H' := { toEquiv := e, map_rel_iff' := by intro x y; simp [H'] }
  have hH'conn : H'.Connected := by
    obtain ⟨w₀⟩ := hconn.nonempty
    have hne : Nonempty (Fin (Fintype.card W)) := ⟨e w₀⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro x y
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hH'Δ : ∀ v : Fin (Fintype.card W), H'.degree v ≤ 5 := fun v => by
    have hdeg : H'.degree v = H.degree (e.symm v) := by
      rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      have hmap : (H.neighborFinset (e.symm v)).image e = H'.neighborFinset v := by
        ext y; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [iso] using iso.map_rel_iff.mpr hz
        · intro hy; refine ⟨e.symm y, ?_, by simp⟩; exact iso.symm.map_rel_iff.mpr hy
      rw [← hmap, Finset.card_image_of_injective _ e.injective]
    rw [hdeg]; exact hΔ _
  exact C3HalfCleanMasterSkeleton.halfCleanExc_of_iso iso.symm
    (ih (Fintype.card W) hcard H' hH'conn hH'Δ)

/-- Transport `HC_IH n` directly to `C5HalfCleanCore.HalfCleanExc`. -/
theorem hcIH_to_c5 {n : ℕ} (ih : HC_IH n) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W < n) (hconn : H.Connected) (hΔ : ∀ w : W, H.degree w ≤ 5) :
    C5HalfCleanCore.HalfCleanExc H :=
  c3HalfCleanExc_iff_c5HalfCleanExc.mp (hcIH_to_c3 ih H hcard hconn hΔ)

/- ## Section 2: Unconditional Discharges of `hBase`, `hRule2`, `hC1`, and `hC2` -/

/-- **Contract 1 (`HCBaseLeFiveHyp`):** Unconditional discharge via `C1HCBase.halfCleanExc_of_card_le_five`. -/
theorem hcBaseLeFiveHyp_proved : HCBaseLeFiveHyp := by
  intro n G _ hconn _ hle5
  exact c1HalfCleanExc_implies_c3HalfCleanExc
    (C1HCBase.halfCleanExc_of_card_le_five hconn (by simpa using hle5))

/-- **Contract 2 (`HCRule2StepHyp`):** Unconditional discharge via `C5HalfCleanCore.halfClean_deg4_notB0_universal`. -/
theorem hcRule2StepHyp_proved : HCRule2StepHyp := by
  intro n G _ hconn hΔ _ _ B₀ hB₀ hR2 ih
  classical
  obtain ⟨v, hdeg_v, hv_notB, he_nbrs⟩ := hR2
  refine C5HalfCleanCore.halfClean_deg4_notB0_universal hconn hΔ hB₀ hv_notB hdeg_v he_nbrs ?_
  intro c
  let H := G.induce {z : Fin n | z ≠ v}
  let Hc := H.induce {w | H.connectedComponentMk w = c}
  have hcard_lt : Fintype.card {w // H.connectedComponentMk w = c} < n := by
    have hinj : Function.Injective (fun x : {w // H.connectedComponentMk w = c} => x.1.1) :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    have hsub : (Finset.univ.image (fun x : {w // H.connectedComponentMk w = c} => x.1.1)) ⊆
        (Finset.univ : Finset (Fin n)).erase v := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨x.1.2, Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    have hpos : 0 < n := by
      have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨v⟩
      simpa using this
    omega
  have hHc_conn : Hc.Connected := by
    obtain ⟨w₀, hw₀⟩ := c.exists_rep
    have hne : Nonempty {w // H.connectedComponentMk w = c} := ⟨⟨w₀, hw₀⟩⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hreach : H.Reachable a b := ConnectedComponent.exact (ha.trans hb.symm)
    obtain ⟨p⟩ := hreach
    have hmem : ∀ z ∈ p.support, H.connectedComponentMk z = c := fun z hz => by
      have hrz : H.Reachable a z := (p.takeUntil z hz).reachable
      exact (ConnectedComponent.sound hrz).symm.trans ha
    exact ⟨p.induce {w | H.connectedComponentMk w = c} hmem⟩
  have hHc_Δ : ∀ x : {w // H.connectedComponentMk w = c}, Hc.degree x ≤ 5 := by
    intro x
    have hle : Hc.degree x ≤ G.degree x.1.1 := by
      rw [← Hc.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun y : {w // H.connectedComponentMk w = c} => y.1.1) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      have hsub : (Hc.neighborFinset x).image (fun y => y.1.1) ⊆ G.neighborFinset x.1.1 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact (mem_neighborFinset G x.1.1 y.1.1).mpr ((mem_neighborFinset Hc x y).mp hy)
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hsub
    exact hle.trans (hΔ x.1.1)
  exact hcIH_to_c5 ih Hc hcard_lt hHc_conn hHc_Δ

/-- Helper: contracting a degree-2 vertex `v` (`C1`) preserves connectedness. -/
private lemma bpC1Graph_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {v x y : V} (hdeg : G.degree v = 2)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) :
    (C5HalfCleanCore.bpC1Graph G v x y hxy).Connected := by
  let G' := C5HalfCleanCore.bpC1Graph G v x y hxy
  have hNv : G.neighborFinset v = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzx | hzy
      · rw [hzx]; exact (mem_neighborFinset G v x).mpr hvx
      · rw [hzy]; exact (mem_neighborFinset G v y).mpr hvy
    · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  have hx_ne : x ≠ v := hvx.ne.symm
  have hy_ne : y ≠ v := hvy.ne.symm
  have hxy_adj' : G'.Adj ⟨x, hx_ne⟩ ⟨y, hy_ne⟩ := Or.inr rfl
  have hne : Nonempty {z : V // z ≠ v} := ⟨⟨x, hx_ne⟩⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ hne
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨p⟩ := hconn a b
  have haux : ∀ k : ℕ, ∀ {a b : V} (p : G.Walk a b), p.length ≤ k →
      (ha : a ≠ v) → (hb : b ≠ v) → G'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro k
    induction k with
    | zero =>
      intro a b p hlen ha hb
      cases p with
      | nil => exact Reachable.refl _
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a b p hlen ha hb
      cases p with
      | nil => exact Reachable.refl _
      | @cons _ c _ hac rest =>
        by_cases hcv : c = v
        · cases rest with
          | nil => exact absurd hcv hb
          | @cons _ d _ hcd rest' =>
            have ha_in : a ∈ ({x, y} : Finset V) := hNv ▸ (mem_neighborFinset G v a).mpr (hcv ▸ hac.symm)
            have hd_in : d ∈ ({x, y} : Finset V) := hNv ▸ (mem_neighborFinset G v d).mpr (hcv ▸ hcd)
            have hdv : d ≠ v := (hcv ▸ hcd).ne.symm
            have had_reach : G'.Reachable ⟨a, ha⟩ ⟨d, hdv⟩ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hd_in
              rcases ha_in with h1 | h1 <;> rcases hd_in with h2 | h2
              · have heq : (⟨a, ha⟩ : {z : V // z ≠ v}) = ⟨d, hdv⟩ := Subtype.ext (h1.trans h2.symm)
                rw [heq]
              · have h1' : (⟨a, ha⟩ : {z : V // z ≠ v}) = ⟨x, hx_ne⟩ := Subtype.ext h1
                have h2' : (⟨d, hdv⟩ : {z : V // z ≠ v}) = ⟨y, hy_ne⟩ := Subtype.ext h2
                rw [h1', h2']; exact hxy_adj'.reachable
              · have h1' : (⟨a, ha⟩ : {z : V // z ≠ v}) = ⟨y, hy_ne⟩ := Subtype.ext h1
                have h2' : (⟨d, hdv⟩ : {z : V // z ≠ v}) = ⟨x, hx_ne⟩ := Subtype.ext h2
                rw [h1', h2']; exact hxy_adj'.symm.reachable
              · have heq : (⟨a, ha⟩ : {z : V // z ≠ v}) = ⟨d, hdv⟩ := Subtype.ext (h1.trans h2.symm)
                rw [heq]
            have hlen' : rest'.length ≤ k := by simp only [Walk.length_cons] at hlen; omega
            exact had_reach.trans (ih rest' hlen' hdv hb)
        · have hlen' : rest.length ≤ k := by simp only [Walk.length_cons] at hlen; omega
          exact (show G'.Adj ⟨a, ha⟩ ⟨c, hcv⟩ from Or.inl hac).reachable.trans (ih rest hlen' hcv hb)
  exact haux p.length p (le_refl _) ha hb

/-- **Contract 3 (`HCC1StepHyp`):** Unconditional discharge via `C5HalfCleanCore.halfClean_C1_series`. -/
theorem hcC1StepHyp_proved : HCC1StepHyp := by
  intro n G _ hconn hΔ _ _ hC1 B₀ hB₀ _ ih
  classical
  obtain ⟨v, x, y, hdeg, hvx, hvy, hxy, hnadj⟩ := hC1
  let G' := C5HalfCleanCore.bpC1Graph G v x y hxy
  have hcard_lt : Fintype.card {z : Fin n // z ≠ v} < n := by
    have hfilt : Finset.univ.filter (fun z : Fin n => z ≠ v) = (Finset.univ : Finset (Fin n)).erase v := by
      ext z; simp
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]
    have hpos : 0 < n := by
      have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨v⟩
      simpa using this
    omega
  have hconn' : G'.Connected := bpC1Graph_connected hconn hdeg hvx hvy hxy
  have hΔ' : ∀ z : {z : Fin n // z ≠ v}, G'.degree z ≤ 5 := by
    intro z
    rw [C5HalfCleanCore.bpC1Graph_degree_eq hdeg hvx hvy hxy hnadj z]
    exact hΔ z.1
  have hhc' : C5HalfCleanCore.HalfCleanExc G' := hcIH_to_c5 ih G' hcard_lt hconn' hΔ'
  exact C5HalfCleanCore.halfClean_C1_series hdeg hvx hvy hxy hnadj hhc' B₀ hB₀

/-- **Contract 4 (`HCC2StepHyp`):** Unconditional discharge via `C5HalfCleanCore.halfClean_C2_bridge`. -/
theorem hcC2StepHyp_proved : HCC2StepHyp := by
  intro n G _ hconn hΔ _ _ _ hC2 B₀ hB₀ _ ih
  classical
  obtain ⟨u, v, hbr⟩ := hC2
  let Gdel := G.deleteEdges {s(u, v)}
  let P : Fin n → Prop := fun z => Gdel.Reachable u z
  have huP : P u := Reachable.refl u
  have hvP : ¬ P v := hbr.2.2.2
  have hsep : ∀ x y : Fin n, G.Adj x y → P x → ¬ P y → x = u ∧ y = v := by
    intro x y hxy hx hy
    by_contra hne
    have he_ne : s(x, y) ≠ s(u, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
      · exact hy (hx.trans (by exact absurd hx hvP))
    have hadj_del : Gdel.Adj x y := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hxy, fun h => he_ne (Set.mem_singleton_iff.mp h)⟩
    exact hy (hx.trans hadj_del.reachable)
  have hconn1 : (G.induce {z : Fin n | P z}).Connected := by
    have hne : Nonempty {z : Fin n // P z} := ⟨⟨u, huP⟩⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hreach_u : ∀ (z : Fin n) (hz : P z), (G.induce {w | P w}).Reachable ⟨u, huP⟩ ⟨z, hz⟩ := by
      intro z hz
      obtain ⟨p⟩ := hz
      let hp_G : G.Walk u z := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
      have hp_mem : ∀ w ∈ hp_G.support, P w := by
        intro w hw
        have hw' : w ∈ p.support := by
          simp only [hp_G, Walk.support_map, List.mem_map] at hw
          rcases hw with ⟨w', hw', rfl⟩; exact hw'
        exact (p.takeUntil w hw').reachable
      exact ⟨hp_G.induce {w | P w} hp_mem⟩
    exact (hreach_u a ha).symm.trans (hreach_u b hb)
  have hconn2 : (G.induce {z : Fin n | ¬ P z}).Connected := by
    have hne : Nonempty {z : Fin n // ¬ P z} := ⟨⟨v, hvP⟩⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hreach_v : ∀ (z : Fin n) (hz : ¬ P z), (G.induce {w | ¬ P w}).Reachable ⟨v, hvP⟩ ⟨z, hz⟩ := by
      intro z hz
      have hdel_vz : Gdel.Reachable v z := by
        obtain ⟨p⟩ := hconn u z
        have haux : ∀ {x y : Fin n} (q : G.Walk x y), (P x ∨ Gdel.Reachable v x) → ¬ P y →
            Gdel.Reachable v y := by
          intro x y q
          induction q with
          | nil =>
            intro hx hy
            rcases hx with hPx | hrv
            · exact absurd hPx hy
            · exact hrv
          | @cons x w y hxw rest ihq =>
            intro hx hy
            by_cases hPw : P w
            · exact ihq (Or.inl hPw) hy
            · rcases hx with hPx | hrv
              · have ⟨_, hwv⟩ := hsep x w hxw hPx hPw
                exact ihq (Or.inr (by rw [hwv])) hy
              · have hnotPx : ¬ P x := fun hPx => hvP (hPx.trans hrv.symm)
                have he_ne : s(x, w) ≠ s(u, v) := by
                  intro heq
                  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hnotPx (h1 ▸ huP)
                  · exact hPw (h2 ▸ huP)
                have hadj' : Gdel.Adj x w :=
                  SimpleGraph.deleteEdges_adj.mpr ⟨hxw, fun h => he_ne (Set.mem_singleton_iff.mp h)⟩
                exact ihq (Or.inr (hrv.trans hadj'.reachable)) hy
        exact haux p (Or.inl huP) hz
      obtain ⟨p⟩ := hdel_vz
      let hp_G : G.Walk v z := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
      have hp_mem : ∀ w ∈ hp_G.support, ¬ P w := by
        intro w hw hPw
        have hw' : w ∈ p.support := by
          simp only [hp_G, Walk.support_map, List.mem_map] at hw
          rcases hw with ⟨w', hw', rfl⟩; exact hw'
        exact hvP (hPw.trans (p.takeUntil w hw').reachable.symm)
      exact ⟨hp_G.induce {w | ¬ P w} hp_mem⟩
    exact (hreach_v a ha).symm.trans (hreach_v b hb)
  have hcard1 : Fintype.card {z : Fin n // P z} < n := by
    have hsub : (Finset.univ.filter (fun z : Fin n => P z)) ⊆ (Finset.univ : Finset (Fin n)).erase v := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => hvP (h ▸ (Finset.mem_filter.mp hz).2), Finset.mem_univ z⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    have hpos : 0 < n := by
      have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨u⟩
      simpa using this
    rw [Fintype.card_subtype]; omega
  have hcard2 : Fintype.card {z : Fin n // ¬ P z} < n := by
    have hsub : (Finset.univ.filter (fun z : Fin n => ¬ P z)) ⊆ (Finset.univ : Finset (Fin n)).erase u := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hz).2 (h ▸ huP), Finset.mem_univ z⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hle
    have hpos : 0 < n := by
      have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨u⟩
      simpa using this
    rw [Fintype.card_subtype]; omega
  have hΔ_ind : ∀ (Q : Fin n → Prop) [DecidablePred Q] (x : {z : Fin n // Q z}),
      (G.induce {z | Q z}).degree x ≤ 5 := by
    intro Q _ x
    have hle : (G.induce {z | Q z}).degree x ≤ G.degree x.1 := by
      rw [← (G.induce {z | Q z}).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have hsub : ((G.induce {z | Q z}).neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact (mem_neighborFinset G x.1 y.1).mpr ((mem_neighborFinset _ x y).mp hy)
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact hle.trans (hΔ x.1)
  have hhc1 := hcIH_to_c5 ih (G.induce {z | P z}) hcard1 hconn1 (hΔ_ind P)
  have hhc2 := hcIH_to_c5 ih (G.induce {z | ¬ P z}) hcard2 hconn2 (hΔ_ind (fun z => ¬ P z))
  exact C5HalfCleanCore.halfClean_C2_bridge hbr P huP hvP hsep hhc1 hhc2 B₀ hB₀


/- ## Section 3: `C4` Case A (`Fin 7` Kernel-Checked Clean Witnesses + Cut-Edge Gluing) -/

private def pair5 (i : Nat) : Fin 5 × Fin 5 :=
  match i with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)

private def isPair5 (a b : Nat) (p : Fin 5 × Fin 5) : Bool :=
  (a == p.1.val && b == p.2.val) || (a == p.2.val && b == p.1.val)

private def c4CaseAAdj (isK5 : Bool) (i1 i2 t3 w3 : Nat) (x y : Fin 7) : Bool :=
  let a := if x.val ≤ y.val then x.val else y.val
  let b := if x.val ≤ y.val then y.val else x.val
  let p1 := pair5 i1
  let p2 := pair5 i2
  if a == b then false
  else if b < 5 then
    (isK5 || !(a == 0 && b == 1)) && !(isPair5 a b p1) && !(isPair5 a b p2)
  else if a < 5 && b == 5 then
    a == p1.1.val || a == p1.2.val || a == t3
  else if a < 5 && b == 6 then
    a == p2.1.val || a == p2.2.val || a == w3
  else if a == 5 && b == 6 then
    true
  else false

private lemma c4CaseAAdj_symm (isK5 : Bool) (i1 i2 t3 w3 : Nat) (x y : Fin 7) :
    c4CaseAAdj isK5 i1 i2 t3 w3 x y = c4CaseAAdj isK5 i1 i2 t3 w3 y x := by
  unfold c4CaseAAdj
  by_cases h1 : x.val ≤ y.val <;> by_cases h2 : y.val ≤ x.val
  · have hxy : x.val = y.val := le_antisymm h1 h2; simp [hxy]
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

private lemma c4CaseAAdj_irrefl (isK5 : Bool) (i1 i2 t3 w3 : Nat) (x : Fin 7) :
    c4CaseAAdj isK5 i1 i2 t3 w3 x x = false := by
  simp [c4CaseAAdj]

private def c4CaseAGraph (isK5 : Bool) (i1 i2 t3 w3 : Nat) : SimpleGraph (Fin 7) where
  Adj x y := c4CaseAAdj isK5 i1 i2 t3 w3 x y = true
  symm := ⟨fun x y h => by rw [c4CaseAAdj_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [c4CaseAAdj_irrefl] at h; exact Bool.false_ne_true h⟩

private instance (isK5 : Bool) (i1 i2 t3 w3 : Nat) :
    DecidableRel (c4CaseAGraph isK5 i1 i2 t3 w3).Adj :=
  fun x y => inferInstanceAs (Decidable (c4CaseAAdj isK5 i1 i2 t3 w3 x y = true))

private def listEdges7 : List (Fin 7) → List (Sym2 (Fin 7))
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listEdges7 (b :: rest)

private def checkWalk7 (adj : Fin 7 → Fin 7 → Bool) : List (Fin 7) → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest =>
    adj a b && (match rest with | [] => true | _ => checkWalk7 adj (b :: rest))

private def isEnd7 (z : Fin 7) (l : List (Fin 7)) : Bool :=
  match l with
  | [] => false
  | a :: rest => z == a || z == rest.getLastD a

private def deg7 (adj : Fin 7 → Fin 7 → Bool) (z : Fin 7) : Nat :=
  (List.finRange 7).countP (fun w => adj z w)

private def checkClean7 (adj : Fin 7 → Fin 7 → Bool) (ws : List (List (Fin 7))) (forbidUV : Bool) : Bool :=
  ws.all (fun l => decide l.Nodup && checkWalk7 adj l) &&
  decide (ws.map listEdges7).flatten.Nodup &&
  (List.finRange 7).all (fun x =>
    (List.finRange 7).all (fun y =>
      !(adj x y) || decide (s(x, y) ∈ (ws.map listEdges7).flatten))) &&
  (List.finRange 7).all (fun z =>
    let d := deg7 adj z
    let ec := ws.countP (isEnd7 z)
    if d % 2 == 1 then ec == 1 else (ec == 0 || ec == 2)) &&
  decide (2 * (List.finRange 7).countP (fun z => deg7 adj z % 2 == 0 && ws.countP (isEnd7 z) == 2) ≤
          (List.finRange 7).countP (fun z => deg7 adj z % 2 == 0)) &&
  (!forbidUV || ws.all (fun l => !(isEnd7 5 l && isEnd7 6 l)))

private def c4CaseAWitness (isK5 : Bool) (i1 i2 t3 w3 : Nat) : List (List (Fin 7)) :=
  match isK5, i1, i2, t3, w3 with
  | true, 0, 1, 5, 5 => [[5, 0, 6, 2, 3, 1], [6, 5, 1, 4, 3, 0], [0, 4, 2, 1]]
  | true, 0, 1, 2, 5 => [[2, 5, 0, 3, 1], [6, 5, 1, 2, 3, 4, 0], [0, 6, 2, 4, 1]]
  | true, 0, 1, 2, 1 => [[1, 3, 2, 5, 0], [2, 6, 1, 4, 0, 3], [0, 6, 5, 1, 2, 4, 3]]
  | true, 0, 1, 2, 3 => [[2, 5, 0, 6, 3, 1], [3, 2, 6, 5, 1, 4, 0], [0, 3, 4, 2, 1]]
  | true, 0, 1, 2, 4 => [[2, 5, 0, 6, 4, 1], [4, 2, 6, 5, 1, 3, 0], [0, 4, 3, 2, 1]]
  | true, 0, 1, 3, 5 => [[3, 5, 0, 6, 2, 1], [6, 5, 1, 3, 2, 4, 0], [0, 3, 4, 1]]
  | true, 0, 1, 3, 1 => [[1, 3, 5, 0, 4, 2], [3, 2, 1, 6, 0], [0, 3, 4, 1, 5, 6, 2]]
  | true, 0, 1, 3, 4 => [[3, 5, 0, 6, 2, 1, 4], [0, 3, 2, 4, 6, 5, 1], [0, 4, 3, 1]]
  | true, 0, 1, 4, 5 => [[4, 5, 0, 6, 2, 3, 1], [6, 5, 1, 4, 3, 0], [0, 4, 2, 1]]
  | true, 0, 1, 4, 1 => [[1, 3, 2, 6, 5, 0, 4], [0, 6, 1, 4, 2], [0, 3, 4, 5, 1, 2]]
  | true, 0, 1, 4, 3 => [[3, 1, 4, 5, 0], [4, 3, 0, 6, 2, 1], [0, 4, 2, 3, 6, 5, 1]]
  | true, 0, 7, 5, 5 => [[5, 0, 2, 6, 3, 1], [6, 5, 1, 4, 3, 0], [0, 4, 2, 1]]
  | true, 0, 7, 2, 5 => [[2, 5, 0, 3, 1], [6, 3, 4, 1, 2, 0], [0, 4, 2, 6, 5, 1]]
  | true, 0, 7, 2, 0 => [[0, 5, 2, 6, 3, 1], [2, 0, 6, 5, 1, 4, 3], [1, 2, 4, 0, 3]]
  | true, 0, 7, 2, 1 => [[1, 3, 6, 5, 2, 0], [2, 6, 1, 4, 0, 3], [0, 5, 1, 2, 4, 3]]
  | true, 0, 7, 2, 4 => [[2, 5, 0, 3, 1, 4], [0, 2, 4, 6, 5, 1], [0, 4, 3, 6, 2, 1]]
  | true, 0, 7, 3, 5 => [[3, 5, 0, 2, 1], [6, 3, 1, 4, 0], [0, 3, 4, 2, 6, 5, 1]]
  | true, 0, 7, 3, 0 => [[0, 5, 3, 1, 4, 2], [3, 0, 6, 2, 1], [1, 5, 6, 3, 4, 0, 2]]
  | true, 0, 7, 3, 1 => [[1, 3, 5, 0, 2], [3, 6, 1, 2, 4, 0], [0, 3, 4, 1, 5, 6, 2]]
  | true, 0, 7, 3, 4 => [[3, 5, 0, 2, 6, 4, 1], [4, 2, 1, 3, 0], [0, 4, 3, 6, 5, 1]]
  | true, 0, 7, 4, 5 => [[4, 5, 0, 2, 6, 3, 1], [6, 5, 1, 4, 3, 0], [0, 4, 2, 1]]
  | true, 0, 7, 4, 0 => [[0, 5, 6, 3, 1, 4, 2], [4, 3, 0, 2, 1], [1, 5, 4, 0, 6, 2]]
  | true, 0, 7, 4, 1 => [[1, 3, 6, 5, 0, 2, 4], [0, 3, 4, 5, 1, 6, 2], [0, 4, 1, 2]]
  | false, 1, 2, 5, 5 => [[5, 2, 1, 4, 3, 6, 0], [1, 3, 2, 4, 0, 5, 6]]
  | false, 1, 2, 1, 5 => [[0, 5, 2, 3, 1], [6, 3, 4, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 1, 2, 1, 2 => [[0, 5, 2, 6, 3, 1], [2, 1, 4, 3], [1, 5, 6, 0, 4, 2, 3]]
  | false, 1, 2, 1, 4 => [[0, 5, 2, 3, 6, 4, 1], [4, 3, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 1, 2, 3, 5 => [[0, 5, 3, 1, 4, 2], [1, 2, 5, 6, 3], [6, 0, 4, 3, 2]]
  | false, 1, 2, 3, 1 => [[0, 5, 3, 1, 4, 2], [3, 6, 5, 2, 1], [1, 6, 0, 4, 3, 2]]
  | false, 1, 2, 3, 2 => [[0, 5, 3, 1, 4, 2], [1, 2, 5, 6, 3, 4], [3, 2, 6, 0, 4]]
  | false, 1, 2, 3, 4 => [[0, 5, 3, 1, 4, 2], [1, 2, 5, 6, 0, 4, 3], [4, 6, 3, 2]]
  | false, 1, 2, 4, 5 => [[0, 5, 2, 3, 4], [1, 3, 6, 5, 4, 2], [6, 0, 4, 1, 2]]
  | false, 1, 2, 4, 1 => [[0, 5, 2, 3, 4, 1], [4, 5, 6, 1, 2], [1, 3, 6, 0, 4, 2]]
  | false, 1, 2, 4, 2 => [[0, 5, 2, 3, 1, 4], [1, 2, 6, 5, 4, 3], [2, 4, 0, 6, 3]]
  | false, 1, 3, 5, 5 => [[5, 2, 3, 1, 4, 6, 0], [1, 2, 4, 3, 0, 5, 6]]
  | false, 1, 3, 1, 5 => [[0, 5, 2, 3, 1], [6, 0, 3, 4, 1, 2], [1, 5, 6, 4, 2]]
  | false, 1, 3, 1, 2 => [[0, 5, 2, 6, 4, 1, 3], [2, 3, 0, 6, 5, 1], [1, 2, 4, 3]]
  | false, 1, 3, 1, 3 => [[0, 5, 2, 3, 1], [3, 6, 4, 1, 2], [1, 5, 6, 0, 3, 4, 2]]
  | false, 1, 3, 3, 5 => [[0, 5, 3, 1, 4, 2], [1, 2, 5, 6, 0, 3], [6, 4, 3, 2]]
  | false, 1, 3, 3, 1 => [[0, 5, 3, 1, 6, 4, 2], [3, 2, 1], [1, 4, 3, 0, 6, 5, 2]]
  | false, 1, 3, 3, 2 => [[0, 5, 3, 1, 4, 6, 2], [1, 2, 5, 6, 0, 3, 4], [3, 2, 4]]
  | false, 1, 3, 4, 5 => [[0, 5, 2, 3, 4], [1, 3, 0, 6, 5, 4, 2], [6, 4, 1, 2]]
  | false, 1, 3, 4, 1 => [[0, 5, 2, 3, 4, 1], [4, 5, 6, 1, 2], [1, 3, 0, 6, 4, 2]]
  | false, 1, 3, 4, 2 => [[0, 5, 2, 6, 4, 1, 3], [1, 2, 3, 0, 6, 5, 4], [2, 4, 3]]
  | false, 1, 3, 4, 3 => [[0, 5, 2, 3, 6, 4], [1, 3, 0, 6, 5, 4, 2], [3, 4, 1, 2]]
  | false, 1, 4, 5, 5 => [[5, 2, 6, 1, 3, 4, 0], [1, 4, 2, 3, 0, 5, 6]]
  | false, 1, 4, 1, 5 => [[0, 5, 2, 6, 1], [6, 5, 1, 3, 0, 4, 2], [1, 4, 3, 2]]
  | false, 1, 4, 1, 0 => [[0, 5, 2, 6, 1], [0, 6, 5, 1, 3, 4, 2], [1, 4, 0, 3, 2]]
  | false, 1, 4, 1, 3 => [[0, 5, 2, 6, 1, 3], [1, 4, 3, 2], [1, 5, 6, 3, 0, 4, 2]]
  | false, 1, 4, 1, 4 => [[0, 5, 2, 6, 1, 3, 4], [1, 4, 0, 3, 2], [1, 5, 6, 4, 2]]
  | false, 1, 4, 3, 5 => [[0, 5, 3, 1, 6, 2], [1, 4, 3, 2], [3, 0, 4, 2, 5, 6]]
  | false, 1, 4, 3, 0 => [[1, 3, 5, 2, 6, 0], [3, 0, 5, 6, 1, 4, 2], [0, 4, 3, 2]]
  | false, 1, 4, 3, 4 => [[0, 5, 3, 1, 6, 2, 4], [1, 4, 3, 2], [3, 0, 4, 6, 5, 2]]
  | false, 1, 4, 4, 5 => [[0, 5, 2, 6, 1, 3, 4], [1, 4, 0, 3, 2], [6, 5, 4, 2]]
  | false, 1, 4, 4, 0 => [[1, 3, 2, 5, 0, 4], [0, 6, 1, 4, 2], [0, 3, 4, 5, 6, 2]]
  | false, 1, 4, 4, 3 => [[0, 5, 2, 6, 1, 3, 4], [1, 4, 5, 6, 3, 2], [3, 0, 4, 2]]
  | false, 1, 5, 5, 5 => [[5, 2, 3, 6, 1, 4, 0], [1, 2, 4, 3, 0, 5, 6]]
  | false, 1, 5, 1, 5 => [[0, 5, 2, 3, 4, 1], [6, 1, 2], [1, 5, 6, 3, 0, 4, 2]]
  | false, 1, 5, 1, 0 => [[0, 5, 2, 3, 6, 1], [0, 3, 4, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 1, 5, 1, 2 => [[0, 5, 2, 6, 1, 4, 3], [2, 3, 6, 5, 1], [1, 2, 4, 0, 3]]
  | false, 1, 5, 1, 4 => [[0, 5, 2, 3, 4, 1], [4, 6, 1, 2], [1, 5, 6, 3, 0, 4, 2]]
  | false, 1, 5, 3, 5 => [[0, 5, 3, 6, 1, 2], [1, 4, 3, 2], [3, 0, 4, 2, 5, 6]]
  | false, 1, 5, 3, 0 => [[1, 6, 3, 5, 0, 4, 2], [3, 2, 5, 6, 0], [0, 3, 4, 1, 2]]
  | false, 1, 5, 3, 2 => [[0, 5, 3, 6, 2, 1, 4], [1, 6, 5, 2, 3, 0, 4], [2, 4, 3]]
  | false, 1, 5, 3, 4 => [[0, 5, 3, 6, 1, 4, 2], [1, 2, 5, 6, 4, 3], [4, 0, 3, 2]]
  | false, 1, 5, 4, 5 => [[0, 5, 2, 3, 4], [1, 6, 3, 0, 4, 2], [6, 5, 4, 1, 2]]
  | false, 1, 5, 4, 0 => [[1, 6, 3, 2, 5, 0, 4], [0, 6, 5, 4, 1, 2], [0, 3, 4, 2]]
  | false, 1, 5, 4, 2 => [[0, 5, 2, 6, 1, 4, 3], [1, 2, 3, 6, 5, 4], [2, 4, 0, 3]]
  | false, 1, 6, 5, 5 => [[5, 2, 3, 1, 6, 4, 0], [1, 2, 4, 3, 0, 5, 6]]
  | false, 1, 6, 1, 5 => [[0, 5, 2, 3, 4, 6, 1], [6, 5, 1, 3, 0, 4, 2], [1, 2]]
  | false, 1, 6, 1, 0 => [[0, 5, 2, 3, 1], [0, 3, 4, 6, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 1, 6, 1, 2 => [[0, 5, 2, 6, 1, 3], [2, 3, 0, 4, 6, 5, 1], [1, 2, 4, 3]]
  | false, 1, 6, 1, 3 => [[0, 5, 2, 3, 1], [3, 0, 4, 6, 1, 2], [1, 5, 6, 3, 4, 2]]
  | false, 1, 6, 3, 5 => [[0, 5, 3, 1, 2], [1, 6, 5, 2, 4, 3], [6, 4, 0, 3, 2]]
  | false, 1, 6, 3, 0 => [[1, 3, 5, 2, 4, 6, 0], [3, 0, 5, 6, 1, 2], [0, 4, 3, 2]]
  | false, 1, 6, 3, 2 => [[0, 5, 3, 1, 6, 2, 4], [1, 2, 5, 6, 4, 3], [2, 3, 0, 4]]
  | false, 1, 6, 4, 5 => [[0, 5, 2, 3, 4], [1, 6, 5, 4, 2], [6, 4, 0, 3, 1, 2]]
  | false, 1, 6, 4, 0 => [[1, 3, 2, 5, 0, 6, 4], [0, 3, 4, 5, 6, 1, 2], [0, 4, 2]]
  | false, 1, 6, 4, 2 => [[0, 5, 2, 6, 4, 3], [1, 3, 2, 4], [2, 1, 6, 5, 4, 0, 3]]
  | false, 1, 6, 4, 3 => [[0, 5, 2, 3, 6, 4], [1, 3, 0, 4, 2], [3, 4, 5, 6, 1, 2]]
  | false, 1, 7, 5, 5 => [[5, 2, 6, 3, 1, 4, 0], [1, 2, 4, 3, 0, 5, 6]]
  | false, 1, 7, 1, 5 => [[0, 5, 2, 6, 3, 4, 1], [6, 5, 1, 3, 0, 4, 2], [1, 2]]
  | false, 1, 7, 1, 0 => [[0, 5, 2, 6, 3, 1], [0, 3, 4, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 1, 7, 1, 4 => [[0, 5, 2, 6, 3, 4, 1], [4, 6, 5, 1, 2], [1, 3, 0, 4, 2]]
  | false, 1, 7, 3, 5 => [[0, 5, 3, 1, 2], [1, 4, 3, 6, 5, 2], [3, 0, 4, 2, 6]]
  | false, 1, 7, 3, 0 => [[1, 3, 5, 2, 6, 0], [3, 6, 5, 0, 4, 1, 2], [0, 3, 4, 2]]
  | false, 1, 7, 3, 1 => [[0, 5, 3, 1, 6, 2], [3, 0, 4, 2, 1], [1, 4, 3, 6, 5, 2]]
  | false, 1, 7, 3, 4 => [[0, 5, 3, 1, 4, 6, 2], [1, 2, 5, 6, 3, 0, 4], [3, 4, 2]]
  | false, 1, 7, 4, 5 => [[0, 5, 2, 6, 3, 4], [1, 3, 0, 4, 2], [6, 5, 4, 1, 2]]
  | false, 1, 7, 4, 0 => [[1, 3, 6, 5, 2, 4, 0], [4, 5, 0, 6, 2], [0, 3, 4, 1, 2]]
  | false, 1, 7, 4, 1 => [[0, 5, 2, 6, 3, 4, 1], [4, 5, 6, 1, 2], [1, 3, 0, 4, 2]]
  | false, 1, 8, 5, 5 => [[5, 2, 6, 4, 1, 3, 0], [1, 2, 3, 4, 0, 5, 6]]
  | false, 1, 8, 1, 5 => [[0, 5, 2, 6, 4, 3, 1], [6, 5, 1, 4, 0, 3, 2], [1, 2]]
  | false, 1, 8, 1, 0 => [[0, 5, 2, 6, 4, 1], [0, 3, 1, 2], [1, 5, 6, 0, 4, 3, 2]]
  | false, 1, 8, 1, 3 => [[0, 5, 2, 6, 3, 1], [3, 0, 4, 1, 2], [1, 5, 6, 4, 3, 2]]
  | false, 1, 8, 3, 5 => [[0, 5, 3, 1, 2], [1, 4, 3, 2, 5, 6], [3, 0, 4, 6, 2]]
  | false, 1, 8, 3, 0 => [[1, 3, 5, 2, 6, 0], [3, 0, 5, 6, 4, 1, 2], [0, 4, 3, 2]]
  | false, 1, 8, 3, 1 => [[0, 5, 3, 1, 6, 2], [3, 0, 4, 6, 5, 2, 1], [1, 4, 3, 2]]
  | false, 1, 8, 4, 5 => [[0, 5, 2, 6, 4], [1, 4, 3, 2], [6, 5, 4, 0, 3, 1, 2]]
  | false, 1, 8, 4, 0 => [[1, 3, 2, 5, 0, 6, 4], [0, 3, 4, 5, 6, 2], [0, 4, 1, 2]]
  | false, 1, 8, 4, 1 => [[0, 5, 2, 6, 4, 1], [4, 3, 1, 2], [1, 6, 5, 4, 0, 3, 2]]
  | false, 1, 8, 4, 3 => [[0, 5, 2, 6, 4, 3], [1, 4, 5, 6, 3, 2], [4, 0, 3, 1, 2]]
  | false, 1, 9, 5, 5 => [[5, 2, 1, 3, 6, 4, 0], [1, 4, 2, 3, 0, 5, 6]]
  | false, 1, 9, 1, 5 => [[0, 5, 2, 3, 1], [6, 3, 0, 4, 1, 2], [1, 5, 6, 4, 2]]
  | false, 1, 9, 1, 0 => [[0, 5, 2, 3, 1], [0, 6, 4, 1, 2], [1, 5, 6, 3, 0, 4, 2]]
  | false, 1, 9, 1, 2 => [[0, 5, 2, 6, 3, 1], [2, 1, 4, 0, 3], [1, 5, 6, 4, 2, 3]]
  | false, 1, 9, 3, 5 => [[0, 5, 3, 1, 4, 2], [1, 2, 5, 6, 3], [6, 4, 0, 3, 2]]
  | false, 1, 9, 3, 0 => [[1, 3, 5, 2, 4, 6, 0], [3, 6, 5, 0, 4, 1, 2], [0, 3, 2]]
  | false, 1, 9, 3, 1 => [[0, 5, 3, 1, 6, 4, 2], [3, 6, 5, 2, 1], [1, 4, 0, 3, 2]]
  | false, 1, 9, 3, 2 => [[0, 5, 3, 1, 4, 6, 2], [1, 2, 5, 6, 3, 0, 4], [3, 2, 4]]
  | false, 1, 9, 4, 5 => [[0, 5, 2, 3, 6, 4], [1, 3, 0, 4, 2], [6, 5, 4, 1, 2]]
  | false, 1, 9, 4, 0 => [[1, 3, 6, 5, 2, 4, 0], [4, 5, 0, 3, 2], [0, 6, 4, 1, 2]]
  | false, 1, 9, 4, 1 => [[0, 5, 2, 3, 6, 4, 1], [4, 5, 6, 1, 2], [1, 3, 0, 4, 2]]
  | false, 1, 9, 4, 2 => [[0, 5, 2, 6, 4, 1, 3], [1, 2, 3, 6, 5, 4], [2, 4, 0, 3]]
  | false, 7, 1, 5, 5 => [[5, 3, 0, 6, 2, 4, 1], [0, 4, 3, 1, 2, 5, 6]]
  | false, 7, 1, 0, 5 => [[1, 3, 5, 2, 6, 0], [6, 5, 0, 3, 4, 1, 2], [0, 4, 2]]
  | false, 7, 1, 0, 1 => [[0, 5, 3, 1, 6, 2], [0, 3, 4, 2, 1], [1, 4, 0, 6, 5, 2]]
  | false, 7, 1, 0, 3 => [[1, 3, 5, 2, 6, 0], [3, 6, 5, 0, 4, 1, 2], [0, 3, 4, 2]]
  | false, 7, 1, 0, 4 => [[1, 3, 5, 2, 6, 0, 4], [0, 5, 6, 4, 1, 2], [0, 3, 4, 2]]
  | false, 7, 1, 1, 5 => [[0, 6, 5, 3, 4, 1, 2], [6, 2, 5, 1], [1, 3, 0, 4, 2]]
  | false, 7, 1, 1, 3 => [[0, 6, 3, 5, 2, 1], [3, 0, 4, 1, 5, 6, 2], [1, 3, 4, 2]]
  | false, 7, 1, 1, 4 => [[0, 6, 5, 3, 4, 1, 2], [4, 6, 2, 5, 1], [1, 3, 0, 4, 2]]
  | false, 7, 1, 4, 5 => [[0, 6, 5, 3, 4, 1, 2], [1, 3, 0, 4, 5, 2], [4, 2, 6]]
  | false, 7, 1, 4, 1 => [[0, 6, 1, 3, 4, 5, 2], [4, 0, 3, 5, 6, 2, 1], [1, 4, 2]]
  | false, 7, 1, 4, 3 => [[0, 6, 3, 5, 2, 1, 4], [1, 3, 0, 4, 5, 6, 2], [3, 4, 2]]
  | false, 7, 2, 5, 5 => [[5, 3, 6, 0, 2, 4, 1], [0, 4, 3, 1, 2, 5, 6]]
  | false, 7, 2, 0, 5 => [[1, 3, 5, 2, 0], [6, 5, 0, 4, 1, 2], [0, 6, 3, 4, 2]]
  | false, 7, 2, 0, 1 => [[0, 5, 3, 1, 4, 2], [0, 6, 5, 2, 1], [1, 6, 3, 4, 0, 2]]
  | false, 7, 2, 0, 2 => [[1, 3, 5, 2, 6, 0], [2, 1, 4, 0, 5, 6, 3], [0, 2, 4, 3]]
  | false, 7, 2, 0, 4 => [[1, 3, 5, 2, 0, 6, 4], [0, 5, 6, 3, 4, 1, 2], [0, 4, 2]]
  | false, 7, 2, 1, 5 => [[0, 2, 5, 3, 1], [6, 3, 4, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 7, 2, 1, 2 => [[0, 2, 5, 3, 1], [2, 6, 5, 1, 4, 3], [1, 2, 4, 0, 6, 3]]
  | false, 7, 2, 1, 4 => [[0, 2, 5, 3, 6, 4, 1], [4, 3, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 7, 2, 4, 5 => [[0, 2, 5, 3, 4], [1, 3, 6, 5, 4, 2], [6, 0, 4, 1, 2]]
  | false, 7, 2, 4, 1 => [[0, 2, 5, 3, 4, 1], [4, 5, 6, 1, 2], [1, 3, 6, 0, 4, 2]]
  | false, 7, 2, 4, 2 => [[0, 2, 5, 3, 1, 4], [1, 2, 6, 5, 4, 3], [2, 4, 0, 6, 3]]
  | false, 7, 3, 5, 5 => [[5, 3, 1, 2, 4, 6, 0], [1, 4, 3, 0, 2, 5, 6]]
  | false, 7, 3, 0, 5 => [[1, 3, 5, 2, 0], [6, 5, 0, 3, 4, 1, 2], [0, 6, 4, 2]]
  | false, 7, 3, 0, 1 => [[0, 5, 3, 1, 6, 4, 2], [0, 2, 1], [1, 4, 3, 0, 6, 5, 2]]
  | false, 7, 3, 0, 2 => [[1, 3, 5, 2, 6, 0], [2, 1, 4, 6, 5, 0, 3], [0, 2, 4, 3]]
  | false, 7, 3, 0, 3 => [[1, 3, 5, 2, 0], [3, 0, 5, 6, 4, 1, 2], [0, 6, 3, 4, 2]]
  | false, 7, 3, 1, 5 => [[0, 2, 5, 3, 1], [6, 0, 3, 4, 1, 2], [1, 5, 6, 4, 2]]
  | false, 7, 3, 1, 2 => [[0, 2, 5, 3, 1], [2, 6, 5, 1, 4, 3], [1, 2, 4, 6, 0, 3]]
  | false, 7, 3, 1, 3 => [[0, 2, 5, 3, 1], [3, 6, 4, 1, 2], [1, 5, 6, 0, 3, 4, 2]]
  | false, 7, 3, 4, 5 => [[0, 2, 5, 3, 4], [1, 3, 0, 6, 5, 4, 2], [6, 4, 1, 2]]
  | false, 7, 3, 4, 1 => [[0, 2, 5, 3, 4, 1], [4, 5, 6, 1, 2], [1, 3, 0, 6, 4, 2]]
  | false, 7, 3, 4, 2 => [[0, 2, 5, 3, 1, 4], [1, 2, 6, 5, 4, 3], [2, 4, 6, 0, 3]]
  | false, 7, 3, 4, 3 => [[0, 2, 5, 3, 6, 4], [1, 3, 0, 6, 5, 4, 2], [3, 4, 1, 2]]
  | false, 7, 4, 5, 5 => [[5, 3, 1, 6, 2, 4, 0], [1, 4, 3, 0, 2, 5, 6]]
  | false, 7, 4, 0, 5 => [[1, 3, 5, 2, 0], [6, 5, 0, 3, 4, 2], [0, 4, 1, 6, 2]]
  | false, 7, 4, 0, 3 => [[1, 3, 5, 2, 0], [3, 6, 5, 0, 4, 2], [0, 3, 4, 1, 6, 2]]
  | false, 7, 4, 0, 4 => [[1, 3, 5, 2, 6, 4, 0], [4, 1, 6, 5, 0, 2], [0, 3, 4, 2]]
  | false, 7, 4, 1, 5 => [[0, 2, 5, 3, 4, 1], [6, 1, 3, 0, 4, 2], [1, 5, 6, 2]]
  | false, 7, 4, 1, 0 => [[0, 2, 5, 3, 1], [0, 3, 4, 1, 6, 2], [1, 5, 6, 0, 4, 2]]
  | false, 7, 4, 1, 3 => [[0, 2, 5, 3, 1], [3, 0, 4, 1, 6, 2], [1, 5, 6, 3, 4, 2]]
  | false, 7, 4, 1, 4 => [[0, 2, 5, 3, 4, 1], [4, 0, 3, 1, 6, 2], [1, 5, 6, 4, 2]]
  | false, 7, 4, 4, 5 => [[0, 2, 5, 3, 4], [1, 3, 0, 4, 5, 6, 2], [6, 1, 4, 2]]
  | false, 7, 4, 4, 0 => [[1, 3, 5, 2, 0, 4], [0, 6, 1, 4, 2], [0, 3, 4, 5, 6, 2]]
  | false, 7, 4, 4, 3 => [[0, 2, 5, 3, 1, 4], [1, 6, 3, 0, 4, 2], [3, 4, 5, 6, 2]]
  | false, 7, 5, 5, 5 => [[5, 3, 6, 1, 2, 4, 0], [1, 4, 3, 0, 2, 5, 6]]
  | false, 7, 5, 0, 5 => [[1, 6, 3, 5, 2, 0], [6, 5, 0, 3, 4, 1, 2], [0, 4, 2]]
  | false, 7, 5, 0, 2 => [[1, 6, 3, 5, 2, 0], [2, 1, 4, 0, 3], [0, 5, 6, 2, 4, 3]]
  | false, 7, 5, 0, 4 => [[1, 6, 3, 5, 2, 0, 4], [0, 5, 6, 4, 1, 2], [0, 3, 4, 2]]
  | false, 7, 5, 1, 5 => [[0, 2, 5, 3, 4, 1], [6, 1, 2], [1, 5, 6, 3, 0, 4, 2]]
  | false, 7, 5, 1, 0 => [[0, 2, 5, 3, 6, 1], [0, 3, 4, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 7, 5, 1, 2 => [[0, 2, 5, 3, 6, 1], [2, 6, 5, 1, 4, 3], [1, 2, 4, 0, 3]]
  | false, 7, 5, 1, 4 => [[0, 2, 5, 3, 4, 1], [4, 6, 1, 2], [1, 5, 6, 3, 0, 4, 2]]
  | false, 7, 5, 4, 5 => [[0, 2, 5, 3, 4], [1, 6, 3, 0, 4, 2], [6, 5, 4, 1, 2]]
  | false, 7, 5, 4, 0 => [[1, 6, 3, 5, 2, 0, 4], [0, 6, 5, 4, 1, 2], [0, 3, 4, 2]]
  | false, 7, 5, 4, 2 => [[0, 2, 5, 3, 6, 1, 4], [1, 2, 6, 5, 4, 3], [2, 4, 0, 3]]
  | false, 7, 6, 5, 5 => [[5, 3, 0, 2, 4, 6, 1], [0, 4, 3, 1, 2, 5, 6]]
  | false, 7, 6, 0, 5 => [[1, 3, 5, 2, 0], [6, 5, 0, 3, 4, 2], [0, 4, 6, 1, 2]]
  | false, 7, 6, 0, 2 => [[1, 3, 5, 2, 6, 4, 0], [2, 0, 3], [0, 5, 6, 1, 2, 4, 3]]
  | false, 7, 6, 0, 3 => [[1, 3, 5, 2, 0], [3, 6, 5, 0, 4, 2], [0, 3, 4, 6, 1, 2]]
  | false, 7, 6, 1, 5 => [[0, 2, 5, 3, 4, 6, 1], [6, 5, 1, 3, 0, 4, 2], [1, 2]]
  | false, 7, 6, 1, 0 => [[0, 2, 5, 3, 1], [0, 3, 4, 6, 1, 2], [1, 5, 6, 0, 4, 2]]
  | false, 7, 6, 1, 2 => [[0, 2, 5, 3, 1], [2, 1, 6, 4, 3], [1, 5, 6, 2, 4, 0, 3]]
  | false, 7, 6, 1, 3 => [[0, 2, 5, 3, 1], [3, 0, 4, 6, 1, 2], [1, 5, 6, 3, 4, 2]]
  | false, 7, 6, 4, 5 => [[0, 2, 5, 3, 4], [1, 6, 5, 4, 2], [6, 4, 0, 3, 1, 2]]
  | false, 7, 6, 4, 0 => [[1, 3, 5, 2, 0, 6, 4], [0, 3, 4, 5, 6, 1, 2], [0, 4, 2]]
  | false, 7, 6, 4, 2 => [[0, 2, 5, 3, 1, 6, 4], [1, 2, 6, 5, 4, 3], [2, 4, 0, 3]]
  | false, 7, 6, 4, 3 => [[0, 2, 5, 3, 6, 4], [1, 3, 0, 4, 2], [3, 4, 5, 6, 1, 2]]
  | false, 7, 8, 5, 5 => [[5, 3, 1, 2, 6, 4, 0], [1, 4, 3, 0, 2, 5, 6]]
  | false, 7, 8, 0, 5 => [[1, 3, 5, 2, 6, 4, 0], [6, 5, 0, 2], [0, 3, 4, 1, 2]]
  | false, 7, 8, 0, 1 => [[0, 5, 3, 1, 6, 2], [0, 3, 4, 6, 5, 2, 1], [1, 4, 0, 2]]
  | false, 7, 8, 0, 3 => [[1, 3, 5, 2, 6, 4, 0], [3, 6, 5, 0, 2], [0, 3, 4, 1, 2]]
  | false, 7, 8, 1, 5 => [[0, 2, 5, 3, 4, 1], [6, 5, 1, 2], [1, 3, 0, 4, 6, 2]]
  | false, 7, 8, 1, 0 => [[0, 2, 5, 3, 1], [0, 3, 4, 6, 5, 1, 2], [1, 4, 0, 6, 2]]
  | false, 7, 8, 1, 3 => [[0, 2, 5, 3, 1], [3, 0, 4, 6, 5, 1, 2], [1, 4, 3, 6, 2]]
  | false, 7, 8, 4, 5 => [[0, 2, 5, 3, 4], [1, 3, 0, 4, 5, 6, 2], [6, 4, 1, 2]]
  | false, 7, 8, 4, 0 => [[1, 3, 5, 2, 6, 4, 0], [4, 5, 6, 0, 2], [0, 3, 4, 1, 2]]
  | false, 7, 8, 4, 1 => [[0, 2, 5, 3, 4, 1], [4, 5, 6, 1, 2], [1, 3, 0, 4, 6, 2]]
  | false, 7, 8, 4, 3 => [[0, 2, 5, 3, 6, 4], [1, 3, 0, 4, 5, 6, 2], [3, 4, 1, 2]]
  | false, 7, 9, 5, 5 => [[5, 3, 6, 4, 1, 2, 0], [1, 3, 0, 4, 2, 5, 6]]
  | false, 7, 9, 0, 5 => [[1, 3, 5, 2, 0], [6, 3, 0, 4, 1, 2], [0, 5, 6, 4, 2]]
  | false, 7, 9, 0, 1 => [[0, 5, 3, 1, 6, 4, 2], [0, 2, 1], [1, 4, 0, 3, 6, 5, 2]]
  | false, 7, 9, 0, 2 => [[1, 3, 5, 2, 0], [2, 1, 4, 6, 5, 0, 3], [0, 4, 2, 6, 3]]
  | false, 7, 9, 1, 5 => [[0, 2, 5, 3, 1], [6, 3, 0, 4, 1, 2], [1, 5, 6, 4, 2]]
  | false, 7, 9, 1, 0 => [[0, 2, 5, 3, 1], [0, 6, 4, 1, 2], [1, 5, 6, 3, 0, 4, 2]]
  | false, 7, 9, 1, 2 => [[0, 2, 5, 3, 1], [2, 6, 5, 1, 4, 0, 3], [1, 2, 4, 6, 3]]
  | false, 7, 9, 4, 5 => [[0, 2, 5, 3, 6, 4], [1, 3, 0, 4, 2], [6, 5, 4, 1, 2]]
  | false, 7, 9, 4, 0 => [[1, 3, 5, 2, 0, 6, 4], [0, 3, 6, 5, 4, 1, 2], [0, 4, 2]]
  | false, 7, 9, 4, 1 => [[0, 2, 5, 3, 6, 4, 1], [4, 5, 6, 1, 2], [1, 3, 0, 4, 2]]
  | false, 7, 9, 4, 2 => [[0, 2, 5, 3, 1, 4], [1, 2, 6, 5, 4, 0, 3], [2, 4, 6, 3]]
  | _, _, _, _, _ => []


private def validCaseA (i1 i2 t3 w3 : Nat) : Bool :=
  let p1 := pair5 i1
  let p2 := pair5 i2
  i1 ≠ i2 &&
  (t3 == 5 || (t3 < 5 && t3 != p1.1.val && t3 != p1.2.val)) &&
  (w3 == 5 || (w3 < 5 && w3 != p2.1.val && w3 != p2.2.val && w3 != t3 && t3 != 5))

private lemma c4_caseA_k5_ok :
    ∀ (b2 : Bool) (t3 w3 : Fin 6),
      let i2 := if b2 then 7 else 1
      validCaseA 0 i2 t3.val w3.val = true →
      checkClean7 (c4CaseAAdj true 0 i2 t3.val w3.val)
        (c4CaseAWitness true 0 i2 t3.val w3.val) (t3.val == 5 && w3.val == 5) = true := by
  decide

private lemma c4_caseA_k5e_1_ok :
    ∀ (i2 : Fin 9) (t3 w3 : Fin 6),
      validCaseA 1 (i2.val + 1) t3.val w3.val = true →
      checkClean7 (c4CaseAAdj false 1 (i2.val + 1) t3.val w3.val)
        (c4CaseAWitness false 1 (i2.val + 1) t3.val w3.val) (t3.val == 5 && w3.val == 5) = true := by
  decide

private lemma c4_caseA_k5e_7_ok :
    ∀ (i2 : Fin 9) (t3 w3 : Fin 6),
      validCaseA 7 (i2.val + 1) t3.val w3.val = true →
      checkClean7 (c4CaseAAdj false 7 (i2.val + 1) t3.val w3.val)
        (c4CaseAWitness false 7 (i2.val + 1) t3.val w3.val) (t3.val == 5 && w3.val == 5) = true := by
  decide

/-- Build a `PathPiece H` from a validated nodup vertex list on `Fin 7`, preserving endpoints and edges. -/
private lemma mkPieceOfList7 {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj]
    (l : List (Fin 7)) (hnd : l.Nodup)
    (hw : checkWalk7 (fun a b => decide (H.Adj a b)) l = true) :
    ∃ P : PathPiece H, P.walk.edges = listEdges7 l ∧
      ∀ z : Fin 7, (z = P.fst ∨ z = P.snd) ↔ isEnd7 z l = true := by
  have hwalk : ∀ (a b : Fin 7) (rest : List (Fin 7)),
      (a :: b :: rest).Nodup →
      checkWalk7 (fun x y => decide (H.Adj x y)) (a :: b :: rest) = true →
      ∃ (e : Fin 7) (w : H.Walk a e),
        w.support = a :: b :: rest ∧ w.edges = listEdges7 (a :: b :: rest) ∧
        a ≠ e ∧ e = (b :: rest).getLastD a := by
    intro a b rest
    induction rest generalizing a b with
    | nil =>
      intro hnd2 hw2
      simp only [checkWalk7, Bool.and_true, decide_eq_true_eq] at hw2
      have hab : a ≠ b := (List.nodup_cons.mp hnd2).1 |> fun h heq => h (heq ▸ List.mem_cons_self)
      exact ⟨b, Walk.cons hw2 Walk.nil, rfl, rfl, hab, rfl⟩
    | cons c rest' ih =>
      intro hnd3 hw3
      have hw3' : H.Adj a b ∧ checkWalk7 (fun x y => decide (H.Adj x y)) (b :: c :: rest') = true := by
        change (decide (H.Adj a b) && checkWalk7 (fun x y => decide (H.Adj x y)) (b :: c :: rest')) = true at hw3
        simpa [Bool.and_eq_true] using hw3
      have hnd_cons := List.nodup_cons.mp hnd3
      obtain ⟨e, w, hsupp, hedges, _, hlast⟩ := ih b c hnd_cons.2 hw3'.2
      have hae : a ≠ e := fun heq => hnd_cons.1 (by rw [← hsupp, heq]; exact Walk.end_mem_support w)
      exact ⟨e, Walk.cons hw3'.1 w, by simp [Walk.support_cons, hsupp],
        by simp [Walk.edges_cons, listEdges7, hedges], hae, by simpa [List.getLastD] using hlast⟩
  match l with
  | [] => simp [checkWalk7] at hw
  | [_] => simp [checkWalk7] at hw
  | a :: b :: rest =>
    obtain ⟨e, w, hsupp, hedges, hae, hlast⟩ := hwalk a b rest hnd hw
    have hp : w.IsPath := Walk.IsPath.mk' (hsupp.symm ▸ hnd)
    refine ⟨⟨a, e, w, hp, hae⟩, hedges, fun z => ?_⟩
    simp only [isEnd7, Bool.or_eq_true, beq_iff_eq, hlast]

/-- Soundness of `checkClean7`: converts a kernel-verified witness list into a genuine
`IsCleanDecomp` on `Fin 7` hitting at most half of `V_E`, plus `forbidUV`! -/
private lemma clean7_of_checkClean7 {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj]
    {adj : Fin 7 → Fin 7 → Bool} (hadj : ∀ x y : Fin 7, H.Adj x y ↔ adj x y = true)
    {ws : List (List (Fin 7))} {forbidUV : Bool}
    (hchk : checkClean7 adj ws forbidUV = true) :
    ∃ L : List (PathPiece H),
      IsCleanDecomp H L ∧
      2 * (evenSupport H L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts H).card ∧
      (forbidUV = true → ∀ P ∈ L, ¬ ((P.fst = 5 ∧ P.snd = 6) ∨ (P.fst = 6 ∧ P.snd = 5))) := by
  have hfun : (fun a b => decide (H.Adj a b)) = adj := by
    funext a b; cases h : adj a b
    · simp [hadj a b, h]
    · simp [hadj a b, h]
  simp only [checkClean7, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hall, hflat_nd⟩, hcov⟩, hclean_b⟩, hhalf_b⟩, hfuv_b⟩ := hchk
  have hbuild : ∀ (ls : List (List (Fin 7))),
      (∀ l ∈ ls, l.Nodup ∧ checkWalk7 adj l = true) →
      (ls.map listEdges7).flatten.Nodup →
      ∃ L : List (PathPiece H),
        PairwiseEdgeDisj L ∧
        (∀ e : Sym2 (Fin 7), e ∈ edgeUnion L ↔ e ∈ (ls.map listEdges7).flatten) ∧
        (∀ z : Fin 7, endCount L z = ls.countP (isEnd7 z)) ∧
        (∀ P ∈ L, ∃ l ∈ ls, ∀ z : Fin 7, (z = P.fst ∨ z = P.snd) ↔ isEnd7 z l = true) := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      exact ⟨[], List.Pairwise.nil, fun e => by simp [edgeUnion], fun _ => rfl, fun _ h => nomatch h⟩
    | cons l ls' ih =>
      intro hall' hnd'
      have h1 := hall' l List.mem_cons_self
      obtain ⟨P, hPe, hPend⟩ := mkPieceOfList7 (H := H) l h1.1 (by rw [hfun]; exact h1.2)
      rw [List.map_cons, List.flatten_cons, List.nodup_append] at hnd'
      obtain ⟨L', hdisj', hunion', hend', hmem'⟩ :=
        ih (fun l' hl' => hall' l' (List.mem_cons_of_mem l hl')) hnd'.2.1
      refine ⟨P :: L', ?_, ?_, ?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, hdisj'⟩
        rw [Set.disjoint_left]; intro e heP heQ
        rw [Walk.mem_edges_toSubgraph, hPe] at heP
        have heL' : e ∈ edgeUnion L' := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
        rw [hunion'] at heL'
        exact hnd'.2.2 e heP e heL' rfl
      · intro e
        simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.map_cons, List.flatten_cons,
          List.mem_append]
        constructor
        · rintro ⟨Q, rfl | hQ, heQ⟩
          · left; rwa [Walk.mem_edges_toSubgraph, hPe] at heQ
          · right; exact (hunion' e).mp (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩)
        · rintro (he1 | he2)
          · exact ⟨P, Or.inl rfl, by rw [Walk.mem_edges_toSubgraph, hPe]; exact he1⟩
          · rcases Set.mem_iUnion₂.mp ((hunion' e).mpr he2) with ⟨Q, hQ, heQ⟩
            exact ⟨Q, Or.inr hQ, heQ⟩
      · intro z
        rw [endCount_cons, List.countP_cons, hend' z]
        by_cases h : isEnd7 z l = true
        · simp [h, (hPend z).mpr h, Nat.add_comm]
        · simp [h, mt (hPend z).mp h]
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact ⟨l, List.mem_cons_self, hPend⟩
        · obtain ⟨l', hl', hl'end⟩ := hmem' Q hQ'
          exact ⟨l', List.mem_cons_of_mem l hl', hl'end⟩
  obtain ⟨L, hdisj, hunion_mem, hend_eq, hP_mem⟩ := hbuild ws hall hflat_nd
  have hcov_L : edgeUnion L = H.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rw [hunion_mem]
    constructor
    · intro he
      have he' : s(x, y) ∈ edgeUnion L := (hunion_mem _).mpr he
      rcases Set.mem_iUnion₂.mp he' with ⟨P, _, hPe⟩
      exact P.walk.toSubgraph.edgeSet_subset hPe
    · intro hxy
      rcases hcov x (List.mem_finRange x) y (List.mem_finRange y) with hfalse | hin
      · exact absurd ((hadj x y).mp hxy) (by rw [hfalse]; decide)
      · exact hin
  have hdeg_eq : ∀ z : Fin 7, deg7 adj z = H.degree z := by
    intro z
    rw [deg7, ← H.card_neighborFinset_eq_degree, List.countP_eq_length_filter]
    have hnodup : ((List.finRange 7).filter (fun w => adj z w)).Nodup := (List.nodup_finRange 7).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext w
    rw [List.mem_toFinset, List.mem_filter, mem_neighborFinset, hadj z w]
    simp
  have hclean : IsCleanDecomp H L := by
    refine ⟨⟨hdisj, hcov_L⟩, ?_, ?_⟩
    · intro z hodd
      have hc := hclean_b z (List.mem_finRange z)
      rw [hdeg_eq z, ← hend_eq z] at hc
      have hmod : H.degree z % 2 = 1 := Nat.odd_iff.mp hodd
      simpa [hmod] using hc
    · intro z hev
      have hc := hclean_b z (List.mem_finRange z)
      rw [hdeg_eq z, ← hend_eq z] at hc
      have hmod : H.degree z % 2 = 0 := Nat.even_iff.mp hev
      simpa [hmod] using hc
  have hhalf : 2 * (evenSupport H L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts H).card := by
    have hcard_S : (evenSupport H L).card =
        (List.finRange 7).countP (fun z => deg7 adj z % 2 == 0 && ws.countP (isEnd7 z) == 2) := by
      rw [List.countP_eq_length_filter]
      have hnodup : ((List.finRange 7).filter
          (fun z => deg7 adj z % 2 == 0 && ws.countP (isEnd7 z) == 2)).Nodup :=
        (List.nodup_finRange 7).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1; ext z
      rw [mem_evenSupport, List.mem_toFinset, List.mem_filter]
      simp [hdeg_eq z, hend_eq z, Nat.even_iff]
    have hcard_E : (C3HalfCleanMasterSkeleton.evenVerts H).card =
        (List.finRange 7).countP (fun z => deg7 adj z % 2 == 0) := by
      rw [List.countP_eq_length_filter]
      have hnodup : ((List.finRange 7).filter (fun z => deg7 adj z % 2 == 0)).Nodup :=
        (List.nodup_finRange 7).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1; ext z
      rw [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, List.mem_toFinset, List.mem_filter]
      simp [hdeg_eq z, Nat.even_iff]
    rw [hcard_S, hcard_E]; exact hhalf_b
  refine ⟨L, hclean, hhalf, ?_⟩
  intro hfuv P hP h56
  obtain ⟨l, hl_mem, hl_end⟩ := hP_mem P hP
  rcases hfuv_b with hf | hall_fuv
  · exact Bool.false_ne_true (hf.symm.trans hfuv)
  · have hnot := hall_fuv l hl_mem
    have h5 : isEnd7 5 l = true := (hl_end 5).mp (by rcases h56 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
    have h6 : isEnd7 6 l = true := (hl_end 6).mp (by rcases h56 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
    simp [h5, h6] at hnot

/-- Helper: map any `K₅` or `K₅ - e` 5-vertex subgraph `C` + `{u, v}` (`Case A`) into the
canonical `Fin 7` graph and pull back its kernel-verified clean decomposition! -/
lemma c4_caseA_clean_on_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)]
    {u v t₁ t₂ w₁ w₂ : V}
    (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (ht1S : t₁ ∈ S) (ht2S : t₂ ∈ S) (hw1S : w₁ ∈ S) (hw2S : w₂ ∈ S)
    (ht1_ne : t₁ ≠ u ∧ t₁ ≠ v) (ht2_ne : t₂ ≠ u ∧ t₂ ≠ v)
    (hw1_ne : w₁ ≠ u ∧ w₁ ≠ v) (hw2_ne : w₂ ≠ u ∧ w₂ ≠ v)
    (ht12 : t₁ ≠ t₂) (hw12 : w₁ ≠ w₂) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    {t3_opt w3_opt : Option V}
    (ht3_spec : ∀ x, t3_opt = some x → x ∈ S ∧ x ≠ u ∧ x ≠ v ∧ x ≠ t₁ ∧ x ≠ t₂)
    (hw3_spec : ∀ y, w3_opt = some y → y ∈ S ∧ y ≠ u ∧ y ≠ v ∧ y ≠ w₁ ∧ y ≠ w₂ ∧ t3_opt ≠ some y)
    (hopt_ord : t3_opt = none → w3_opt = none)
    (hcardS : Fintype.card {z : V // z ∈ S} = 7)
    (hC_exc : let VC := {z : V // z ∈ S ∧ z ≠ u ∧ z ≠ v}
      let C : SimpleGraph VC := {
        Adj := fun x y => G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(t₁, t₂) ∨ s(x.1, y.1) = s(w₁, w₂)
        symm := ⟨fun _ _ h => by rcases h with h | h | h; exact Or.inl h.symm; exact Or.inr (Or.inl (Sym2.eq_swap.trans h)); exact Or.inr (Or.inr (Sym2.eq_swap.trans h))⟩
        loopless := ⟨fun x h => by
          rcases h with h | h | h
          · exact G.loopless.irrefl _ h
          · exact ht12 (by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1.symm.trans h2; exact h2.symm.trans h1)
          · exact hw12 (by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1.symm.trans h2; exact h2.symm.trans h1)⟩
      }
      C5HalfCleanCore.IsK5 C ∨ C5HalfCleanCore.IsK5MinusE C)
    (hnt12 : ¬ G.Adj t₁ t₂) (hnw12 : ¬ G.Adj w₁ w₂)
    (hG_u : ∀ z ∈ S, G.Adj u z ↔ (z = v ∨ z = t₁ ∨ z = t₂ ∨ t3_opt = some z))
    (hG_v : ∀ z ∈ S, G.Adj v z ↔ (z = u ∨ z = w₁ ∨ z = w₂ ∨ w3_opt = some z)) :
    let H := G.induce S
    ∃ L_H : List (PathPiece H),
      IsCleanDecomp H L_H ∧
      2 * (evenSupport H L_H).card ≤ (C3HalfCleanMasterSkeleton.evenVerts H).card ∧
      (t3_opt = none ∧ w3_opt = none →
        ∀ P ∈ L_H, ¬ ((P.fst.1 = u ∧ P.snd.1 = v) ∨ (P.fst.1 = v ∧ P.snd.1 = u))) := by
  classical
  let H := G.induce S
  let VC := {z : V // z ∈ S ∧ z ≠ u ∧ z ≠ v}
  let C : SimpleGraph VC := {
    Adj := fun x y => G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(t₁, t₂) ∨ s(x.1, y.1) = s(w₁, w₂)
    symm := ⟨fun _ _ h => by
      rcases h with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl (Sym2.eq_swap.trans h))
      · exact Or.inr (Or.inr (Sym2.eq_swap.trans h))⟩
    loopless := ⟨fun x h => by
      rcases h with h | h | h
      · exact G.loopless.irrefl _ h
      · exact ht12 (by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1.symm.trans h2; exact h2.symm.trans h1)
      · exact hw12 (by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1.symm.trans h2; exact h2.symm.trans h1)⟩
  }
  have hcanon5 : ∃ (isK5 : Bool) (i1 i2 : Nat) (e5 : Fin 5 ≃ VC),
      (isK5 = true → i1 = 0 ∧ (i2 = 1 ∨ i2 = 7)) ∧
      (isK5 = false → (i1 = 1 ∨ i1 = 7) ∧ 1 ≤ i2 ∧ i2 ≤ 9 ∧ i2 ≠ i1) ∧
      (∀ x y : Fin 5, C.Adj (e5 x) (e5 y) ↔ x ≠ y ∧ (isK5 = true ∨ s(x, y) ≠ s((0 : Fin 5), 1))) ∧
      s((e5 (pair5 i1).1).1, (e5 (pair5 i1).2).1) = s(t₁, t₂) ∧
      s((e5 (pair5 i2).1).1, (e5 (pair5 i2).2).1) = s(w₁, w₂) := by
    let vt1 : VC := ⟨t₁, ht1S, ht1_ne⟩
    let vt2 : VC := ⟨t₂, ht2S, ht2_ne⟩
    let vw1 : VC := ⟨w₁, hw1S, hw1_ne⟩
    let vw2 : VC := ⟨w₂, hw2S, hw2_ne⟩
    have hvt12 : vt1 ≠ vt2 := fun h => ht12 (congrArg Subtype.val h)
    have hvw12 : vw1 ≠ vw2 := fun h => hw12 (congrArg Subtype.val h)
    have hcard_VC : Fintype.card VC = 5 := by
      rcases hC_exc with hK5 | hK5e
      · exact hK5.1
      · exact hK5e.1
    have mkEquiv5 : ∀ (a0 a1 a2 a3 a4 : VC),
        a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 →
        a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 →
        a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
        ∃ e : Fin 5 ≃ VC, e 0 = a0 ∧ e 1 = a1 ∧ e 2 = a2 ∧ e 3 = a3 ∧ e 4 = a4 := by
      intro a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      let f : Fin 5 → VC
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
      have hinj : Function.Injective f := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> dsimp [f] at hxy <;> first
          | rfl
          | exact absurd hxy h01 | exact absurd hxy h01.symm
          | exact absurd hxy h02 | exact absurd hxy h02.symm
          | exact absurd hxy h03 | exact absurd hxy h03.symm
          | exact absurd hxy h04 | exact absurd hxy h04.symm
          | exact absurd hxy h12 | exact absurd hxy h12.symm
          | exact absurd hxy h13 | exact absurd hxy h13.symm
          | exact absurd hxy h14 | exact absurd hxy h14.symm
          | exact absurd hxy h23 | exact absurd hxy h23.symm
          | exact absurd hxy h24 | exact absurd hxy h24.symm
          | exact absurd hxy h34 | exact absurd hxy h34.symm
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hcard_VC]⟩
      exact ⟨Equiv.ofBijective f hbij, rfl, rfl, rfl, rfl, rfl⟩
    have pick2 : ∀ s : Finset VC, s.card = 2 → ∃ a b : VC, a ≠ b ∧ a ∈ s ∧ b ∈ s := by
      intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      exact ⟨a, b, hab, by simp, by simp⟩
    rcases hC_exc with hK5 | hK5e
    · by_cases hsh : vw1 = vt1 ∨ vw1 = vt2 ∨ vw2 = vt1 ∨ vw2 = vt2
      · have hex3 : ∃ a0 a1 a2 : VC, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
            s(a0.1, a1.1) = s(t₁, t₂) ∧ s(a0.1, a2.1) = s(w₁, w₂) := by
          rcases hsh with h | h | h | h
          · refine ⟨vt1, vt2, vw2, hvt12, h ▸ hvw12, ?_, rfl, by rw [← h]⟩
            intro heq; apply he12; rw [show w₁ = t₁ from congrArg Subtype.val h, show w₂ = t₂ from congrArg Subtype.val heq.symm]
          · refine ⟨vt2, vt1, vw2, hvt12.symm, h ▸ hvw12, ?_, Sym2.eq_swap, by rw [← h]⟩
            intro heq; apply he12; rw [show w₁ = t₂ from congrArg Subtype.val h, show w₂ = t₁ from congrArg Subtype.val heq.symm, Sym2.eq_swap]
          · refine ⟨vt1, vt2, vw1, hvt12, h ▸ hvw12.symm, ?_, rfl, by rw [← h, Sym2.eq_swap]⟩
            intro heq; apply he12; rw [show w₂ = t₁ from congrArg Subtype.val h, show w₁ = t₂ from congrArg Subtype.val heq.symm, Sym2.eq_swap]
          · refine ⟨vt2, vt1, vw1, hvt12.symm, h ▸ hvw12.symm, ?_, Sym2.eq_swap, by rw [← h, Sym2.eq_swap]⟩
            intro heq; apply he12; rw [show w₂ = t₂ from congrArg Subtype.val h, show w₁ = t₁ from congrArg Subtype.val heq.symm]
        obtain ⟨a0, a1, a2, h01, h02, h12, he1_eq, he2_eq⟩ := hex3
        have hc2 : (((Finset.univ.erase a0).erase a1).erase a2).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_VC]
        obtain ⟨a3, a4, h34, ha3, ha4⟩ := pick2 _ hc2
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha3 ha4
        obtain ⟨e5, he0, he1, he2, _, _⟩ :=
          mkEquiv5 a0 a1 a2 a3 a4 h01 h02 ha3.2.2.symm ha4.2.2.symm h12 ha3.2.1.symm ha4.2.1.symm ha3.1.symm ha4.1.symm h34
        refine ⟨true, 0, 1, e5, fun _ => ⟨rfl, Or.inl rfl⟩, fun h => Bool.noConfusion h, fun x y => ?_, ?_, ?_⟩
        · simp only [true_or, and_true]; exact ⟨fun h heq => C.loopless.irrefl _ (heq ▸ h), fun h => hK5.2 _ _ (e5.injective.ne h)⟩
        · simp only [pair5, he0, he1]; exact he1_eq
        · simp only [pair5, he0, he2]; exact he2_eq
      · push Not at hsh
        obtain ⟨h11, h12', h21, h22⟩ := hsh
        have hc1 : ((((Finset.univ.erase vt1).erase vt2).erase vw1).erase vw2).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw12.symm, Finset.mem_erase.mpr ⟨h22, Finset.mem_erase.mpr ⟨h21, Finset.mem_univ _⟩⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12', Finset.mem_erase.mpr ⟨h11, Finset.mem_univ _⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvt12.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_VC]
        obtain ⟨a4, ha4_eq⟩ := Finset.card_eq_one.mp hc1
        have ha4 : a4 ∈ (((Finset.univ.erase vt1).erase vt2).erase vw1).erase vw2 := ha4_eq ▸ Finset.mem_singleton_self _
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha4
        obtain ⟨e5, he0, he1, he2, he3, _⟩ :=
          mkEquiv5 vt1 vt2 vw1 vw2 a4 hvt12 h11.symm h21.symm ha4.2.2.2.symm
            h12'.symm h22.symm ha4.2.2.1.symm hvw12 ha4.2.1.symm ha4.1.symm
        refine ⟨true, 0, 7, e5, fun _ => ⟨rfl, Or.inr rfl⟩, fun h => Bool.noConfusion h, fun x y => ?_, ?_, ?_⟩
        · simp only [true_or, and_true]; exact ⟨fun h heq => C.loopless.irrefl _ (heq ▸ h), fun h => hK5.2 _ _ (e5.injective.ne h)⟩
        · simp only [pair5, he0, he1]; rfl
        · simp only [pair5, he2, he3]; rfl
    · obtain ⟨_, o1, o2, ho12, hadj_C⟩ := hK5e
      have hvt_ne_o : s(vt1, vt2) ≠ s(o1, o2) := by
        have hC_e1 : C.Adj vt1 vt2 := Or.inr (Or.inl rfl)
        exact (hadj_C vt1 vt2 hvt12).mp hC_e1
      have hvw_ne_o : s(vw1, vw2) ≠ s(o1, o2) := by
        have hC_e2 : C.Adj vw1 vw2 := Or.inr (Or.inr rfl)
        exact (hadj_C vw1 vw2 hvw12).mp hC_e2
      have hex_e5 : ∃ (i1 : Nat) (e5 : Fin 5 ≃ VC), (i1 = 1 ∨ i1 = 7) ∧
          s(e5 0, e5 1) = s(o1, o2) ∧
          s((e5 (pair5 i1).1).1, (e5 (pair5 i1).2).1) = s(t₁, t₂) := by
        by_cases htouch : vt1 = o1 ∨ vt1 = o2 ∨ vt2 = o1 ∨ vt2 = o2
        · have hex3 : ∃ a0 a1 a2 : VC, s(a0, a1) = s(o1, o2) ∧ a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
              s(a0.1, a2.1) = s(t₁, t₂) := by
            rcases htouch with h | h | h | h
            · refine ⟨o1, o2, vt2, rfl, ho12, h ▸ hvt12, ?_, by rw [← h]⟩
              intro heq; exact hvt_ne_o (by rw [h, heq])
            · refine ⟨o2, o1, vt2, Sym2.eq_swap, ho12.symm, h ▸ hvt12, ?_, by rw [← h]⟩
              intro heq; exact hvt_ne_o (by rw [h, heq, Sym2.eq_swap])
            · refine ⟨o1, o2, vt1, rfl, ho12, h ▸ hvt12.symm, ?_, by rw [← h, Sym2.eq_swap]⟩
              intro heq; exact hvt_ne_o (by rw [h, heq, Sym2.eq_swap])
            · refine ⟨o2, o1, vt1, Sym2.eq_swap, ho12.symm, h ▸ hvt12.symm, ?_, by rw [← h, Sym2.eq_swap]⟩
              intro heq; exact hvt_ne_o (by rw [h, heq])
          obtain ⟨a0, a1, a2, hs01, h01, h02, h12, he1_eq⟩ := hex3
          have hc2 : (((Finset.univ.erase a0).erase a1).erase a2).card = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_VC]
          obtain ⟨a3, a4, h34, ha3, ha4⟩ := pick2 _ hc2
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha3 ha4
          obtain ⟨e5, he0, he1, he2, _, _⟩ :=
            mkEquiv5 a0 a1 a2 a3 a4 h01 h02 ha3.2.2.symm ha4.2.2.symm h12 ha3.2.1.symm ha4.2.1.symm ha3.1.symm ha4.1.symm h34
          exact ⟨1, e5, Or.inl rfl, by rw [he0, he1]; exact hs01, by simp only [pair5, he0, he2]; exact he1_eq⟩
        · push Not at htouch
          obtain ⟨h11, h12', h21, h22⟩ := htouch
          have hc1 : ((((Finset.univ.erase o1).erase o2).erase vt1).erase vt2).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvt12.symm, Finset.mem_erase.mpr ⟨h22, Finset.mem_erase.mpr ⟨h21, Finset.mem_univ _⟩⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12', Finset.mem_erase.mpr ⟨h11, Finset.mem_univ _⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_VC]
          obtain ⟨a4, ha4_eq⟩ := Finset.card_eq_one.mp hc1
          have ha4 : a4 ∈ (((Finset.univ.erase o1).erase o2).erase vt1).erase vt2 := ha4_eq ▸ Finset.mem_singleton_self _
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha4
          obtain ⟨e5, he0, he1, he2, he3, _⟩ :=
            mkEquiv5 o1 o2 vt1 vt2 a4 ho12 h11.symm h21.symm ha4.2.2.2.symm
              h12'.symm h22.symm ha4.2.2.1.symm hvt12 ha4.2.1.symm ha4.1.symm
          exact ⟨7, e5, Or.inr rfl, by rw [he0, he1], by simp only [pair5, he2, he3]; rfl⟩
      obtain ⟨i1, e5, hi1, hs01, he1_eq⟩ := hex_e5
      let q1 := e5.symm vw1
      let q2 := e5.symm vw2
      have hq12 : q1 ≠ q2 := fun h => hvw12 (e5.symm.injective h)
      have hq_ne01 : s(q1, q2) ≠ s((0 : Fin 5), 1) := by
        intro heq
        apply hvw_ne_o
        have h1 : s(e5 q1, e5 q2) = s(e5 0, e5 1) := by
          have := congrArg (Sym2.map e5) heq; simpa [Sym2.map_mk] using this
        simpa [q1, q2, hs01] using h1
      have hex_i2 : ∃ i2 : Nat, 1 ≤ i2 ∧ i2 ≤ 9 ∧ s((pair5 i2).1, (pair5 i2).2) = s(q1, q2) := by
        have hfind : ∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s((0 : Fin 5), 1) →
            ∃ i2 : Fin 9, s((pair5 (i2.val + 1)).1, (pair5 (i2.val + 1)).2) = s(a, b) := by
          decide
        obtain ⟨i2, hi2⟩ := hfind q1 q2 hq12 hq_ne01
        exact ⟨i2.val + 1, by omega, by omega, hi2⟩
      obtain ⟨i2, hi2_ge, hi2_le, hi2_eq⟩ := hex_i2
      have he2_eq : s((e5 (pair5 i2).1).1, (e5 (pair5 i2).2).1) = s(w₁, w₂) := by
        have h1 : s(e5 (pair5 i2).1, e5 (pair5 i2).2) = s(vw1, vw2) := by
          have := congrArg (Sym2.map e5) hi2_eq
          simpa [Sym2.map_mk, q1, q2] using this
        have h2 := congrArg (Sym2.map Subtype.val) h1
        simpa [Sym2.map_mk, vw1, vw2] using h2
      have hi2_ne : i2 ≠ i1 := by
        intro h; subst h; exact he12 (he1_eq.symm.trans he2_eq)
      refine ⟨false, i1, i2, e5, fun h => Bool.noConfusion h, fun _ => ⟨hi1, hi2_ge, hi2_le, hi2_ne⟩,
        fun x y => ?_, he1_eq, he2_eq⟩
      simp only [Bool.false_eq_true, false_or]
      constructor
      · intro hadj
        have hxy : x ≠ y := fun h => C.loopless.irrefl _ (h ▸ hadj)
        refine ⟨hxy, fun h01 => ?_⟩
        have h1 : s(e5 x, e5 y) = s(o1, o2) := by
          have := congrArg (Sym2.map e5) h01
          simpa [Sym2.map_mk, hs01] using this
        exact (hadj_C (e5 x) (e5 y) (e5.injective.ne hxy)).mp hadj h1
      · rintro ⟨hxy, hne01⟩
        refine (hadj_C (e5 x) (e5 y) (e5.injective.ne hxy)).mpr (fun h01 => hne01 ?_)
        have h1 : s(e5 x, e5 y) = s(e5 0, e5 1) := h01.trans hs01.symm
        have := congrArg (Sym2.map e5.symm) h1
        simpa [Sym2.map_mk] using this
  obtain ⟨isK5, i1, i2, e5, hk5_c, hk5e_c, hC_adj, he1_eq, he2_eq⟩ := hcanon5
  have ht3_n_ex : ∃ t3_n : Fin 6,
      (t3_opt = none → t3_n.val = 5) ∧
      (∀ x, t3_opt = some x → ∃ hxs : x ∈ S ∧ x ≠ u ∧ x ≠ v, t3_n.val = (e5.symm ⟨x, hxs⟩).val) := by
    cases ht : t3_opt with
    | none => exact ⟨5, fun _ => rfl, fun _ h => by simp at h⟩
    | some x =>
      have hxs := ht3_spec x ht
      refine ⟨⟨(e5.symm ⟨x, hxs.1, hxs.2.1, hxs.2.2.1⟩).val, by omega⟩, fun h => by simp at h, fun x' hx' => ?_⟩
      rcases Option.some.inj hx' with rfl
      exact ⟨⟨hxs.1, hxs.2.1, hxs.2.2.1⟩, rfl⟩
  obtain ⟨t3_n, ht3_none, ht3_some⟩ := ht3_n_ex
  have hw3_n_ex : ∃ w3_n : Fin 6,
      (w3_opt = none → w3_n.val = 5) ∧
      (∀ y, w3_opt = some y → ∃ hys : y ∈ S ∧ y ≠ u ∧ y ≠ v, w3_n.val = (e5.symm ⟨y, hys⟩).val) := by
    cases hw : w3_opt with
    | none => exact ⟨5, fun _ => rfl, fun _ h => by simp at h⟩
    | some y =>
      have hys := hw3_spec y hw
      refine ⟨⟨(e5.symm ⟨y, hys.1, hys.2.1, hys.2.2.1⟩).val, by omega⟩, fun h => by simp at h, fun y' hy' => ?_⟩
      rcases Option.some.inj hy' with rfl
      exact ⟨⟨hys.1, hys.2.1, hys.2.2.1⟩, rfl⟩
  obtain ⟨w3_n, hw3_none, hw3_some⟩ := hw3_n_ex
  let f7 : Fin 7 → {z : V // z ∈ S} := fun k =>
    if hk : k.val < 5 then ⟨(e5 ⟨k.val, hk⟩).1, (e5 ⟨k.val, hk⟩).2.1⟩
    else if k.val = 5 then ⟨u, huS⟩ else ⟨v, hvS⟩
  have hf7_inj : Function.Injective f7 := by
    intro a b hab
    by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
    · simp only [f7, ha, hb, ↓reduceDIte] at hab
      have hval : (e5 ⟨a.val, ha⟩).1 = (e5 ⟨b.val, hb⟩).1 := congrArg (Subtype.val : {z : V // z ∈ S} → V) hab
      have h1 : e5 ⟨a.val, ha⟩ = e5 ⟨b.val, hb⟩ := Subtype.ext hval
      exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (e5.injective h1))
    · simp only [f7, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab with hb5
      · exact absurd (congrArg (Subtype.val : {z : V // z ∈ S} → V) hab) (e5 ⟨a.val, ha⟩).2.2.1
      · exact absurd (congrArg (Subtype.val : {z : V // z ∈ S} → V) hab) (e5 ⟨a.val, ha⟩).2.2.2
    · simp only [f7, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab with ha5
      · exact absurd (congrArg (Subtype.val : {z : V // z ∈ S} → V) hab).symm (e5 ⟨b.val, hb⟩).2.2.1
      · exact absurd (congrArg (Subtype.val : {z : V // z ∈ S} → V) hab).symm (e5 ⟨b.val, hb⟩).2.2.2
    · simp only [f7, ha, hb, ↓reduceDIte] at hab
      split_ifs at hab with ha5 hb5
      · exact Fin.ext (by omega)
      · exact absurd (congrArg (Subtype.val : {z : V // z ∈ S} → V) hab) huv
      · exact absurd (congrArg (Subtype.val : {z : V // z ∈ S} → V) hab).symm huv
      · exact Fin.ext (by omega)
  have hf7_bij : Function.Bijective f7 :=
    (Fintype.bijective_iff_injective_and_card f7).mpr ⟨hf7_inj, by rw [Fintype.card_fin, hcardS]⟩
  let e7 : Fin 7 ≃ {z : V // z ∈ S} := Equiv.ofBijective f7 hf7_bij
  have hiso_adj : ∀ x y : Fin 7, H.Adj (e7 x) (e7 y) ↔
      c4CaseAAdj isK5 i1 i2 t3_n.val w3_n.val x y = true := by
    have hmem_p : ∀ (p : Fin 5 × Fin 5) (a b : Fin 5),
        isPair5 a.val b.val p = true ↔ s(a, b) = s(p.1, p.2) := by
      intro p a b
      simp only [isPair5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Sym2.eq_iff, Fin.ext_iff]
    have hmem_p_eq : ∀ (k : Fin 5) (a b : V) (i : Nat),
        s((e5 (pair5 i).1).1, (e5 (pair5 i).2).1) = s(a, b) →
        ((e5 k).1 = a ∨ (e5 k).1 = b ↔ k.val = (pair5 i).1.val ∨ k.val = (pair5 i).2.val) := by
      intro k a b i hs
      have h1 : (e5 k).1 = a ∨ (e5 k).1 = b ↔ (e5 k).1 ∈ s(a, b) := by simp [Sym2.mem_iff]
      rw [h1, ← hs, Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · left; exact congrArg Fin.val (e5.injective (Subtype.ext h))
        · right; exact congrArg Fin.val (e5.injective (Subtype.ext h))
      · rintro (h | h)
        · left; rw [show k = (pair5 i).1 from Fin.ext h]
        · right; rw [show k = (pair5 i).2 from Fin.ext h]
    have ht3_eq : ∀ k : Fin 5, t3_opt = some (e5 k).1 ↔ k.val = t3_n.val := by
      intro k
      cases ht : t3_opt with
      | none =>
        rw [ht3_none ht]; exact ⟨fun h => by simp at h, fun h => by omega⟩
      | some x =>
        obtain ⟨hxs, htn⟩ := ht3_some x ht
        rw [htn]
        constructor
        · intro hx
          have hx' : x = (e5 k).1 := Option.some.inj hx
          have hsub : (⟨x, hxs⟩ : VC) = e5 k := Subtype.ext hx'
          rw [hsub, e5.symm_apply_apply]
        · intro hk
          have hfin : k = e5.symm ⟨x, hxs⟩ := Fin.ext hk
          rw [hfin, e5.apply_symm_apply]
    have hw3_eq : ∀ k : Fin 5, w3_opt = some (e5 k).1 ↔ k.val = w3_n.val := by
      intro k
      cases hw : w3_opt with
      | none =>
        rw [hw3_none hw]; exact ⟨fun h => by simp at h, fun h => by omega⟩
      | some y =>
        obtain ⟨hys, hwn⟩ := hw3_some y hw
        rw [hwn]
        constructor
        · intro hy
          have hy' : y = (e5 k).1 := Option.some.inj hy
          have hsub : (⟨y, hys⟩ : VC) = e5 k := Subtype.ext hy'
          rw [hsub, e5.symm_apply_apply]
        · intro hk
          have hfin : k = e5.symm ⟨y, hys⟩ := Fin.ext hk
          rw [hfin, e5.apply_symm_apply]
    have hle_case : ∀ x y : Fin 7, x.val ≤ y.val →
        (H.Adj (e7 x) (e7 y) ↔ c4CaseAAdj isK5 i1 i2 t3_n.val w3_n.val x y = true) := by
      intro x y hxy
      by_cases heq : x = y
      · subst heq; simp [c4CaseAAdj_irrefl]
      have hlt : x.val < y.val := Nat.lt_of_le_of_ne hxy (fun h => heq (Fin.ext h))
      by_cases hy5 : y.val < 5
      · have hx5 : x.val < 5 := by omega
        let x5 : Fin 5 := ⟨x.val, hx5⟩
        let y5 : Fin 5 := ⟨y.val, hy5⟩
        have hxy5 : x5 ≠ y5 := fun h => heq (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h))
        have he7x : e7 x = ⟨(e5 x5).1, (e5 x5).2.1⟩ := by simp [e7, f7, hx5, x5]
        have he7y : e7 y = ⟨(e5 y5).1, (e5 y5).2.1⟩ := by simp [e7, f7, hy5, y5]
        rw [he7x, he7y]; change G.Adj (e5 x5).1 (e5 y5).1 ↔ _
        have hC_xy := hC_adj x5 y5
        have hne_e1 : s((e5 x5).1, (e5 y5).1) = s(t₁, t₂) ↔ s(x5, y5) = s((pair5 i1).1, (pair5 i1).2) := by
          rw [← he1_eq]
          constructor
          · intro h
            have h1 : s(e5 x5, e5 y5) = s(e5 (pair5 i1).1, e5 (pair5 i1).2) := by
              rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [Subtype.ext h1, Subtype.ext h2]
              · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
            have := congrArg (Sym2.map e5.symm) h1; simpa [Sym2.map_mk] using this
          · intro h
            have := congrArg (Sym2.map (fun k => (e5 k).1)) h; simpa [Sym2.map_mk] using this
        have hne_e2 : s((e5 x5).1, (e5 y5).1) = s(w₁, w₂) ↔ s(x5, y5) = s((pair5 i2).1, (pair5 i2).2) := by
          rw [← he2_eq]
          constructor
          · intro h
            have h1 : s(e5 x5, e5 y5) = s(e5 (pair5 i2).1, e5 (pair5 i2).2) := by
              rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [Subtype.ext h1, Subtype.ext h2]
              · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
            have := congrArg (Sym2.map e5.symm) h1; simpa [Sym2.map_mk] using this
          · intro h
            have := congrArg (Sym2.map (fun k => (e5 k).1)) h; simpa [Sym2.map_mk] using this
        have hG_iff : G.Adj (e5 x5).1 (e5 y5).1 ↔
            C.Adj (e5 x5) (e5 y5) ∧ s((e5 x5).1, (e5 y5).1) ≠ s(t₁, t₂) ∧ s((e5 x5).1, (e5 y5).1) ≠ s(w₁, w₂) := by
          constructor
          · intro hG
            refine ⟨Or.inl hG, fun h1 => ?_, fun h2 => ?_⟩
            · rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact hnt12 (ha ▸ hb ▸ hG)
              · exact hnt12 (ha ▸ hb ▸ hG).symm
            · rcases Sym2.eq_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact hnw12 (ha ▸ hb ▸ hG)
              · exact hnw12 (ha ▸ hb ▸ hG).symm
          · rintro ⟨hC | h1 | h2, hn1, hn2⟩
            · exact hC
            · exact absurd h1 hn1
            · exact absurd h2 hn2
        rw [hG_iff, hC_xy]
        simp only [ne_eq, hne_e1, hne_e2]
        unfold c4CaseAAdj
        have hne_val : (x.val == y.val) = false := beq_false_of_ne (by omega)
        simp only [hxy, ↓reduceIte, hne_val, Bool.false_eq_true, hy5, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        have hp1 : isPair5 x.val y.val (pair5 i1) = false ↔ ¬ s(x5, y5) = s((pair5 i1).1, (pair5 i1).2) := by
          rw [← Bool.not_eq_true, hmem_p (pair5 i1) x5 y5]
        have hp2 : isPair5 x.val y.val (pair5 i2) = false ↔ ¬ s(x5, y5) = s((pair5 i2).1, (pair5 i2).2) := by
          rw [← Bool.not_eq_true, hmem_p (pair5 i2) x5 y5]
        have h01_iff : (x.val == 0 && y.val == 1) = false ↔ ¬ s(x5, y5) = s((0 : Fin 5), 1) := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Sym2.eq_iff, Fin.ext_iff, x5, y5]
          constructor
          · rintro (h | h) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
          · intro h; by_cases hx0 : x.val = 0
            · right; intro hy1; exact h (Or.inl ⟨hx0, hy1⟩)
            · left; exact hx0
        rw [hp1, hp2, h01_iff]
        exact ⟨fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hxy5, h1⟩, h2, h3⟩⟩
      · by_cases hy5eq : y.val = 5
        · have hx5 : x.val < 5 := by omega
          let x5 : Fin 5 := ⟨x.val, hx5⟩
          have he7x : e7 x = ⟨(e5 x5).1, (e5 x5).2.1⟩ := by simp [e7, f7, hx5, x5]
          have he7y : e7 y = ⟨u, huS⟩ := by simp [e7, f7, hy5eq]
          rw [he7x, he7y]; change G.Adj (e5 x5).1 u ↔ _
          rw [G.adj_comm, hG_u (e5 x5).1 (e5 x5).2.1]
          have hne_v : (e5 x5).1 ≠ v := (e5 x5).2.2.2
          simp only [hne_v, false_or]
          rw [← or_assoc, hmem_p_eq x5 t₁ t₂ i1 he1_eq, ht3_eq x5]
          unfold c4CaseAAdj
          have hxle5 : x.val ≤ 5 := by omega
          have hxne5 : x.val ≠ 5 := by omega
          simp [x5, hxle5, hxne5, hx5, hy5eq, or_assoc]
        · have hy6eq : y.val = 6 := by omega
          by_cases hx5 : x.val < 5
          · let x5 : Fin 5 := ⟨x.val, hx5⟩
            have he7x : e7 x = ⟨(e5 x5).1, (e5 x5).2.1⟩ := by simp [e7, f7, hx5, x5]
            have he7y : e7 y = ⟨v, hvS⟩ := by simp [e7, f7, hy5, hy5eq]
            rw [he7x, he7y]; change G.Adj (e5 x5).1 v ↔ _
            rw [G.adj_comm, hG_v (e5 x5).1 (e5 x5).2.1]
            have hne_u : (e5 x5).1 ≠ u := (e5 x5).2.2.1
            simp only [hne_u, false_or]
            rw [← or_assoc, hmem_p_eq x5 w₁ w₂ i2 he2_eq, hw3_eq x5]
            unfold c4CaseAAdj
            have hxle6 : x.val ≤ 6 := by omega
            have hxne6 : x.val ≠ 6 := by omega
            simp [x5, hxle6, hxne6, hx5, hy6eq, or_assoc]
          · have hx5eq : x.val = 5 := by omega
            have he7x : e7 x = ⟨u, huS⟩ := by simp [e7, f7, hx5eq]
            have he7y : e7 y = ⟨v, hvS⟩ := by simp [e7, f7, hy5, hy5eq]
            rw [he7x, he7y]; change G.Adj u v ↔ _
            rw [hG_u v hvS]
            unfold c4CaseAAdj
            simp [hx5eq, hy6eq]
    intro x y
    by_cases hxy : x.val ≤ y.val
    · exact hle_case x y hxy
    · rw [H.adj_comm, c4CaseAAdj_symm]
      exact hle_case y x (by omega)
  let iso : c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val ≃g H :=
    { toEquiv := e7, map_rel_iff' := by intro x y; exact hiso_adj x y }
  have hvalid : validCaseA i1 i2 t3_n.val w3_n.val = true := by
    have hi12 : i1 ≠ i2 := by
      cases isK5
      · exact (hk5e_c rfl).2.2.2.symm
      · have ⟨h1, h2⟩ := hk5_c rfl; rcases h2 with h2 | h2 <;> omega
    have ht3_ok : (t3_n.val == 5 || (decide (t3_n.val < 5) && t3_n.val != (pair5 i1).1.val && t3_n.val != (pair5 i1).2.val)) = true := by
      cases ht : t3_opt with
      | none => simp [ht3_none ht]
      | some x =>
        have hxs := ht3_spec x ht
        obtain ⟨hxs', htn⟩ := ht3_some x ht
        let x5 : Fin 5 := e5.symm ⟨x, hxs'⟩
        have hx_ne1 : x5.val ≠ (pair5 i1).1.val := by
          intro heq
          have h1 : x = (e5 (pair5 i1).1).1 := by
            have := congrArg (fun k => (e5 k).1) (Fin.ext heq : x5 = (pair5 i1).1)
            simpa [x5] using this
          have hm : x ∈ s(t₁, t₂) := by rw [← he1_eq, h1]; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hm with h | h
          · exact hxs.2.2.2.1 h
          · exact hxs.2.2.2.2 h
        have hx_ne2 : x5.val ≠ (pair5 i1).2.val := by
          intro heq
          have h1 : x = (e5 (pair5 i1).2).1 := by
            have := congrArg (fun k => (e5 k).1) (Fin.ext heq : x5 = (pair5 i1).2)
            simpa [x5] using this
          have hm : x ∈ s(t₁, t₂) := by rw [← he1_eq, h1]; exact Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp hm with h | h
          · exact hxs.2.2.2.1 h
          · exact hxs.2.2.2.2 h
        dsimp only [x5] at hx_ne1 hx_ne2
        simp [htn, hx_ne1, hx_ne2]
    have hw3_ok : (w3_n.val == 5 || (decide (w3_n.val < 5) && w3_n.val != (pair5 i2).1.val &&
        w3_n.val != (pair5 i2).2.val && w3_n.val != t3_n.val && t3_n.val != 5)) = true := by
      cases hw : w3_opt with
      | none => simp [hw3_none hw]
      | some y =>
        have hys := hw3_spec y hw
        cases ht : t3_opt with
        | none => exact absurd (hopt_ord ht) (by rw [hw]; simp)
        | some x =>
          obtain ⟨hxs', htn⟩ := ht3_some x ht
          obtain ⟨hys', hwn⟩ := hw3_some y hw
          let x5 : Fin 5 := e5.symm ⟨x, hxs'⟩
          let y5 : Fin 5 := e5.symm ⟨y, hys'⟩
          have hy_ne1 : y5.val ≠ (pair5 i2).1.val := by
            intro heq
            have h1 : y = (e5 (pair5 i2).1).1 := by
              have := congrArg (fun k => (e5 k).1) (Fin.ext heq : y5 = (pair5 i2).1)
              simpa [y5] using this
            have hm : y ∈ s(w₁, w₂) := by rw [← he2_eq, h1]; exact Sym2.mem_mk_left _ _
            rcases Sym2.mem_iff.mp hm with h | h
            · exact hys.2.2.2.1 h
            · exact hys.2.2.2.2.1 h
          have hy_ne2 : y5.val ≠ (pair5 i2).2.val := by
            intro heq
            have h1 : y = (e5 (pair5 i2).2).1 := by
              have := congrArg (fun k => (e5 k).1) (Fin.ext heq : y5 = (pair5 i2).2)
              simpa [y5] using this
            have hm : y ∈ s(w₁, w₂) := by rw [← he2_eq, h1]; exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_iff.mp hm with h | h
            · exact hys.2.2.2.1 h
            · exact hys.2.2.2.2.1 h
          have hyx : y5.val ≠ x5.val := by
            intro heq
            have h1 : y = x := by
              have := congrArg (fun k => (e5 k).1) (Fin.ext heq : y5 = x5)
              simpa [x5, y5] using this
            exact hys.2.2.2.2.2 (by rw [ht, h1])
          have hx5_ne : x5.val ≠ 5 := by omega
          dsimp only [x5, y5] at hy_ne1 hy_ne2 hyx hx5_ne
          simp [htn, hwn, hy_ne1, hy_ne2, hyx, hx5_ne]
    simp only [validCaseA, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hi12, ht3_ok⟩, hw3_ok⟩
  have hchk : checkClean7 (c4CaseAAdj isK5 i1 i2 t3_n.val w3_n.val)
      (c4CaseAWitness isK5 i1 i2 t3_n.val w3_n.val) (t3_n.val == 5 && w3_n.val == 5) = true := by
    cases isK5
    · obtain ⟨hi1, hi2_ge, hi2_le, _⟩ := hk5e_c rfl
      let i2f : Fin 9 := ⟨i2 - 1, by omega⟩
      have hi2_eq' : i2f.val + 1 = i2 := by simp [i2f]; omega
      rcases hi1 with rfl | rfl
      · simpa [hi2_eq'] using c4_caseA_k5e_1_ok i2f t3_n w3_n (by simpa [hi2_eq'] using hvalid)
      · simpa [hi2_eq'] using c4_caseA_k5e_7_ok i2f t3_n w3_n (by simpa [hi2_eq'] using hvalid)
    · obtain ⟨rfl, hi2⟩ := hk5_c rfl
      rcases hi2 with rfl | rfl
      · exact c4_caseA_k5_ok false t3_n w3_n hvalid
      · exact c4_caseA_k5_ok true t3_n w3_n hvalid
  obtain ⟨L0, hcl0, hhalf0, hfuv0⟩ :=
    clean7_of_checkClean7 (H := c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val) (fun _ _ => Iff.rfl) hchk
  let g : PathPiece (c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val) → PathPiece H :=
    PathPiece.map iso.toHom iso.injective
  let L_H := L0.map g
  have hdeg_iso : ∀ k : Fin 7, H.degree (iso k) = (c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val).degree k := by
    intro k
    rw [← H.card_neighborFinset_eq_degree, ← (c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val).card_neighborFinset_eq_degree]
    have hmap : ((c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val).neighborFinset k).image iso = H.neighborFinset (iso k) := by
      ext y; simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact iso.map_rel_iff.mpr hz
      · intro hy; exact ⟨iso.symm y, by simpa using iso.symm.map_rel_iff.mpr hy, by simp⟩
    rw [← hmap, Finset.card_image_of_injective _ iso.injective]
  have hmap_edge : ∀ P, (g P).walk.toSubgraph.edgeSet = Sym2.map iso '' P.walk.toSubgraph.edgeSet := by
    intro P; ext e; simp only [g, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]; rfl
  have hdec_H : IsPathListDecomp H L_H := by
    constructor
    · rw [PairwiseEdgeDisj, List.pairwise_map]
      refine hcl0.1.1.imp_of_mem (fun {A B} _ _ hAB => ?_)
      rw [hmap_edge A, hmap_edge B]
      exact Set.disjoint_image_of_injective (Sym2.map.injective iso.injective) hAB
    · ext e
      simp only [edgeUnion, L_H, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨P, _, rfl⟩, he⟩; exact (g P).walk.toSubgraph.edgeSet_subset he
      · intro he
        induction e using Sym2.ind with | _ a b =>
        have h1 : s(iso.symm a, iso.symm b) ∈ edgeUnion L0 := by
          rw [hcl0.1.2]; exact iso.symm.map_rel_iff.mpr he
        rcases Set.mem_iUnion₂.mp h1 with ⟨P, hP, hPe⟩
        exact ⟨g P, ⟨P, hP, rfl⟩, by rw [hmap_edge P]; exact ⟨s(iso.symm a, iso.symm b), hPe, by simp [Sym2.map_mk]⟩⟩
  have hec_iso : ∀ k : Fin 7, endCount L_H (iso k) = endCount L0 k := by
    have hgen : ∀ M k, endCount (M.map g) (iso k) = endCount M k := by
      intro M k; induction M with
      | nil => rfl
      | cons P rest ih =>
        simp only [List.map_cons, endCount_cons]
        have h1 : (iso k = (g P).fst ∨ iso k = (g P).snd) ↔ (k = P.fst ∨ k = P.snd) := by
          simp [g, PathPiece.map, iso.injective.eq_iff]
        simp [h1, ih]
    exact hgen L0
  have hcl_H : IsCleanDecomp H L_H := by
    refine ⟨hdec_H, ?_, ?_⟩
    · intro x hx
      have hx' : Odd ((c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val).degree (iso.symm x)) := by
        rwa [← hdeg_iso (iso.symm x), iso.apply_symm_apply]
      have := hec_iso (iso.symm x); rw [iso.apply_symm_apply] at this
      rw [this]; exact hcl0.2.1 (iso.symm x) hx'
    · intro x hx
      have hx' : Even ((c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val).degree (iso.symm x)) := by
        rwa [← hdeg_iso (iso.symm x), iso.apply_symm_apply]
      have := hec_iso (iso.symm x); rw [iso.apply_symm_apply] at this
      rw [this]; exact hcl0.2.2 (iso.symm x) hx'
  have hS_eq : (evenSupport H L_H).card = (evenSupport (c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val) L0).card := by
    have hmap : (evenSupport (c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val) L0).image iso = evenSupport H L_H := by
      ext x; simp only [Finset.mem_image, mem_evenSupport]
      constructor
      · rintro ⟨k, ⟨hkE, hk2⟩, rfl⟩; exact ⟨by rw [hdeg_iso k]; exact hkE, by rw [hec_iso k]; exact hk2⟩
      · rintro ⟨hxE, hx2⟩
        refine ⟨iso.symm x, ⟨?_, ?_⟩, iso.apply_symm_apply x⟩
        · rw [← hdeg_iso (iso.symm x), iso.apply_symm_apply]; exact hxE
        · rw [← hec_iso (iso.symm x), iso.apply_symm_apply]; exact hx2
    rw [← hmap, Finset.card_image_of_injective _ iso.injective]
  have hE_eq : (C3HalfCleanMasterSkeleton.evenVerts H).card =
      (C3HalfCleanMasterSkeleton.evenVerts (c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val)).card := by
    have hmap : (C3HalfCleanMasterSkeleton.evenVerts (c4CaseAGraph isK5 i1 i2 t3_n.val w3_n.val)).image iso =
        C3HalfCleanMasterSkeleton.evenVerts H := by
      ext x; simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hkE, rfl⟩; rw [hdeg_iso k]; exact hkE
      · intro hxE; exact ⟨iso.symm x, by rw [← hdeg_iso (iso.symm x), iso.apply_symm_apply]; exact hxE, iso.apply_symm_apply x⟩
    rw [← hmap, Finset.card_image_of_injective _ iso.injective]
  refine ⟨L_H, hcl_H, by rw [hS_eq, hE_eq]; exact hhalf0, ?_⟩
  rintro ⟨ht_none, hw_none⟩ P hP hPuv
  rcases List.mem_map.mp hP with ⟨P0, hP0, rfl⟩
  have h5_eq : iso 5 = ⟨u, huS⟩ := by simp [iso, e7, f7]
  have h6_eq : iso 6 = ⟨v, hvS⟩ := by simp [iso, e7, f7]
  have h56 : (P0.fst = 5 ∧ P0.snd = 6) ∨ (P0.fst = 6 ∧ P0.snd = 5) := by
    rcases hPuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨iso.injective (by rw [h5_eq]; exact Subtype.ext h1), iso.injective (by rw [h6_eq]; exact Subtype.ext h2)⟩
    · right; exact ⟨iso.injective (by rw [h6_eq]; exact Subtype.ext h1), iso.injective (by rw [h5_eq]; exact Subtype.ext h2)⟩
  have hfuv_true : (t3_n.val == 5 && w3_n.val == 5) = true := by simp [ht3_none ht_none, hw3_none hw_none]
  exact hfuv0 hfuv_true P0 hP0 h56

/- ## Section 4: `C4` Glue, Pickers, Subdivide-Merge Lifts & Budget -/

section Section4
open Erdos583.C5HalfCleanCore

/- ### 4.1 Permutation, Extraction & Subgraph Lifting Micro-Helpers -/

lemma perm_pairwiseEdgeDisj {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) (h : PairwiseEdgeDisj L₁) :
    PairwiseEdgeDisj L₂ :=
  (hp.pairwise_iff (fun hd => Disjoint.symm hd)).mp h

lemma perm_edgeUnion {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) :
    edgeUnion L₁ = edgeUnion L₂ := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨P, hP, he⟩ => ⟨P, hp.subset hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P, hp.symm.subset hP, he⟩⟩

lemma perm_endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) (z : V) :
    endCount L₁ z = endCount L₂ z :=
  hp.countP_eq _

lemma extract_piece_ending_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {w : V} (hpos : 0 < endCount L w) :
    ∃ (P : PathPiece G) (rest : List (PathPiece G)),
      (P.fst = w ∨ P.snd = w) ∧ L.Perm (P :: rest) := by
  have hex : ∃ P ∈ L, decide (w = P.fst ∨ w = P.snd) = true := List.countP_pos_iff.mp hpos
  obtain ⟨P, hP_mem, hP_end⟩ := hex
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hP_mem
  exact ⟨P, A ++ B, (of_decide_eq_true hP_end).imp Eq.symm Eq.symm, List.perm_middle⟩

/-- Lift a `PathPiece (G.induce S)` directly into `PathPiece G`. -/
def liftSubPiece {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) : PathPiece G :=
  PathPiece.map (⟨Subtype.val, fun h => h⟩ : (G.induce S) →g G) Subtype.val_injective P

private lemma liftSubPiece_mem_support {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) (z : V) :
    z ∈ (liftSubPiece P).walk.support ↔ ∃ x ∈ P.walk.support, x.1 = z := by
  simp only [liftSubPiece, PathPiece.map, Walk.support_map, List.mem_map]; rfl

lemma liftSubPiece_edgeSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) :
    (liftSubPiece P).walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [liftSubPiece, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
    Set.mem_image]
  rfl

lemma liftSubPiece_endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} [DecidablePred (· ∈ S)]
    (L : List (PathPiece (G.induce S))) (z : V) :
    endCount (L.map liftSubPiece) z =
      if hz : z ∈ S then endCount L ⟨z, hz⟩ else 0 := by
  induction L with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons, ih]
    by_cases hz : z ∈ S
    · rw [dif_pos hz, dif_pos hz, endCount_cons]
      have hiff : (z = (liftSubPiece P).fst ∨ z = (liftSubPiece P).snd) ↔
          (⟨z, hz⟩ = P.fst ∨ ⟨z, hz⟩ = P.snd) := by
        simp [liftSubPiece, PathPiece.map, Subtype.ext_iff]; rfl
      simp [hiff]
    · rw [dif_neg hz, dif_neg hz, add_zero]
      have hne1 : z ≠ (liftSubPiece P).fst := fun h => hz (h ▸ P.fst.2)
      have hne2 : z ≠ (liftSubPiece P).snd := fun h => hz (h ▸ P.snd.2)
      simp [hne1, hne2]

private lemma liftSubPiece_pairwiseEdgeDisj {V : Type*} {G : SimpleGraph V} {S : Set V}
    {L : List (PathPiece (G.induce S))} (h : PairwiseEdgeDisj L) :
    PairwiseEdgeDisj (L.map liftSubPiece) := by
  rw [PairwiseEdgeDisj, List.pairwise_map]
  refine h.imp_of_mem (fun {A B} _ _ hAB => ?_)
  rw [liftSubPiece_edgeSet A, liftSubPiece_edgeSet B]
  exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB

lemma liftSubPiece_edgeUnion {V : Type*} {G : SimpleGraph V} {S : Set V}
    {L : List (PathPiece (G.induce S))} (hcov : edgeUnion L = (G.induce S).edgeSet) :
    edgeUnion (L.map liftSubPiece) = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨_, ⟨P, _, rfl⟩, he⟩
    rw [liftSubPiece_edgeSet] at he
    rcases he with ⟨e', he', heq⟩
    induction e' using Sym2.ind with | _ x y =>
    have hxy : G.Adj x.1 y.1 := P.walk.toSubgraph.edgeSet_subset he'
    have hpair : s(x.1, y.1) = s(a, b) := heq
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hxy, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl; exact x.2; exact y.2
    · refine ⟨hxy.symm, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl; exact y.2; exact x.2
  · rintro ⟨hab, hall⟩
    have ha : a ∈ S := hall a (Sym2.mem_mk_left a b)
    have hb : b ∈ S := hall b (Sym2.mem_mk_right a b)
    have hmem : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ edgeUnion L := by rw [hcov]; exact hab
    rcases Set.mem_iUnion₂.mp hmem with ⟨P, hP, hPe⟩
    refine ⟨liftSubPiece P, ⟨P, hP, rfl⟩, ?_⟩
    rw [liftSubPiece_edgeSet]
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hPe, rfl⟩

/- ### 4.2 Cut-Edge Gluing Lemmas (`glue_one_cut_edge`, `glue_two_cut_edges`) -/

/-- Glue a clean decomp `L_H` of `G[S]` and a clean decomp `L_R` of `G[Sᶜ]` across a SINGLE
crossing edge `s(x, y)` (`x ∈ S, y ∉ S`) where `G[S].degree x` is odd (so `G.degree x` is even)!
Produces a clean decomp `L` of `G` with `endCount L x = 0`! -/
lemma glue_one_cut_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)]
    {x y : V} (hxS : x ∈ S) (hyS : y ∉ S) (hxy : G.Adj x y)
    (hcross : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → a = x ∧ b = y)
    {L_H : List (PathPiece (G.induce S))} (hcl_H : IsCleanDecomp (G.induce S) L_H)
    (hx_oddH : Odd ((G.induce S).degree ⟨x, hxS⟩))
    {L_R : List (PathPiece (G.induce Sᶜ))} (hcl_R : IsCleanDecomp (G.induce Sᶜ) L_R) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L x = 0 ∧
      endCount L y = (if Odd (G.degree y) then 1 else 2) ∧
      (∀ z : V, z ≠ x → z ≠ y →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩) := by
  classical
  have hdeg_S : ∀ z : {z : V // z ∈ S},
      (G.induce S).degree z + (if z.1 = x then 1 else 0) = G.degree z.1 := by
    intro z
    rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzx : z.1 = x
    · rw [if_pos hzx]
      have himg : ((G.induce S).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase y := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => hyS (h ▸ a.2), ha⟩
        · rintro ⟨hwy, hzw⟩
          by_cases hwS : w ∈ S
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
          · exact absurd (hcross z.1 w hzw z.2 hwS).2 hwy
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem ((mem_neighborFinset G z.1 y).mpr (hzx ▸ hxy))]
      have hpos : 0 < (G.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨y, (mem_neighborFinset G z.1 y).mpr (hzx ▸ hxy)⟩
      omega
    · rw [if_neg hzx, Nat.add_zero]
      have himg : ((G.induce S).neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hzw
          by_cases hwS : w ∈ S
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
          · exact absurd (hcross z.1 w hzw z.2 hwS).1 hzx
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  have hdeg_Sc : ∀ z : {z : V // z ∈ Sᶜ},
      (G.induce Sᶜ).degree z + (if z.1 = y then 1 else 0) = G.degree z.1 := by
    intro z
    rw [← (G.induce Sᶜ).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzy : z.1 = y
    · rw [if_pos hzy]
      have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase x := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => a.2 (h ▸ hxS), ha⟩
        · rintro ⟨hwx, hzw⟩
          by_cases hwS : w ∈ S
          · exact absurd (hcross w z.1 hzw.symm hwS z.2).1 hwx
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem ((mem_neighborFinset G z.1 x).mpr (hzy ▸ hxy.symm))]
      have hpos : 0 < (G.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨x, (mem_neighborFinset G z.1 x).mpr (hzy ▸ hxy.symm)⟩
      omega
    · rw [if_neg hzy, Nat.add_zero]
      have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hzw
          by_cases hwS : w ∈ S
          · exact absurd (hcross w z.1 hzw.symm hwS z.2).2 hzy
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  let LH := L_H.map liftSubPiece
  let LR := L_R.map liftSubPiece
  have hLH_disj : PairwiseEdgeDisj LH := liftSubPiece_pairwiseEdgeDisj hcl_H.1.1
  have hLR_disj : PairwiseEdgeDisj LR := liftSubPiece_pairwiseEdgeDisj hcl_R.1.1
  have hLH_un : edgeUnion LH = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := liftSubPiece_edgeUnion hcl_H.1.2
  have hLR_un : edgeUnion LR = {e ∈ G.edgeSet | ∀ z ∈ e, z ∉ S} := liftSubPiece_edgeUnion hcl_R.1.2
  have hLH_supp : ∀ P ∈ LH, ∀ z ∈ P.walk.support, z ∈ S := by
    intro P hP z hz
    rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    rcases (liftSubPiece_mem_support Q z).mp hz with ⟨a, _, rfl⟩
    exact a.2
  have hLR_supp : ∀ P ∈ LR, ∀ z ∈ P.walk.support, z ∉ S := by
    intro P hP z hz
    rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    rcases (liftSubPiece_mem_support Q z).mp hz with ⟨a, _, rfl⟩
    exact a.2
  have hLH_LR_disj : ∀ P ∈ LH, ∀ Q ∈ LR, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro P hP Q hQ
    rw [Set.disjoint_left]; intro e heP heQ
    have h1 : e ∈ edgeUnion LH := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    have h2 : e ∈ edgeUnion LR := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hLH_un] at h1; rw [hLR_un] at h2
    induction e using Sym2.ind with | _ a b =>
    exact h2.2 a (Sym2.mem_mk_left a b) (h1.2 a (Sym2.mem_mk_left a b))
  have hnot_xy_H : ∀ P ∈ LH, s(x, y) ∉ P.walk.toSubgraph.edgeSet := fun P hP he => by
    have h1 : s(x, y) ∈ edgeUnion LH := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
    rw [hLH_un] at h1; exact hyS (h1.2 y (Sym2.mem_mk_right x y))
  have hnot_xy_R : ∀ P ∈ LR, s(x, y) ∉ P.walk.toSubgraph.edgeSet := fun P hP he => by
    have h1 : s(x, y) ∈ edgeUnion LR := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
    rw [hLR_un] at h1; exact h1.2 x (Sym2.mem_mk_left x y) hxS
  have hcov_all : insert s(x, y) (edgeUnion LH ∪ edgeUnion LR) = G.edgeSet := by
    rw [hLH_un, hLR_un]; ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      · exact h
      · exact h
    · intro hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · right; left; refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl; exact ha; exact hb
      · left; obtain ⟨rfl, rfl⟩ := hcross a b hab ha hb; rfl
      · left; obtain ⟨rfl, rfl⟩ := hcross b a hab.symm hb ha; exact Sym2.eq_swap
      · right; right; refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl; exact ha; exact hb
  have hLH_end : ∀ z, endCount LH z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else 0 := liftSubPiece_endCount L_H
  have hLR_end : ∀ z, endCount LR z = if hz : z ∉ S then endCount L_R ⟨z, hz⟩ else 0 := liftSubPiece_endCount L_R
  have hPx_ec : endCount LH x = 1 := by
    rw [hLH_end x, dif_pos hxS]; exact hcl_H.2.1 ⟨x, hxS⟩ hx_oddH
  obtain ⟨Px, LH', hPx_end, hperm_H⟩ := extract_piece_ending_at (by omega : 0 < endCount LH x)
  have hPx_in : Px ∈ LH := hperm_H.symm.subset List.mem_cons_self
  have hPx_noty : y ∉ Px.walk.support := fun h => hyS (hLH_supp Px hPx_in y h)
  let Px' := extendPieceAt Px hPx_end hPx_noty hxy
  have hPx'_edge : Px'.walk.toSubgraph.edgeSet = insert s(x, y) Px.walk.toSubgraph.edgeSet :=
    extendPieceAt_edgeSet Px hPx_end hPx_noty hxy
  have hdisj_H' := List.pairwise_cons.mp (perm_pairwiseEdgeDisj hperm_H hLH_disj)
  have hLR_ec_y : endCount LR y = endCount L_R ⟨y, hyS⟩ := by rw [hLR_end y, dif_pos hyS]
  -- Helper to verify `IsCleanDecomp G L` from endpoint formulas!
  have mk_clean : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      endCount L x = 0 →
      endCount L y = (if Odd (G.degree y) then 1 else 2) →
      (∀ z : V, z ≠ x → z ≠ y →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩) →
      IsCleanDecomp G L := by
    intro L hdec hx0 hyf hoth
    refine ⟨hdec, ?_, ?_⟩
    · intro z hzodd
      by_cases hzx : z = x
      · rw [hzx] at hzodd
        have hdx := hdeg_S ⟨x, hxS⟩; simp only [eq_self, ↓reduceIte] at hdx
        obtain ⟨k, hk⟩ := hx_oddH
        have hev : Even (G.degree x) := ⟨k + 1, by omega⟩
        exact absurd hev (Nat.not_even_iff_odd.mpr hzodd)
      · by_cases hzy : z = y
        · rw [hzy, hyf, if_pos (hzy ▸ hzodd)]
        · rw [hoth z hzx hzy]
          by_cases hzS : z ∈ S
          · rw [dif_pos hzS]
            have hd := hdeg_S ⟨z, hzS⟩; simp only [hzx, ↓reduceIte, Nat.add_zero] at hd
            exact hcl_H.2.1 ⟨z, hzS⟩ (hd.symm ▸ hzodd)
          · rw [dif_neg hzS]
            have hd := hdeg_Sc ⟨z, hzS⟩; simp only [hzy, ↓reduceIte, Nat.add_zero] at hd
            exact hcl_R.2.1 ⟨z, hzS⟩ (hd.symm ▸ hzodd)
    · intro z hzev
      by_cases hzx : z = x
      · rw [hzx, hx0]; exact Or.inl rfl
      · by_cases hzy : z = y
        · rw [hzy, hyf, if_neg (Nat.not_odd_iff_even.mpr (hzy ▸ hzev))]; exact Or.inr rfl
        · rw [hoth z hzx hzy]
          by_cases hzS : z ∈ S
          · rw [dif_pos hzS]
            have hd := hdeg_S ⟨z, hzS⟩; simp only [hzx, ↓reduceIte, Nat.add_zero] at hd
            exact hcl_H.2.2 ⟨z, hzS⟩ (hd.symm ▸ hzev)
          · rw [dif_neg hzS]
            have hd := hdeg_Sc ⟨z, hzS⟩; simp only [hzy, ↓reduceIte, Nat.add_zero] at hd
            exact hcl_R.2.2 ⟨z, hzS⟩ (hd.symm ▸ hzev)
  -- Case split on whether `y` is odd in `G` and has `endCount L_R ⟨y, hyS⟩ = 2`!
  by_cases hmerge : Odd (G.degree y) ∧ endCount L_R ⟨y, hyS⟩ = 2
  · obtain ⟨Py, LR', hPy_end, hperm_R⟩ := extract_piece_ending_at (by omega : 0 < endCount LR y)
    have hPy_in : Py ∈ LR := hperm_R.symm.subset List.mem_cons_self
    have hinter : ∀ z, z ∈ Px'.walk.support → z ∈ Py.walk.support → z = y := by
      intro z h1 h2
      rw [extendPieceAt_mem_support] at h1
      rcases h1 with rfl | h1'
      · rfl
      · exact absurd (hLH_supp Px hPx_in z h1') (hLR_supp Py hPy_in z h2)
    let Pm := concatPiecesAt Px' Py (w := y) (Or.inl (extendPieceAt_fst _ _ _ _)) hPy_end hinter
    have hPm_edge : Pm.walk.toSubgraph.edgeSet =
        insert s(x, y) Px.walk.toSubgraph.edgeSet ∪ Py.walk.toSubgraph.edgeSet := by
      dsimp only [Pm, Px']
      rw [concatPiecesAt_edgeSet, extendPieceAt_edgeSet]
    have hdisj_R' := List.pairwise_cons.mp (perm_pairwiseEdgeDisj hperm_R hLR_disj)
    let L := Pm :: (LH' ++ LR')
    have hdisj_L : PairwiseEdgeDisj L := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_append]
      refine ⟨fun Q hQ => ?_, hdisj_H'.2, hdisj_R'.2, fun A hA B hB =>
        hLH_LR_disj A (hperm_H.symm.subset (List.mem_cons_of_mem _ hA))
          B (hperm_R.symm.subset (List.mem_cons_of_mem _ hB))⟩
      rw [hPm_edge, Set.disjoint_union_left, Set.disjoint_insert_left]
      rcases List.mem_append.mp hQ with hQH | hQR
      · have hQH_in : Q ∈ LH := hperm_H.symm.subset (List.mem_cons_of_mem _ hQH)
        exact ⟨⟨hnot_xy_H Q hQH_in, hdisj_H'.1 Q hQH⟩, (hLH_LR_disj Q hQH_in Py hPy_in).symm⟩
      · have hQR_in : Q ∈ LR := hperm_R.symm.subset (List.mem_cons_of_mem _ hQR)
        exact ⟨⟨hnot_xy_R Q hQR_in, hLH_LR_disj Px hPx_in Q hQR_in⟩, hdisj_R'.1 Q hQR⟩
    have hunion_L : edgeUnion L = G.edgeSet := by
      rw [← hcov_all, perm_edgeUnion hperm_H, perm_edgeUnion hperm_R]
      ext e
      simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.mem_append,
        Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | (hQH | hQR), he⟩
        · rw [hPm_edge] at he
          rcases he with (rfl | h1) | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨Px, Or.inl rfl, h1⟩)
          · exact Or.inr (Or.inr ⟨Py, Or.inl rfl, h2⟩)
        · exact Or.inr (Or.inl ⟨Q, Or.inr hQH, he⟩)
        · exact Or.inr (Or.inr ⟨Q, Or.inr hQR, he⟩)
      · rintro (rfl | ⟨Q, rfl | hQH, he⟩ | ⟨Q, rfl | hQR, he⟩)
        · exact ⟨Pm, Or.inl rfl, by rw [hPm_edge]; exact Or.inl (Or.inl rfl)⟩
        · exact ⟨Pm, Or.inl rfl, by rw [hPm_edge]; exact Or.inl (Or.inr he)⟩
        · exact ⟨Q, Or.inr (Or.inl hQH), he⟩
        · exact ⟨Pm, Or.inl rfl, by rw [hPm_edge]; exact Or.inr he⟩
        · exact ⟨Q, Or.inr (Or.inr hQR), he⟩
    have hend_L : ∀ z : V, endCount L z + (if z = x then 1 else 0) + (if z = y then 1 else 0) =
        endCount LH z + endCount LR z := by
      intro z
      have h1 : endCount L z = ((if Pm.fst = z then 1 else 0) + (if Pm.snd = z then 1 else 0)) +
          endCount LH' z + endCount LR' z := by
        simp only [L, endCount_cons_add, endCount_append]; omega
      have h2 : endCount LH z = ((if Px.fst = z then 1 else 0) + (if Px.snd = z then 1 else 0)) +
          endCount LH' z := by
        rw [perm_endCount hperm_H, endCount_cons_add]
      have h3 : endCount LR z = ((if Py.fst = z then 1 else 0) + (if Py.snd = z then 1 else 0)) +
          endCount LR' z := by
        rw [perm_endCount hperm_R, endCount_cons_add]
      have hcat := concatPiecesAt_endContrib Px' Py (w := y) (Or.inl (extendPieceAt_fst _ _ _ _)) hPy_end hinter z
      have hext := extendPieceAt_endContrib Px hPx_end hPx_noty hxy z
      have h2y : (if z = y then 2 else 0) = (if z = y then 1 else 0) + (if z = y then 1 else 0) := by
        split_ifs <;> omega
      dsimp only [Pm, Px'] at h1 hcat
      rw [h2y] at hcat
      omega
    have hx0 : endCount L x = 0 := by
      have h := hend_L x
      have hLRx : endCount LR x = 0 := by rw [hLR_end x, dif_neg (not_not.mpr hxS)]
      have hne : x ≠ y := hxy.ne
      simp only [eq_self, hne, ↓reduceIte, hPx_ec, hLRx] at h; omega
    have hyf : endCount L y = if Odd (G.degree y) then 1 else 2 := by
      have h := hend_L y
      have hLHy : endCount LH y = 0 := by rw [hLH_end y, dif_neg hyS]
      have hne : y ≠ x := hxy.ne.symm
      rw [if_pos hmerge.1]
      simp only [eq_self, hne, ↓reduceIte, hLHy, hLR_ec_y, hmerge.2] at h; omega
    have hoth : ∀ z : V, z ≠ x → z ≠ y →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩ := by
      intro z hzx hzy
      have h := hend_L z
      simp only [hzx, hzy, ↓reduceIte, hLH_end z, hLR_end z] at h
      by_cases hzS : z ∈ S
      · simp only [hzS, not_true_eq_false, ↓reduceDIte] at h ⊢; omega
      · simp only [hzS, not_false_eq_true, ↓reduceDIte] at h ⊢; omega
    exact ⟨L, mk_clean L ⟨hdisj_L, hunion_L⟩ hx0 hyf hoth, hx0, hyf, hoth⟩
  · -- Non-merge case: just extend `Px` by `(x - y)`!
    let L := Px' :: (LH' ++ LR)
    have hdisj_L : PairwiseEdgeDisj L := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_append]
      refine ⟨fun Q hQ => ?_, hdisj_H'.2, hLR_disj, fun A hA B hB =>
        hLH_LR_disj A (hperm_H.symm.subset (List.mem_cons_of_mem _ hA)) B hB⟩
      rw [hPx'_edge, Set.disjoint_insert_left]
      rcases List.mem_append.mp hQ with hQH | hQR
      · exact ⟨hnot_xy_H Q (hperm_H.symm.subset (List.mem_cons_of_mem _ hQH)), hdisj_H'.1 Q hQH⟩
      · exact ⟨hnot_xy_R Q hQR, hLH_LR_disj Px hPx_in Q hQR⟩
    have hunion_L : edgeUnion L = G.edgeSet := by
      rw [← hcov_all, perm_edgeUnion hperm_H]
      ext e
      simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.mem_append,
        Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | (hQH | hQR), he⟩
        · rw [hPx'_edge] at he
          rcases he with rfl | h1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨Px, Or.inl rfl, h1⟩)
        · exact Or.inr (Or.inl ⟨Q, Or.inr hQH, he⟩)
        · exact Or.inr (Or.inr ⟨Q, hQR, he⟩)
      · rintro (rfl | ⟨Q, rfl | hQH, he⟩ | ⟨Q, hQR, he⟩)
        · exact ⟨Px', Or.inl rfl, by rw [hPx'_edge]; exact Or.inl rfl⟩
        · exact ⟨Px', Or.inl rfl, by rw [hPx'_edge]; exact Or.inr he⟩
        · exact ⟨Q, Or.inr (Or.inl hQH), he⟩
        · exact ⟨Q, Or.inr (Or.inr hQR), he⟩
    have hend_L : ∀ z : V, endCount L z + (if z = x then 1 else 0) =
        endCount LH z + endCount LR z + (if z = y then 1 else 0) := by
      intro z
      have h1 : endCount L z = ((if Px'.fst = z then 1 else 0) + (if Px'.snd = z then 1 else 0)) +
          endCount LH' z + endCount LR z := by
        simp only [L, endCount_cons_add, endCount_append]; omega
      have h2 : endCount LH z = ((if Px.fst = z then 1 else 0) + (if Px.snd = z then 1 else 0)) +
          endCount LH' z := by
        rw [perm_endCount hperm_H, endCount_cons_add]
      have hext := extendPieceAt_endContrib Px hPx_end hPx_noty hxy z
      dsimp only [Px'] at h1
      omega
    have hx0 : endCount L x = 0 := by
      have h := hend_L x
      have hLRx : endCount LR x = 0 := by rw [hLR_end x, dif_neg (not_not.mpr hxS)]
      have hne : x ≠ y := hxy.ne
      simp only [eq_self, hne, ↓reduceIte, hPx_ec, hLRx] at h; omega
    have hyf : endCount L y = if Odd (G.degree y) then 1 else 2 := by
      have h := hend_L y
      have hLHy : endCount LH y = 0 := by rw [hLH_end y, dif_neg hyS]
      have hne : y ≠ x := hxy.ne.symm
      simp only [eq_self, hne, ↓reduceIte, hLHy, hLR_ec_y] at h
      have hdy := hdeg_Sc ⟨y, hyS⟩; simp only [↓reduceIte] at hdy
      by_cases hyodd : Odd (G.degree y)
      · rw [if_pos hyodd]
        have hevR : Even ((G.induce Sᶜ).degree ⟨y, hyS⟩) := by
          obtain ⟨k, hk⟩ := hyodd; exact ⟨k, by omega⟩
        rcases hcl_R.2.2 ⟨y, hyS⟩ hevR with h0 | h2
        · omega
        · exact absurd ⟨hyodd, h2⟩ hmerge
      · rw [if_neg hyodd]
        have hevG : Even (G.degree y) := Nat.not_odd_iff_even.mp hyodd
        have hpos : 0 < G.degree y := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G y x).mpr hxy.symm⟩
        have hoddR : Odd ((G.induce Sᶜ).degree ⟨y, hyS⟩) := by
          obtain ⟨k, hk⟩ := hevG; exact ⟨k - 1, by omega⟩
        have h1 := hcl_R.2.1 ⟨y, hyS⟩ hoddR
        omega
    have hoth : ∀ z : V, z ≠ x → z ≠ y →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩ := by
      intro z hzx hzy
      have h := hend_L z
      simp only [hzx, hzy, ↓reduceIte, hLH_end z, hLR_end z] at h
      by_cases hzS : z ∈ S
      · simp only [hzS, not_true_eq_false, ↓reduceDIte] at h ⊢; omega
      · simp only [hzS, not_false_eq_true, ↓reduceDIte] at h ⊢; omega
    exact ⟨L, mk_clean L ⟨hdisj_L, hunion_L⟩ hx0 hyf hoth, hx0, hyf, hoth⟩

/-- Glue `L_H` on `G[S]` and `L_R` on `G[Sᶜ]` across TWO disjoint crossing edges
`s(u, t₃)` and `s(v, w₃)` (`u, v ∈ S`, `t₃, w₃ ∉ S`), where `u` and `v` have odd degree in `G[S]`
and lie on DIFFERENT pieces of `L_H`! Produces a clean decomp `L` of `G` with
`endCount L u = 0` AND `endCount L v = 0`! -/
lemma glue_two_cut_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)]
    {u v t₃ w₃ : V}
    (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (htS : t₃ ∉ S) (hwS : w₃ ∉ S) (htw : t₃ ≠ w₃)
    (hut : G.Adj u t₃) (hvw : G.Adj v w₃)
    (hcross : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → (a = u ∧ b = t₃) ∨ (a = v ∧ b = w₃))
    {L_H : List (PathPiece (G.induce S))} (hcl_H : IsCleanDecomp (G.induce S) L_H)
    (hu_oddH : Odd ((G.induce S).degree ⟨u, huS⟩))
    (hv_oddH : Odd ((G.induce S).degree ⟨v, hvS⟩))
    (hdiff_uv : ∀ P ∈ L_H, ¬ ((P.fst.1 = u ∧ P.snd.1 = v) ∨ (P.fst.1 = v ∧ P.snd.1 = u)))
    {L_R : List (PathPiece (G.induce Sᶜ))} (hcl_R : IsCleanDecomp (G.induce Sᶜ) L_R) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L u = 0 ∧
      endCount L v = 0 ∧
      endCount L t₃ = (if Odd (G.degree t₃) then 1 else 2) ∧
      endCount L w₃ = (if Odd (G.degree w₃) then 1 else 2) ∧
      (∀ z : V, z ≠ u → z ≠ v → z ≠ t₃ → z ≠ w₃ →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩) := by
  classical
  -- Step 1: Apply `glue_one_cut_edge` on `G₀ := G.deleteEdges {s(v, w₃)}` across the SINGLE crossing edge `s(u, t₃)`!
  -- Wait: even simpler, lift `L_H` and `L_R`, extract `Pu, Pv` from `LH`, handle `t₃` and `w₃` directly!
  let LH := L_H.map liftSubPiece
  let LR := L_R.map liftSubPiece
  have hLH_disj : PairwiseEdgeDisj LH := liftSubPiece_pairwiseEdgeDisj hcl_H.1.1
  have hLR_disj : PairwiseEdgeDisj LR := liftSubPiece_pairwiseEdgeDisj hcl_R.1.1
  have hLH_un : edgeUnion LH = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := liftSubPiece_edgeUnion hcl_H.1.2
  have hLR_un : edgeUnion LR = {e ∈ G.edgeSet | ∀ z ∈ e, z ∉ S} := liftSubPiece_edgeUnion hcl_R.1.2
  have hLH_supp : ∀ P ∈ LH, ∀ z ∈ P.walk.support, z ∈ S := by
    intro P hP z hz; rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    rcases (liftSubPiece_mem_support Q z).mp hz with ⟨a, _, rfl⟩; exact a.2
  have hLR_supp : ∀ P ∈ LR, ∀ z ∈ P.walk.support, z ∉ S := by
    intro P hP z hz; rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    rcases (liftSubPiece_mem_support Q z).mp hz with ⟨a, _, rfl⟩; exact a.2
  have hLH_LR_disj : ∀ P ∈ LH, ∀ Q ∈ LR, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro P hP Q hQ; rw [Set.disjoint_left]; intro e heP heQ
    have h1 : e ∈ edgeUnion LH := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    have h2 : e ∈ edgeUnion LR := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hLH_un] at h1; rw [hLR_un] at h2
    induction e using Sym2.ind with | _ a b =>
    exact h2.2 a (Sym2.mem_mk_left a b) (h1.2 a (Sym2.mem_mk_left a b))
  have hLH_end : ∀ z, endCount LH z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else 0 := liftSubPiece_endCount L_H
  have hLR_end : ∀ z, endCount LR z = if hz : z ∉ S then endCount L_R ⟨z, hz⟩ else 0 := liftSubPiece_endCount L_R
  have hdeg_S : ∀ z : {z : V // z ∈ S},
      (G.induce S).degree z + (if z.1 = u ∨ z.1 = v then 1 else 0) = G.degree z.1 := by
    intro z
    rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzu : z.1 = u
    · rw [if_pos (Or.inl hzu)]
      have himg : ((G.induce S).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase t₃ := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => htS (h ▸ a.2), ha⟩
        · rintro ⟨hwt, hzw⟩
          by_cases hwS : w ∈ S
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
          · rcases hcross z.1 w hzw z.2 hwS with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd h2 hwt
            · exact absurd (hzu.symm.trans h1) huv
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem ((mem_neighborFinset G z.1 t₃).mpr (hzu ▸ hut))]
      have hpos : 0 < (G.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨t₃, (mem_neighborFinset G z.1 t₃).mpr (hzu ▸ hut)⟩
      omega
    · by_cases hzv : z.1 = v
      · rw [if_pos (Or.inr hzv)]
        have himg : ((G.induce S).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase w₃ := by
          ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => hwS (h ▸ a.2), ha⟩
          · rintro ⟨hww, hzw⟩
            by_cases hwS : w ∈ S
            · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
            · rcases hcross z.1 w hzw z.2 hwS with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1 hzu
              · exact absurd h2 hww
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
          Finset.card_erase_of_mem ((mem_neighborFinset G z.1 w₃).mpr (hzv ▸ hvw))]
        have hpos : 0 < (G.neighborFinset z.1).card :=
          Finset.card_pos.mpr ⟨w₃, (mem_neighborFinset G z.1 w₃).mpr (hzv ▸ hvw)⟩
        omega
      · rw [if_neg (by tauto), Nat.add_zero]
        have himg : ((G.induce S).neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
          ext w; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hzw
            by_cases hwS : w ∈ S
            · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
            · rcases hcross z.1 w hzw z.2 hwS with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hzu
              · exact absurd h1 hzv
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  have hdeg_Sc : ∀ z : {z : V // z ∈ Sᶜ},
      (G.induce Sᶜ).degree z + (if z.1 = t₃ ∨ z.1 = w₃ then 1 else 0) = G.degree z.1 := by
    intro z
    rw [← (G.induce Sᶜ).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzt : z.1 = t₃
    · rw [if_pos (Or.inl hzt)]
      have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase u := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => a.2 (h ▸ huS), ha⟩
        · rintro ⟨hwu, hzw⟩
          by_cases hwS : w ∈ S
          · rcases hcross w z.1 hzw.symm hwS z.2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 hwu
            · exact absurd (hzt.symm.trans h2) htw
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem ((mem_neighborFinset G z.1 u).mpr (hzt ▸ hut.symm))]
      have hpos : 0 < (G.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨u, (mem_neighborFinset G z.1 u).mpr (hzt ▸ hut.symm)⟩
      omega
    · by_cases hzw3 : z.1 = w₃
      · rw [if_pos (Or.inr hzw3)]
        have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase v := by
          ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => a.2 (h ▸ hvS), ha⟩
          · rintro ⟨hwv, hzw⟩
            by_cases hwS : w ∈ S
            · rcases hcross w z.1 hzw.symm hwS z.2 with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact absurd h2 hzt
              · exact absurd h1 hwv
            · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
          Finset.card_erase_of_mem ((mem_neighborFinset G z.1 v).mpr (hzw3 ▸ hvw.symm))]
        have hpos : 0 < (G.neighborFinset z.1).card :=
          Finset.card_pos.mpr ⟨v, (mem_neighborFinset G z.1 v).mpr (hzw3 ▸ hvw.symm)⟩
        omega
      · rw [if_neg (by tauto), Nat.add_zero]
        have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
          ext w; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hzw
            by_cases hwS : w ∈ S
            · rcases hcross w z.1 hzw.symm hwS z.2 with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact absurd h2 hzt
              · exact absurd h2 hzw3
            · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  -- Extract `Pu` ending at `u` and `Pv` ending at `v` from `LH` (`Pu ≠ Pv` by `hdiff_uv`!)
  have hPu_ec : endCount LH u = 1 := by rw [hLH_end u, dif_pos huS]; exact hcl_H.2.1 ⟨u, huS⟩ hu_oddH
  have hPv_ec : endCount LH v = 1 := by rw [hLH_end v, dif_pos hvS]; exact hcl_H.2.1 ⟨v, hvS⟩ hv_oddH
  obtain ⟨Pu, LH1, hPu_end, hperm_H1⟩ := extract_piece_ending_at (by omega : 0 < endCount LH u)
  have hPu_in : Pu ∈ LH := hperm_H1.symm.subset List.mem_cons_self
  have hPu_notv : Pu.fst ≠ v ∧ Pu.snd ≠ v := by
    rcases List.mem_map.mp hPu_in with ⟨Q, hQ, rfl⟩
    have hd := hdiff_uv Q hQ
    rcases hPu_end with h1 | h2
    · refine ⟨by rw [h1]; exact huv, fun h => hd (Or.inl ⟨h1, h⟩)⟩
    · refine ⟨fun h => hd (Or.inr ⟨h, h2⟩), by rw [h2]; exact huv⟩
  have hPv_ec1 : endCount LH1 v = 1 := by
    have h := perm_endCount hperm_H1 v
    rw [endCount_cons_add, if_neg hPu_notv.1, if_neg hPu_notv.2] at h
    omega
  obtain ⟨Pv, LH', hPv_end, hperm_H2⟩ := extract_piece_ending_at (by omega : 0 < endCount LH1 v)
  have hperm_H : LH.Perm (Pu :: Pv :: LH') := hperm_H1.trans (List.Perm.cons Pu hperm_H2)
  have hPv_in : Pv ∈ LH := hperm_H.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hPu_nott : t₃ ∉ Pu.walk.support := fun h => htS (hLH_supp Pu hPu_in t₃ h)
  have hPv_notw : w₃ ∉ Pv.walk.support := fun h => hwS (hLH_supp Pv hPv_in w₃ h)
  let Pu' := extendPieceAt Pu hPu_end hPu_nott hut
  let Pv' := extendPieceAt Pv hPv_end hPv_notw hvw
  have hPu'_edge : Pu'.walk.toSubgraph.edgeSet = insert s(u, t₃) Pu.walk.toSubgraph.edgeSet :=
    extendPieceAt_edgeSet Pu hPu_end hPu_nott hut
  have hPv'_edge : Pv'.walk.toSubgraph.edgeSet = insert s(v, w₃) Pv.walk.toSubgraph.edgeSet :=
    extendPieceAt_edgeSet Pv hPv_end hPv_notw hvw
  have hdisj_H' := List.pairwise_cons.mp (perm_pairwiseEdgeDisj hperm_H hLH_disj)
  have hdisj_H'' := List.pairwise_cons.mp hdisj_H'.2
  -- Helper: given an option to merge `Pu'` with a piece of `LR` at `t₃`, and an option to merge `Pv'` with a DIFFERENT piece of `LR` at `w₃`!
  -- Actually, construct the merged/extended `(Qu, Qv, LR')` uniformly via a 2-step extraction from `LR`!
  have hstep_R : ∃ (Qu Qv : PathPiece G) (LR' : List (PathPiece G)),
      PairwiseEdgeDisj (Qu :: Qv :: (LH' ++ LR')) ∧
      edgeUnion (Qu :: Qv :: (LH' ++ LR')) = insert s(u, t₃) (insert s(v, w₃) (edgeUnion LH ∪ edgeUnion LR)) ∧
      (∀ z : V,
        endCount (Qu :: Qv :: (LH' ++ LR')) z + (if z = u then 1 else 0) + (if z = v then 1 else 0) +
          (if Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2 then (if z = t₃ then 1 else 0) else 0) +
          (if Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2 then (if z = w₃ then 1 else 0) else 0) =
        endCount LH z + endCount LR z +
          (if Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2 then 0 else (if z = t₃ then 1 else 0)) +
          (if Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2 then 0 else (if z = w₃ then 1 else 0))) := by
    have hLR_ect : endCount LR t₃ = endCount L_R ⟨t₃, htS⟩ := by rw [hLR_end t₃, dif_pos htS]
    have hLR_ecw : endCount LR w₃ = endCount L_R ⟨w₃, hwS⟩ := by rw [hLR_end w₃, dif_pos hwS]
    have hnot_cross_H : ∀ a b, a ∈ S → b ∉ S → ∀ P ∈ LH, s(a, b) ∉ P.walk.toSubgraph.edgeSet := by
      intro a b _ hb P hP he
      have h1 : s(a, b) ∈ edgeUnion LH := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
      rw [hLH_un] at h1; exact hb (h1.2 b (Sym2.mem_mk_right a b))
    have hnot_cross_R : ∀ a b, a ∈ S → b ∉ S → ∀ P ∈ LR, s(a, b) ∉ P.walk.toSubgraph.edgeSet := by
      intro a b ha _ P hP he
      have h1 : s(a, b) ∈ edgeUnion LR := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
      rw [hLR_un] at h1; exact h1.2 a (Sym2.mem_mk_left a b) ha
    have he_ne_ut_vw : s(u, t₃) ≠ s(v, w₃) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact hwS (h1 ▸ huS)
    -- Extract optional `Pt` at `t₃` from `LR`:
    have hex_t : ∃ (ot : Option (PathPiece G)) (LR1 : List (PathPiece G)),
        (ot.isSome ↔ Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2) ∧
        (∀ Pt, ot = some Pt → Pt.fst = t₃ ∨ Pt.snd = t₃) ∧
        LR.Perm (ot.toList ++ LR1) := by
      by_cases ht : Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2
      · obtain ⟨Pt, LR1, hPt_end, hperm_t⟩ := extract_piece_ending_at (by omega : 0 < endCount LR t₃)
        exact ⟨some Pt, LR1, by simp [ht], fun P hP => Option.some.inj hP ▸ hPt_end, by simpa using hperm_t⟩
      · exact ⟨none, LR, by simp [ht], fun _ h => by simp at h, List.Perm.refl _⟩
    obtain ⟨ot, LR1, hot_iff, hot_end, hperm_R1⟩ := hex_t
    -- Extract optional `Pw` at `w₃` from `LR1` (note: even if `ot = some Pt`, `Pt` has at most 1 endpoint = `w₃`, so `endCount LR1 w₃ ≥ 1`!):
    have hex_w : ∃ (ow : Option (PathPiece G)) (LR' : List (PathPiece G)),
        (ow.isSome ↔ Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2) ∧
        (∀ Pw, ow = some Pw → Pw.fst = w₃ ∨ Pw.snd = w₃) ∧
        LR1.Perm (ow.toList ++ LR') := by
      by_cases hw : Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2
      · have hpos1 : 0 < endCount LR1 w₃ := by
          have hp := perm_endCount hperm_R1 w₃
          cases ot with
          | none => simp only [Option.toList_none, List.nil_append] at hp; omega
          | some Pt =>
            simp only [Option.toList_some, List.singleton_append, endCount_cons_add] at hp
            have hne := Pt.ne_ends
            have hle1 : (if Pt.fst = w₃ then 1 else 0) + (if Pt.snd = w₃ then 1 else 0) ≤ 1 := by
              split_ifs with h1 h2; exact absurd (h1.trans h2.symm) hne; all_goals omega
            omega
        obtain ⟨Pw, LR', hPw_end, hperm_w⟩ := extract_piece_ending_at hpos1
        exact ⟨some Pw, LR', by simp [hw], fun P hP => Option.some.inj hP ▸ hPw_end, by simpa using hperm_w⟩
      · exact ⟨none, LR1, by simp [hw], fun _ h => by simp at h, List.Perm.refl _⟩
    obtain ⟨ow, LR', how_iff, how_end, hperm_R2⟩ := hex_w
    have hperm_R : LR.Perm (ot.toList ++ ow.toList ++ LR') := by
      rw [List.append_assoc]; exact hperm_R1.trans (List.Perm.append_left _ hperm_R2)
    -- Build `Qu` from `Pu'` + `ot`, and `Qv` from `Pv'` + `ow`!
    have mkQ : ∀ (P' : PathPiece G) (o : Option (PathPiece G)) (x y : V),
        P'.fst = y → (∀ z ∈ P'.walk.support, z = y ∨ z ∈ S) →
        (∀ R, o = some R → R ∈ LR ∧ (R.fst = y ∨ R.snd = y)) →
        ∃ Q : PathPiece G,
          Q.walk.toSubgraph.edgeSet = P'.walk.toSubgraph.edgeSet ∪ (match o with | none => ∅ | some R => R.walk.toSubgraph.edgeSet) ∧
          (∀ z : V,
            (if Q.fst = z then 1 else 0) + (if Q.snd = z then 1 else 0) +
              (if o.isSome then (if z = y then 2 else 0) else 0) =
            (if P'.fst = z then 1 else 0) + (if P'.snd = z then 1 else 0) +
              endCount o.toList z) := by
      intro P' o _ y hPf hPsup hoR
      cases o with
      | none => exact ⟨P', by simp, fun z => by simp [endCount]⟩
      | some R =>
        obtain ⟨hRin, hRend⟩ := hoR R rfl
        have hinter : ∀ z, z ∈ P'.walk.support → z ∈ R.walk.support → z = y := by
          intro z h1 h2
          rcases hPsup z h1 with rfl | hS
          · rfl
          · exact absurd hS (hLR_supp R hRin z h2)
        let Q := concatPiecesAt P' R (w := y) (Or.inl hPf) hRend hinter
        refine ⟨Q, concatPiecesAt_edgeSet P' R (Or.inl hPf) hRend hinter, fun z => ?_⟩
        have hc := concatPiecesAt_endContrib P' R (w := y) (Or.inl hPf) hRend hinter z
        have hec : endCount (some R).toList z = (if R.fst = z then 1 else 0) + (if R.snd = z then 1 else 0) := by
          change endCount (R :: []) z = _
          rw [endCount_cons_add, show endCount ([] : List (PathPiece G)) z = 0 from rfl, Nat.add_zero]
        rw [hec]; simpa [Q] using hc
    have hPu'_supp : ∀ z ∈ Pu'.walk.support, z = t₃ ∨ z ∈ S := fun z hz => by
      rw [extendPieceAt_mem_support] at hz
      rcases hz with rfl | h'; exact Or.inl rfl; exact Or.inr (hLH_supp Pu hPu_in z h')
    have hPv'_supp : ∀ z ∈ Pv'.walk.support, z = w₃ ∨ z ∈ S := fun z hz => by
      rw [extendPieceAt_mem_support] at hz
      rcases hz with rfl | h'; exact Or.inl rfl; exact Or.inr (hLH_supp Pv hPv_in z h')
    obtain ⟨Qu, hQu_edge, hQu_end⟩ := mkQ Pu' ot u t₃ (extendPieceAt_fst _ _ _ _) hPu'_supp (fun R hR =>
      ⟨hperm_R.symm.subset (by rw [hR]; simp), hot_end R hR⟩)
    obtain ⟨Qv, hQv_edge, hQv_end⟩ := mkQ Pv' ow v w₃ (extendPieceAt_fst _ _ _ _) hPv'_supp (fun R hR =>
      ⟨hperm_R.symm.subset (by rw [hR]; simp), how_end R hR⟩)
    have hdisj_R_all := perm_pairwiseEdgeDisj hperm_R hLR_disj
    -- Prove `PairwiseEdgeDisj (Qu :: Qv :: (LH' ++ LR'))`:
    have hot_disj_ow : ∀ Rt ∈ ot.toList, ∀ Rw ∈ ow.toList, Disjoint Rt.walk.toSubgraph.edgeSet Rw.walk.toSubgraph.edgeSet := by
      intro Rt hRt Rw hRw
      have h1 := List.pairwise_append.mp hdisj_R_all
      have h2 := List.pairwise_append.mp h1.1
      exact h2.2.2 Rt hRt Rw hRw
    have hot_disj_LR' : ∀ Rt ∈ ot.toList, ∀ R ∈ LR', Disjoint Rt.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro Rt hRt R hR
      have h1 := List.pairwise_append.mp hdisj_R_all
      exact h1.2.2 Rt (List.mem_append_left _ hRt) R hR
    have how_disj_LR' : ∀ Rw ∈ ow.toList, ∀ R ∈ LR', Disjoint Rw.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro Rw hRw R hR
      have h1 := List.pairwise_append.mp hdisj_R_all
      exact h1.2.2 Rw (List.mem_append_right _ hRw) R hR
    have hLR'_disj : PairwiseEdgeDisj LR' := (List.pairwise_append.mp hdisj_R_all).2.1
    have hQu_Qv_disj : Disjoint Qu.walk.toSubgraph.edgeSet Qv.walk.toSubgraph.edgeSet := by
      rw [hQu_edge, hQv_edge, hPu'_edge, hPv'_edge, Set.disjoint_union_left, Set.disjoint_union_right,
        Set.disjoint_union_right, Set.disjoint_insert_left, Set.disjoint_insert_left]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [Set.mem_insert_iff, not_or]; exact ⟨he_ne_ut_vw, hnot_cross_H u t₃ huS htS Pv hPv_in⟩
      · rw [Set.disjoint_insert_right]
        exact ⟨fun h => hnot_cross_H v w₃ hvS hwS Pu hPu_in h, hdisj_H'.1 Pv List.mem_cons_self⟩
      · cases ow with
        | none => simp
        | some Rw =>
          have hRw_in : Rw ∈ LR := hperm_R.symm.subset (by simp)
          exact ⟨hnot_cross_R u t₃ huS htS Rw hRw_in, hLH_LR_disj Pu hPu_in Rw hRw_in⟩
      · cases ot with
        | none => simp
        | some Rt =>
          have hRt_in : Rt ∈ LR := hperm_R.symm.subset (by simp)
          refine ⟨?_, ?_⟩
          · rw [Set.disjoint_insert_right]
            exact ⟨fun h => hnot_cross_R v w₃ hvS hwS Rt hRt_in h, (hLH_LR_disj Pv hPv_in Rt hRt_in).symm⟩
          · cases ow with
            | none => simp
            | some Rw => exact hot_disj_ow Rt (by simp) Rw (by simp)
    have hdisj_all : PairwiseEdgeDisj (Qu :: Qv :: (LH' ++ LR')) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_append]
      refine ⟨fun Q hQ => ?_, fun Q hQ => ?_, hdisj_H''.2, hLR'_disj, fun A hA B hB =>
        hLH_LR_disj A (hperm_H.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA)))
          B (hperm_R.symm.subset (List.mem_append_right _ hB))⟩
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hQu_Qv_disj
        · rw [hQu_edge, hPu'_edge, Set.disjoint_union_left, Set.disjoint_insert_left]
          rcases List.mem_append.mp hQ' with hQH | hQR
          · have hQH_in : Q ∈ LH := hperm_H.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQH))
            refine ⟨⟨hnot_cross_H u t₃ huS htS Q hQH_in, hdisj_H'.1 Q (List.mem_cons_of_mem _ hQH)⟩, ?_⟩
            cases ot with
            | none => simp
            | some Rt => exact (hLH_LR_disj Q hQH_in Rt (hperm_R.symm.subset (by simp))).symm
          · have hQR_in : Q ∈ LR := hperm_R.symm.subset (List.mem_append_right _ hQR)
            refine ⟨⟨hnot_cross_R u t₃ huS htS Q hQR_in, hLH_LR_disj Pu hPu_in Q hQR_in⟩, ?_⟩
            cases ot with
            | none => simp
            | some Rt => exact hot_disj_LR' Rt (by simp) Q hQR
      · rw [hQv_edge, hPv'_edge, Set.disjoint_union_left, Set.disjoint_insert_left]
        rcases List.mem_append.mp hQ with hQH | hQR
        · have hQH_in : Q ∈ LH := hperm_H.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQH))
          refine ⟨⟨hnot_cross_H v w₃ hvS hwS Q hQH_in, hdisj_H''.1 Q hQH⟩, ?_⟩
          cases ow with
          | none => simp
          | some Rw => exact (hLH_LR_disj Q hQH_in Rw (hperm_R.symm.subset (by simp))).symm
        · have hQR_in : Q ∈ LR := hperm_R.symm.subset (List.mem_append_right _ hQR)
          refine ⟨⟨hnot_cross_R v w₃ hvS hwS Q hQR_in, hLH_LR_disj Pv hPv_in Q hQR_in⟩, ?_⟩
          cases ow with
          | none => simp
          | some Rw => exact how_disj_LR' Rw (by simp) Q hQR
    have hunion_all : edgeUnion (Qu :: Qv :: (LH' ++ LR')) =
        insert s(u, t₃) (insert s(v, w₃) (edgeUnion LH ∪ edgeUnion LR)) := by
      rw [perm_edgeUnion hperm_H, perm_edgeUnion hperm_R]
      ext e
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.mem_append,
        Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | rfl | (hQH | hQR), he⟩
        · rw [hQu_edge, hPu'_edge] at he
          rcases he with (rfl | h1) | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl ⟨Pu, Or.inl rfl, h1⟩))
          · cases ot with
            | none => exact False.elim h2
            | some Rt => exact Or.inr (Or.inr (Or.inr ⟨Rt, Or.inl (Or.inl (by simp)), h2⟩))
        · rw [hQv_edge, hPv'_edge] at he
          rcases he with (rfl | h1) | h2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ⟨Pv, Or.inr (Or.inl rfl), h1⟩))
          · cases ow with
            | none => exact False.elim h2
            | some Rw => exact Or.inr (Or.inr (Or.inr ⟨Rw, Or.inl (Or.inr (by simp)), h2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨Q, Or.inr (Or.inr hQH), he⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨Q, Or.inr hQR, he⟩))
      · rintro (rfl | rfl | ⟨Q, rfl | rfl | hQH, he⟩ | ⟨Q, (hQt | hQw) | hQR, he⟩)
        · exact ⟨Qu, Or.inl rfl, by rw [hQu_edge, hPu'_edge]; exact Or.inl (Or.inl rfl)⟩
        · exact ⟨Qv, Or.inr (Or.inl rfl), by rw [hQv_edge, hPv'_edge]; exact Or.inl (Or.inl rfl)⟩
        · exact ⟨Qu, Or.inl rfl, by rw [hQu_edge, hPu'_edge]; exact Or.inl (Or.inr he)⟩
        · exact ⟨Qv, Or.inr (Or.inl rfl), by rw [hQv_edge, hPv'_edge]; exact Or.inl (Or.inr he)⟩
        · exact ⟨Q, Or.inr (Or.inr (Or.inl hQH)), he⟩
        · cases ot with
          | none => simp at hQt
          | some Rt =>
            simp only [Option.toList_some, List.mem_singleton] at hQt; subst hQt
            exact ⟨Qu, Or.inl rfl, by rw [hQu_edge]; exact Or.inr he⟩
        · cases ow with
          | none => simp at hQw
          | some Rw =>
            simp only [Option.toList_some, List.mem_singleton] at hQw; subst hQw
            exact ⟨Qv, Or.inr (Or.inl rfl), by rw [hQv_edge]; exact Or.inr he⟩
        · exact ⟨Q, Or.inr (Or.inr (Or.inr hQR)), he⟩
    refine ⟨Qu, Qv, LR', hdisj_all, hunion_all, fun z => ?_⟩
    have hL_e : endCount (Qu :: Qv :: (LH' ++ LR')) z =
        ((if Qu.fst = z then 1 else 0) + (if Qu.snd = z then 1 else 0)) +
        ((if Qv.fst = z then 1 else 0) + (if Qv.snd = z then 1 else 0)) +
        endCount LH' z + endCount LR' z := by
      simp only [endCount_cons_add, endCount_append]; omega
    have hH_e : endCount LH z =
        ((if Pu.fst = z then 1 else 0) + (if Pu.snd = z then 1 else 0)) +
        ((if Pv.fst = z then 1 else 0) + (if Pv.snd = z then 1 else 0)) + endCount LH' z := by
      rw [perm_endCount hperm_H]; simp only [endCount_cons_add]; omega
    have hR_e : endCount LR z = endCount ot.toList z + endCount ow.toList z + endCount LR' z := by
      rw [perm_endCount hperm_R, endCount_append, endCount_append]
    have hqu := hQu_end z
    have hqv := hQv_end z
    have hext_u := extendPieceAt_endContrib Pu hPu_end hPu_nott hut z
    have hext_v := extendPieceAt_endContrib Pv hPv_end hPv_notw hvw z
    dsimp only [Pu', Pv'] at hqu hqv
    have h2t : (if z = t₃ then 2 else 0) = (if z = t₃ then 1 else 0) + (if z = t₃ then 1 else 0) := by split_ifs <;> omega
    have h2w : (if z = w₃ then 2 else 0) = (if z = w₃ then 1 else 0) + (if z = w₃ then 1 else 0) := by split_ifs <;> omega
    by_cases htm : Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2 <;>
      by_cases hwm : Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2
    · have hot_t : ot.isSome = true := hot_iff.mpr htm
      have how_t : ow.isSome = true := how_iff.mpr hwm
      rw [if_pos hot_t, h2t] at hqu; rw [if_pos how_t, h2w] at hqv
      rw [if_pos htm, if_pos htm, if_pos hwm, if_pos hwm]; omega
    · have hot_t : ot.isSome = true := hot_iff.mpr htm
      have how_f : ow.isSome = false := Bool.eq_false_iff.mpr (fun h => hwm (how_iff.mp h))
      rw [if_pos hot_t, h2t] at hqu; rw [how_f] at hqv; simp only [Bool.false_eq_true, ↓reduceIte] at hqv
      rw [if_pos htm, if_pos htm, if_neg hwm, if_neg hwm]; omega
    · have hot_f : ot.isSome = false := Bool.eq_false_iff.mpr (fun h => htm (hot_iff.mp h))
      have how_t : ow.isSome = true := how_iff.mpr hwm
      rw [hot_f] at hqu; simp only [Bool.false_eq_true, ↓reduceIte] at hqu; rw [if_pos how_t, h2w] at hqv
      rw [if_neg htm, if_neg htm, if_pos hwm, if_pos hwm]; omega
    · have hot_f : ot.isSome = false := Bool.eq_false_iff.mpr (fun h => htm (hot_iff.mp h))
      have how_f : ow.isSome = false := Bool.eq_false_iff.mpr (fun h => hwm (how_iff.mp h))
      rw [hot_f] at hqu; rw [how_f] at hqv; simp only [Bool.false_eq_true, ↓reduceIte] at hqu hqv
      rw [if_neg htm, if_neg htm, if_neg hwm, if_neg hwm]; omega
  obtain ⟨Qu, Qv, LR', hdisj_L, hunion_L', hend_rel⟩ := hstep_R
  let L := Qu :: Qv :: (LH' ++ LR')
  have hcov_all : insert s(u, t₃) (insert s(v, w₃) (edgeUnion LH ∪ edgeUnion LR)) = G.edgeSet := by
    rw [hLH_un, hLR_un]; ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut; exact hut.symm
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw; exact hvw.symm
      · exact h
      · exact h
    · intro hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · right; right; left; refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl; exact ha; exact hb
      · rcases hcross a b hab ha hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases hcross b a hab.symm hb ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl Sym2.eq_swap)
      · right; right; right; refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl; exact ha; exact hb
  have hunion_L : edgeUnion L = G.edgeSet := hunion_L'.trans hcov_all
  have hu0 : endCount L u = 0 := by
    have h := hend_rel u
    have hLRu : endCount LR u = 0 := by rw [hLR_end u, dif_neg (not_not.mpr huS)]
    have hut_ne : u ≠ t₃ := hut.ne
    have huw_ne : u ≠ w₃ := fun h1 => hwS (h1 ▸ huS)
    dsimp only [L]
    simp only [eq_self, huv, hut_ne, huw_ne, ↓reduceIte, hPu_ec, hLRu] at h; split_ifs at h <;> omega
  have hv0 : endCount L v = 0 := by
    have h := hend_rel v
    have hLRv : endCount LR v = 0 := by rw [hLR_end v, dif_neg (not_not.mpr hvS)]
    have hvt_ne : v ≠ t₃ := fun h1 => htS (h1 ▸ hvS)
    have hvw_ne : v ≠ w₃ := hvw.ne
    dsimp only [L]
    simp only [eq_self, huv.symm, hvt_ne, hvw_ne, ↓reduceIte, hPv_ec, hLRv] at h; split_ifs at h <;> omega
  have ht3_f : endCount L t₃ = if Odd (G.degree t₃) then 1 else 2 := by
    have h := hend_rel t₃
    have hLHt : endCount LH t₃ = 0 := by rw [hLH_end t₃, dif_neg htS]
    have hLRt : endCount LR t₃ = endCount L_R ⟨t₃, htS⟩ := by rw [hLR_end t₃, dif_pos htS]
    have htu : t₃ ≠ u := hut.ne.symm
    have htv : t₃ ≠ v := fun h1 => htS (h1 ▸ hvS)
    dsimp only [L]
    simp only [eq_self, htu, htv, htw, ↓reduceIte, hLHt, hLRt] at h
    have hdt := hdeg_Sc ⟨t₃, htS⟩; simp only [eq_self, true_or, ↓reduceIte] at hdt
    by_cases htodd : Odd (G.degree t₃)
    · rw [if_pos htodd]
      have hevR : Even ((G.induce Sᶜ).degree ⟨t₃, htS⟩) := by obtain ⟨k, hk⟩ := htodd; exact ⟨k, by omega⟩
      rcases hcl_R.2.2 ⟨t₃, htS⟩ hevR with h0 | h2
      · simp only [htodd, h0, OfNat.zero_ne_ofNat, and_false, ↓reduceIte] at h; split_ifs at h <;> omega
      · simp only [htodd, h2, and_self, ↓reduceIte] at h; split_ifs at h <;> omega
    · rw [if_neg htodd]
      have hevG : Even (G.degree t₃) := Nat.not_odd_iff_even.mp htodd
      have hpos : 0 < G.degree t₃ := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G t₃ u).mpr hut.symm⟩
      have hoddR : Odd ((G.induce Sᶜ).degree ⟨t₃, htS⟩) := by obtain ⟨k, hk⟩ := hevG; exact ⟨k - 1, by omega⟩
      have h1 := hcl_R.2.1 ⟨t₃, htS⟩ hoddR
      simp only [htodd, false_and, ↓reduceIte] at h; split_ifs at h <;> omega
  have hw3_f : endCount L w₃ = if Odd (G.degree w₃) then 1 else 2 := by
    have h := hend_rel w₃
    have hLHw : endCount LH w₃ = 0 := by rw [hLH_end w₃, dif_neg hwS]
    have hLRw : endCount LR w₃ = endCount L_R ⟨w₃, hwS⟩ := by rw [hLR_end w₃, dif_pos hwS]
    have hwu : w₃ ≠ u := fun h1 => hwS (h1 ▸ huS)
    have hwv : w₃ ≠ v := hvw.ne.symm
    dsimp only [L]
    simp only [eq_self, hwu, hwv, htw.symm, ↓reduceIte, hLHw, hLRw] at h
    have hdw := hdeg_Sc ⟨w₃, hwS⟩; simp only [eq_self, or_true, ↓reduceIte] at hdw
    by_cases hwodd : Odd (G.degree w₃)
    · rw [if_pos hwodd]
      have hevR : Even ((G.induce Sᶜ).degree ⟨w₃, hwS⟩) := by obtain ⟨k, hk⟩ := hwodd; exact ⟨k, by omega⟩
      rcases hcl_R.2.2 ⟨w₃, hwS⟩ hevR with h0 | h2
      · simp only [hwodd, h0, OfNat.zero_ne_ofNat, and_false, ↓reduceIte] at h; split_ifs at h <;> omega
      · simp only [hwodd, h2, and_self, ↓reduceIte] at h; split_ifs at h <;> omega
    · rw [if_neg hwodd]
      have hevG : Even (G.degree w₃) := Nat.not_odd_iff_even.mp hwodd
      have hpos : 0 < G.degree w₃ := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G w₃ v).mpr hvw.symm⟩
      have hoddR : Odd ((G.induce Sᶜ).degree ⟨w₃, hwS⟩) := by obtain ⟨k, hk⟩ := hevG; exact ⟨k - 1, by omega⟩
      have h1 := hcl_R.2.1 ⟨w₃, hwS⟩ hoddR
      simp only [hwodd, false_and, ↓reduceIte] at h; split_ifs at h <;> omega
  have hoth : ∀ z : V, z ≠ u → z ≠ v → z ≠ t₃ → z ≠ w₃ →
      endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩ := by
    intro z hzu hzv hzt hzw
    have h := hend_rel z
    dsimp only [L]
    simp only [hzu, hzv, hzt, hzw, ↓reduceIte, hLH_end z, hLR_end z] at h
    by_cases hzS : z ∈ S
    · simp only [hzS, not_true_eq_false, ↓reduceDIte] at h ⊢; split_ifs at h <;> omega
    · simp only [hzS, not_false_eq_true, ↓reduceDIte] at h ⊢; split_ifs at h <;> omega
  have hcl_L : IsCleanDecomp G L := by
    refine ⟨⟨hdisj_L, hunion_L⟩, ?_, ?_⟩
    · intro z hzodd
      by_cases hzu : z = u
      · rw [hzu] at hzodd; have hd := hdeg_S ⟨u, huS⟩; simp only [eq_self, true_or, ↓reduceIte] at hd
        obtain ⟨k, hk⟩ := hu_oddH; exact absurd (⟨k + 1, by omega⟩ : Even (G.degree u)) (Nat.not_even_iff_odd.mpr hzodd)
      · by_cases hzv : z = v
        · rw [hzv] at hzodd; have hd := hdeg_S ⟨v, hvS⟩; simp only [eq_self, or_true, ↓reduceIte] at hd
          obtain ⟨k, hk⟩ := hv_oddH; exact absurd (⟨k + 1, by omega⟩ : Even (G.degree v)) (Nat.not_even_iff_odd.mpr hzodd)
        · by_cases hzt : z = t₃
          · rw [hzt, ht3_f, if_pos (hzt ▸ hzodd)]
          · by_cases hzw : z = w₃
            · rw [hzw, hw3_f, if_pos (hzw ▸ hzodd)]
            · rw [hoth z hzu hzv hzt hzw]
              by_cases hzS : z ∈ S
              · rw [dif_pos hzS]; have hd := hdeg_S ⟨z, hzS⟩; simp only [hzu, hzv, or_self, ↓reduceIte, Nat.add_zero] at hd
                exact hcl_H.2.1 ⟨z, hzS⟩ (hd.symm ▸ hzodd)
              · rw [dif_neg hzS]; have hd := hdeg_Sc ⟨z, hzS⟩; simp only [hzt, hzw, or_self, ↓reduceIte, Nat.add_zero] at hd
                exact hcl_R.2.1 ⟨z, hzS⟩ (hd.symm ▸ hzodd)
    · intro z hzev
      by_cases hzu : z = u
      · rw [hzu, hu0]; exact Or.inl rfl
      · by_cases hzv : z = v
        · rw [hzv, hv0]; exact Or.inl rfl
        · by_cases hzt : z = t₃
          · rw [hzt, ht3_f, if_neg (Nat.not_odd_iff_even.mpr (hzt ▸ hzev))]; exact Or.inr rfl
          · by_cases hzw : z = w₃
            · rw [hzw, hw3_f, if_neg (Nat.not_odd_iff_even.mpr (hzw ▸ hzev))]; exact Or.inr rfl
            · rw [hoth z hzu hzv hzt hzw]
              by_cases hzS : z ∈ S
              · rw [dif_pos hzS]; have hd := hdeg_S ⟨z, hzS⟩; simp only [hzu, hzv, or_self, ↓reduceIte, Nat.add_zero] at hd
                exact hcl_H.2.2 ⟨z, hzS⟩ (hd.symm ▸ hzev)
              · rw [dif_neg hzS]; have hd := hdeg_Sc ⟨z, hzS⟩; simp only [hzt, hzw, or_self, ↓reduceIte, Nat.add_zero] at hd
                exact hcl_R.2.2 ⟨z, hzS⟩ (hd.symm ▸ hzev)
  exact ⟨L, hcl_L, hu0, hv0, ht3_f, hw3_f, hoth⟩

/- ### 4.3 `K₅ - e` Short-Path Clean Decomposition & `exc_full` Pickers -/

/-- On `K₅ - e` (missing `s(a, b)`, deg-4 vertices `s₀, s₁, z₀`), explicit 3-path clean
decomposition `[P₁, P₂, P₃]` where `P₁ = [s₀, s₁]` has ONLY 1 edge `s(s₀, s₁)` and ONLY 2
vertices `{s₀, s₁}` (avoiding BOTH `a` and `b`!) and `endCount L s₀ = 2`, `endCount L s₁ = 2`,
`endCount L z₀ = 0`! -/
lemma k5MinusE_clean_short_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {a b : V} (hab : a ≠ b)
    (hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ s(u, v) ≠ s(a, b)))
    {s₀ s₁ : V} (hs01 : s₀ ≠ s₁)
    (hs0a : s₀ ≠ a) (hs0b : s₀ ≠ b) (hs1a : s₁ ≠ a) (hs1b : s₁ ≠ b) :
    ∃ (P₁ : PathPiece G) (L : List (PathPiece G)),
      IsCleanDecomp G L ∧
      P₁ ∈ L ∧
      P₁.fst = s₀ ∧ P₁.snd = s₁ ∧
      (∀ z ∈ P₁.walk.support, z = s₀ ∨ z = s₁) ∧
      P₁.walk.toSubgraph.edgeSet = {s(s₀, s₁)} ∧
      endCount L s₀ = 2 ∧ endCount L s₁ = 2 ∧
      2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
  have hc1 : ((((Finset.univ.erase a).erase b).erase s₀).erase s₁).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_erase.mpr ⟨hs1b, Finset.mem_erase.mpr ⟨hs1a, Finset.mem_univ _⟩⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs0b, Finset.mem_erase.mpr ⟨hs0a, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  obtain ⟨z₀, hz0_eq⟩ := Finset.card_eq_one.mp hc1
  have hz0_m : z₀ ∈ (((Finset.univ.erase a).erase b).erase s₀).erase s₁ := hz0_eq ▸ Finset.mem_singleton_self z₀
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz0_m
  obtain ⟨hzs1, hzs0, hzb, hza⟩ := hz0_m
  have hall : ∀ x : V, x = a ∨ x = b ∨ x = z₀ ∨ x = s₀ ∨ x = s₁ := by
    intro x
    by_cases h1 : x = a; exact Or.inl h1
    by_cases h2 : x = b; exact Or.inr (Or.inl h2)
    by_cases h3 : x = s₀; exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : x = s₁; exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    have hx : x ∈ ({z₀} : Finset V) := hz0_eq ▸ Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩⟩
    exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hx)))
  have hadj_ne : ∀ u v : V, u ≠ v → s(u, v) ≠ s(a, b) → G.Adj u v := fun u v huv hne => (hadj u v huv).mpr hne
  have hne_ab : ∀ u v : V, (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b) → s(u, v) ≠ s(a, b) := by
    intro u v h heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 rfl; exact h2 rfl
    · rcases h with ⟨_, h1⟩ | ⟨h2, _⟩; exact h1 rfl; exact h2 rfl
  -- P1 = [s0, s1]
  have e_s0s1 : G.Adj s₀ s₁ := hadj_ne s₀ s₁ hs01 (hne_ab s₀ s₁ (Or.inl ⟨hs0a, hs0b⟩))
  -- P2 = [a, z0, s1, b, s0]
  have e_az0 : G.Adj a z₀ := hadj_ne a z₀ hza.symm (hne_ab a z₀ (Or.inr ⟨hza, hzb⟩))
  have e_z0s1 : G.Adj z₀ s₁ := hadj_ne z₀ s₁ hzs1 (hne_ab z₀ s₁ (Or.inl ⟨hza, hzb⟩))
  have e_s1b : G.Adj s₁ b := hadj_ne s₁ b hs1b (hne_ab s₁ b (Or.inl ⟨hs1a, hs1b⟩))
  have e_bs0 : G.Adj b s₀ := hadj_ne b s₀ hs0b.symm (hne_ab b s₀ (Or.inr ⟨hs0a, hs0b⟩))
  -- P3 = [b, z0, s0, a, s1]
  have e_bz0 : G.Adj b z₀ := hadj_ne b z₀ hzb.symm (hne_ab b z₀ (Or.inr ⟨hza, hzb⟩))
  have e_z0s0 : G.Adj z₀ s₀ := hadj_ne z₀ s₀ hzs0 (hne_ab z₀ s₀ (Or.inl ⟨hza, hzb⟩))
  have e_s0a : G.Adj s₀ a := hadj_ne s₀ a hs0a (hne_ab s₀ a (Or.inl ⟨hs0a, hs0b⟩))
  have e_as1 : G.Adj a s₁ := hadj_ne a s₁ hs1a.symm (hne_ab a s₁ (Or.inr ⟨hs1a, hs1b⟩))
  let w1 : G.Walk s₀ s₁ := Walk.cons e_s0s1 Walk.nil
  let w2 : G.Walk a s₀ := Walk.cons e_az0 (Walk.cons e_z0s1 (Walk.cons e_s1b (Walk.cons e_bs0 Walk.nil)))
  let w3 : G.Walk b s₁ := Walk.cons e_bz0 (Walk.cons e_z0s0 (Walk.cons e_s0a (Walk.cons e_as1 Walk.nil)))
  have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hs01]
  have hp2 : w2.IsPath := by
    rw [Walk.isPath_def]; simp [w2, hza.symm, hs1a.symm, hab, hs0a.symm, hzs1, hzb, hzs0, hs1b, hs01.symm, hs0b.symm]
  have hp3 : w3.IsPath := by
    rw [Walk.isPath_def]; simp [w3, hzb.symm, hs0b.symm, hab.symm, hs1b.symm, hzs0, hza, hzs1, hs0a, hs01, hs1a.symm]
  let P₁ : PathPiece G := ⟨s₀, s₁, w1, hp1, hs01⟩
  let P₂ : PathPiece G := ⟨a, s₀, w2, hp2, hs0a.symm⟩
  let P₃ : PathPiece G := ⟨b, s₁, w3, hp3, hs1b.symm⟩
  let L : List (PathPiece G) := [P₁, P₂, P₃]
  have hE1 : P₁.walk.toSubgraph.edgeSet = {s(s₀, s₁)} := by
    ext e; simp [P₁, w1]
  have hE2 : P₂.walk.toSubgraph.edgeSet = {s(a, z₀), s(z₀, s₁), s(s₁, b), s(b, s₀)} := by
    ext e; simp [P₂, w2]; tauto
  have hE3 : P₃.walk.toSubgraph.edgeSet = {s(b, z₀), s(z₀, s₀), s(s₀, a), s(a, s₁)} := by
    ext e; simp [P₃, w3]; tauto
  have hdisj : PairwiseEdgeDisj L := by
    have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
      rw [hE1, hE2, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have h13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE1, hE3, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have h23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE2, hE3, Set.disjoint_left]
      rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 hs01 | exact absurd h2 hs01 | exact absurd h1.symm hs01 | exact absurd h2.symm hs01 | simp_all
    exact List.Pairwise.cons (fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | h; exact h12; rcases List.mem_singleton.mp h with rfl; exact h13)
      (List.Pairwise.cons (fun Q hQ => by rcases List.mem_singleton.mp hQ with rfl; exact h23)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
  have hunion : edgeUnion L = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨Q, _, he⟩; exact Q.walk.toSubgraph.edgeSet_subset he
    · intro huv
      have hne : u ≠ v := huv.ne
      have hnab : s(u, v) ≠ s(a, b) := (hadj u v hne).mp huv
      rcases hall u with rfl | rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      · exact absurd rfl hnab
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inl rfl⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inr (Or.inr rfl))⟩
      · exact absurd Sym2.eq_swap hnab
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inl rfl⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inl Sym2.eq_swap⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inl Sym2.eq_swap⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inl rfl)⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inl rfl)⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inl Sym2.eq_swap)⟩
      · exact ⟨P₁, Or.inl rfl, by rw [hE1]; rfl⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inl Sym2.eq_swap)⟩
      · exact ⟨P₁, Or.inl rfl, by rw [hE1]; exact Sym2.eq_swap⟩
  have hdeg : ∀ x : V, G.degree x = if x = a ∨ x = b then 3 else 4 :=
    isK5MinusE_degree hcard hab hadj
  have hec_a : endCount L a = 1 := by
    simp [L, P₁, P₂, P₃, endCount, hs0a.symm, hs1a.symm, hab]
  have hec_b : endCount L b = 1 := by
    simp [L, P₁, P₂, P₃, endCount, hs0b.symm, hs1b.symm, hab.symm]
  have hec_s0 : endCount L s₀ = 2 := by
    simp [L, P₁, P₂, P₃, endCount, hs01, hs0a, hs0b]
  have hec_s1 : endCount L s₁ = 2 := by
    simp [L, P₁, P₂, P₃, endCount, hs01.symm, hs1a, hs1b]
  have hec_z0 : endCount L z₀ = 0 := by
    simp [L, P₁, P₂, P₃, endCount, hzs0, hzs1, hza, hzb]
  have hcl : IsCleanDecomp G L := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro x hx
      rcases hall x with h | h | h | h | h
      · rw [h]; exact hec_a
      · rw [h]; exact hec_b
      · rw [h, hdeg z₀, if_neg (by tauto)] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
      · rw [h, hdeg s₀, if_neg (by tauto)] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
      · rw [h, hdeg s₁, if_neg (by tauto)] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
    · intro x hx
      rcases hall x with h | h | h | h | h
      · rw [h, hdeg a, if_pos (Or.inl rfl)] at hx; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr hx)
      · rw [h, hdeg b, if_pos (Or.inr rfl)] at hx; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr hx)
      · rw [h]; exact Or.inl hec_z0
      · rw [h]; exact Or.inr hec_s0
      · rw [h]; exact Or.inr hec_s1
  have hbud : 2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
    have hS : evenSupport G L = {s₀, s₁} := by
      ext x; rw [mem_evenSupport]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hall x with h | h | h | h | h
      · rw [h]; simp [hdeg a, hec_a, hs0a.symm, hs1a.symm]
      · rw [h]; simp [hdeg b, hec_b, hs0b.symm, hs1b.symm]
      · rw [h]; simp [hdeg z₀, hec_z0, hzs0, hzs1]
      · rw [h, hdeg s₀, if_neg (by tauto), hec_s0]; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨⟨2, rfl⟩, rfl⟩⟩
      · rw [h, hdeg s₁, if_neg (by tauto), hec_s1]; exact ⟨fun _ => Or.inr rfl, fun _ => ⟨⟨2, rfl⟩, rfl⟩⟩
    have hE : C3HalfCleanMasterSkeleton.evenVerts G = {z₀, s₀, s₁} := by
      ext x; simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      rcases hall x with h | h | h | h | h
      · rw [h, hdeg a, if_pos (Or.inl rfl)]; exact ⟨fun h => absurd h (by decide), by simp [hza.symm, hs0a.symm, hs1a.symm]⟩
      · rw [h, hdeg b, if_pos (Or.inr rfl)]; exact ⟨fun h => absurd h (by decide), by simp [hzb.symm, hs0b.symm, hs1b.symm]⟩
      · rw [h, hdeg z₀, if_neg (by tauto)]; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨2, rfl⟩⟩
      · rw [h, hdeg s₀, if_neg (by tauto)]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ⟨2, rfl⟩⟩
      · rw [h, hdeg s₁, if_neg (by tauto)]; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => ⟨2, rfl⟩⟩
    rw [hS, hE, Finset.card_pair hs01,
      Finset.card_insert_of_notMem (by simp [hzs0, hzs1]), Finset.card_pair hs01]
  refine ⟨P₁, L, hcl, List.mem_cons_self, rfl, rfl, ?_, hE1, hec_s0, hec_s1, hbud⟩
  intro z hz; simp [P₁, w1] at hz; exact hz

/-- Picker 1 for `C ∈ {K₃, K₅, K₅ - e}`: given an even vertex `t` (and optional second even vertex `w ≠ t`),
produce a clean decomp `L` of `C` with `endCount L t = 2` (and `endCount L w = 2` if `w` is given)! -/
lemma exc_c4_pick_even_hit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hexc : C5HalfCleanCore.IsExcGraph G)
    {t : V} (ht_ev : Even (G.degree t))
    (w_opt : Option V) (hw_spec : ∀ w, w_opt = some w → w ≠ t ∧ Even (G.degree w)) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L t = 2 ∧
      (∀ w, w_opt = some w → endCount L w = 2) ∧
      2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
  classical
  -- Helper: given a clean decomp `L` with `x ∉ evenSupport G L`, compute `2 * |S| ≤ |V_E| + 1` AND `endCount = 2` at non-avoided vertices!
  rcases hexc with hK3 | hK5 | hK5e
  · -- `K₃`: 3 even vertices; pick `z ∉ {t}` (and `≠ w` if `w_opt = some w`) to avoid!
    have hcard3 : Fintype.card V = 3 := hK3.1
    have hex_z : ∃ z : V, z ≠ t ∧ ∀ w, w_opt = some w → z ≠ w := by
      cases hw : w_opt with
      | none =>
        have hc : (Finset.univ.erase t).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard3]
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase t).card)
        exact ⟨z, (Finset.mem_erase.mp hz).1, fun _ h => by simp at h⟩
      | some w =>
        have hwt : w ≠ t := (hw_spec w hw).1
        have hc : ((Finset.univ.erase t).erase w).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwt, Finset.mem_univ w⟩),
            Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard3]
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t).erase w).card)
        have hm := Finset.mem_erase.mp hz
        exact ⟨z, (Finset.mem_erase.mp hm.2).1, fun w' hw' => by rcases Option.some.inj hw' with rfl; exact hm.1⟩
    obtain ⟨z, hzt, hzw⟩ := hex_z
    -- Build explicit K₃ decomp hitting the 2 vertices ≠ z (`a, b`):
    have hc2 : (Finset.univ.erase z).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard3]
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hc2
    have haz : a ≠ z := (Finset.mem_erase.mp (hS ▸ Finset.mem_insert_self a {b})).1
    have hbz : b ≠ z := (Finset.mem_erase.mp (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hall : ∀ x : V, x = z ∨ x = a ∨ x = b := by
      intro x; by_cases hxz : x = z; exact Or.inl hxz
      have hm : x ∈ ({a, b} : Finset V) := hS ▸ Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact Or.inr hm
    let w1 : G.Walk a b := Walk.cons (hK3.2 a z haz) (Walk.cons (hK3.2 z b hbz.symm) Walk.nil)
    let w2 : G.Walk a b := Walk.cons (hK3.2 a b hab) Walk.nil
    have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, haz, hab, hbz.symm]
    have hp2 : w2.IsPath := by rw [Walk.isPath_def]; simp [w2, hab]
    let P1 : PathPiece G := ⟨a, b, w1, hp1, hab⟩
    let P2 : PathPiece G := ⟨a, b, w2, hp2, hab⟩
    let L := [P1, P2]
    have hE1 : P1.walk.toSubgraph.edgeSet = {s(a, z), s(z, b)} := by ext e; simp [P1, w1]; tauto
    have hE2 : P2.walk.toSubgraph.edgeSet = {s(a, b)} := by ext e; simp [P2, w2]
    have hdisj : PairwiseEdgeDisj L := by
      refine List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
      rcases List.mem_singleton.mp hQ with rfl
      rw [hE1, hE2, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1.symm haz | exact absurd h2.symm hbz | exact absurd h1 haz | exact absurd h2 hbz | simp_all
    have hunion : edgeUnion L = G.edgeSet := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨Q, _, he⟩; exact Q.walk.toSubgraph.edgeSet_subset he
      · intro hxy
        rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
        all_goals try exact absurd rfl hxy.ne
        · exact ⟨P1, Or.inl rfl, by rw [hE1]; exact Or.inl Sym2.eq_swap⟩
        · exact ⟨P1, Or.inl rfl, by rw [hE1]; exact Or.inr rfl⟩
        · exact ⟨P1, Or.inl rfl, by rw [hE1]; exact Or.inl rfl⟩
        · exact ⟨P2, Or.inr rfl, by rw [hE2]; rfl⟩
        · exact ⟨P1, Or.inl rfl, by rw [hE1]; exact Or.inr Sym2.eq_swap⟩
        · exact ⟨P2, Or.inr rfl, by rw [hE2]; exact Sym2.eq_swap⟩
    have hdeg2 : ∀ x : V, G.degree x = 2 := isK3_degree hK3
    have hec_a : endCount L a = 2 := by simp [L, P1, P2, endCount, hab]
    have hec_b : endCount L b = 2 := by simp [L, P1, P2, endCount, hab.symm]
    have hec_z : endCount L z = 0 := by simp [L, P1, P2, endCount, haz.symm, hbz.symm]
    have hcl : IsCleanDecomp G L := by
      refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
      · intro x hx; rw [hdeg2 x] at hx; exact absurd ⟨1, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
      · intro x _; rcases hall x with rfl | rfl | rfl
        · exact Or.inl hec_z
        · exact Or.inr hec_a
        · exact Or.inr hec_b
    have hbud : 2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
      have hS_sub : evenSupport G L ⊆ (C3HalfCleanMasterSkeleton.evenVerts G).erase z := by
        intro x hx; rw [mem_evenSupport] at hx
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h, hec_z] at hx; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
      have hle := Finset.card_le_card hS_sub
      have hE_eq : C3HalfCleanMasterSkeleton.evenVerts G = Finset.univ := by
        ext x; simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, hdeg2 x]; exact ⟨1, rfl⟩
      rw [hE_eq, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard3] at hle
      rw [hE_eq, Finset.card_univ, hcard3]
      omega
    refine ⟨L, hcl, ?_, ?_, hbud⟩
    · rcases hall t with h | rfl | rfl; exact absurd h.symm hzt; exact hec_a; exact hec_b
    · intro w hw; rcases hall w with h | rfl | rfl; exact absurd h.symm (hzw w hw); exact hec_a; exact hec_b
  · -- `K₅`: 5 even vertices; pick `z0 ≠ z1` avoiding `t` (and `w` if given)!
    have hcard5 : Fintype.card V = 5 := hK5.1
    have hdeg4 : ∀ x : V, G.degree x = 4 := isK5_degree hK5
    have hex_z : ∃ z0 z1 : V, z0 ≠ z1 ∧ z0 ≠ t ∧ z1 ≠ t ∧
        (∀ w, w_opt = some w → z0 ≠ w ∧ z1 ≠ w) := by
      cases hw : w_opt with
      | none =>
        have hc : (Finset.univ.erase t).card = 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard5]
        obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase t).card)
        have hc' : ((Finset.univ.erase t).erase z0).card = 3 := by
          rw [Finset.card_erase_of_mem hz0, hc]
        obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t).erase z0).card)
        exact ⟨z0, z1, (Finset.mem_erase.mp hz1).1.symm, (Finset.mem_erase.mp hz0).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz1).2).1, fun _ h => by simp at h⟩
      | some w =>
        have hwt : w ≠ t := (hw_spec w hw).1
        have hc : ((Finset.univ.erase t).erase w).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwt, Finset.mem_univ w⟩),
            Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard5]
        obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t).erase w).card)
        have hc' : (((Finset.univ.erase t).erase w).erase z0).card = 2 := by
          rw [Finset.card_erase_of_mem hz0, hc]
        obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase t).erase w).erase z0).card)
        have h0 := Finset.mem_erase.mp hz0
        have h1 := Finset.mem_erase.mp hz1
        have h1' := Finset.mem_erase.mp h1.2
        exact ⟨z0, z1, h1.1.symm, (Finset.mem_erase.mp h0.2).1, (Finset.mem_erase.mp h1'.2).1,
          fun w' hw' => by rcases Option.some.inj hw' with rfl; exact ⟨h0.1, h1'.1⟩⟩
    obtain ⟨z0, z1, hz01, hz0t, hz1t, hzw⟩ := hex_z
    -- Use explicit K₅ clean decomp from `k5_clean_avoiding_two`? Wait: we need `endCount L t = 2` (NOT just `z0, z1 ∉ S`, since in K₅ any clean decomp has `|S| ≥ 3`!).
    -- Wait: in `K₅`, EVERY clean decomp has `|S| ≥ 3` because 10 edges require ≥ 3 simple paths (each path has ≤ 4 edges, so 2 paths have ≤ 8 < 10 edges!),
    -- so `∑ endCount = 2 * |L| ≥ 6`, hence `|S| ≥ 3`! And since `z0, z1 ∉ S` leaves ONLY 3 vertices (`{s0, s1, s2}`), ALL THREE of them MUST have `endCount = 2`!!
    obtain ⟨L, hcl, hz0_not, hz1_not⟩ := k5_clean_avoiding_two hK5 hz01
    have hL_ge3 : 3 ≤ L.length := by
      -- Sum of path edge counts ≤ 4 * L.length, and total edges of K₅ is 10!
      have hedge_sum : ∀ M : List (PathPiece G), (M.map (fun P => P.walk.edges.length)).sum ≤ 4 * M.length := by
        intro M; induction M with
        | nil => simp
        | cons P rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hP_le : P.walk.edges.length ≤ 4 := by
            have hnd : P.walk.support.Nodup := P.isPath.support_nodup
            have hle : P.walk.support.length ≤ Fintype.card V := by
              rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
            have hlen : P.walk.support.length = P.walk.length + 1 := Walk.length_support P.walk
            have hed : P.walk.edges.length = P.walk.length := Walk.length_edges P.walk
            omega
          omega
      have htot : 10 ≤ (L.map (fun P => P.walk.edges.length)).sum := by
        have h10 : G.edgeFinset.card = 10 := by
          have htop : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
            ext e; induction e using Sym2.ind with | _ x y =>
            simp only [SimpleGraph.mem_edgeFinset]
            exact ⟨fun h => h.ne, fun h => hK5.2 x y h⟩
          rw [htop]
          have hhs := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
          have hd : ∀ v : V, (⊤ : SimpleGraph V).degree v = 4 := by
            intro v; rw [← (⊤ : SimpleGraph V).card_neighborFinset_eq_degree]
            have : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by ext w; simp [ne_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard5]
          simp only [hd, Finset.sum_const, Finset.card_univ, hcard5, smul_eq_mul] at hhs; omega
        have hsub : G.edgeFinset ⊆ (L.map (fun P => P.walk.edges)).flatten.toFinset := by
          intro e he
          have he' : e ∈ edgeUnion L := by rw [hcl.1.2]; exact G.mem_edgeFinset.mp he
          rcases Set.mem_iUnion₂.mp he' with ⟨P, hP, hPe⟩
          rw [List.mem_toFinset, List.mem_flatten]
          exact ⟨P.walk.edges, List.mem_map.mpr ⟨P, hP, rfl⟩, (Walk.mem_edges_toSubgraph _).mp hPe⟩
        have hle := Finset.card_le_card hsub
        have hle2 : (L.map (fun P => P.walk.edges)).flatten.toFinset.card ≤
            (L.map (fun P => P.walk.edges)).flatten.length := List.toFinset_card_le _
        have hflat : (L.map (fun P => P.walk.edges)).flatten.length =
            (L.map (fun P => P.walk.edges.length)).sum := by
          rw [List.length_flatten, List.map_map]; rfl
        omega
      have := hedge_sum L; omega
    have hsum_ec : ∑ x : V, endCount L x = 2 * L.length := by
      have hgen : ∀ M : List (PathPiece G), ∑ x : V, endCount M x = 2 * M.length := by
        intro M; induction M with
        | nil => simp [endCount]
        | cons P rest ih =>
          simp only [endCount_cons_add, Finset.sum_add_distrib, ih, List.length_cons]
          have h1 : (∑ x : V, if P.fst = x then 1 else 0) = 1 := by simp
          have h2 : (∑ x : V, if P.snd = x then 1 else 0) = 1 := by simp
          omega
      exact hgen L
    have hS_sub : evenSupport G L ⊆ (Finset.univ.erase z0).erase z1 := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => hz1_not (h ▸ hx), Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ hx), Finset.mem_univ x⟩⟩
    have hsum_S : ∑ x : V, endCount L x = 2 * (evenSupport G L).card := by
      have h1 : ∀ x : V, endCount L x = if x ∈ evenSupport G L then 2 else 0 := by
        intro x
        rcases hcl.2.2 x (by rw [hdeg4 x]; exact ⟨2, rfl⟩) with h0 | h2
        · rw [if_neg (by rw [mem_evenSupport]; omega)]; exact h0
        · rw [if_pos (by rw [mem_evenSupport]; exact ⟨by rw [hdeg4 x]; exact ⟨2, rfl⟩, h2⟩)]; exact h2
      simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hS_eq : evenSupport G L = (Finset.univ.erase z0).erase z1 := by
      refine Finset.eq_of_subset_of_card_le hS_sub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, hcard5]
      omega
    have hE_eq : (C3HalfCleanMasterSkeleton.evenVerts G).card = 5 := by
      have : C3HalfCleanMasterSkeleton.evenVerts G = Finset.univ := by
        ext x; simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, hdeg4 x]; exact ⟨2, rfl⟩
      rw [this, Finset.card_univ, hcard5]
    refine ⟨L, hcl, ?_, ?_, ?_⟩
    · have ht_in : t ∈ evenSupport G L := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hz1t.symm, Finset.mem_erase.mpr ⟨hz0t.symm, Finset.mem_univ t⟩⟩
      exact (mem_evenSupport.mp ht_in).2
    · intro w hw
      have hw_in : w ∈ evenSupport G L := by
        rw [hS_eq]; exact Finset.mem_erase.mpr ⟨(hzw w hw).2.symm, Finset.mem_erase.mpr ⟨(hzw w hw).1.symm, Finset.mem_univ w⟩⟩
      exact (mem_evenSupport.mp hw_in).2
    · rw [hS_eq, hE_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, hcard5]
  · -- `K₅ - e`: 3 even vertices, 2 odd vertices `a, b`! Use `k5MinusE_clean_short_path`!
    obtain ⟨hcard5, a, b, hab, hadj⟩ := hK5e
    have hdeg := isK5MinusE_degree hcard5 hab hadj
    have hta : t ≠ a := fun h => by rw [h, hdeg a, if_pos (Or.inl rfl)] at ht_ev; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr ht_ev)
    have htb : t ≠ b := fun h => by rw [h, hdeg b, if_pos (Or.inr rfl)] at ht_ev; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr ht_ev)
    have hex_s1 : ∃ s1 : V, s1 ≠ t ∧ s1 ≠ a ∧ s1 ≠ b ∧ ∀ w, w_opt = some w → s1 = w := by
      cases hw : w_opt with
      | none =>
        have hc : (((Finset.univ.erase a).erase b).erase t).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨hta, Finset.mem_univ t⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard5]
        obtain ⟨s1, hs1⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase a).erase b).erase t).card)
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs1
        exact ⟨s1, hs1.1, hs1.2.2, hs1.2.1, fun _ h => by simp at h⟩
      | some w =>
        have hws := hw_spec w hw
        have hwa : w ≠ a := fun h => by rw [h, hdeg a, if_pos (Or.inl rfl)] at hws; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr hws.2)
        have hwb : w ≠ b := fun h => by rw [h, hdeg b, if_pos (Or.inr rfl)] at hws; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr hws.2)
        exact ⟨w, hws.1, hwa, hwb, fun w' hw' => Option.some.inj hw'⟩
    obtain ⟨s1, hs1t, hs1a, hs1b, hs1w⟩ := hex_s1
    obtain ⟨_, L, hcl, _, _, _, _, _, ht2, hs1_2, hbud⟩ :=
      k5MinusE_clean_short_path hcard5 hab hadj hs1t.symm hta htb hs1a hs1b
    exact ⟨L, hcl, ht2, fun w hw => hs1w w hw ▸ hs1_2, hbud⟩

/-- Picker 2 for `K₅ - e` when `t` is even, `w` is odd (`a` or `b`), and we need a piece `P ∈ L`
ending at `t`, avoiding `w`, and avoiding ONE optional forbidden edge `e_forb`! -/
lemma exc_c4_pick_k5e_avoid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK5e : C5HalfCleanCore.IsK5MinusE G)
    {t w : V} (ht_ev : Even (G.degree t)) (hw_odd : Odd (G.degree w))
    (e_forb : Option (Sym2 V)) :
    ∃ (P : PathPiece G) (L : List (PathPiece G)),
      IsCleanDecomp G L ∧
      P ∈ L ∧ (P.fst = t ∨ P.snd = t) ∧
      w ∉ P.walk.support ∧
      (∀ e, e_forb = some e → e ∉ P.walk.toSubgraph.edgeSet) ∧
      endCount L t = 2 ∧
      2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
  obtain ⟨hcard5, a, b, hab, hadj⟩ := hK5e
  have hdeg := isK5MinusE_degree hcard5 hab hadj
  have hta : t ≠ a := fun h => by rw [h, hdeg a, if_pos (Or.inl rfl)] at ht_ev; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr ht_ev)
  have htb : t ≠ b := fun h => by rw [h, hdeg b, if_pos (Or.inr rfl)] at ht_ev; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr ht_ev)
  have hw_ab : w = a ∨ w = b := by
    by_contra h; rw [hdeg w, if_neg h] at hw_odd
    exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hw_odd)
  -- The remaining 2 even vertices `x₁, x₂` are distinct and ≠ t, a, b!
  have hc2 : (((Finset.univ.erase a).erase b).erase t).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨hta, Finset.mem_univ t⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard5]
  obtain ⟨x₁, x₂, hx12, hS⟩ := Finset.card_eq_two.mp hc2
  have hx1m : x₁ ∈ (((Finset.univ.erase a).erase b).erase t) := hS ▸ Finset.mem_insert_self x₁ {x₂}
  have hx2m : x₂ ∈ (((Finset.univ.erase a).erase b).erase t) := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx1m hx2m
  -- At least one of `s(t, x₁)` and `s(t, x₂)` is `≠ e_forb`!
  have hne_edges : s(t, x₁) ≠ s(t, x₂) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hx12 h2
    · exact hx2m.1 h1.symm
  have hex_s1 : ∃ s1 : V, s1 ≠ t ∧ s1 ≠ a ∧ s1 ≠ b ∧ (∀ e, e_forb = some e → e ≠ s(t, s1)) := by
    cases he : e_forb with
    | none => exact ⟨x₁, hx1m.1, hx1m.2.2, hx1m.2.1, fun _ h => by simp at h⟩
    | some e0 =>
      by_cases h1 : e0 = s(t, x₁)
      · refine ⟨x₂, hx2m.1, hx2m.2.2, hx2m.2.1, fun e he' => ?_⟩
        rcases Option.some.inj he' with rfl; rw [h1]; exact hne_edges
      · refine ⟨x₁, hx1m.1, hx1m.2.2, hx1m.2.1, fun e he' => ?_⟩
        rcases Option.some.inj he' with rfl; exact h1
  obtain ⟨s1, hs1t, hs1a, hs1b, hs1_forb⟩ := hex_s1
  obtain ⟨P₁, L, hcl, hP1_mem, hP1f, _, hP1_supp, hP1_edge, ht2, _, hbud⟩ :=
    k5MinusE_clean_short_path hcard5 hab hadj hs1t.symm hta htb hs1a hs1b
  refine ⟨P₁, L, hcl, hP1_mem, Or.inl hP1f, ?_, ?_, ht2, hbud⟩
  · intro hwP
    rcases hP1_supp w hwP with rfl | rfl
    · rcases hw_ab with rfl | rfl; exact hta rfl; exact htb rfl
    · rcases hw_ab with rfl | rfl; exact hs1a rfl; exact hs1b rfl
  · intro e he heP
    rw [hP1_edge, Set.mem_singleton_iff] at heP
    exact hs1_forb e he heP

/- ### 4.5 Unified `C4` Budget Lemma (`c4_budget_general`) -/

/-- Unified budget lemma for ALL `C4` lifts (normal, slack, single-merge at `u`, single-merge at `v`,
and double-merge at `u` and `v`)! -/
lemma c4_budget_general {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hR2_u : ¬ (u ∉ B₀ ∧ Even (G.degree t₃)))
    (hR2_v : ¬ (v ∉ B₀ ∧ Even (G.degree w₃)))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    {L : List (PathPiece G)}
    (hu_le : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v,
      endCount L u = 0 ∨ (Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 ∧ endCount L u = 2))
    (hv_le : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v,
      endCount L v = 0 ∨ (Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 ∧ endCount L v = 2))
    (hz_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z) :
    let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
    let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} :=
      Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
    (∀ z ∈ B₀', Even (G'.degree z)) ∧
    ∀ (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v),
      2 * (B₀ ∩ evenSupport G L).card + B₀'.card +
        (if u ∈ B₀ ∧ Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 ∧ endCount L u = 0 then 2 else 0) +
        (if v ∈ B₀ ∧ Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 ∧ endCount L v = 0 then 2 else 0) +
        (if u ∈ B₀ ∧ Even (G.degree t₃) ∧ t₃ ∉ B₀ then 1 else 0) +
        (if v ∈ B₀ ∧ Even (G.degree w₃) ∧ w₃ ∉ B₀ then 1 else 0) ≤
      2 * (B₀' ∩ evenSupport G' L').card + B₀.card := by
  classical
  intro G' B₀'
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hdeg' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := by
    intro z hz
    have hzf := (Finset.mem_filter.mp hz).2
    have hdz := hdeg' z
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt] at hzf
      change ((G'.degree z + if z.1 = t₃ then 1 else 0) + if z.1 = w₃ then 1 else 0) = G.degree z.1 at hdz
      rw [if_pos hzt, if_neg hzw] at hdz
      obtain ⟨k, hk⟩ := hzt ▸ hzf.1
      exact ⟨k, by omega⟩
    · rw [if_neg hzt] at hzf
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw] at hzf
        change ((G'.degree z + if z.1 = t₃ then 1 else 0) + if z.1 = w₃ then 1 else 0) = G.degree z.1 at hdz
        rw [if_neg hzt, if_pos hzw] at hdz
        obtain ⟨k, hk⟩ := hzw ▸ hzf.1
        exact ⟨k, by omega⟩
      · rw [if_neg hzw] at hzf
        change ((G'.degree z + if z.1 = t₃ then 1 else 0) + if z.1 = w₃ then 1 else 0) = G.degree z.1 at hdz
        rw [if_neg hzt, if_neg hzw] at hdz
        have : G'.degree z = G.degree z.1 := by omega
        rw [this]; exact hB₀ z.1 hzf
  refine ⟨hB0'_ev, fun ht3 hw3 => ?_⟩
  -- Split `B₀` and `B₀'` into `rest` (`z ∉ {u, v, t₃, w₃}`), `{u, t₃}`-block, and `{v, w₃}`-block!
  let R : Finset V := B₀.filter (fun z => z ≠ u ∧ z ≠ v ∧ z ≠ t₃ ∧ z ≠ w₃)
  let R' : Finset {z : V // z ≠ u ∧ z ≠ v} := B₀'.filter (fun z => z.1 ≠ t₃ ∧ z.1 ≠ w₃)
  have hR_img : R'.image Subtype.val = R := by
    ext z; simp only [R, R', B₀', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨haB, hat, haw⟩, rfl⟩
      rw [if_neg hat, if_neg haw] at haB
      exact ⟨haB, a.2.1, a.2.2, hat, haw⟩
    · rintro ⟨hzB, hzu, hzv, hzt, hzw⟩
      refine ⟨⟨z, hzu, hzv⟩, ⟨?_, hzt, hzw⟩, rfl⟩
      rw [if_neg hzt, if_neg hzw]; exact hzB
  have hR_card : R'.card = R.card := by
    rw [← hR_img, Finset.card_image_of_injective _ Subtype.val_injective]
  have hRS_img : (R' ∩ evenSupport G' L').image Subtype.val = R ∩ evenSupport G L := by
    ext z; simp only [R, R', B₀', Finset.mem_image, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_evenSupport]
    constructor
    · rintro ⟨a, ⟨⟨haB, hat, haw⟩, _, ha2⟩, rfl⟩
      rw [if_neg hat, if_neg haw] at haB
      have hec := hz_ec a; rw [if_neg hat, if_neg haw] at hec
      exact ⟨⟨haB, a.2.1, a.2.2, hat, haw⟩, hB₀ a.1 haB, hec.trans ha2⟩
    · rintro ⟨⟨hzB, hzu, hzv, hzt, hzw⟩, hzE, hz2⟩
      refine ⟨⟨z, hzu, hzv⟩, ⟨⟨?_, hzt, hzw⟩, ?_, ?_⟩, rfl⟩
      · rw [if_neg hzt, if_neg hzw]; exact hzB
      · have hdz := hdeg' ⟨z, hzu, hzv⟩
        change ((G'.degree ⟨z, hzu, hzv⟩ + if z = t₃ then 1 else 0) + if z = w₃ then 1 else 0) = G.degree z at hdz
        rw [if_neg hzt, if_neg hzw] at hdz
        rw [show G'.degree ⟨z, hzu, hzv⟩ = G.degree z by omega]; exact hzE
      · have hec := hz_ec ⟨z, hzu, hzv⟩; dsimp only at hec; rw [if_neg hzt, if_neg hzw] at hec; omega
  have hRS_card : (R' ∩ evenSupport G' L').card = (R ∩ evenSupport G L).card := by
    rw [← hRS_img, Finset.card_image_of_injective _ Subtype.val_injective]
  -- Count `B₀ \ R ⊆ {u, v, t₃, w₃}` and `B₀' \ R' ⊆ {⟨t₃⟩, ⟨w₃⟩}`!
  have h4_card : ∀ (A : Finset V), (∀ z ∈ A, z = u ∨ z = v ∨ z = t₃ ∨ z = w₃) →
      A.card = (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) +
        (if t₃ ∈ A then 1 else 0) + (if w₃ ∈ A then 1 else 0) := by
    intro A hA
    have hsub : A ⊆ {u, v, t₃, w₃} := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hA z hz
    have h1 : A = ({u, v, t₃, w₃} : Finset V).filter (fun z => z ∈ A) := by
      ext z; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    conv_lhs => rw [h1]
    rw [Finset.card_filter]
    have hu_n : u ∉ ({v, t₃, w₃} : Finset V) := by simp [huv.ne, ht3.1.symm, hw3.1.symm]
    have hv_n : v ∉ ({t₃, w₃} : Finset V) := by simp [ht3.2.symm, hw3.2.symm]
    rw [Finset.sum_insert hu_n, Finset.sum_insert hv_n, Finset.sum_pair htw]
    omega
  have h2_card : ∀ (A : Finset {z : V // z ≠ u ∧ z ≠ v}), (∀ z ∈ A, z = ⟨t₃, ht3⟩ ∨ z = ⟨w₃, hw3⟩) →
      A.card = (if ⟨t₃, ht3⟩ ∈ A then 1 else 0) + (if ⟨w₃, hw3⟩ ∈ A then 1 else 0) := by
    intro A hA
    have hsub : A ⊆ {⟨t₃, ht3⟩, ⟨w₃, hw3⟩} := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hA z hz
    have h1 : A = ({⟨t₃, ht3⟩, ⟨w₃, hw3⟩} : Finset {z : V // z ≠ u ∧ z ≠ v}).filter (fun z => z ∈ A) := by
      ext z; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    conv_lhs => rw [h1]
    rw [Finset.card_filter, Finset.sum_pair (fun h => htw (congrArg Subtype.val h))]
  have hB0_split : B₀.card = R.card + (if u ∈ B₀ then 1 else 0) + (if v ∈ B₀ then 1 else 0) +
      (if t₃ ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
    have hRsub : R ⊆ B₀ := Finset.filter_subset _ _
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 := h4_card (B₀ \ R) (fun z hz => by
      have h := Finset.mem_sdiff.mp hz; simp only [R, Finset.mem_filter, not_and, not_not] at h
      by_cases h1 : z = u; exact Or.inl h1
      by_cases h2 : z = v; exact Or.inr (Or.inl h2)
      by_cases h3 : z = t₃; exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr (h.2 h.1 h1 h2 h3))))
    have hm : ∀ x ∈ ({u, v, t₃, w₃} : Finset V), x ∈ B₀ \ R ↔ x ∈ B₀ := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, R, Finset.mem_filter]
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    simp only [hm u (by simp), hm v (by simp), hm t₃ (by simp), hm w₃ (by simp)] at h2; omega
  have hS_split : (B₀ ∩ evenSupport G L).card = (R ∩ evenSupport G L).card +
      (if u ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if v ∈ B₀ ∩ evenSupport G L then 1 else 0) +
      (if t₃ ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if w₃ ∈ B₀ ∩ evenSupport G L then 1 else 0) := by
    have hRsub : R ∩ evenSupport G L ⊆ B₀ ∩ evenSupport G L :=
      Finset.inter_subset_inter_right (Finset.filter_subset _ _)
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 := h4_card ((B₀ ∩ evenSupport G L) \ (R ∩ evenSupport G L)) (fun z hz => by
      have h := Finset.mem_sdiff.mp hz
      have hzB := (Finset.mem_inter.mp h.1).1
      have hzS := (Finset.mem_inter.mp h.1).2
      simp only [R, Finset.mem_inter, Finset.mem_filter, not_and] at h
      by_cases h1 : z = u; exact Or.inl h1
      by_cases h2 : z = v; exact Or.inr (Or.inl h2)
      by_cases h3 : z = t₃; exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr (by by_contra h4; exact h.2 ⟨hzB, h1, h2, h3, h4⟩ hzS))))
    have hm : ∀ x ∈ ({u, v, t₃, w₃} : Finset V),
        x ∈ (B₀ ∩ evenSupport G L) \ (R ∩ evenSupport G L) ↔ x ∈ B₀ ∩ evenSupport G L := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, Finset.mem_inter, R, Finset.mem_filter]
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    simp only [hm u (by simp), hm v (by simp), hm t₃ (by simp), hm w₃ (by simp)] at h2; omega
  have hB0'_split : B₀'.card = R'.card + (if ⟨t₃, ht3⟩ ∈ B₀' then 1 else 0) + (if ⟨w₃, hw3⟩ ∈ B₀' then 1 else 0) := by
    have hRsub : R' ⊆ B₀' := Finset.filter_subset _ _
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 := h2_card (B₀' \ R') (fun z hz => by
      have h := Finset.mem_sdiff.mp hz; simp only [R', Finset.mem_filter, not_and, not_not] at h
      by_cases h1 : z.1 = t₃; exact Or.inl (Subtype.ext h1)
      exact Or.inr (Subtype.ext (h.2 h.1 h1)))
    have hm : ∀ x ∈ ({⟨t₃, ht3⟩, ⟨w₃, hw3⟩} : Finset {z : V // z ≠ u ∧ z ≠ v}), x ∈ B₀' \ R' ↔ x ∈ B₀' := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, R', Finset.mem_filter]
      rcases hx with rfl | rfl <;> simp
    simp only [hm ⟨t₃, ht3⟩ (by simp), hm ⟨w₃, hw3⟩ (by simp)] at h2; omega
  have hS'_split : (B₀' ∩ evenSupport G' L').card = (R' ∩ evenSupport G' L').card +
      (if ⟨t₃, ht3⟩ ∈ B₀' ∩ evenSupport G' L' then 1 else 0) +
      (if ⟨w₃, hw3⟩ ∈ B₀' ∩ evenSupport G' L' then 1 else 0) := by
    have hRsub : R' ∩ evenSupport G' L' ⊆ B₀' ∩ evenSupport G' L' :=
      Finset.inter_subset_inter_right (Finset.filter_subset _ _)
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 := h2_card ((B₀' ∩ evenSupport G' L') \ (R' ∩ evenSupport G' L')) (fun z hz => by
      have h := Finset.mem_sdiff.mp hz
      have hzB := (Finset.mem_inter.mp h.1).1
      have hzS := (Finset.mem_inter.mp h.1).2
      simp only [R', Finset.mem_inter, Finset.mem_filter, not_and] at h
      by_cases h1 : z.1 = t₃; exact Or.inl (Subtype.ext h1)
      exact Or.inr (Subtype.ext (by by_contra h2; exact h.2 ⟨hzB, h1, h2⟩ hzS)))
    have hm : ∀ x ∈ ({⟨t₃, ht3⟩, ⟨w₃, hw3⟩} : Finset {z : V // z ≠ u ∧ z ≠ v}),
        x ∈ (B₀' ∩ evenSupport G' L') \ (R' ∩ evenSupport G' L') ↔ x ∈ B₀' ∩ evenSupport G' L' := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, Finset.mem_inter, R', Finset.mem_filter]
      rcases hx with rfl | rfl <;> simp
    simp only [hm ⟨t₃, ht3⟩ (by simp), hm ⟨w₃, hw3⟩ (by simp)] at h2; omega
  -- Now prove the `u`-side inequality and `v`-side inequality INDEPENDENTLY!
  have hu_side :
      2 * ((if u ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if t₃ ∈ B₀ ∩ evenSupport G L then 1 else 0)) +
        (if ⟨t₃, ht3⟩ ∈ B₀' then 1 else 0) +
        (if u ∈ B₀ ∧ Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 ∧ endCount L u = 0 then 2 else 0) +
        (if u ∈ B₀ ∧ Even (G.degree t₃) ∧ t₃ ∉ B₀ then 1 else 0) ≤
      2 * (if ⟨t₃, ht3⟩ ∈ B₀' ∩ evenSupport G' L' then 1 else 0) +
        (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) := by
    have ht3_in_B0' : ⟨t₃, ht3⟩ ∈ B₀' ↔ Odd (G.degree t₃) ∧ u ∈ B₀ := by simp [B₀']
    by_cases ht_odd : Odd (G.degree t₃)
    · have ht_not_ev : ¬ Even (G.degree t₃) := Nat.not_even_iff_odd.mpr ht_odd
      have ht_not_B0 : t₃ ∉ B₀ := fun h => ht_not_ev (hB₀ t₃ h)
      have ht_not_S : t₃ ∉ B₀ ∩ evenSupport G L := fun h => ht_not_B0 (Finset.mem_inter.mp h).1
      have hd' : Even (G'.degree ⟨t₃, ht3⟩) := by
        have h := hdeg' ⟨t₃, ht3⟩
        change ((G'.degree ⟨t₃, ht3⟩ + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at h
        rw [if_pos rfl, if_neg htw] at h
        obtain ⟨k, hk⟩ := ht_odd; exact ⟨k, by omega⟩
      by_cases huB : u ∈ B₀
      · have htB' : ⟨t₃, ht3⟩ ∈ B₀' := ht3_in_B0'.mpr ⟨ht_odd, huB⟩
        rcases hu_le ht3 with hu0 | ⟨_, hec2, hu2⟩
        · have hu_notS : u ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
          by_cases hec2 : endCount L' ⟨t₃, ht3⟩ = 2
          · have htS' : ⟨t₃, ht3⟩ ∈ B₀' ∩ evenSupport G' L' :=
              Finset.mem_inter.mpr ⟨htB', mem_evenSupport.mpr ⟨hd', hec2⟩⟩
            simp [hu_notS, ht_not_S, htB', htS', huB, ht_odd, hec2, hu0, ht_not_ev, ht_not_B0]
          · simp [hu_notS, ht_not_S, htB', huB, ht_odd, hec2, hu0, ht_not_ev, ht_not_B0]
        · have htS' : ⟨t₃, ht3⟩ ∈ B₀' ∩ evenSupport G' L' :=
            Finset.mem_inter.mpr ⟨htB', mem_evenSupport.mpr ⟨hd', hec2⟩⟩
          simp [ht_not_S, htB', htS', huB, ht_odd, hec2, hu2, ht_not_ev, ht_not_B0]
          split_ifs <;> omega
      · have hu_notS : u ∉ B₀ ∩ evenSupport G L := fun h => huB (Finset.mem_inter.mp h).1
        have ht_notB' : ⟨t₃, ht3⟩ ∉ B₀' := fun h => huB (ht3_in_B0'.mp h).2
        simp [hu_notS, ht_not_S, ht_notB', huB, ht_not_B0]
    · have ht_ev : Even (G.degree t₃) := Nat.not_odd_iff_even.mp ht_odd
      have huB : u ∈ B₀ := by by_contra h; exact hR2_u ⟨h, ht_ev⟩
      have hu0 : endCount L u = 0 := by
        rcases hu_le ht3 with h0 | ⟨ho, _, _⟩; exact h0; exact absurd ho ht_odd
      have hu_notS : u ∉ B₀ ∩ evenSupport G L := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
      have ht_notB' : ⟨t₃, ht3⟩ ∉ B₀' := fun h => ht_odd (ht3_in_B0'.mp h).1
      by_cases htB : t₃ ∈ B₀
      · simp [hu_notS, ht_notB', huB, htB, ht_odd, ht_ev]; split_ifs <;> omega
      · have ht_notS : t₃ ∉ B₀ ∩ evenSupport G L := fun h => htB (Finset.mem_inter.mp h).1
        simp [hu_notS, ht_notS, ht_notB', huB, htB, ht_odd, ht_ev]
  have hv_side :
      2 * ((if v ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if w₃ ∈ B₀ ∩ evenSupport G L then 1 else 0)) +
        (if ⟨w₃, hw3⟩ ∈ B₀' then 1 else 0) +
        (if v ∈ B₀ ∧ Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 ∧ endCount L v = 0 then 2 else 0) +
        (if v ∈ B₀ ∧ Even (G.degree w₃) ∧ w₃ ∉ B₀ then 1 else 0) ≤
      2 * (if ⟨w₃, hw3⟩ ∈ B₀' ∩ evenSupport G' L' then 1 else 0) +
        (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
    have hw3_in_B0' : ⟨w₃, hw3⟩ ∈ B₀' ↔ Odd (G.degree w₃) ∧ v ∈ B₀ := by simp [B₀', htw.symm]
    by_cases hw_odd : Odd (G.degree w₃)
    · have hw_not_ev : ¬ Even (G.degree w₃) := Nat.not_even_iff_odd.mpr hw_odd
      have hw_not_B0 : w₃ ∉ B₀ := fun h => hw_not_ev (hB₀ w₃ h)
      have hw_not_S : w₃ ∉ B₀ ∩ evenSupport G L := fun h => hw_not_B0 (Finset.mem_inter.mp h).1
      have hd' : Even (G'.degree ⟨w₃, hw3⟩) := by
        have h := hdeg' ⟨w₃, hw3⟩
        change ((G'.degree ⟨w₃, hw3⟩ + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at h
        rw [if_neg htw.symm, if_pos rfl] at h
        obtain ⟨k, hk⟩ := hw_odd; exact ⟨k, by omega⟩
      by_cases hvB : v ∈ B₀
      · have hwB' : ⟨w₃, hw3⟩ ∈ B₀' := hw3_in_B0'.mpr ⟨hw_odd, hvB⟩
        rcases hv_le hw3 with hv0 | ⟨_, hec2, hv2⟩
        · have hv_notS : v ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
          by_cases hec2 : endCount L' ⟨w₃, hw3⟩ = 2
          · have hwS' : ⟨w₃, hw3⟩ ∈ B₀' ∩ evenSupport G' L' :=
              Finset.mem_inter.mpr ⟨hwB', mem_evenSupport.mpr ⟨hd', hec2⟩⟩
            simp [hv_notS, hw_not_S, hwB', hwS', hvB, hw_odd, hec2, hv0, hw_not_ev, hw_not_B0]
          · simp [hv_notS, hw_not_S, hwB', hvB, hw_odd, hec2, hv0, hw_not_ev, hw_not_B0]
        · have hwS' : ⟨w₃, hw3⟩ ∈ B₀' ∩ evenSupport G' L' :=
            Finset.mem_inter.mpr ⟨hwB', mem_evenSupport.mpr ⟨hd', hec2⟩⟩
          simp [hw_not_S, hwB', hwS', hvB, hw_odd, hec2, hv2, hw_not_ev, hw_not_B0]
          split_ifs <;> omega
      · have hv_notS : v ∉ B₀ ∩ evenSupport G L := fun h => hvB (Finset.mem_inter.mp h).1
        have hw_notB' : ⟨w₃, hw3⟩ ∉ B₀' := fun h => hvB (hw3_in_B0'.mp h).2
        simp [hv_notS, hw_not_S, hw_notB', hvB, hw_not_B0]
    · have hw_ev : Even (G.degree w₃) := Nat.not_odd_iff_even.mp hw_odd
      have hvB : v ∈ B₀ := by by_contra h; exact hR2_v ⟨h, hw_ev⟩
      have hv0 : endCount L v = 0 := by
        rcases hv_le hw3 with h0 | ⟨ho, _, _⟩; exact h0; exact absurd ho hw_odd
      have hv_notS : v ∉ B₀ ∩ evenSupport G L := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
      have hw_notB' : ⟨w₃, hw3⟩ ∉ B₀' := fun h => hw_odd (hw3_in_B0'.mp h).1
      by_cases hwB : w₃ ∈ B₀
      · simp [hv_notS, hw_notB', hvB, hwB, hw_odd, hw_ev]; split_ifs <;> omega
      · have hw_notS : w₃ ∉ B₀ ∩ evenSupport G L := fun h => hwB (Finset.mem_inter.mp h).1
        simp [hv_notS, hw_notS, hw_notB', hvB, hwB, hw_odd, hw_ev]
  omega

/- ### Section 4.4: Subdivide-and-Merge Lifts for `C4` (`exc_full` Cases 3 & 4) -/

private lemma perm_pairwiseEdgeDisj_c {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) (hd : PairwiseEdgeDisj L₁) :
    PairwiseEdgeDisj L₂ :=
  h.pairwise_iff (fun hdisj => hdisj.symm) |>.mp hd

private lemma perm_edgeUnion_c {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) :
    edgeUnion L₁ = edgeUnion L₂ := by
  ext e; simp only [edgeUnion, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨P, hP, he⟩ => ⟨P, h.subset hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P, h.symm.subset hP, he⟩⟩

lemma edgeUnion_cons {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (P :: L) = P.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e; simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨Q, rfl | hQ, he⟩; exact Or.inl he; exact Or.inr ⟨Q, hQ, he⟩
  · rintro (he | ⟨Q, hQ, he⟩); exact ⟨P, Or.inl rfl, he⟩; exact ⟨Q, Or.inr hQ, he⟩

private lemma perm_endCount_c {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) (v : V) :
    endCount L₁ v = endCount L₂ v := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [endCount_cons_add, ih]
  | swap x y l => simp only [endCount_cons_add]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma endCount_singleton_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (z : V) :
    endCount [P] z = (if P.fst = z then 1 else 0) + (if P.snd = z then 1 else 0) := by
  rw [endCount_cons_add, endCount_nil, add_zero]

/-- Extend a `PathPiece G` ending at `x` by a simple walk `q : G.Walk x y` whose support intersects
`P.walk.support` ONLY at `x`. Produces `Q : PathPiece G` with `Q.snd = y`,
`Q.support = P.support ∪ q.support`, `Q.edgeSet = P.edgeSet ∪ q.edgeSet`, and exact `endCount`. -/
lemma extendPieceByWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {x y : V}
    (hx : P.fst = x ∨ P.snd = x)
    (q : G.Walk x y) (hq : q.IsPath)
    (hdisj_supp : ∀ z, z ∈ P.walk.support → z ∈ q.support → z = x) :
    ∃ Q : PathPiece G,
      Q.snd = y ∧
      (∀ z, z ∈ Q.walk.support ↔ z ∈ P.walk.support ∨ z ∈ q.support) ∧
      Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet ∧
      (∀ z, endCount [Q] z + (if z = x then 1 else 0) = endCount [P] z + (if z = y then 1 else 0)) := by
  have helper : ∀ {a : V} (p : G.Walk a x),
      p.IsPath → a ≠ x →
      p.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet →
      (∀ z, z ∈ p.support ↔ z ∈ P.walk.support) →
      (∀ z, (if a = z then 1 else 0) + (if x = z then 1 else 0) = endCount [P] z) →
      ∃ Q : PathPiece G,
        Q.snd = y ∧
        (∀ z, z ∈ Q.walk.support ↔ z ∈ P.walk.support ∨ z ∈ q.support) ∧
        Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet ∧
        (∀ z, endCount [Q] z + (if z = x then 1 else 0) = endCount [P] z + (if z = y then 1 else 0)) := by
    intro a p hp_path hax hp_edges hp_supp hp_ec
    have hay : a ≠ y := fun h => hax (hdisj_supp a ((hp_supp a).mp p.start_mem_support) (h ▸ q.end_mem_support))
    let w : G.Walk a y := p.append q
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hp_path.support_nodup, hq.support_nodup.tail, fun z hzp z' hzq hzz => ?_⟩
      subst hzz
      have hzx : z = x := hdisj_supp z ((hp_supp z).mp hzp) (List.mem_of_mem_tail hzq)
      subst hzx
      have hcons : q.support = z :: q.support.tail := by cases q <;> rfl
      have hnd := hq.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hzq
    let Q : PathPiece G := ⟨a, y, w, hw_path, hay⟩
    refine ⟨Q, rfl, ?_, ?_, ?_⟩
    · intro z
      have hsupp : w.support = p.support ++ q.support.tail := Walk.support_append p q
      simp only [Q, hsupp, List.mem_append]
      constructor
      · rintro (h | h)
        · exact Or.inl ((hp_supp z).mp h)
        · exact Or.inr (List.mem_of_mem_tail h)
      · rintro (h | h)
        · exact Or.inl ((hp_supp z).mpr h)
        · have hcons : q.support = x :: q.support.tail := by cases q <;> rfl
          rw [hcons, List.mem_cons] at h
          rcases h with rfl | ht
          · exact Or.inl p.end_mem_support
          · exact Or.inr ht
    · ext e
      simp only [Q, w, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
      have hp_mem : e ∈ p.edges ↔ e ∈ P.walk.edges := by
        simpa only [Walk.mem_edges_toSubgraph] using Set.ext_iff.mp hp_edges e
      rw [hp_mem]
    · intro z
      have h1 := endCount_singleton_eq Q z
      have h2 := hp_ec z
      simp only [Q] at h1
      rw [h1, ← h2]
      have hzx_eq : (if z = x then (1 : ℕ) else 0) = if x = z then 1 else 0 := by
        by_cases h : z = x; simp [h]; simp [h, Ne.symm h]
      have hzy_eq : (if z = y then (1 : ℕ) else 0) = if y = z then 1 else 0 := by
        by_cases h : z = y; simp [h]; simp [h, Ne.symm h]
      omega
  by_cases h2 : P.snd = x
  · subst h2
    exact helper P.walk P.isPath P.ne_ends rfl (fun _ => Iff.rfl) (fun z => (endCount_singleton_eq P z).symm)
  · have h1 : P.fst = x := hx.resolve_right h2
    subst h1
    refine helper P.walk.reverse P.isPath.reverse P.ne_ends.symm
      (by ext e; simp)
      (fun z => by simp [Walk.support_reverse])
      (fun z => ?_)
    rw [endCount_singleton_eq]; omega

/-- Lift a single `PathPiece` along an injective map `f : V' → V` when every edge of the piece
maps to a genuine edge of `G`. -/
lemma liftPieceOfEdges {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f)
    (P : PathPiece G')
    (hlift : ∀ x y : V', s(x, y) ∈ P.walk.toSubgraph.edgeSet → G.Adj (f x) (f y)) :
    ∃ Q : PathPiece G,
      Q.fst = f P.fst ∧ Q.snd = f P.snd ∧
      (∀ z : V, z ∈ Q.walk.support ↔ ∃ w ∈ P.walk.support, f w = z) ∧
      Q.walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  have liftWalk : ∀ {a b : V'} (w : G'.Walk a b),
      (∀ x y : V', s(x, y) ∈ w.toSubgraph.edgeSet → G.Adj (f x) (f y)) →
      ∃ wG : G.Walk (f a) (f b),
        wG.support = w.support.map f ∧
        wG.edges = w.edges.map (Sym2.map f) := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
    | @cons a b c hab w' ih =>
      intro hl
      have hadj : G.Adj (f a) (f b) := hl a b (by simp)
      obtain ⟨wG', hsupp', hedges'⟩ := ih (fun x y hxy => hl x y (by
        rw [Walk.mem_edges_toSubgraph] at hxy ⊢; exact List.mem_cons_of_mem _ hxy))
      exact ⟨Walk.cons hadj wG', by simp [hsupp'], by simp [hedges', Sym2.map_mk]⟩
  obtain ⟨wG, hsupp, hedges⟩ := liftWalk P.walk hlift
  have hwG_path : wG.IsPath := by
    rw [Walk.isPath_def, hsupp]; exact P.isPath.support_nodup.map hf
  let Q : PathPiece G := ⟨f P.fst, f P.snd, wG, hwG_path, fun h => P.ne_ends (hf h)⟩
  refine ⟨Q, rfl, rfl, fun z => by simp [Q, hsupp], ?_⟩
  ext e; simp only [Q, Walk.mem_edges_toSubgraph, hedges, List.mem_map, Set.mem_image]

/-- Basic distinctness facts for the 8 vertices of a `C4` configuration. -/
lemma c4_distinct_facts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (_huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃}) :
    G.Adj u t₁ ∧ G.Adj u t₂ ∧ G.Adj u t₃ ∧
    G.Adj v w₁ ∧ G.Adj v w₂ ∧ G.Adj v w₃ ∧
    (t₁ ≠ u ∧ t₁ ≠ v) ∧ (t₂ ≠ u ∧ t₂ ≠ v) ∧ (t₃ ≠ u ∧ t₃ ≠ v) ∧
    (w₁ ≠ u ∧ w₁ ≠ v) ∧ (w₂ ≠ u ∧ w₂ ≠ v) ∧ (w₃ ≠ u ∧ w₃ ≠ v) ∧
    t₃ ≠ t₁ ∧ t₃ ≠ t₂ ∧ w₃ ≠ w₁ ∧ w₃ ≠ w₂ := by
  have hNu_adj : ∀ z ∈ ({v, t₁, t₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (G.mem_neighborFinset u z).mp (hNu ▸ hz)
  have hNv_adj : ∀ z ∈ ({u, w₁, w₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (G.mem_neighborFinset v z).mp (hNv ▸ hz)
  have hut₁ := hNu_adj t₁ (by simp)
  have hut₂ := hNu_adj t₂ (by simp)
  have hut₃ := hNu_adj t₃ (by simp)
  have hvw₁ := hNv_adj w₁ (by simp)
  have hvw₂ := hNv_adj w₂ (by simp)
  have hvw₃ := hNv_adj w₃ (by simp)
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hcard4_ne : ∀ {a b c d : V}, ({a, b, c, d} : Finset V).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d hc
    have hle3 : ∀ {x y z : V}, ({x, y, z} : Finset V).card ≤ 3 := fun {x y z} => Finset.card_le_three
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have : ({a, a, c, d} : Finset V) = {a, c, d} := by ext z; simp
      rw [this] at hc; have := @hle3 a c d; omega
    · rintro rfl; have : ({a, b, a, d} : Finset V) = {a, b, d} := by ext z; simp; tauto
      rw [this] at hc; have := @hle3 a b d; omega
    · rintro rfl; have : ({a, b, c, a} : Finset V) = {a, b, c} := by ext z; simp; tauto
      rw [this] at hc; have := @hle3 a b c; omega
    · rintro rfl; have : ({a, b, b, d} : Finset V) = {a, b, d} := by ext z; simp
      rw [this] at hc; have := @hle3 a b d; omega
    · rintro rfl; have : ({a, b, c, b} : Finset V) = {a, b, c} := by ext z; simp; tauto
      rw [this] at hc; have := @hle3 a b c; omega
    · rintro rfl; have : ({a, b, c, c} : Finset V) = {a, b, c} := by ext z; simp
      rw [this] at hc; have := @hle3 a b c; omega
  have hdu := hcard4_ne hNu_card
  have hdv := hcard4_ne hNv_card
  exact ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃,
    ⟨hut₁.ne.symm, hdu.1.symm⟩, ⟨hut₂.ne.symm, hdu.2.1.symm⟩, ⟨hut₃.ne.symm, hdu.2.2.1.symm⟩,
    ⟨hdv.1.symm, hvw₁.ne.symm⟩, ⟨hdv.2.1.symm, hvw₂.ne.symm⟩, ⟨hdv.2.2.1.symm, hvw₃.ne.symm⟩,
    hdu.2.2.2.2.1.symm, hdu.2.2.2.2.2.symm, hdv.2.2.2.2.1.symm, hdv.2.2.2.2.2.symm⟩

/-- Exact edge-set decomposition of `G` in terms of `bpC4Graph`. -/
lemma c4_edgeSet_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂) (e : Sym2 V) :
    e ∈ G.edgeSet ↔
      (e ∈ Sym2.map Subtype.val '' (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).edgeSet ∧
        e ≠ s(t₁, t₂) ∧ e ≠ s(w₁, w₂)) ∨
      e ∈ ({s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂), s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)) := by
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, _⟩ := c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeSet, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hab
    by_cases hau : a = u
    · rw [hau] at hab ⊢
      have hb : b ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u b).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h | h <;> rw [h]
      · right; right; right; right; right; right; left; rfl
      · right; left; exact Sym2.eq_swap
      · right; right; left; rfl
      · right; right; right; right; right; left; exact Sym2.eq_swap
    by_cases hbu : b = u
    · rw [hbu] at hab ⊢
      have ha : a ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u a).mpr hab.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h | h | h <;> rw [h]
      · right; right; right; right; right; right; left; exact Sym2.eq_swap
      · right; left; rfl
      · right; right; left; exact Sym2.eq_swap
      · right; right; right; right; right; left; rfl
    by_cases hav : a = v
    · rw [hav] at hab ⊢
      have hb : b ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v b).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h | h
      · exact absurd h hbu
      · rw [h]; right; right; right; left; exact Sym2.eq_swap
      · rw [h]; right; right; right; right; left; rfl
      · rw [h]; right; right; right; right; right; right; right; rfl
    by_cases hbv : b = v
    · rw [hbv] at hab ⊢
      have ha : a ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v a).mpr hab.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h | h | h
      · exact absurd h hau
      · rw [h]; right; right; right; left; rfl
      · rw [h]; right; right; right; right; left; exact Sym2.eq_swap
      · rw [h]; right; right; right; right; right; right; right; exact Sym2.eq_swap
    left
    refine ⟨⟨s(⟨a, hau, hav⟩, ⟨b, hbu, hbv⟩), Or.inl hab, by simp [Sym2.map_mk]⟩, ?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnt hab; exact hnt hab.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnw hab; exact hnw hab.symm
  · rintro (⟨⟨e', he', heq⟩, hne1, hne2⟩ | (h | h | h | h | h | h | h))
    · induction e' using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk] at heq
      rcases he' with hG | h1 | h2
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hG; exact hG.symm
      · exact absurd (heq.symm.trans h1) hne1
      · exact absurd (heq.symm.trans h2) hne2
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₁.symm; exact hut₁
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₂; exact hut₂.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₁.symm; exact hvw₁
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₂; exact hvw₂.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₃.symm; exact hut₃
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₃; exact hvw₃.symm

/-- Common cleanliness wrap-up for ALL `C4` subdivide-merge lifts (Cases A, B, double-merge). -/
lemma c4_finish_clean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (ht3_odd : Odd (G.degree t₃))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    {L : List (PathPiece G)}
    (hd : PairwiseEdgeDisj L) (hcov : edgeUnion L = G.edgeSet)
    (hu0 : endCount L u = 0)
    (hv_or : endCount L v = 0 ∨ endCount L v = 2)
    (hz_eq : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z) :
    IsCleanDecomp G L := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hdeg' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  refine ⟨⟨hd, hcov⟩, ?_, ?_⟩
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu, hdeg_u] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
    by_cases hxv : x = v
    · rw [hxv, hdeg_v] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
    have hec := hz_eq ⟨x, hxu, hxv⟩; dsimp only at hec
    by_cases hxt : x = t₃
    · rw [if_pos hxt, if_pos ht3_odd] at hec; exact hec
    · rw [if_neg hxt] at hec
      by_cases hxw : x = w₃
      · rw [if_pos hxw, if_pos (hxw ▸ hx)] at hec; exact hec
      · rw [if_neg hxw] at hec
        have hdx := hdeg' ⟨x, hxu, hxv⟩
        change ((G'.degree ⟨x, hxu, hxv⟩ + if x = t₃ then 1 else 0) + if x = w₃ then 1 else 0) = G.degree x at hdx
        rw [if_neg hxt, if_neg hxw] at hdx
        rw [hec]; exact hcl'.2.1 ⟨x, hxu, hxv⟩ (by rw [show G'.degree ⟨x, hxu, hxv⟩ = G.degree x by omega]; exact hx)
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu]; exact Or.inl hu0
    by_cases hxv : x = v
    · rw [hxv]; exact hv_or
    have hec := hz_eq ⟨x, hxu, hxv⟩; dsimp only at hec
    by_cases hxt : x = t₃
    · rw [hxt] at hx; exact absurd hx (Nat.not_even_iff_odd.mpr ht3_odd)
    · rw [if_neg hxt] at hec
      by_cases hxw : x = w₃
      · rw [if_pos hxw, if_neg (Nat.not_odd_iff_even.mpr (hxw ▸ hx))] at hec
        have hdx := hdeg' ⟨x, hxu, hxv⟩
        change ((G'.degree ⟨x, hxu, hxv⟩ + if x = t₃ then 1 else 0) + if x = w₃ then 1 else 0) = G.degree x at hdx
        rw [if_neg hxt, if_pos hxw] at hdx
        have hodd' : Odd (G'.degree ⟨x, hxu, hxv⟩) := by
          obtain ⟨k, hk⟩ := hx
          have h1 : 1 ≤ G.degree x := by rw [← hdx]; omega
          exact ⟨k - 1, by omega⟩
        have hec1 : endCount L' ⟨x, hxu, hxv⟩ = 1 := hcl'.2.1 ⟨x, hxu, hxv⟩ hodd'
        right; omega
      · rw [if_neg hxw] at hec
        have hdx := hdeg' ⟨x, hxu, hxv⟩
        change ((G'.degree ⟨x, hxu, hxv⟩ + if x = t₃ then 1 else 0) + if x = w₃ then 1 else 0) = G.degree x at hdx
        rw [if_neg hxt, if_neg hxw] at hdx
        rw [hec]; exact hcl'.2.2 ⟨x, hxu, hxv⟩ (by rw [show G'.degree ⟨x, hxu, hxv⟩ = G.degree x by omega]; exact hx)

/-- Intermediate graph on `{z : V // z ≠ v}` with ONLY virtual edge `s(w₁, w₂)`. -/
private def c4MidGraph {V : Type*} (G : SimpleGraph V) (v w₁ w₂ : V) (hw₁₂ : w₁ ≠ w₂) :
    SimpleGraph {z : V // z ≠ v} where
  Adj x y := G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(w₁, w₂)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (by rw [Sym2.eq_swap]; exact h2))⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x.1) (fun h2 => by
    rcases Sym2.eq_iff.mp h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hw₁₂ (h1.symm.trans h2)
    · exact hw₁₂ (h2.symm.trans h1))⟩

/-- Double-subdivide ANY edge-disjoint sublist `L_rest` of `bpC4Graph` that contains both virtual
edges `s(t₁, t₂)` and `s(w₁, w₂)`. -/
lemma double_subdivide_sublist {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (huv : G.Adj u v)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂)
    (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    {L_rest : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hdisj : PairwiseEdgeDisj L_rest)
    (he1_mem : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest)
    (he2_mem : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest) :
    ∃ L_sub : List (PathPiece G),
      PairwiseEdgeDisj L_sub ∧
      edgeUnion L_sub =
        (Sym2.map Subtype.val '' edgeUnion L_rest \ {s(t₁, t₂), s(w₁, w₂)}) ∪
          {s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)} ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount L_sub z.1 = endCount L_rest z) ∧
      endCount L_sub u = 0 ∧
      endCount L_sub v = 0 := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let G_mid := c4MidGraph G v w₁ w₂ hw₁₂
  have hu_ne_v : u ≠ v := huv.ne
  have ht1_ne_v : t₁ ≠ v := by
    rcases he1_mem with ⟨e, _, he⟩; induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ a.2.2
    · exact h2 ▸ b.2.2
  have ht2_ne_v : t₂ ≠ v := by
    rcases he1_mem with ⟨e, _, he⟩; induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ b.2.2
    · exact h1 ▸ a.2.2
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
  have hf₁ : Function.Injective f₁ := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ≠ v} → V) h)
  have he1_mid : s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩) ∈ Sym2.map f₁ '' edgeUnion L_rest := by
    rcases he1_mem with ⟨e, heL, heq⟩; refine ⟨e, heL, ?_⟩
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at heq ⊢
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
  obtain ⟨L_mid, _, hdisj_mid, hun_mid, hec_mid, hec_mid_u⟩ :=
    single_subdivide_pathList (G := G_mid) (G' := G') f₁ hf₁
      ⟨u, hu_ne_v⟩ ⟨t₁, ht1_ne_v⟩ ⟨t₂, ht2_ne_v⟩
      (fun w h => w.2.1 (congrArg Subtype.val h))
      (Or.inl hut₁) (Or.inl hut₂)
      (fun x y hxy hne => by
        rcases hxy with hG | he1 | he2
        · exact Or.inl hG
        · exact absurd (by
            rcases Sym2.eq_iff.mp he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)) hne
        · exact Or.inr he2)
      hdisj he1_mid
  have he2_mid : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_mid := by
    rcases he2_mem with ⟨e, heL, heq⟩
    refine ⟨Sym2.map f₁ e, ?_, by induction e using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq⟩
    rw [hun_mid]; left; refine ⟨⟨e, heL, rfl⟩, fun h => ?_⟩
    have hval := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
    have hcomp : Sym2.map Subtype.val (Sym2.map f₁ e) = Sym2.map Subtype.val e := by
      induction e using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]
    rw [hcomp, heq] at hval; exact he12 (by simpa [Sym2.map_mk] using hval.symm)
  obtain ⟨L_sub, _, hdisj_sub, hun_sub, hec_sub, hec_sub_v⟩ :=
    single_subdivide_pathList (G := G) (G' := G_mid) Subtype.val Subtype.val_injective
      v w₁ w₂ (fun w => w.2) hvw₁ hvw₂
      (fun x y hxy hne => hxy.elim id (fun h => absurd h hne))
      hdisj_mid he2_mid
  refine ⟨L_sub, hdisj_sub, ?_, ?_, ?_, ?_⟩
  · rw [hun_sub, hun_mid]
    have hu_not_e2 : ∀ z : V, s(u, z) ≠ s(w₁, w₂) := by
      intro z h; rcases he2_mem with ⟨e, _, he⟩
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk] at he
      have hu_in : u ∈ s(w₁, w₂) := by rw [← h]; simp
      rw [← he] at hu_in
      rcases Sym2.mem_iff.mp hu_in with h1 | h2
      · exact a.2.1 h1.symm
      · exact b.2.1 h2.symm
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (⟨⟨e', (⟨⟨e0, he0, rfl⟩, hne1⟩ | (rfl | rfl)), rfl⟩, hne2⟩ | (rfl | rfl))
      · left
        refine ⟨⟨e0, he0, by induction e0 using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]⟩, ?_⟩
        rintro (h1 | h2)
        · apply hne1; induction e0 using Sym2.ind with | _ a b =>
          simp only [f₁, Sym2.map_mk] at h1 ⊢
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
        · exact hne2 h2
      · right; left; simp [Sym2.map_mk]
      · right; right; left; simp [Sym2.map_mk]
      · right; right; right; left; rfl
      · right; right; right; right; rfl
    · rintro (⟨⟨e0, he0, rfl⟩, hne⟩ | (rfl | rfl | rfl | rfl))
      · push Not at hne; left
        refine ⟨⟨Sym2.map f₁ e0, Or.inl ⟨⟨e0, he0, rfl⟩, ?_⟩,
          by induction e0 using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]⟩, hne.2⟩
        intro h; apply hne.1
        have hval := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
        induction e0 using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using hval
      · left
        refine ⟨⟨s(⟨t₁, ht1_ne_v⟩, ⟨u, hu_ne_v⟩), Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩, ?_⟩
        rw [Sym2.eq_swap]; exact hu_not_e2 t₁
      · left
        refine ⟨⟨s(⟨u, hu_ne_v⟩, ⟨t₂, ht2_ne_v⟩), Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩,
          hu_not_e2 t₂⟩
      · right; left; rfl
      · right; right; rfl
  · intro z; exact (hec_sub (f₁ z)).trans (hec_mid z)
  · exact (hec_sub ⟨u, hu_ne_v⟩).trans (hec_mid_u ⟨u, hu_ne_v⟩ (fun z h => z.2.1 (congrArg Subtype.val h)))
  · exact hec_sub_v v (fun z => z.2)

/-- Helper: the 3 crossing/bridge edges `{s(t₃, u), s(u, v), s(v, w₃)}` are disjoint from
`(Sym2.map Subtype.val '' S) ∪ {s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)}`. -/
private lemma c4_bridge_edges_disj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (S : Set (Sym2 {z : V // z ≠ u ∧ z ≠ v}))
    {e : Sym2 V} (he1 : e ∈ ({s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)))
    (he2 : e ∈ Sym2.map Subtype.val '' S ∨ e ∈ ({s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)} : Set (Sym2 V))) :
    False := by
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1, ht2, ht3, hw1, hw2, hw3, ht31, ht32, hw31, hw32⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
  rcases he2 with ⟨e', _, rfl⟩ | (h | h | h | h)
  · induction e' using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at he1
    rcases he1 with h | h | h
    · have : u ∈ s(a.1, b.1) := by rw [h]; simp
      rcases Sym2.mem_iff.mp this with h1 | h2; exact a.2.1 h1.symm; exact b.2.1 h2.symm
    · have : u ∈ s(a.1, b.1) := by rw [h]; simp
      rcases Sym2.mem_iff.mp this with h1 | h2; exact a.2.1 h1.symm; exact b.2.1 h2.symm
    · have : v ∈ s(a.1, b.1) := by rw [h]; simp
      rcases Sym2.mem_iff.mp this with h1 | h2; exact a.2.2 h1.symm; exact b.2.2 h2.symm
  · rcases he1 with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact ht31 h1 | exact ht3.1 h1 | exact ht1.1 h1.symm | exact ht1.2 h2.symm |
        exact huv.ne.symm h2 | exact huv.ne.symm h1 | exact ht1.2 h1.symm
  · rcases he1 with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact ht3.1 h1 | exact ht32 h1 | exact ht2.2 h2.symm | exact ht2.1 h1.symm |
        exact huv.ne.symm h1 | exact huv.ne.symm h2 | exact ht2.2 h1.symm
  · rcases he1 with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact huv.ne h2 | exact huv.ne h1 | exact hw1.1 h1.symm | exact hw1.2 h2.symm |
        exact hw1.2 h1.symm | exact hw31 h2 | exact ht3.2 h1
  · rcases he1 with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact huv.ne h1 | exact huv.ne h2 | exact hw2.2 h2.symm | exact hw2.1 h1.symm |
        exact hw32 h2 | exact hw2.2 h1.symm | exact ht3.2 h1

/-- **Single-Merge `C4` Lift — Subcase (A):** `P_t` avoids `e₁, e₂, w₃`, and either `Even (G.degree w₃)`
or `endCount L' ⟨w₃⟩ = 0`. Extends `P_t` by `t₃ — u — v — w₃`, giving `endCount L u = 0` and
`endCount L v = 0`! -/
lemma c4_subdivide_lift_merge_u_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v)
    (ht3_odd : Odd (G.degree t₃))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    (ht3_ec : endCount L' ⟨t₃, ht3⟩ = 2)
    (P_t : PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))
    (L_rest : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)))
    (hperm : L'.Perm (P_t :: L_rest))
    (hPt_end : P_t.fst = ⟨t₃, ht3⟩ ∨ P_t.snd = ⟨t₃, ht3⟩)
    (hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hw_or : Even (G.degree w₃) ∨ endCount L' ⟨w₃, hw3⟩ = 0)
    (hPt_not_w3 : ⟨w₃, hw3⟩ ∉ P_t.walk.support) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L u = 0 ∧
      endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
          else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
          else endCount L' z) := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, _, hw1_ne, hw2_ne, _, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have hdisj_t : PairwiseEdgeDisj (P_t :: L_rest) := perm_pairwiseEdgeDisj_c hperm hcl'.1.1
  have hPt_disj_rest := (List.pairwise_cons.mp hdisj_t).1
  have hdisj_rest := (List.pairwise_cons.mp hdisj_t).2
  have hun_t : edgeUnion L' = P_t.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
    rw [perm_edgeUnion_c hperm, edgeUnion_cons]
  have hec_t : ∀ z, endCount L' z = endCount [P_t] z + endCount L_rest z := fun z => by
    rw [perm_endCount_c hperm z, endCount_cons_add, endCount_singleton_eq]
  have he1_rest : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest := by
    have hm : s(⟨t₁, ht1_ne⟩, ⟨t₂, ht2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inl rfl)
    rw [hun_t] at hm
    rcases hm with hP | hR
    · exact absurd ⟨_, hP, by simp [Sym2.map_mk]⟩ hPt_no_e1
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  have he2_rest : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest := by
    have hm : s(⟨w₁, hw1_ne⟩, ⟨w₂, hw2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inr rfl)
    rw [hun_t] at hm
    rcases hm with hP | hR
    · exact absurd ⟨_, hP, by simp [Sym2.map_mk]⟩ hPt_no_e2
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  obtain ⟨L_sub, hdisj_sub, hun_sub, hec_sub, hec_sub_u, hec_sub_v⟩ :=
    double_subdivide_sublist huv hut₁ hut₂ hvw₁ hvw₂ he12 ht₁₂ hw₁₂ hdisj_rest he1_rest he2_rest
  obtain ⟨P_tG, hPtG_fst, hPtG_snd, hPtG_supp, hPtG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := G') Subtype.val Subtype.val_injective P_t (fun x y hxy => by
      rcases P_t.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPt_no_e1
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPt_no_e2)
  have hPtG_end : P_tG.fst = t₃ ∨ P_tG.snd = t₃ := by
    rcases hPt_end with h | h; left; rw [hPtG_fst, h]; right; rw [hPtG_snd, h]
  let q : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]; simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, ht3.1, ht3.2, htw, huv.ne,
      hw3.1.symm, hw3.2.symm, not_false_eq_true, and_self]
  have hq_edges : q.toSubgraph.edgeSet = {s(t₃, u), s(u, v), s(v, w₃)} := by
    ext e; simp only [q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨P_m, _, _, hPm_edge, hPm_ec⟩ := extendPieceByWalk P_tG hPtG_end q hq_path (fun z hzP hzq => by
    simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with h | h | h | h
    · exact h
    · rw [h] at hzP; rcases (hPtG_supp u).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.1
    · rw [h] at hzP; rcases (hPtG_supp v).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.2
    · rw [h] at hzP; rcases (hPtG_supp w₃).mp hzP with ⟨w, hwP, hww⟩
      exact absurd ((Subtype.ext hww : w = ⟨w₃, hw3⟩) ▸ hwP) hPt_not_w3)
  rw [hq_edges] at hPm_edge
  let L : List (PathPiece G) := P_m :: L_sub
  have hdisj_L : PairwiseEdgeDisj L := by
    refine List.Pairwise.cons (fun Q hQ => ?_) hdisj_sub
    rw [Set.disjoint_left]; intro e hePm heQ
    have heSub : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hun_sub] at heSub; rw [hPm_edge] at hePm
    rcases hePm with hePt | heq
    · rcases heSub with ⟨⟨e2, he2R, he2q⟩, _⟩ | (rfl | rfl | rfl | rfl)
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, he1P, he1q⟩
        have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPt_disj_rest R hR) he1P (this ▸ heR)
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
    · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (edgeUnion L_rest) heq
        (heSub.imp (fun h => h.1) id)
  have hcov_L : edgeUnion L = G.edgeSet := by
    ext e; rw [c4_edgeSet_eq huv hdeg_u hdeg_v hNu hNv hnt hnw ht₁₂ hw₁₂ e]
    have hL_un : edgeUnion L = P_m.walk.toSubgraph.edgeSet ∪ edgeUnion L_sub := by ext x; simp [L, edgeUnion]
    rw [hL_un, hPm_edge, hPtG_edge, hun_sub, ← hcl'.1.2, hun_t]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨e', he', rfl⟩ | (rfl | rfl | rfl)) | (⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl | rfl | rfl)))
      · left; exact ⟨⟨e', Or.inl he', rfl⟩, fun h => hPt_no_e1 ⟨e', he', h⟩, fun h => hPt_no_e2 ⟨e', he', h⟩⟩
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; rfl
      · push Not at hne; left; exact ⟨⟨e', Or.inr he', rfl⟩, hne.1, hne.2⟩
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
    · rintro (⟨⟨e', heP | heR, rfl⟩, hne1, hne2⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      · left; left; exact ⟨e', heP, rfl⟩
      · right; left; exact ⟨⟨e', heR, rfl⟩, by rintro (h | h); exact hne1 h; exact hne2 h⟩
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; rfl
      · left; right; left; rfl
      · left; right; right; left; rfl
      · left; right; right; right; rfl
  have hec_L_val : ∀ z : V, endCount L z = endCount [P_m] z + endCount L_sub z := fun z => by
    rw [endCount_cons_add, endCount_singleton_eq]
  have hPtG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_tG] z.1 = endCount [P_t] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [Subtype.val_injective.eq_iff]
  have hPtG_u : endCount [P_tG] u = 0 := by
    rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.1, P_t.snd.2.1]
  have hPtG_v : endCount [P_tG] v = 0 := by
    rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.2, P_t.snd.2.2]
  have hu0 : endCount L u = 0 := by
    have h1 := hPm_ec u; rw [if_neg ht3.1.symm, if_neg hw3.1.symm, hPtG_u] at h1
    rw [hec_L_val u, hec_sub_u]; omega
  have hv0 : endCount L v = 0 := by
    have h1 := hPm_ec v; rw [if_neg ht3.2.symm, if_neg hw3.2.symm, hPtG_v] at h1
    rw [hec_L_val v, hec_sub_v]; omega
  have hz_eq : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z := by
    intro z
    have h1 := hPm_ec z.1; have h2 := hec_t z; have h3 := hec_sub z; have h4 := hPtG_ec z
    rw [hec_L_val z.1, h3]
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt, if_pos ht3_odd]; rw [if_pos hzt, if_neg hzw] at h1
      have hzt' : z = ⟨t₃, ht3⟩ := Subtype.ext hzt
      subst hzt'; omega
    · rw [if_neg hzt]
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw]; rw [if_neg hzt, if_pos hzw] at h1
        have hzw' : z = ⟨w₃, hw3⟩ := Subtype.ext hzw
        by_cases hwo : Odd (G.degree w₃)
        · rw [if_pos hwo]
          have hw0 : endCount L' ⟨w₃, hw3⟩ = 0 := hw_or.resolve_left (Nat.not_even_iff_odd.mpr hwo)
          subst hzw'; omega
        · rw [if_neg hwo]; omega
      · rw [if_neg hzw]; rw [if_neg hzt, if_neg hzw] at h1; omega
  exact ⟨L, c4_finish_clean huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ ht3_odd hcl'
    hdisj_L hcov_L hu0 (Or.inl hv0) hz_eq, hu0, hv0, hz_eq⟩

/-- Helper for Subcase (B): subdivide `s(t₁, t₂)` on `P_w :: L_rest2` into `P_wM :: L_mid2`
while preserving `s(w₁, w₂) ∉ P_wM`! -/
private lemma c4_mid_split_subdivide {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (huv : G.Adj u v)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂)
    (ht1_ne_v : t₁ ≠ v) (ht2_ne_v : t₂ ≠ v)
    (hw1_ne_u : w₁ ≠ u) (hw2_ne_u : w₂ ≠ u)
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    {P_w : PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)}
    {L_rest2 : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hdisj : PairwiseEdgeDisj (P_w :: L_rest2))
    (he1_mem : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2))
    (hPw_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet) :
    let G_mid := c4MidGraph G v w₁ w₂ hw₁₂
    let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
    ∃ (P_wM : PathPiece G_mid) (L_mid2 : List (PathPiece G_mid)),
      PairwiseEdgeDisj (P_wM :: L_mid2) ∧
      edgeUnion (P_wM :: L_mid2) =
        (Sym2.map f₁ '' edgeUnion (P_w :: L_rest2) \ {s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩)}) ∪
          {s(⟨t₁, ht1_ne_v⟩, ⟨u, huv.ne⟩), s(⟨u, huv.ne⟩, ⟨t₂, ht2_ne_v⟩)} ∧
      P_wM.fst = f₁ P_w.fst ∧ P_wM.snd = f₁ P_w.snd ∧
      s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_wM.walk.toSubgraph.edgeSet ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount L_mid2 (f₁ z) = endCount L_rest2 z) ∧
      endCount L_mid2 ⟨u, huv.ne⟩ = 0 := by
  classical
  intro G_mid f₁
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hf₁ : Function.Injective f₁ := fun a b h => Subtype.ext (congrArg (Subtype.val : {z : V // z ≠ v} → V) h)
  have hPw_disj_r2 := (List.pairwise_cons.mp hdisj).1
  have hdisj_r2 := (List.pairwise_cons.mp hdisj).2
  have hun_w : edgeUnion (P_w :: L_rest2) = P_w.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest2 := by
    ext e; simp [edgeUnion]
  have hu_not_e2 : ∀ z : V, s(u, z) ≠ s(w₁, w₂) := fun z h => by
    have hu_in : u ∈ s(w₁, w₂) := by rw [← h]; simp
    rcases Sym2.mem_iff.mp hu_in with h1 | h2; exact hw1_ne_u h1.symm; exact hw2_ne_u h2.symm
  by_cases hPw_e1 : s(t₁, t₂) ∈ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet
  · have he1_Pw : s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩) ∈ Sym2.map f₁ '' edgeUnion [P_w] := by
      rcases hPw_e1 with ⟨e, heP, heq⟩; refine ⟨e, Set.mem_iUnion₂.mpr ⟨P_w, List.mem_cons_self, heP⟩, ?_⟩
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk] at heq ⊢
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
    obtain ⟨L_PwM, hlen1, _, hun1, hec1, _⟩ :=
      single_subdivide_pathList (G := G_mid) (G' := G') f₁ hf₁
        ⟨u, huv.ne⟩ ⟨t₁, ht1_ne_v⟩ ⟨t₂, ht2_ne_v⟩
        (fun w h => w.2.1 (congrArg Subtype.val h))
        (Or.inl hut₁) (Or.inl hut₂)
        (fun x y hxy hne => by
          rcases hxy with hG | he1 | he2
          · exact Or.inl hG
          · exact absurd (by
              rcases Sym2.eq_iff.mp he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)) hne
          · exact Or.inr he2)
        (List.pairwise_singleton _ _) he1_Pw
    rcases List.length_eq_one_iff.mp hlen1 with ⟨P_wM, rfl⟩
    have hr2_no_e1 : ∀ Q ∈ L_rest2, s(t₁, t₂) ∉ Sym2.map Subtype.val '' Q.walk.toSubgraph.edgeSet := by
      intro Q hQ ⟨e2, he2, he2q⟩; rcases hPw_e1 with ⟨e1, he1, he1q⟩
      have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
      exact Set.disjoint_left.mp (hPw_disj_r2 Q hQ) he1 (this ▸ he2)
    have hlist_r2 : ∀ M : List (PathPiece G'),
        PairwiseEdgeDisj M →
        (∀ Q ∈ M, s(t₁, t₂) ∉ Sym2.map Subtype.val '' Q.walk.toSubgraph.edgeSet) →
        ∃ MM : List (PathPiece G_mid),
          PairwiseEdgeDisj MM ∧
          edgeUnion MM = Sym2.map f₁ '' edgeUnion M ∧
          (∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount MM (f₁ z) = endCount M z) ∧
          endCount MM ⟨u, huv.ne⟩ = 0 := by
      intro M; induction M with
      | nil => intro _ _; exact ⟨[], List.Pairwise.nil, by simp [edgeUnion], fun _ => rfl, rfl⟩
      | cons Q rest ih =>
        intro hM hno
        obtain ⟨QM, hQf, hQs, _, hQe⟩ := liftPieceOfEdges (G := G_mid) (G' := G') f₁ hf₁ Q (fun x y hxy => by
          rcases Q.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
          · exact Or.inl hG
          · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ (hno Q List.mem_cons_self)
          · exact Or.inr he2)
        obtain ⟨MM, hMMd, hMMu, hMMec, hMMu0⟩ :=
          ih (List.pairwise_cons.mp hM).2 (fun R hR => hno R (List.mem_cons_of_mem _ hR))
        refine ⟨QM :: MM, List.Pairwise.cons (fun R hR => ?_) hMMd, ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro e heQM heR
          have heMM : e ∈ edgeUnion MM := Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩
          rw [hMMu] at heMM; rw [hQe] at heQM
          rcases heQM with ⟨e1, he1, rfl⟩; rcases heMM with ⟨e2, he2, heq⟩
          have : e1 = e2 := Sym2.map.injective hf₁ heq.symm
          rcases Set.mem_iUnion₂.mp he2 with ⟨R', hR', heR'⟩
          exact Set.disjoint_left.mp ((List.pairwise_cons.mp hM).1 R' hR') he1 (this ▸ heR')
        · ext e; simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_image]
          constructor
          · rintro ⟨R, rfl | hR, he⟩
            · rw [hQe] at he; rcases he with ⟨e', he', rfl⟩; exact ⟨e', ⟨Q, Or.inl rfl, he'⟩, rfl⟩
            · have : e ∈ edgeUnion MM := Set.mem_iUnion₂.mpr ⟨R, hR, he⟩
              rw [hMMu] at this; rcases this with ⟨e', he', rfl⟩
              rcases Set.mem_iUnion₂.mp he' with ⟨R', hR', heR'⟩
              exact ⟨e', ⟨R', Or.inr hR', heR'⟩, rfl⟩
          · rintro ⟨e', ⟨R, rfl | hR, he'⟩, rfl⟩
            · exact ⟨QM, Or.inl rfl, hQe ▸ ⟨e', he', rfl⟩⟩
            · have : Sym2.map f₁ e' ∈ edgeUnion MM := by
                rw [hMMu]; exact ⟨e', Set.mem_iUnion₂.mpr ⟨R, hR, he'⟩, rfl⟩
              rcases Set.mem_iUnion₂.mp this with ⟨R', hR', heR'⟩
              exact ⟨R', Or.inr hR', heR'⟩
        · intro z; simp only [endCount_cons_add, hMMec z, hQf, hQs, hf₁.eq_iff]
        · simp only [endCount_cons_add, hMMu0, hQf, hQs]
          have h1 : f₁ Q.fst ≠ ⟨u, huv.ne⟩ := fun h => Q.fst.2.1 (congrArg Subtype.val h)
          have h2 : f₁ Q.snd ≠ ⟨u, huv.ne⟩ := fun h => Q.snd.2.1 (congrArg Subtype.val h)
          simp [h1, h2]
    obtain ⟨L_mid2, hdisj_m2, hun_m2, hec_m2, hec_m2u⟩ := hlist_r2 L_rest2 hdisj_r2 hr2_no_e1
    have hPwM_ends : (P_wM.fst = f₁ P_w.fst ∧ P_wM.snd = f₁ P_w.snd) ∨
        (P_wM.fst = f₁ P_w.snd ∧ P_wM.snd = f₁ P_w.fst) := by
      have h1 := hec1 P_w.fst; have h2 := hec1 P_w.snd
      rw [endCount_singleton_eq, endCount_singleton_eq] at h1 h2
      simp only [P_w.ne_ends, P_w.ne_ends.symm, ↓reduceIte] at h1 h2
      by_cases ha : P_wM.fst = f₁ P_w.fst
      · left; refine ⟨ha, ?_⟩
        by_contra hb
        have h1' : P_wM.fst ≠ f₁ P_w.snd := by rw [ha]; exact fun h => P_w.ne_ends (hf₁ h)
        simp [h1', hb] at h2
      · right
        have hb : P_wM.snd = f₁ P_w.fst := by by_contra hb; simp [ha, hb] at h1
        refine ⟨?_, hb⟩
        by_contra ha2
        have h2' : P_wM.snd ≠ f₁ P_w.snd := by rw [hb]; exact fun h => P_w.ne_ends (hf₁ h)
        simp [ha2, h2'] at h2
    let P_wM' : PathPiece G_mid :=
      if P_wM.fst = f₁ P_w.fst then P_wM
      else ⟨P_wM.snd, P_wM.fst, P_wM.walk.reverse, P_wM.isPath.reverse, P_wM.ne_ends.symm⟩
    have hPwM'_edge : P_wM'.walk.toSubgraph.edgeSet = P_wM.walk.toSubgraph.edgeSet := by
      by_cases h : P_wM.fst = f₁ P_w.fst
      · have heq : P_wM' = P_wM := if_pos h
        rw [heq]
      · have heq : P_wM' = ⟨P_wM.snd, P_wM.fst, P_wM.walk.reverse, P_wM.isPath.reverse, P_wM.ne_ends.symm⟩ := if_neg h
        rw [heq]; ext e; simp
    have hPwM'_fst : P_wM'.fst = f₁ P_w.fst := by
      by_cases h : P_wM.fst = f₁ P_w.fst
      · simp [P_wM', h]
      · simp only [P_wM', if_neg h]; exact (hPwM_ends.resolve_left (fun hc => h hc.1)).2
    have hPwM'_snd : P_wM'.snd = f₁ P_w.snd := by
      by_cases h : P_wM.fst = f₁ P_w.fst
      · simp only [P_wM', if_pos h]
        rcases hPwM_ends with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd (hf₁ (h.symm.trans h1)) P_w.ne_ends
      · simp only [P_wM', if_neg h]; exact (hPwM_ends.resolve_left (fun hc => h hc.1)).1
    have hPwM'_un : P_wM'.walk.toSubgraph.edgeSet =
        (Sym2.map f₁ '' P_w.walk.toSubgraph.edgeSet \ {s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩)}) ∪
          {s(⟨t₁, ht1_ne_v⟩, ⟨u, huv.ne⟩), s(⟨u, huv.ne⟩, ⟨t₂, ht2_ne_v⟩)} := by
      rw [hPwM'_edge]; simpa [edgeUnion] using hun1
    refine ⟨P_wM', L_mid2, ?_, ?_, hPwM'_fst, hPwM'_snd, ?_, hec_m2, hec_m2u⟩
    · refine List.Pairwise.cons (fun Q hQ => ?_) hdisj_m2
      rw [Set.disjoint_left]; intro e heP heQ
      have he2 : e ∈ edgeUnion L_mid2 := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hun_m2] at he2; rw [hPwM'_un] at heP
      rcases he2 with ⟨e2, he2R, rfl⟩
      rcases heP with ⟨⟨e1, he1P, heq⟩, _⟩ | (h | h)
      · have : e1 = e2 := Sym2.map.injective hf₁ heq
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPw_disj_r2 R hR) he1P (this ▸ heR)
      · have hu_in : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) ∈ Sym2.map f₁ e2 := by rw [h]; simp
        rw [Sym2.mem_map] at hu_in; rcases hu_in with ⟨w, _, hw⟩; exact w.2.1 (congrArg Subtype.val hw)
      · simp only [Set.mem_singleton_iff] at h
        have hu_in : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) ∈ Sym2.map f₁ e2 := by rw [h]; simp
        rw [Sym2.mem_map] at hu_in; rcases hu_in with ⟨w, _, hw⟩; exact w.2.1 (congrArg Subtype.val hw)
    · rw [edgeUnion_cons, hPwM'_un, hun_m2, hun_w]
      ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl)) | ⟨e', he', rfl⟩)
        · left; exact ⟨⟨e', Or.inl he', rfl⟩, hne⟩
        · right; left; rfl
        · right; right; rfl
        · left; refine ⟨⟨e', Or.inr he', rfl⟩, fun h => ?_⟩
          rcases Set.mem_iUnion₂.mp he' with ⟨Q, hQ, heQ⟩
          apply hr2_no_e1 Q hQ; refine ⟨e', heQ, ?_⟩
          have := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
          induction e' using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using this
      · rintro (⟨⟨e', heP | heR, rfl⟩, hne⟩ | (rfl | rfl))
        · left; left; exact ⟨⟨e', heP, rfl⟩, hne⟩
        · right; exact ⟨e', heR, rfl⟩
        · left; right; left; rfl
        · left; right; right; rfl
    · intro ⟨e, heP, heq⟩
      rw [hPwM'_un] at heP
      rcases heP with ⟨⟨e', he', rfl⟩, _⟩ | (rfl | rfl)
      · apply hPw_no_e2; refine ⟨e', he', ?_⟩
        induction e' using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq
      · simp only [Sym2.map_mk] at heq; rw [Sym2.eq_swap] at heq; exact hu_not_e2 t₁ heq
      · simp only [Sym2.map_mk] at heq; exact hu_not_e2 t₂ heq
  · obtain ⟨P_wM, hPwM_fst, hPwM_snd, _, hPwM_edge⟩ :=
      liftPieceOfEdges (G := G_mid) (G' := G') f₁ hf₁ P_w (fun x y hxy => by
        rcases P_w.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
        · exact Or.inl hG
        · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPw_e1
        · exact Or.inr he2)
    have he1_r2 : s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩) ∈ Sym2.map f₁ '' edgeUnion L_rest2 := by
      rcases he1_mem with ⟨e, heL, heq⟩
      rw [hun_w] at heL
      rcases heL with heP | heR2
      · exact absurd ⟨e, heP, heq⟩ hPw_e1
      · refine ⟨e, heR2, ?_⟩
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.map_mk] at heq ⊢
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
    obtain ⟨L_mid2, _, hdisj_m2, hun_m2, hec_m2, hec_m2u⟩ :=
      single_subdivide_pathList (G := G_mid) (G' := G') f₁ hf₁
        ⟨u, huv.ne⟩ ⟨t₁, ht1_ne_v⟩ ⟨t₂, ht2_ne_v⟩
        (fun w h => w.2.1 (congrArg Subtype.val h))
        (Or.inl hut₁) (Or.inl hut₂)
        (fun x y hxy hne => by
          rcases hxy with hG | he1 | he2
          · exact Or.inl hG
          · exact absurd (by
              rcases Sym2.eq_iff.mp he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)) hne
          · exact Or.inr he2)
        hdisj_r2 he1_r2
    refine ⟨P_wM, L_mid2, ?_, ?_, hPwM_fst, hPwM_snd, ?_, hec_m2,
      hec_m2u ⟨u, huv.ne⟩ (fun z h => z.2.1 (congrArg Subtype.val h))⟩
    · refine List.Pairwise.cons (fun Q hQ => ?_) hdisj_m2
      rw [Set.disjoint_left]; intro e heP heQ
      have he2 : e ∈ edgeUnion L_mid2 := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hun_m2] at he2; rw [hPwM_edge] at heP
      rcases heP with ⟨e1, he1P, rfl⟩
      rcases he2 with ⟨⟨e2, he2R, heq⟩, _⟩ | (h | h)
      · have : e1 = e2 := Sym2.map.injective hf₁ heq.symm
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPw_disj_r2 R hR) he1P (this ▸ heR)
      · have hu_in : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) ∈ Sym2.map f₁ e1 := by rw [h]; simp
        rw [Sym2.mem_map] at hu_in; rcases hu_in with ⟨w, _, hw⟩; exact w.2.1 (congrArg Subtype.val hw)
      · simp only [Set.mem_singleton_iff] at h
        have hu_in : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) ∈ Sym2.map f₁ e1 := by rw [h]; simp
        rw [Sym2.mem_map] at hu_in; rcases hu_in with ⟨w, _, hw⟩; exact w.2.1 (congrArg Subtype.val hw)
    · rw [edgeUnion_cons, hPwM_edge, hun_m2, hun_w]
      ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨e', he', rfl⟩ | (⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl)))
        · left; refine ⟨⟨e', Or.inl he', rfl⟩, fun h => ?_⟩
          apply hPw_e1; refine ⟨e', he', ?_⟩
          have := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
          induction e' using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using this
        · left; exact ⟨⟨e', Or.inr he', rfl⟩, hne⟩
        · right; left; rfl
        · right; right; rfl
      · rintro (⟨⟨e', heP | heR, rfl⟩, hne⟩ | (rfl | rfl))
        · left; exact ⟨e', heP, rfl⟩
        · right; left; exact ⟨⟨e', heR, rfl⟩, hne⟩
        · right; right; left; rfl
        · right; right; right; rfl
    · intro ⟨e, heP, heq⟩
      rw [hPwM_edge] at heP; rcases heP with ⟨e', he', rfl⟩
      apply hPw_no_e2; refine ⟨e', he', ?_⟩
      induction e' using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq

/-- Helper for Subcase (B): lifted image of `P_wM` plus `L_mid2 \ {e₂}`. -/
private lemma c4_mid_img_eq {V : Type*} [DecidableEq V]
    {u v t₁ t₂ w₁ w₂ : V}
    (hu_ne_v : u ≠ v) (ht1_ne_v : t₁ ≠ v) (ht2_ne_v : t₂ ≠ v)
    (hw1_ne_u : w₁ ≠ u) (hw2_ne_u : w₂ ≠ u)
    {P_set M2_set : Set (Sym2 {z : V // z ≠ v})}
    {R_set : Set (Sym2 {z : V // z ≠ u ∧ z ≠ v})}
    (hun_all : P_set ∪ M2_set =
      (Sym2.map (fun z : {z : V // z ≠ u ∧ z ≠ v} => (⟨z.1, z.2.2⟩ : {z : V // z ≠ v})) '' R_set \
        {s(⟨t₁, ht1_ne_v⟩, ⟨t₂, ht2_ne_v⟩)}) ∪
        {s(⟨t₁, ht1_ne_v⟩, ⟨u, hu_ne_v⟩), s(⟨u, hu_ne_v⟩, ⟨t₂, ht2_ne_v⟩)})
    (hP_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_set) :
    Sym2.map Subtype.val '' P_set ∪ (Sym2.map Subtype.val '' M2_set \ {s(w₁, w₂)}) =
      (Sym2.map Subtype.val '' R_set \ {s(t₁, t₂), s(w₁, w₂)}) ∪ {s(t₁, u), s(u, t₂)} := by
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
  have hcomp_img : ∀ e0 : Sym2 {z : V // z ≠ u ∧ z ≠ v},
      Sym2.map Subtype.val (Sym2.map f₁ e0) = Sym2.map Subtype.val e0 := fun e0 => by
    induction e0 using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]
  have hu_ne_e2 : ∀ z : V, s(u, z) ≠ s(w₁, w₂) := fun z h => by
    have hu_in : u ∈ s(w₁, w₂) := by rw [← h]; simp
    rcases Sym2.mem_iff.mp hu_in with h1 | h2; exact hw1_ne_u h1.symm; exact hw2_ne_u h2.symm
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨eM, heP, rfl⟩ | ⟨⟨eM, heM2, rfl⟩, hne2⟩)
    · have he_all : eM ∈ P_set ∪ M2_set := Or.inl heP
      rw [hun_all] at he_all
      rcases he_all with ⟨⟨e0, he0, rfl⟩, hne1⟩ | (rfl | rfl)
      · left; refine ⟨⟨e0, he0, (hcomp_img e0).symm⟩, ?_⟩
        rintro (h1 | h2)
        · apply hne1; induction e0 using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk] at h1 ⊢
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
        · exact hP_no_e2 ⟨Sym2.map f₁ e0, heP, h2⟩
      · right; left; simp [Sym2.map_mk]
      · right; right; simp [Sym2.map_mk]
    · have he_all : eM ∈ P_set ∪ M2_set := Or.inr heM2
      rw [hun_all] at he_all
      rcases he_all with ⟨⟨e0, he0, rfl⟩, hne1⟩ | (rfl | rfl)
      · left; refine ⟨⟨e0, he0, (hcomp_img e0).symm⟩, ?_⟩
        rintro (h1 | h2)
        · apply hne1; induction e0 using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk] at h1 ⊢
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
        · exact hne2 h2
      · right; left; simp [Sym2.map_mk]
      · right; right; simp [Sym2.map_mk]
  · rintro (⟨⟨e0, he0, rfl⟩, hne⟩ | (rfl | rfl))
    · push Not at hne
      have he_all : Sym2.map f₁ e0 ∈ P_set ∪ M2_set := by
        rw [hun_all]; left; refine ⟨⟨e0, he0, rfl⟩, fun h => hne.1 ?_⟩
        have := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
        rw [hcomp_img] at this; simpa [Sym2.map_mk] using this
      rcases he_all with hP | hM2
      · left; exact ⟨Sym2.map f₁ e0, hP, hcomp_img e0⟩
      · right; exact ⟨⟨Sym2.map f₁ e0, hM2, hcomp_img e0⟩, hne.2⟩
    · have he_all : s(⟨t₁, ht1_ne_v⟩, ⟨u, hu_ne_v⟩) ∈ P_set ∪ M2_set := by
        rw [hun_all]; right; left; rfl
      rcases he_all with hP | hM2
      · left; exact ⟨_, hP, by simp [Sym2.map_mk]⟩
      · right; exact ⟨⟨_, hM2, by simp [Sym2.map_mk]⟩, by rw [Sym2.eq_swap]; exact hu_ne_e2 t₁⟩
    · have he_all : s(⟨u, hu_ne_v⟩, ⟨t₂, ht2_ne_v⟩) ∈ P_set ∪ M2_set := by
        rw [hun_all]; right; right; rfl
      rcases he_all with hP | hM2
      · left; exact ⟨_, hP, by simp [Sym2.map_mk]⟩
      · right; exact ⟨⟨_, hM2, by simp [Sym2.map_mk]⟩, hu_ne_e2 t₂⟩

/-- **Single-Merge `C4` Lift — Subcase (B):** `Odd (G.degree w₃)`, `endCount L' ⟨w₃⟩ = 2`, and
`L' ~ P_t :: P_w :: L_rest2` where `P_t` avoids `e₁, e₂` and `P_w` avoids `e₂`. Extends `P_t` by
`t₃ — u — v` and `P_w` by `w₃ — v`, giving `endCount L u = 0` and `endCount L v = 2`! -/
lemma c4_subdivide_lift_merge_u_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v)
    (ht3_odd : Odd (G.degree t₃)) (hw3_odd : Odd (G.degree w₃))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    (ht3_ec : endCount L' ⟨t₃, ht3⟩ = 2) (hw3_ec : endCount L' ⟨w₃, hw3⟩ = 2)
    (P_t P_w : PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))
    (L_rest2 : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)))
    (hperm : L'.Perm (P_t :: P_w :: L_rest2))
    (hPt_end : P_t.fst = ⟨t₃, ht3⟩ ∨ P_t.snd = ⟨t₃, ht3⟩)
    (hPw_end : P_w.fst = ⟨w₃, hw3⟩ ∨ P_w.snd = ⟨w₃, hw3⟩)
    (hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPw_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L u = 0 ∧
      endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
          else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
          else endCount L' z) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, _, hw1_ne, hw2_ne, _, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have hdisj_all : PairwiseEdgeDisj (P_t :: P_w :: L_rest2) := perm_pairwiseEdgeDisj_c hperm hcl'.1.1
  have hPt_disj_rest := (List.pairwise_cons.mp hdisj_all).1
  have hdisj_rest := (List.pairwise_cons.mp hdisj_all).2
  have hun_t : edgeUnion L' = P_t.walk.toSubgraph.edgeSet ∪ edgeUnion (P_w :: L_rest2) := by
    rw [perm_edgeUnion_c hperm, edgeUnion_cons]
  have hec_all : ∀ z, endCount L' z = endCount [P_t] z + endCount [P_w] z + endCount L_rest2 z := fun z => by
    rw [perm_endCount_c hperm z, endCount_cons_add, endCount_cons_add, endCount_singleton_eq, endCount_singleton_eq]; omega
  have he1_rest : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2) := by
    have hm : s(⟨t₁, ht1_ne⟩, ⟨t₂, ht2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inl rfl)
    rw [hun_t] at hm
    rcases hm with hP | hR
    · exact absurd ⟨_, hP, by simp [Sym2.map_mk]⟩ hPt_no_e1
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  have he2_rest : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2) := by
    have hm : s(⟨w₁, hw1_ne⟩, ⟨w₂, hw2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inr rfl)
    rw [hun_t] at hm
    rcases hm with hP | hR
    · exact absurd ⟨_, hP, by simp [Sym2.map_mk]⟩ hPt_no_e2
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  obtain ⟨P_wM, L_mid2, hdisj_mid_all, hun_mid_all, hPwM_fst, hPwM_snd, hPwM_no_e2, hec_m2, hec_m2u⟩ :=
    c4_mid_split_subdivide huv hut₁ hut₂ ht1_ne.2 ht2_ne.2 hw1_ne.1 hw2_ne.1 ht₁₂ hw₁₂
      hdisj_rest he1_rest hPw_no_e2
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → {z : V // z ≠ v} := fun z => ⟨z.1, z.2.2⟩
  have hPwM_disj_m2 := (List.pairwise_cons.mp hdisj_mid_all).1
  have hdisj_m2 := (List.pairwise_cons.mp hdisj_mid_all).2
  have he2_m2 : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_mid2 := by
    rcases he2_rest with ⟨e, heR, heq⟩
    have hm : Sym2.map f₁ e ∈ edgeUnion (P_wM :: L_mid2) := by
      rw [hun_mid_all]; left; refine ⟨⟨e, heR, rfl⟩, fun h => ?_⟩
      have hval := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ v} → V)) h
      have hcomp : Sym2.map Subtype.val (Sym2.map f₁ e) = Sym2.map Subtype.val e := by
        induction e using Sym2.ind with | _ a b => simp [f₁, Sym2.map_mk]
      rw [hcomp, heq] at hval; exact he12 (by simpa [Sym2.map_mk] using hval.symm)
    rw [edgeUnion_cons] at hm
    rcases hm with hP | hM2
    · exact absurd ⟨Sym2.map f₁ e, hP, by induction e using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq⟩ hPwM_no_e2
    · exact ⟨Sym2.map f₁ e, hM2, by induction e using Sym2.ind with | _ a b => simpa [f₁, Sym2.map_mk] using heq⟩
  obtain ⟨L_sub2, _, hdisj_sub2, hun_sub2, hec_sub2, hec_sub2_v⟩ :=
    single_subdivide_pathList (G := G) (G' := c4MidGraph G v w₁ w₂ hw₁₂) Subtype.val Subtype.val_injective
      v w₁ w₂ (fun w => w.2) hvw₁ hvw₂
      (fun x y hxy hne => hxy.elim id (fun h => absurd h hne))
      hdisj_m2 he2_m2
  obtain ⟨P_tG, hPtG_fst, hPtG_snd, hPtG_supp, hPtG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := G') Subtype.val Subtype.val_injective P_t (fun x y hxy => by
      rcases P_t.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPt_no_e1
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPt_no_e2)
  obtain ⟨P_wG, hPwG_fst, hPwG_snd, hPwG_supp, hPwG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := c4MidGraph G v w₁ w₂ hw₁₂) Subtype.val Subtype.val_injective P_wM (fun x y hxy => by
      rcases P_wM.walk.toSubgraph.edgeSet_subset hxy with hG | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPwM_no_e2)
  have hPtG_end : P_tG.fst = t₃ ∨ P_tG.snd = t₃ := by
    rcases hPt_end with h | h; left; rw [hPtG_fst, h]; right; rw [hPtG_snd, h]
  have hPwG_end : P_wG.fst = w₃ ∨ P_wG.snd = w₃ := by
    rcases hPw_end with h | h; left; rw [hPwG_fst, hPwM_fst, h]; right; rw [hPwG_snd, hPwM_snd, h]
  let qt : G.Walk t₃ v := Walk.cons hut₃.symm (Walk.cons huv Walk.nil)
  have hqt_path : qt.IsPath := by
    rw [Walk.isPath_def]; simp only [qt, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, ht3.1, ht3.2, huv.ne,
      not_false_eq_true, and_self]
  have hqt_edges : qt.toSubgraph.edgeSet = {s(t₃, u), s(u, v)} := by
    ext e; simp only [qt, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨P_tm, _, _, hPtm_edge, hPtm_ec⟩ := extendPieceByWalk P_tG hPtG_end qt hqt_path (fun z hzP hzq => by
    simp only [qt, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with h | h | h
    · exact h
    · rw [h] at hzP; rcases (hPtG_supp u).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.1
    · rw [h] at hzP; rcases (hPtG_supp v).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.2)
  rw [hqt_edges] at hPtm_edge
  let qw : G.Walk w₃ v := Walk.cons hvw₃.symm Walk.nil
  have hqw_path : qw.IsPath := by
    rw [Walk.isPath_def]; simp only [qw, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, hw3.2, not_false_eq_true, and_self]
  have hqw_edges : qw.toSubgraph.edgeSet = {s(w₃, v)} := by
    ext e; simp only [qw, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_singleton_iff]
  obtain ⟨P_wm, _, _, hPwm_edge, hPwm_ec⟩ := extendPieceByWalk P_wG hPwG_end qw hqw_path (fun z hzP hzq => by
    simp only [qw, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with h | h
    · exact h
    · rw [h] at hzP; rcases (hPwG_supp v).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2)
  rw [hqw_edges] at hPwm_edge
  let L : List (PathPiece G) := P_tm :: P_wm :: L_sub2
  -- Key set identity for the lifted middle edges:
  have hmid_img_sub : ∀ e ∈ Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2),
      e ∈ Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2) ∨ e = s(t₁, u) ∨ e = s(u, t₂) := by
    rintro e ⟨eM, heM, rfl⟩
    rw [hun_mid_all] at heM
    rcases heM with ⟨⟨e0, he0, rfl⟩, _⟩ | (rfl | rfl)
    · left; exact ⟨e0, he0, by induction e0 using Sym2.ind with | _ a b => simp [Sym2.map_mk]⟩
    · right; left; simp [Sym2.map_mk]
    · right; right; simp [Sym2.map_mk]
  have hmid_no_br : ∀ e ∈ Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2),
      e ∉ ({s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)) := fun e he hbr =>
    c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (edgeUnion (P_w :: L_rest2)) hbr
      ((hmid_img_sub e he).imp id (by rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)))
  have hPtG_no_u : ∀ z : V, s(u, z) ∉ P_tG.walk.toSubgraph.edgeSet := fun z he => by
    rw [hPtG_edge] at he; rcases he with ⟨e1, _, he1q⟩
    have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
    rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
  have hPtG_no_v : ∀ z : V, s(v, z) ∉ P_tG.walk.toSubgraph.edgeSet := fun z he => by
    rw [hPtG_edge] at he; rcases he with ⟨e1, _, he1q⟩
    have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
    rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
  have hPt_disj_mid : Disjoint P_tG.walk.toSubgraph.edgeSet (Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2)) := by
    rw [Set.disjoint_left]; intro e hePt heM
    rcases hmid_img_sub e heM with ⟨e2, he2R, he2q⟩ | (rfl | rfl)
    · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, he1P, he1q⟩
      have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
      rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
      exact Set.disjoint_left.mp (hPt_disj_rest R hR) he1P (this ▸ heR)
    · exact hPtG_no_u t₁ (by rw [Sym2.eq_swap]; exact hePt)
    · exact hPtG_no_u t₂ hePt
  have hdisj_L : PairwiseEdgeDisj L := by
    have hdisj_Pw_sub2 : ∀ Q ∈ L_sub2, Disjoint P_wm.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro Q hQ; rw [Set.disjoint_left]; intro e hePwm heQ
      have heS2 : e ∈ edgeUnion L_sub2 := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hun_sub2] at heS2; rw [hPwm_edge, hPwG_edge] at hePwm
      rcases hePwm with ⟨e1, he1P, rfl⟩ | rfl
      · rcases heS2 with ⟨⟨e2, he2M, heq⟩, _⟩ | (h | h)
        · have : e1 = e2 := Sym2.map.injective Subtype.val_injective heq.symm
          rcases Set.mem_iUnion₂.mp he2M with ⟨R, hR, heR⟩
          exact Set.disjoint_left.mp (hPwM_disj_m2 R hR) he1P (this ▸ heR)
        · have : v ∈ Sym2.map Subtype.val e1 := by rw [h]; simp
          rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2 hw
        · have : v ∈ Sym2.map Subtype.val e1 := by rw [h]; simp
          rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2 hw
      · rcases heS2 with ⟨⟨e2, he2M, heq⟩, _⟩ | (h | h)
        · rcases Set.mem_iUnion₂.mp he2M with ⟨R, hR, heR⟩
          exact hmid_no_br s(v, w₃) ⟨e2, Set.mem_iUnion₂.mpr ⟨R, List.mem_cons_of_mem _ hR, heR⟩, heq.trans Sym2.eq_swap⟩
            (Or.inr (Or.inr rfl))
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inr (Or.inr rfl))
            (Or.inr (Or.inr (Or.inr (Or.inl (Sym2.eq_swap.trans h)))))
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inr (Or.inr rfl))
            (Or.inr (Or.inr (Or.inr (Or.inr (Sym2.eq_swap.trans h)))))
    have hdisj_Pt_Pw : Disjoint P_tm.walk.toSubgraph.edgeSet P_wm.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hePtm hePwm
      rw [hPtm_edge] at hePtm; rw [hPwm_edge, hPwG_edge] at hePwm
      rcases hePwm with ⟨e2, he2P, rfl⟩ | rfl
      · have he2_all : Sym2.map Subtype.val e2 ∈ Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2) :=
          ⟨e2, Set.mem_iUnion₂.mpr ⟨P_wM, List.mem_cons_self, he2P⟩, rfl⟩
        rcases hePtm with hePt | (h | h)
        · exact Set.disjoint_left.mp hPt_disj_mid hePt he2_all
        · exact hmid_no_br _ he2_all (Or.inl h)
        · exact hmid_no_br _ he2_all (Or.inr (Or.inl h))
      · rcases hePtm with hePt | (h | h)
        · exact hPtG_no_v w₃ (by rw [Sym2.eq_swap]; exact hePt)
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact huv.ne.symm h2; exact hw3.1 h1
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hw3.1 h1; exact huv.ne.symm h2
    have hdisj_Pt_sub2 : ∀ Q ∈ L_sub2, Disjoint P_tm.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro Q hQ; rw [Set.disjoint_left]; intro e hePtm heQ
      have heS2 : e ∈ edgeUnion L_sub2 := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hun_sub2] at heS2; rw [hPtm_edge] at hePtm
      rcases heS2 with ⟨⟨e2, he2M, rfl⟩, _⟩ | (rfl | rfl)
      · rcases Set.mem_iUnion₂.mp he2M with ⟨R, hR, heR⟩
        have he2_all : Sym2.map Subtype.val e2 ∈ Sym2.map Subtype.val '' edgeUnion (P_wM :: L_mid2) :=
          ⟨e2, Set.mem_iUnion₂.mpr ⟨R, List.mem_cons_of_mem _ hR, heR⟩, rfl⟩
        rcases hePtm with hePt | (h | h)
        · exact Set.disjoint_left.mp hPt_disj_mid hePt he2_all
        · exact hmid_no_br _ he2_all (Or.inl h)
        · exact hmid_no_br _ he2_all (Or.inr (Or.inl h))
      · rcases hePtm with hePt | (h | h)
        · exact hPtG_no_v w₁ (by rw [Sym2.eq_swap]; exact hePt)
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inl h)
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inr (Or.inl h))
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases hePtm with hePt | (h | h)
        · exact hPtG_no_v w₂ hePt
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inl h)
            (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (∅ : Set _) (Or.inr (Or.inl h))
            (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    exact List.Pairwise.cons (fun Q hQ => by
      rcases List.mem_cons.mp hQ with rfl | hQ2; exact hdisj_Pt_Pw; exact hdisj_Pt_sub2 Q hQ2)
      (List.Pairwise.cons hdisj_Pw_sub2 hdisj_sub2)
  have hmid_img_eq : Sym2.map Subtype.val '' P_wM.walk.toSubgraph.edgeSet ∪
      (Sym2.map Subtype.val '' edgeUnion L_mid2 \ {s(w₁, w₂)}) =
      (Sym2.map Subtype.val '' edgeUnion (P_w :: L_rest2) \ {s(t₁, t₂), s(w₁, w₂)}) ∪
        {s(t₁, u), s(u, t₂)} :=
    c4_mid_img_eq huv.ne ht1_ne.2 ht2_ne.2 hw1_ne.1 hw2_ne.1
      (by rw [← edgeUnion_cons]; exact hun_mid_all) hPwM_no_e2
  have hcov_L : edgeUnion L = G.edgeSet := by
    ext e; rw [c4_edgeSet_eq huv hdeg_u hdeg_v hNu hNv hnt hnw ht₁₂ hw₁₂ e]
    have hL_un : edgeUnion L =
        P_tG.walk.toSubgraph.edgeSet ∪
          (Sym2.map Subtype.val '' P_wM.walk.toSubgraph.edgeSet ∪
            (Sym2.map Subtype.val '' edgeUnion L_mid2 \ {s(w₁, w₂)})) ∪
          {s(t₃, u), s(u, v), s(w₃, v), s(w₁, v), s(v, w₂)} := by
      have h0 : edgeUnion L = P_tm.walk.toSubgraph.edgeSet ∪ P_wm.walk.toSubgraph.edgeSet ∪ edgeUnion L_sub2 := by
        rw [show edgeUnion L = _ from edgeUnion_cons P_tm (P_wm :: L_sub2), edgeUnion_cons, Set.union_assoc]
      rw [h0, hPtm_edge, hPwm_edge, hPwG_edge, hun_sub2]
      have hrearr : ∀ (A B C : Set (Sym2 V)) (a b c d f : Sym2 V),
          ((A ∪ {a, b}) ∪ (B ∪ {c})) ∪ (C ∪ {d, f}) = A ∪ (B ∪ C) ∪ {a, b, c, d, f} := by
        intro A B C a b c d f; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (((hA | h1 | h2) | (hB | h3)) | (hC | h4 | h5))
          · exact Or.inl (Or.inl hA)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inl (Or.inr (Or.inr hC))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
        · rintro ((hA | hB | hC) | (h1 | h2 | h3 | h4 | h5))
          · exact Or.inl (Or.inl (Or.inl hA))
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inr (Or.inl hC)
          · exact Or.inl (Or.inl (Or.inr (Or.inl h1)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr h2)))
          · exact Or.inl (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inr (Or.inl h4))
          · exact Or.inr (Or.inr (Or.inr h5))
      exact hrearr _ _ _ _ _ _ _ _
    rw [hL_un, hPtG_edge, hmid_img_eq, ← hcl'.1.2, hun_t]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨e', he', rfl⟩ | (⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl))) | (rfl | rfl | rfl | rfl | rfl))
      · left; exact ⟨⟨e', Or.inl he', rfl⟩, fun h => hPt_no_e1 ⟨e', he', h⟩, fun h => hPt_no_e2 ⟨e', he', h⟩⟩
      · push Not at hne; left; exact ⟨⟨e', Or.inr he', rfl⟩, hne.1, hne.2⟩
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; exact Sym2.eq_swap
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
    · rintro (⟨⟨e', heP | heR, rfl⟩, hne1, hne2⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      · left; left; exact ⟨e', heP, rfl⟩
      · left; right; left; exact ⟨⟨e', heR, rfl⟩, by rintro (h | h); exact hne1 h; exact hne2 h⟩
      · left; right; right; left; rfl
      · left; right; right; right; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; exact Sym2.eq_swap
  have hec_L_val : ∀ z : V, endCount L z = endCount [P_tm] z + endCount [P_wm] z + endCount L_sub2 z :=
    fun z => by rw [endCount_cons_add, endCount_cons_add, endCount_singleton_eq, endCount_singleton_eq]; omega
  have hPtG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_tG] z.1 = endCount [P_t] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [Subtype.val_injective.eq_iff]
  have hPwG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_wG] z.1 = endCount [P_w] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPwG_fst, hPwG_snd, hPwM_fst, hPwM_snd]
    simp [Subtype.val_injective.eq_iff]
  have hPtG_u : endCount [P_tG] u = 0 := by rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.1, P_t.snd.2.1]
  have hPtG_v : endCount [P_tG] v = 0 := by rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.2, P_t.snd.2.2]
  have hPwG_u : endCount [P_wG] u = 0 := by rw [endCount_singleton_eq, hPwG_fst, hPwG_snd, hPwM_fst, hPwM_snd]; simp [P_w.fst.2.1, P_w.snd.2.1]
  have hPwG_v : endCount [P_wG] v = 0 := by rw [endCount_singleton_eq, hPwG_fst, hPwG_snd, hPwM_fst, hPwM_snd]; simp [P_w.fst.2.2, P_w.snd.2.2]
  have hu0 : endCount L u = 0 := by
    have h1 := hPtm_ec u; rw [if_neg ht3.1.symm, if_neg huv.ne, hPtG_u] at h1
    have h2 := hPwm_ec u; rw [if_neg hw3.1.symm, if_neg huv.ne, hPwG_u] at h2
    have h3 : endCount L_sub2 u = 0 := (hec_sub2 ⟨u, huv.ne⟩).trans hec_m2u
    rw [hec_L_val u, h3]; omega
  have hv2 : endCount L v = 2 := by
    have h1 := hPtm_ec v; rw [if_neg ht3.2.symm, if_pos rfl, hPtG_v] at h1
    have h2 := hPwm_ec v; rw [if_neg hw3.2.symm, if_pos rfl, hPwG_v] at h2
    have h3 : endCount L_sub2 v = 0 := hec_sub2_v v (fun z => z.2)
    rw [hec_L_val v, h3]; omega
  have hz_eq : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z := by
    intro z
    have h1 := hPtm_ec z.1; rw [if_neg z.2.2] at h1
    have h2 := hPwm_ec z.1; rw [if_neg z.2.2] at h2
    have h3 : endCount L_sub2 z.1 = endCount L_rest2 z := (hec_sub2 (f₁ z)).trans (hec_m2 z)
    have h4 := hec_all z; have h6 := hPtG_ec z; have h7 := hPwG_ec z
    rw [hec_L_val z.1, h3]
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt, if_pos ht3_odd]; rw [if_pos hzt] at h1; rw [if_neg hzw] at h2
      have hzt' : z = ⟨t₃, ht3⟩ := Subtype.ext hzt
      subst hzt'; omega
    · rw [if_neg hzt]
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw, if_pos hw3_odd]; rw [if_neg hzt] at h1; rw [if_pos hzw] at h2
        have hzw' : z = ⟨w₃, hw3⟩ := Subtype.ext hzw
        subst hzw'; omega
      · rw [if_neg hzw]; rw [if_neg hzt] at h1; rw [if_neg hzw] at h2; omega
  exact ⟨L, c4_finish_clean huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ ht3_odd hcl'
    hdisj_L hcov_L hu0 (Or.inr hv2) hz_eq, hu0, hv2, hz_eq⟩

/-- **Double-Merge `C4` Lift (`c4_subdivide_lift_double_merge`)** for Case 3 (`E_full.card = 3`). -/
lemma c4_subdivide_lift_double_merge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v)
    (ht3_odd : Odd (G.degree t₃)) (hw3_odd : Odd (G.degree w₃))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    (ht3_ec : endCount L' ⟨t₃, ht3⟩ = 2) (hw3_ec : endCount L' ⟨w₃, hw3⟩ = 2)
    (P_t P_w : PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))
    (L_rest : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂)))
    (hperm : L'.Perm (P_t :: P_w :: L_rest))
    (hPt_end : P_t.fst = ⟨t₃, ht3⟩ ∨ P_t.snd = ⟨t₃, ht3⟩)
    (hPw_end : P_w.fst = ⟨w₃, hw3⟩ ∨ P_w.snd = ⟨w₃, hw3⟩)
    (hPt_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPt_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_t.walk.toSubgraph.edgeSet)
    (hPw_no_e1 : s(t₁, t₂) ∉ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet)
    (hPw_no_e2 : s(w₁, w₂) ∉ Sym2.map Subtype.val '' P_w.walk.toSubgraph.edgeSet)
    (hvdisj : ∀ z, z ∈ P_t.walk.support → z ∉ P_w.walk.support) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L u = 0 ∧
      endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
          else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
          else endCount L' z) := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, _, hw1_ne, hw2_ne, _, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have hdisj_all : PairwiseEdgeDisj (P_t :: P_w :: L_rest) := perm_pairwiseEdgeDisj_c hperm hcl'.1.1
  have hPt_disj_rest : ∀ Q ∈ L_rest, Disjoint P_t.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet :=
    fun Q hQ => (List.pairwise_cons.mp hdisj_all).1 Q (List.mem_cons_of_mem _ hQ)
  have hPw_disj_rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_all).2).1
  have hdisj_rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_all).2).2
  have hun_all : edgeUnion L' = P_t.walk.toSubgraph.edgeSet ∪ P_w.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
    rw [perm_edgeUnion_c hperm, edgeUnion_cons, edgeUnion_cons, Set.union_assoc]
  have hec_all : ∀ z, endCount L' z = endCount [P_t] z + endCount [P_w] z + endCount L_rest z := fun z => by
    rw [perm_endCount_c hperm z, endCount_cons_add, endCount_cons_add, endCount_singleton_eq, endCount_singleton_eq]; omega
  have he1_rest : s(t₁, t₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest := by
    have hm : s(⟨t₁, ht1_ne⟩, ⟨t₂, ht2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inl rfl)
    rw [hun_all] at hm
    rcases hm with (h1 | h2) | hR
    · exact absurd ⟨_, h1, by simp [Sym2.map_mk]⟩ hPt_no_e1
    · exact absurd ⟨_, h2, by simp [Sym2.map_mk]⟩ hPw_no_e1
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  have he2_rest : s(w₁, w₂) ∈ Sym2.map Subtype.val '' edgeUnion L_rest := by
    have hm : s(⟨w₁, hw1_ne⟩, ⟨w₂, hw2_ne⟩) ∈ edgeUnion L' := by rw [hcl'.1.2]; exact Or.inr (Or.inr rfl)
    rw [hun_all] at hm
    rcases hm with (h1 | h2) | hR
    · exact absurd ⟨_, h1, by simp [Sym2.map_mk]⟩ hPt_no_e2
    · exact absurd ⟨_, h2, by simp [Sym2.map_mk]⟩ hPw_no_e2
    · exact ⟨_, hR, by simp [Sym2.map_mk]⟩
  obtain ⟨L_sub, hdisj_sub, hun_sub, hec_sub, hec_sub_u, hec_sub_v⟩ :=
    double_subdivide_sublist huv hut₁ hut₂ hvw₁ hvw₂ he12 ht₁₂ hw₁₂ hdisj_rest he1_rest he2_rest
  obtain ⟨P_tG, hPtG_fst, hPtG_snd, hPtG_supp, hPtG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := G') Subtype.val Subtype.val_injective P_t (fun x y hxy => by
      rcases P_t.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPt_no_e1
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPt_no_e2)
  obtain ⟨P_wG, hPwG_fst, hPwG_snd, hPwG_supp, hPwG_edge⟩ :=
    liftPieceOfEdges (G := G) (G' := G') Subtype.val Subtype.val_injective P_w (fun x y hxy => by
      rcases P_w.walk.toSubgraph.edgeSet_subset hxy with hG | he1 | he2
      · exact hG
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he1⟩ hPw_no_e1
      · exact absurd ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using he2⟩ hPw_no_e2)
  have hPtG_end : P_tG.fst = t₃ ∨ P_tG.snd = t₃ := by
    rcases hPt_end with h | h; left; rw [hPtG_fst, h]; right; rw [hPtG_snd, h]
  have hPwG_end : P_wG.fst = w₃ ∨ P_wG.snd = w₃ := by
    rcases hPw_end with h | h; left; rw [hPwG_fst, h]; right; rw [hPwG_snd, h]
  have hvdisj_G : ∀ z, z ∈ P_tG.walk.support → z ∉ P_wG.walk.support := fun z h1 h2 => by
    rcases (hPtG_supp z).mp h1 with ⟨w1, hw1, rfl⟩
    rcases (hPwG_supp w1.1).mp h2 with ⟨w2, hw2, hw12⟩
    exact hvdisj w1 hw1 (Subtype.ext hw12.symm ▸ hw2)
  let q : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]; simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, ht3.1, ht3.2, htw, huv.ne,
      hw3.1.symm, hw3.2.symm, not_false_eq_true, and_self]
  have hq_edges : q.toSubgraph.edgeSet = {s(t₃, u), s(u, v), s(v, w₃)} := by
    ext e; simp only [q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨P_mid, hPmid_snd, hPmid_supp, hPmid_edge, hPmid_ec⟩ :=
    extendPieceByWalk P_tG hPtG_end q hq_path (fun z hzP hzq => by
      simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
      rcases hzq with h | h | h | h
      · exact h
      · rw [h] at hzP; rcases (hPtG_supp u).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.1
      · rw [h] at hzP; rcases (hPtG_supp v).mp hzP with ⟨w, _, hw⟩; exact absurd hw w.2.2
      · rw [h] at hzP; exact absurd (by rcases hPwG_end with h1 | h2; exact h1 ▸ P_wG.walk.start_mem_support; exact h2 ▸ P_wG.walk.end_mem_support)
          (hvdisj_G w₃ hzP))
  rw [hq_edges] at hPmid_edge
  -- Extend `P_mid` by `P_wG` oriented from `w₃`:
  have hPtw_ex : ∃ P_tw : PathPiece G,
      P_tw.walk.toSubgraph.edgeSet = P_mid.walk.toSubgraph.edgeSet ∪ P_wG.walk.toSubgraph.edgeSet ∧
      (∀ z : V, endCount [P_tw] z + (if z = t₃ then 1 else 0) + (if z = w₃ then 1 else 0) =
        endCount [P_tG] z + endCount [P_wG] z) := by
    have step : ∀ {b_w : V} (qw : G.Walk w₃ b_w), qw.IsPath →
        qw.toSubgraph.edgeSet = P_wG.walk.toSubgraph.edgeSet →
        (∀ z, z ∈ qw.support ↔ z ∈ P_wG.walk.support) →
        (∀ z, (if z = b_w then 1 else 0) + (if z = w₃ then 1 else 0) = endCount [P_wG] z) →
        ∃ P_tw : PathPiece G,
          P_tw.walk.toSubgraph.edgeSet = P_mid.walk.toSubgraph.edgeSet ∪ P_wG.walk.toSubgraph.edgeSet ∧
          (∀ z : V, endCount [P_tw] z + (if z = t₃ then 1 else 0) + (if z = w₃ then 1 else 0) =
            endCount [P_tG] z + endCount [P_wG] z) := by
      intro b_w qw hqw_p hqw_e hqw_s hqw_ec
      obtain ⟨P_tw, _, _, hPtw_e, hPtw_ec⟩ :=
        extendPieceByWalk P_mid (Or.inr hPmid_snd) qw hqw_p (fun z hzM hzq => by
          have hzPw := (hqw_s z).mp hzq
          rcases (hPmid_supp z).mp hzM with hzPt | hzq1
          · exact absurd hzPw (hvdisj_G z hzPt)
          · simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq1
            rcases hzq1 with h | h | h | h
            · rw [h] at hzPw; exact absurd hzPw (hvdisj_G t₃ (by rcases hPtG_end with h1 | h2; exact h1 ▸ P_tG.walk.start_mem_support; exact h2 ▸ P_tG.walk.end_mem_support))
            · rw [h] at hzPw; rcases (hPwG_supp u).mp hzPw with ⟨w, _, hw⟩; exact absurd hw w.2.1
            · rw [h] at hzPw; rcases (hPwG_supp v).mp hzPw with ⟨w, _, hw⟩; exact absurd hw w.2.2
            · exact h)
      rw [hqw_e] at hPtw_e
      refine ⟨P_tw, hPtw_e, fun z => ?_⟩
      have h1 := hPmid_ec z; have h2 := hPtw_ec z; have h3 := hqw_ec z; omega
    by_cases h1 : P_wG.fst = w₃
    · subst h1
      refine step P_wG.walk P_wG.isPath rfl (fun _ => Iff.rfl) (fun z => ?_)
      rw [endCount_singleton_eq]
      have hA : (if z = P_wG.snd then (1 : ℕ) else 0) = if P_wG.snd = z then 1 else 0 := by
        by_cases h : z = P_wG.snd; simp [h]; simp [h, Ne.symm h]
      have hB : (if z = P_wG.fst then (1 : ℕ) else 0) = if P_wG.fst = z then 1 else 0 := by
        by_cases h : z = P_wG.fst; simp [h]; simp [h, Ne.symm h]
      omega
    · have h2 : P_wG.snd = w₃ := hPwG_end.resolve_left h1
      subst h2
      refine step P_wG.walk.reverse P_wG.isPath.reverse
        (by ext e; simp)
        (fun z => by simp [Walk.support_reverse]) (fun z => ?_)
      rw [endCount_singleton_eq]
      have hA : (if z = P_wG.fst then (1 : ℕ) else 0) = if P_wG.fst = z then 1 else 0 := by
        by_cases h : z = P_wG.fst; simp [h]; simp [h, Ne.symm h]
      have hB : (if z = P_wG.snd then (1 : ℕ) else 0) = if P_wG.snd = z then 1 else 0 := by
        by_cases h : z = P_wG.snd; simp [h]; simp [h, Ne.symm h]
      omega
  obtain ⟨P_tw, hPtw_edge, hPtw_ec_comb⟩ := hPtw_ex
  rw [hPmid_edge] at hPtw_edge
  let L : List (PathPiece G) := P_tw :: L_sub
  have hdisj_L : PairwiseEdgeDisj L := by
    refine List.Pairwise.cons (fun Q hQ => ?_) hdisj_sub
    rw [Set.disjoint_left]; intro e hePtw heQ
    have heS : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hun_sub] at heS; rw [hPtw_edge] at hePtw
    rcases hePtw with (hePt | heq) | hePw
    · rcases heS with ⟨⟨e2, he2R, he2q⟩, _⟩ | (rfl | rfl | rfl | rfl)
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, he1P, he1q⟩
        have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPt_disj_rest R hR) he1P (this ▸ heR)
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
      · rw [hPtG_edge] at hePt; rcases hePt with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
    · exact c4_bridge_edges_disj huv hdeg_u hdeg_v hNu hNv (edgeUnion L_rest) heq (heS.imp (fun h => h.1) id)
    · rcases heS with ⟨⟨e2, he2R, he2q⟩, _⟩ | (rfl | rfl | rfl | rfl)
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, he1P, he1q⟩
        have : e1 = e2 := Sym2.map.injective Subtype.val_injective (he1q.trans he2q.symm)
        rcases Set.mem_iUnion₂.mp he2R with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hPw_disj_rest R hR) he1P (this ▸ heR)
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, _, he1q⟩
        have : u ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.1 hw
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
      · rw [hPwG_edge] at hePw; rcases hePw with ⟨e1, _, he1q⟩
        have : v ∈ Sym2.map Subtype.val e1 := by rw [he1q]; simp
        rw [Sym2.mem_map] at this; rcases this with ⟨w, _, hw⟩; exact w.2.2 hw
  have hcov_L : edgeUnion L = G.edgeSet := by
    ext e; rw [c4_edgeSet_eq huv hdeg_u hdeg_v hNu hNv hnt hnw ht₁₂ hw₁₂ e]
    have hL_un : edgeUnion L = P_tw.walk.toSubgraph.edgeSet ∪ edgeUnion L_sub := by ext x; simp [L, edgeUnion]
    rw [hL_un, hPtw_edge, hPtG_edge, hPwG_edge, hun_sub, ← hcl'.1.2, hun_all]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((⟨e', he', rfl⟩ | (rfl | rfl | rfl)) | ⟨e', he', rfl⟩) | (⟨⟨e', he', rfl⟩, hne⟩ | (rfl | rfl | rfl | rfl)))
      · left; exact ⟨⟨e', Or.inl (Or.inl he'), rfl⟩, fun h => hPt_no_e1 ⟨e', he', h⟩, fun h => hPt_no_e2 ⟨e', he', h⟩⟩
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; rfl
      · left; exact ⟨⟨e', Or.inl (Or.inr he'), rfl⟩, fun h => hPw_no_e1 ⟨e', he', h⟩, fun h => hPw_no_e2 ⟨e', he', h⟩⟩
      · push Not at hne; left; exact ⟨⟨e', Or.inr he', rfl⟩, hne.1, hne.2⟩
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
    · rintro (⟨⟨e', (he1 | he2) | heR, rfl⟩, hne1, hne2⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      · left; left; left; exact ⟨e', he1, rfl⟩
      · left; right; exact ⟨e', he2, rfl⟩
      · right; left; exact ⟨⟨e', heR, rfl⟩, by rintro (h | h); exact hne1 h; exact hne2 h⟩
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; rfl
      · left; left; right; left; rfl
      · left; left; right; right; left; rfl
      · left; left; right; right; right; rfl
  have hec_L_val : ∀ z : V, endCount L z = endCount [P_tw] z + endCount L_sub z := fun z => by
    rw [endCount_cons_add, endCount_singleton_eq]
  have hPtG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_tG] z.1 = endCount [P_t] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [Subtype.val_injective.eq_iff]
  have hPwG_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount [P_wG] z.1 = endCount [P_w] z := fun z => by
    rw [endCount_singleton_eq, endCount_singleton_eq, hPwG_fst, hPwG_snd]; simp [Subtype.val_injective.eq_iff]
  have hPtG_u : endCount [P_tG] u = 0 := by rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.1, P_t.snd.2.1]
  have hPtG_v : endCount [P_tG] v = 0 := by rw [endCount_singleton_eq, hPtG_fst, hPtG_snd]; simp [P_t.fst.2.2, P_t.snd.2.2]
  have hPwG_u : endCount [P_wG] u = 0 := by rw [endCount_singleton_eq, hPwG_fst, hPwG_snd]; simp [P_w.fst.2.1, P_w.snd.2.1]
  have hPwG_v : endCount [P_wG] v = 0 := by rw [endCount_singleton_eq, hPwG_fst, hPwG_snd]; simp [P_w.fst.2.2, P_w.snd.2.2]
  have hu0 : endCount L u = 0 := by
    have h1 := hPtw_ec_comb u; rw [if_neg ht3.1.symm, if_neg hw3.1.symm, hPtG_u, hPwG_u] at h1
    rw [hec_L_val u, hec_sub_u]; omega
  have hv0 : endCount L v = 0 := by
    have h1 := hPtw_ec_comb v; rw [if_neg ht3.2.symm, if_neg hw3.2.symm, hPtG_v, hPwG_v] at h1
    rw [hec_L_val v, hec_sub_v]; omega
  have hz_eq : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z := by
    intro z
    have h1 := hPtw_ec_comb z.1; have h2 := hec_all z; have h3 := hec_sub z
    have h4 := hPtG_ec z; have h5 := hPwG_ec z
    rw [hec_L_val z.1, h3]
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt, if_pos ht3_odd]; rw [if_pos hzt, if_neg hzw] at h1
      have hzt' : z = ⟨t₃, ht3⟩ := Subtype.ext hzt
      subst hzt'; omega
    · rw [if_neg hzt]
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw, if_pos hw3_odd]; rw [if_neg hzt, if_pos hzw] at h1
        have hzw' : z = ⟨w₃, hw3⟩ := Subtype.ext hzw
        subst hzw'; omega
      · rw [if_neg hzw]; rw [if_neg hzt, if_neg hzw] at h1; omega
  exact ⟨L, c4_finish_clean huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ ht3_odd hcl'
    hdisj_L hcov_L hu0 (Or.inl hv0) hz_eq, hu0, hv0, hz_eq⟩


end Section4

section Section4Helpers

open scoped Classical
open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions Erdos583.C3BPComponentAssembly Erdos583.C3HalfCleanMasterSkeleton Erdos583.C5HalfCleanCore

/-- Generalized component assembly: given an arbitrary clean decomposition `L_of c` on each
connected component `c` of `G` meeting its component budget, produces a clean decomposition `L`
of `G` preserving `endCount`, containing `liftInduce P` for every `P ∈ L_of c`, and meeting the
global `B₀` budget! -/
lemma c4_assemble_from_lists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₀ : Finset V) (_hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    (L_of : ∀ c : G.ConnectedComponent,
      List (PathPiece (G.induce {x : V | G.connectedComponentMk x = c})))
    (hL_clean : ∀ c : G.ConnectedComponent,
      IsCleanDecomp (G.induce {x : V | G.connectedComponentMk x = c}) (L_of c))
    (hL_bud : ∀ c : G.ConnectedComponent,
      let S_of := {x : V | G.connectedComponentMk x = c}
      let H_of := G.induce S_of
      let B₀_of : Finset S_of := Finset.univ.filter (fun x : S_of => x.1 ∈ B₀)
      2 * (B₀_of ∩ evenSupport H_of (L_of c)).card ≤
        B₀_of.card + (if IsExcFull H_of B₀_of then 1 else 0)) :
    let S_of (c : G.ConnectedComponent) : Set V := {x | G.connectedComponentMk x = c}
    let H_of (c : G.ConnectedComponent) := G.induce (S_of c)
    let B₀_of (c : G.ConnectedComponent) : Finset (S_of c) :=
      Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀)
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      (∀ (c : G.ConnectedComponent) (x : S_of c), endCount L x.1 = endCount (L_of c) x) ∧
      (∀ (c : G.ConnectedComponent) (P : PathPiece (H_of c)), P ∈ L_of c → liftInduce P ∈ L) ∧
      2 * (B₀ ∩ evenSupport G L).card ≤
        B₀.card + (Finset.univ.filter (fun c : G.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card := by
  classical
  let S_of (c : G.ConnectedComponent) : Set V := {x | G.connectedComponentMk x = c}
  let H_of (c : G.ConnectedComponent) := G.induce (S_of c)
  let B₀_of (c : G.ConnectedComponent) : Finset (S_of c) :=
    Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀)
  let cs : List G.ConnectedComponent := Finset.univ.toList
  have hnd : cs.Nodup := Finset.nodup_toList Finset.univ
  have hcomb := combine_component_lists cs hnd L_of (fun c _ => (hL_clean c).1.1)
  let L : List (PathPiece G) := (cs.map (fun c => (L_of c).map liftInduce)).flatten
  have hL_dec : IsPathListDecomp G L := by
    refine ⟨hcomb.2.1, ?_⟩
    rw [hcomb.2.2]
    ext e; simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, _, e', he', rfl⟩
      rw [(hL_clean c).1.2] at he'
      induction e' using Sym2.ind with | _ x y => exact he'
    · intro heG
      induction e using Sym2.ind with | _ x y =>
      let c := G.connectedComponentMk x
      have hyc : G.connectedComponentMk y = c := (ConnectedComponent.sound heG.reachable).symm
      refine ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), s(⟨x, rfl⟩, ⟨y, hyc⟩), ?_, by simp [Sym2.map_mk]⟩
      rw [(hL_clean c).1.2]; exact heG
  have hend_eq : ∀ (c : G.ConnectedComponent) (x : S_of c), endCount L x.1 = endCount (L_of c) x := by
    intro c x
    have hmap_ec : ∀ (c' : G.ConnectedComponent),
        endCount ((L_of c').map liftInduce) x.1 = if c' = c then endCount (L_of c) x else 0 := by
      intro c'
      by_cases hcc : c' = c
      · subst hcc; rw [if_pos rfl]
        have hgen : ∀ (M : List (PathPiece (H_of c'))),
            endCount (M.map liftInduce) x.1 = endCount M x := by
          intro M; induction M with
          | nil => rfl
          | cons P rest ih =>
            simp only [List.map_cons, endCount_cons]
            have h1 : (x.1 = (liftInduce P).fst ∨ x.1 = (liftInduce P).snd) ↔ (x = P.fst ∨ x = P.snd) := by
              simp [liftInduce, PathPiece.map, Subtype.ext_iff]
            simp [h1, ih]
        exact hgen (L_of c')
      · rw [if_neg hcc]
        have hgen : ∀ (M : List (PathPiece (H_of c'))), endCount (M.map liftInduce) x.1 = 0 := by
          intro M; induction M with
          | nil => rfl
          | cons P rest ih =>
            simp only [List.map_cons, endCount_cons, ih, add_zero]
            have hne1 : x.1 ≠ (liftInduce P).fst := fun h => by
              change x.1 = P.fst.1 at h
              exact hcc (P.fst.2.symm.trans (by rw [← h]; exact x.2))
            have hne2 : x.1 ≠ (liftInduce P).snd := fun h => by
              change x.1 = P.snd.1 at h
              exact hcc (P.snd.2.symm.trans (by rw [← h]; exact x.2))
            simp [hne1, hne2]
        exact hgen (L_of c')
    have hflat_ec : ∀ (ds : List G.ConnectedComponent), ds.Nodup →
        endCount (ds.map (fun c' => (L_of c').map liftInduce)).flatten x.1 =
        if c ∈ ds then endCount (L_of c) x else 0 := by
      intro ds hds; induction ds with
      | nil => simp [endCount]
      | cons d ds' ih =>
        have hnd' := List.nodup_cons.mp hds
        rw [List.map_cons, List.flatten_cons, endCount_append, hmap_ec d, ih hnd'.2]
        by_cases hdc : d = c
        · subst hdc; simp [hnd'.1]
        · simp [hdc, Ne.symm hdc]
    rw [hflat_ec cs hnd, if_pos (Finset.mem_toList.mpr (Finset.mem_univ c))]
  have hcl : IsCleanDecomp G L := by
    refine ⟨hL_dec, ?_, ?_⟩
    · intro x hx
      let c := G.connectedComponentMk x
      rw [hend_eq c ⟨x, rfl⟩]
      exact (hL_clean c).2.1 ⟨x, rfl⟩ (by rw [degree_induce_component c ⟨x, rfl⟩]; exact hx)
    · intro x hx
      let c := G.connectedComponentMk x
      rw [hend_eq c ⟨x, rfl⟩]
      exact (hL_clean c).2.2 ⟨x, rfl⟩ (by rw [degree_induce_component c ⟨x, rfl⟩]; exact hx)
  have hmem : ∀ (c : G.ConnectedComponent) (P : PathPiece (H_of c)), P ∈ L_of c → liftInduce P ∈ L := by
    intro c P hP
    rw [List.mem_flatten]
    exact ⟨(L_of c).map liftInduce, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩,
      List.mem_map.mpr ⟨P, hP, rfl⟩⟩
  have hbud : 2 * (B₀ ∩ evenSupport G L).card ≤
      B₀.card + (Finset.univ.filter (fun c : G.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card := by
    have hcard_split : ∀ (A : Finset V), A.card =
        ∑ c : G.ConnectedComponent, (Finset.univ.filter (fun x : S_of c => x.1 ∈ A)).card := by
      intro A
      have hbi : A = Finset.univ.biUnion (fun c : G.ConnectedComponent =>
          (Finset.univ.filter (fun x : S_of c => x.1 ∈ A)).image Subtype.val) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter, Subtype.exists]
        exact ⟨fun hv => ⟨G.connectedComponentMk v, v, rfl, hv, rfl⟩, fun ⟨_, _, _, hv, h⟩ => h ▸ hv⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => Finset.card_image_of_injective _ Subtype.val_injective
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x₂, _, hx⟩
        exact hne (x₁.2.symm.trans (by rw [← hx]; exact x₂.2))
    have hB0_sum : B₀.card = ∑ c : G.ConnectedComponent, (B₀_of c).card := hcard_split B₀
    have hS_sum : (B₀ ∩ evenSupport G L).card =
        ∑ c : G.ConnectedComponent, (B₀_of c ∩ evenSupport (H_of c) (L_of c)).card := by
      rw [hcard_split (B₀ ∩ evenSupport G L)]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext x
      simp only [B₀_of, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, mem_evenSupport]
      rw [degree_induce_component c x, hend_eq c x]
    rw [hB0_sum, hS_sum, Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => hL_bud c
  exact ⟨L, hcl, hend_eq, hmem, hbud⟩

/- ### 4.7 Universal Connectedness & Deg-2 Cut-Vertex Splitting Primitives -/


/-- Bridge any two `Fintype (H.neighborSet x)` instances on `H.degree x` in O(1) without `whnf`. -/
lemma degree_eq_fintype {W : Type*} (H : SimpleGraph W) (x : W)
    (i₁ i₂ : Fintype (H.neighborSet x)) :
    @SimpleGraph.degree W H x i₁ = @SimpleGraph.degree W H x i₂ := by
  cases Subsingleton.elim i₁ i₂; rfl

lemma even_degree_of_eq {W : Type*} (H : SimpleGraph W) (x : W)
    {i₁ i₂ : Fintype (H.neighborSet x)} {k : ℕ}
    (hk : @SimpleGraph.degree W H x i₁ = k) (hev : Even k) :
    Even (@SimpleGraph.degree W H x i₂) := by
  cases Subsingleton.elim i₁ i₂; rw [hk]; exact hev


end Section4Helpers

/- ## Section 5A: 3-Way Classification of Exceptional Components of `bpC4Graph` -/
section Section5AClassification

open Erdos583.C5HalfCleanCore
open scoped Classical

/-- If `s(a, b)` is the unique edge of `G` crossing from `A` to `Aᶜ`, then `s(a, b)` is a bridge. -/
private lemma not_reachable_deleteEdge_of_cut {V : Type*} {G : SimpleGraph V}
    {A : Set V} {a b : V} (haA : a ∈ A) (hbA : b ∉ A)
    (hcut : ∀ x y : V, G.Adj x y → x ∈ A → y ∉ A → x = a ∧ y = b) :
    ¬ (G.deleteEdges {s(a, b)}).Reachable a b := by
  rintro ⟨w⟩
  have hstay : ∀ {p q : V} (wp : (G.deleteEdges {s(a, b)}).Walk p q), p ∈ A → q ∈ A := by
    intro p q wp; induction wp with
    | nil => exact id
    | @cons p x q hpx wp' ih =>
      intro hpA; apply ih
      by_contra hxA
      have hG : G.Adj p x := hpx.1
      have hne : s(p, x) ≠ s(a, b) := fun h => by
        rw [SimpleGraph.deleteEdges_adj] at hpx; exact hpx.2 (by simpa using h)
      have ⟨h1, h2⟩ := hcut p x hG hpA hxA
      exact hne (by rw [h1, h2])
  exact hbA (hstay w haA)

/-- In `bpC4Graph`, a `K₃` component `c` avoiding `t₃, w₃` and containing `e₁` or `e₂`
forces `HasC1 G ∨ HasC5Deg2Any G`. -/
private lemma c4_k3_gives_C1_or_C5d2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (hK3 : C3BPReductions.IsK3 ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (ht3_out : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ ≠ c)
    (hw3_out : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ ≠ c)
    (he_in : (∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c) ∨
      (∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ = c)) :
    HasC1 G ∨ HasC5Deg2Any G := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let Sc : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let Hc := G'.induce Sc
  obtain ⟨hut₁, hut₂, _, hvw₁, hvw₂, _, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have hdeg2 : ∀ x : Sc, G.degree x.1.1 = 2 := fun x => by
    have hd := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ x.1
    have hxt : x.1.1 ≠ t₃ := fun h => ht3_out ht3_ne (by
      have hx_eq : x.1 = ⟨t₃, ht3_ne⟩ := Subtype.ext h; rw [← hx_eq]; exact x.2)
    have hxw : x.1.1 ≠ w₃ := fun h => hw3_out hw3_ne (by
      have hx_eq : x.1 = ⟨w₃, hw3_ne⟩ := Subtype.ext h; rw [← hx_eq]; exact x.2)
    change ((G'.degree x.1 + if x.1.1 = t₃ then 1 else 0) + if x.1.1 = w₃ then 1 else 0) = G.degree x.1.1 at hd
    rw [if_neg hxt, if_neg hxw, add_zero, add_zero, ← degree_induce_component c x] at hd
    have hK3d : Hc.degree x = 2 := by
      have := (degree_ge_of_isBPException (Or.inl ⟨hK3.1, hK3.2⟩) x).1 ⟨hK3.1, hK3.2⟩
      exact (degree_eq_fintype Hc x _ _).trans this
    rw [← hd, degree_eq_fintype Hc x _ _, hK3d]
  have h1_c_iff : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c ↔ G'.connectedComponentMk ⟨t₂, ht2_ne⟩ = c := by
    have hadj : G'.Adj ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ := Or.inr (Or.inl rfl)
    have hsound := ConnectedComponent.sound hadj.reachable
    exact ⟨fun h => hsound.symm.trans h, fun h => hsound.trans h⟩
  have h2_c_iff : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c ↔ G'.connectedComponentMk ⟨w₂, hw2_ne⟩ = c := by
    have hadj : G'.Adj ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ := Or.inr (Or.inr rfl)
    have hsound := ConnectedComponent.sound hadj.reachable
    exact ⟨fun h => hsound.symm.trans h, fun h => hsound.trans h⟩
  -- Helper for single virtual edge in `K₃` → `HasC1 G`!
  have single_gives_C1 : ∀ (a b : Sc), a ≠ b → ¬ G.Adj a.1.1 b.1.1 →
      (∀ x y : Sc, Hc.Adj x y → s(x, y) ≠ s(a, b) → G.Adj x.1.1 y.1.1) → HasC1 G := by
    intro a b hab hnab hreal
    have hc1 : ((Finset.univ.erase a).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK3.1]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hc1
    have hdm : d ∈ (Finset.univ.erase a).erase b := hd_eq ▸ Finset.mem_singleton_self d
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hdm
    have hda : G.Adj d.1.1 a.1.1 := hreal d a (hK3.2 d a hdm.2) (fun h => by
      have : d ∈ s(a, b) := h ▸ Sym2.mem_mk_left d a
      rcases Sym2.mem_iff.mp this with h' | h'; exact hdm.2 h'; exact hdm.1 h')
    have hdb : G.Adj d.1.1 b.1.1 := hreal d b (hK3.2 d b hdm.1) (fun h => by
      have : d ∈ s(a, b) := h ▸ Sym2.mem_mk_left d b
      rcases Sym2.mem_iff.mp this with h' | h'; exact hdm.2 h'; exact hdm.1 h')
    exact ⟨d.1.1, a.1.1, b.1.1, hdeg2 d, hda, hdb, fun h => hab (Subtype.ext (Subtype.ext h)), hnab⟩
  by_cases h1 : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c
  · let t1c : Sc := ⟨⟨t₁, ht1_ne⟩, h1⟩
    let t2c : Sc := ⟨⟨t₂, ht2_ne⟩, h1_c_iff.mp h1⟩
    have ht12c : t1c ≠ t2c := fun h => ht₁₂ (congrArg (fun k : Sc => k.1.1) h)
    by_cases h2 : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c
    · -- Both `e₁, e₂ ∈ c` on 3 vertices ⇒ common vertex `z` ⇒ `HasC5Deg2Any G`!
      right
      let w1c : Sc := ⟨⟨w₁, hw1_ne⟩, h2⟩
      let w2c : Sc := ⟨⟨w₂, hw2_ne⟩, h2_c_iff.mp h2⟩
      have hw12c : w1c ≠ w2c := fun h => hw₁₂ (congrArg (fun k : Sc => k.1.1) h)
      have hcomm : w1c = t1c ∨ w1c = t2c ∨ w2c = t1c ∨ w2c = t2c := by
        by_contra hnone; push Not at hnone
        have h4 : ({t1c, t2c, w1c, w2c} : Finset Sc).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [ht12c, hnone.1.symm, hnone.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hnone.2.1.symm, hnone.2.2.2.symm]),
            Finset.card_pair hw12c]
        have := Finset.card_le_univ ({t1c, t2c, w1c, w2c} : Finset Sc); rw [h4, hK3.1] at this; omega
      have mkC5 : ∀ z : Sc, (z = t1c ∨ z = t2c) → (z = w1c ∨ z = w2c) → HasC5Deg2Any G := by
        intro z hzt hzw
        have huz : G.Adj u z.1.1 := by rcases hzt with rfl | rfl; exact hut₁; exact hut₂
        have hvz : G.Adj v z.1.1 := by rcases hzw with rfl | rfl; exact hvw₁; exact hvw₂
        exact ⟨z.1.1, u, v, huz.symm, huv, hvz, hdeg2 z, hdeg_u, Or.inr hdeg_v⟩
      rcases hcomm with h | h | h | h
      · exact mkC5 w1c (Or.inl h) (Or.inl rfl)
      · exact mkC5 w1c (Or.inr h) (Or.inl rfl)
      · exact mkC5 w2c (Or.inl h) (Or.inr rfl)
      · exact mkC5 w2c (Or.inr h) (Or.inr rfl)
    · left
      exact single_gives_C1 t1c t2c ht12c hnt (fun x y hxy hne => by
        rcases hxy with hG | he1 | he2
        · exact hG
        · exfalso; apply hne; rcases Sym2.eq_iff.mp he1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (Subtype.ext ha), Subtype.ext (Subtype.ext hb)⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (Subtype.ext ha), Subtype.ext (Subtype.ext hb)⟩)
        · exfalso; rcases Sym2.eq_iff.mp he2 with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact h2 (by rw [show (⟨w₁, hw1_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2)
          · exact h2 (h2_c_iff.mpr (by rw [show (⟨w₂, hw2_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2)))
  · have h2 : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c := by
      rcases he_in with h | h; exact absurd (h ht1_ne) h1; exact h hw1_ne
    let w1c : Sc := ⟨⟨w₁, hw1_ne⟩, h2⟩
    let w2c : Sc := ⟨⟨w₂, hw2_ne⟩, h2_c_iff.mp h2⟩
    have hw12c : w1c ≠ w2c := fun h => hw₁₂ (congrArg (fun k : Sc => k.1.1) h)
    left
    exact single_gives_C1 w1c w2c hw12c hnw (fun x y hxy hne => by
      rcases hxy with hG | he1 | he2
      · exact hG
      · exfalso; rcases Sym2.eq_iff.mp he1 with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact h1 (by rw [show (⟨t₁, ht1_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2)
        · exact h1 (h1_c_iff.mpr (by rw [show (⟨t₂, ht2_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2))
      · exfalso; apply hne; rcases Sym2.eq_iff.mp he2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (Subtype.ext ha), Subtype.ext (Subtype.ext hb)⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (Subtype.ext ha), Subtype.ext (Subtype.ext hb)⟩))

/-- Unified `HasC3` killer for ANY `K₅` or `K₅ - e` component `c` containing `e₁` and avoiding `e₂`,
whenever `t₃ ∈ c → Even (G.degree t₃)` and `w₃ ∈ c → Even (G.degree w₃)`! -/
private lemma c4_k5_or_k5e_e1_only_gives_C3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (hK5_or : C5HalfCleanCore.IsK5 ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
        {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}) ∨
      C5HalfCleanCore.IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
        {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (ht1_in : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c)
    (hw1_out : ∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ ≠ c)
    (ht3_ev : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ = c → Even (G.degree t₃))
    (hw3_ev : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ = c → Even (G.degree w₃)) :
    HasC3 G := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let Sc : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let Hc := G'.induce Sc
  obtain ⟨hut₁, hut₂, _, _, _, _, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have h1_c_iff : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c ↔ G'.connectedComponentMk ⟨t₂, ht2_ne⟩ = c := by
    have hsound := ConnectedComponent.sound (show G'.Adj ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ from Or.inr (Or.inl rfl)).reachable
    exact ⟨fun h => hsound.symm.trans h, fun h => hsound.trans h⟩
  have h2_c_iff : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c ↔ G'.connectedComponentMk ⟨w₂, hw2_ne⟩ = c := by
    have hsound := ConnectedComponent.sound (show G'.Adj ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ from Or.inr (Or.inr rfl)).reachable
    exact ⟨fun h => hsound.symm.trans h, fun h => hsound.trans h⟩
  let t1c : Sc := ⟨⟨t₁, ht1_ne⟩, ht1_in ht1_ne⟩
  let t2c : Sc := ⟨⟨t₂, ht2_ne⟩, h1_c_iff.mp (ht1_in ht1_ne)⟩
  have ht12c : t1c ≠ t2c := fun h => ht₁₂ (congrArg (fun k : Sc => k.1.1) h)
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  -- Every degree-4 vertex of `Hc` is neither `t₃` nor `w₃`, hence has `G.degree = 4` and is adjacent to all other vertices of `Hc`!
  have hcard5 : Fintype.card Sc = 5 := hK5_or.elim (fun h => h.1) (fun h => h.1)
  have hex_pq : ∃ p p' q : Sc, p ≠ p' ∧ q ≠ p ∧ q ≠ p' ∧
      s(p, p') = s(t1c, t2c) ∧ Hc.degree p = 4 ∧ Hc.degree q = 4 ∧
      (∀ y : Sc, y ≠ p → Hc.Adj p y) ∧ (∀ y : Sc, y ≠ q → Hc.Adj q y) := by
    rcases hK5_or with hK5 | hK5e
    · have hd4 : ∀ x : Sc, Hc.degree x = 4 := fun x =>
        (degree_eq_fintype Hc x _ _).trans ((degree_ge_of_isBPException (Or.inr (Or.inl ⟨hK5.1, hK5.2⟩)) x).2.1 ⟨hK5.1, hK5.2⟩)
      have hc3 : ((Finset.univ.erase t1c).erase t2c).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht12c.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
      obtain ⟨q, hqm⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t1c).erase t2c).card)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hqm
      exact ⟨t1c, t2c, q, ht12c, hqm.2, hqm.1, rfl, hd4 t1c, hd4 q,
        fun y hy => hK5.2 t1c y hy.symm, fun y hy => hK5.2 q y hy.symm⟩
    · obtain ⟨hc5, a, b, hab, hadj⟩ := hK5e
      have hdeg := isK5MinusE_degree hc5 hab hadj
      have hd_eq : ∀ x : Sc, Hc.degree x = if x = a ∨ x = b then 3 else 4 := fun x =>
        (degree_eq_fintype Hc x _ _).trans (hdeg x)
      have ht12_not_ab : s(t1c, t2c) ≠ s(a, b) := (hadj t1c t2c ht12c).mp (Or.inr (Or.inl rfl))
      have hp_ex : ∃ p p' : Sc, p ≠ p' ∧ s(p, p') = s(t1c, t2c) ∧ p ≠ a ∧ p ≠ b := by
        by_cases h1 : t1c ≠ a ∧ t1c ≠ b
        · exact ⟨t1c, t2c, ht12c, rfl, h1.1, h1.2⟩
        · by_cases h2 : t2c ≠ a ∧ t2c ≠ b
          · exact ⟨t2c, t1c, ht12c.symm, Sym2.eq_swap, h2.1, h2.2⟩
          · exfalso
            have h1' : t1c = a ∨ t1c = b := by by_contra hn; push Not at hn; exact h1 hn
            have h2' : t2c = a ∨ t2c = b := by by_contra hn; push Not at hn; exact h2 hn
            rcases h1' with rfl | rfl <;> rcases h2' with h | h
            · exact ht12c h.symm
            · exact ht12_not_ab (by rw [h])
            · exact ht12_not_ab (by rw [h, Sym2.eq_swap])
            · exact ht12c h.symm
      obtain ⟨p, p', hpp', hpp'_eq, hpa, hpb⟩ := hp_ex
      have h3c : ((Finset.univ.erase a).erase b).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc5]
      have h2c : (((Finset.univ.erase a).erase b).erase p).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpb, Finset.mem_erase.mpr ⟨hpa, Finset.mem_univ _⟩⟩), h3c]
      have h1_pos : 0 < ((((Finset.univ.erase a).erase b).erase p).erase p').card := by
        by_cases hp'm : p' ∈ ((Finset.univ.erase a).erase b).erase p
        · rw [Finset.card_erase_of_mem hp'm, h2c]; omega
        · rw [Finset.erase_eq_of_notMem hp'm, h2c]; omega
      obtain ⟨q, hqm⟩ := Finset.card_pos.mp h1_pos
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hqm
      have hnp : ∀ x y : Sc, x ≠ a → x ≠ b → x ≠ y → Hc.Adj x y := fun x y hxa hxb hxy =>
        (hadj x y hxy).mpr (fun heq => by
          have : x ∈ s(a, b) := heq ▸ Sym2.mem_mk_left x y
          rcases Sym2.mem_iff.mp this with h | h; exact hxa h; exact hxb h)
      exact ⟨p, p', q, hpp', hqm.2.1, hqm.1, hpp'_eq,
        by rw [hd_eq p, if_neg (not_or.mpr ⟨hpa, hpb⟩)],
        by rw [hd_eq q, if_neg (not_or.mpr ⟨hqm.2.2.2, hqm.2.2.1⟩)],
        fun y hy => hnp p y hpa hpb hy.symm,
        fun y hy => hnp q y hqm.2.2.2 hqm.2.2.1 hy.symm⟩
  obtain ⟨p, p', q, hpp', hqp, hqp', hpp'_eq, hdp4, hdq4, hadj_p, hadj_q⟩ := hex_pq
  have hdeg4_G : ∀ x : Sc, Hc.degree x = 4 → G.degree x.1.1 = 4 := by
    intro x hdx4
    have hxt : x.1.1 ≠ t₃ := by
      intro h; have hev := ht3_ev ht3_ne (by rw [show (⟨t₃, ht3_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext h.symm]; exact x.2)
      have hd := hdeg_G' x.1
      change ((G'.degree x.1 + if x.1.1 = t₃ then 1 else 0) + if x.1.1 = w₃ then 1 else 0) = G.degree x.1.1 at hd
      rw [if_pos h, if_neg (h ▸ htw), add_zero, ← degree_induce_component c x, hdx4] at hd
      rw [← h, ← hd] at hev; exact absurd hev (by decide)
    have hxw : x.1.1 ≠ w₃ := by
      intro h; have hev := hw3_ev hw3_ne (by rw [show (⟨w₃, hw3_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext h.symm]; exact x.2)
      have hd := hdeg_G' x.1
      change ((G'.degree x.1 + if x.1.1 = t₃ then 1 else 0) + if x.1.1 = w₃ then 1 else 0) = G.degree x.1.1 at hd
      rw [if_neg (h ▸ htw.symm), if_pos h, add_zero, ← degree_induce_component c x, hdx4] at hd
      rw [← h, ← hd] at hev; exact absurd hev (by decide)
    have hd := hdeg_G' x.1
    change ((G'.degree x.1 + if x.1.1 = t₃ then 1 else 0) + if x.1.1 = w₃ then 1 else 0) = G.degree x.1.1 at hd
    rw [if_neg hxt, if_neg hxw, add_zero, add_zero, ← degree_induce_component c x, hdx4] at hd; exact hd.symm
  have hreal_Hc : ∀ x y : Sc, Hc.Adj x y → s(x, y) ≠ s(p, p') → G.Adj x.1.1 y.1.1 := by
    intro x y hxy hne; rcases hxy with hG | he1 | he2
    · exact hG
    · exfalso; apply hne; rw [hpp'_eq]
      rcases Sym2.eq_iff.mp he1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (Subtype.ext ha), Subtype.ext (Subtype.ext hb)⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (Subtype.ext ha), Subtype.ext (Subtype.ext hb)⟩)
    · exfalso; rcases Sym2.eq_iff.mp he2 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hw1_out hw1_ne (by rw [show (⟨w₁, hw1_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2)
      · exact hw1_out hw1_ne (h2_c_iff.mpr (by rw [show (⟨w₂, hw2_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2))
  have h2c : (((Finset.univ.erase p).erase p').erase q).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqp', Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpp'.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
  obtain ⟨r₁, r₂, hr12, hr_eq⟩ := Finset.card_eq_two.mp h2c
  have hr1m : r₁ ∈ ((Finset.univ.erase p).erase p').erase q := hr_eq ▸ Finset.mem_insert_self r₁ {r₂}
  have hr2m : r₂ ∈ ((Finset.univ.erase p).erase p').erase q := hr_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr1m hr2m
  have hfinj : Function.Injective (fun x : Sc => x.1.1) := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hne_pp' : ∀ x y : Sc, (x ≠ p ∧ x ≠ p') ∨ (y ≠ p ∧ y ≠ p') → s(x, y) ≠ s(p, p') := by
    intro x y h heq
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ha
    · exact h2 hb
    · exact h2 ha
    · exact h1 hb
  have hpu : G.Adj p.1.1 u := by
    have : p ∈ s(t1c, t2c) := hpp'_eq ▸ Sym2.mem_mk_left p p'
    rcases Sym2.mem_iff.mp this with h | h <;> rw [h]; exact hut₁.symm; exact hut₂.symm
  have hpq : G.Adj p.1.1 q.1.1 := hreal_Hc p q (hadj_p q hqp) (hne_pp' p q (Or.inr ⟨hqp, hqp'⟩))
  have hNp : G.neighborFinset p.1.1 = {q.1.1, r₁.1.1, r₂.1.1, u} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr hpq
      · exact (mem_neighborFinset G _ _).mpr (hreal_Hc p r₁ (hadj_p r₁ hr1m.2.2) (hne_pp' p r₁ (Or.inr ⟨hr1m.2.2, hr1m.2.1⟩)))
      · exact (mem_neighborFinset G _ _).mpr (hreal_Hc p r₂ (hadj_p r₂ hr2m.2.2) (hne_pp' p r₂ (Or.inr ⟨hr2m.2.2, hr2m.2.1⟩)))
      · exact (mem_neighborFinset G _ _).mpr hpu
    · rw [G.card_neighborFinset_eq_degree, hdeg4_G p hdp4,
        Finset.card_insert_of_notMem (by simp [hfinj.eq_iff, hr1m.1.symm, hr2m.1.symm, q.1.2.1]),
        Finset.card_insert_of_notMem (by simp [hfinj.eq_iff, hr12, r₁.1.2.1]),
        Finset.card_pair r₂.1.2.1]
  have hNq : G.neighborFinset q.1.1 = {p.1.1, r₁.1.1, r₂.1.1, p'.1.1} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr hpq.symm
      · exact (mem_neighborFinset G _ _).mpr (hreal_Hc q r₁ (hadj_q r₁ hr1m.1) (hne_pp' q r₁ (Or.inl ⟨hqp, hqp'⟩)))
      · exact (mem_neighborFinset G _ _).mpr (hreal_Hc q r₂ (hadj_q r₂ hr2m.1) (hne_pp' q r₂ (Or.inl ⟨hqp, hqp'⟩)))
      · exact (mem_neighborFinset G _ _).mpr (hreal_Hc q p' (hadj_q p' hqp'.symm) (hne_pp' q p' (Or.inl ⟨hqp, hqp'⟩)))
    · rw [G.card_neighborFinset_eq_degree, hdeg4_G q hdq4,
        Finset.card_insert_of_notMem (by simp [hfinj.eq_iff, hr1m.2.2.symm, hr2m.2.2.symm, hpp']),
        Finset.card_insert_of_notMem (by simp [hfinj.eq_iff, hr12, hr1m.2.1]),
        Finset.card_pair (fun h => hr2m.2.1 (hfinj h))]
  exact ⟨p.1.1, q.1.1, r₁.1.1, r₂.1.1, u, p'.1.1, hpq, hdeg4_G p hdp4, hdeg4_G q hdq4,
    fun h => hr12 (hfinj h), p'.1.2.1.symm, hNp, hNq⟩

/-- A `K₅ - e` component `c` containing ONLY `{t₃, w₃}` (both even in `G`, avoiding `e₁, e₂`)
forces `HasC3 G` (`p = t₃`, `q = s₀`)! -/
private lemma c4_k5e_t3_w3_only_gives_C3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (hK5e : C5HalfCleanCore.IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (ht3_ev : Even (G.degree t₃)) (hw3_ev : Even (G.degree w₃))
    (ht3_in : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ = c)
    (hw3_in : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ = c)
    (ht1_out : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ ≠ c)
    (hw1_out : ∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ ≠ c) :
    HasC3 G := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let Sc : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let Hc := G'.induce Sc
  obtain ⟨_, _, hut₃, _, _, _, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have h1_c_iff : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c ↔ G'.connectedComponentMk ⟨t₂, ht2_ne⟩ = c := by
    have hsound := ConnectedComponent.sound (show G'.Adj ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ from Or.inr (Or.inl rfl)).reachable
    exact ⟨fun h => hsound.symm.trans h, fun h => hsound.trans h⟩
  have h2_c_iff : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c ↔ G'.connectedComponentMk ⟨w₂, hw2_ne⟩ = c := by
    have hsound := ConnectedComponent.sound (show G'.Adj ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ from Or.inr (Or.inr rfl)).reachable
    exact ⟨fun h => hsound.symm.trans h, fun h => hsound.trans h⟩
  obtain ⟨hcard5, a, b, hab, hadj⟩ := hK5e
  have hdeg := isK5MinusE_degree hcard5 hab hadj
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  let t3c : Sc := ⟨⟨t₃, ht3_ne⟩, ht3_in ht3_ne⟩
  let w3c : Sc := ⟨⟨w₃, hw3_ne⟩, hw3_in hw3_ne⟩
  have ht3w3c : t3c ≠ w3c := fun h => htw (congrArg (fun k : Sc => k.1.1) h)
  have ht3_ab : t3c = a ∨ t3c = b := by
    by_contra h; have hd := hdeg t3c; rw [if_neg h] at hd
    have h1 := hdeg_G' t3c.1
    change ((G'.degree t3c.1 + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at h1
    rw [if_pos rfl, if_neg htw, add_zero, ← degree_induce_component c t3c, (degree_eq_fintype Hc t3c _ _).trans hd] at h1
    rw [← h1] at ht3_ev; exact absurd ht3_ev (by decide)
  have hw3_ab : w3c = a ∨ w3c = b := by
    by_contra h; have hd := hdeg w3c; rw [if_neg h] at hd
    have h1 := hdeg_G' w3c.1
    change ((G'.degree w3c.1 + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at h1
    rw [if_neg htw.symm, if_pos rfl, add_zero, ← degree_induce_component c w3c, (degree_eq_fintype Hc w3c _ _).trans hd] at h1
    rw [← h1] at hw3_ev; exact absurd hw3_ev (by decide)
  have hsab_eq : s(t3c, w3c) = s(a, b) := by
    rcases ht3_ab with h1 | h1 <;> rcases hw3_ab with h2 | h2
    · exact absurd (h1.trans h2.symm) ht3w3c
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) ht3w3c
  have hreal_all : ∀ x y : Sc, Hc.Adj x y → G.Adj x.1.1 y.1.1 := by
    intro x y hxy; rcases hxy with hG | he1 | he2
    · exact hG
    · exfalso; rcases Sym2.eq_iff.mp he1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact ht1_out ht1_ne (by rw [show (⟨t₁, ht1_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2)
      · exact ht1_out ht1_ne (h1_c_iff.mpr (by rw [show (⟨t₂, ht2_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2))
    · exfalso; rcases Sym2.eq_iff.mp he2 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hw1_out hw1_ne (by rw [show (⟨w₁, hw1_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2)
      · exact hw1_out hw1_ne (h2_c_iff.mpr (by rw [show (⟨w₂, hw2_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 from Subtype.ext ha.symm]; exact x.2))
  have h3c : ((Finset.univ.erase t3c).erase w3c).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht3w3c.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
  obtain ⟨s₀, hs0m⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t3c).erase w3c).card)
  have h2c : (((Finset.univ.erase t3c).erase w3c).erase s₀).card = 2 := by rw [Finset.card_erase_of_mem hs0m, h3c]
  obtain ⟨s₁, z₀, hs1z, h2eq⟩ := Finset.card_eq_two.mp h2c
  have hs1m : s₁ ∈ (((Finset.univ.erase t3c).erase w3c).erase s₀) := h2eq ▸ Finset.mem_insert_self s₁ {z₀}
  have hz0m : z₀ ∈ (((Finset.univ.erase t3c).erase w3c).erase s₀) := h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₀)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs0m hs1m hz0m
  have hfinj : Function.Injective (fun x : Sc => x.1.1) := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hadj_ev : ∀ x y : Sc, x ≠ t3c → x ≠ w3c → x ≠ y → G.Adj x.1.1 y.1.1 := fun x y hxt hxw hxy =>
    hreal_all x y ((hadj x y hxy).mpr (by
      rw [← hsab_eq]; intro heq; have : x ∈ s(t3c, w3c) := heq ▸ Sym2.mem_mk_left x y
      rcases Sym2.mem_iff.mp this with h | h; exact hxt h; exact hxw h))
  have hdeg_t3 : G.degree t₃ = 4 := by
    have h1 := hdeg_G' t3c.1
    change ((G'.degree t3c.1 + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at h1
    have h3 : Hc.degree t3c = 3 := (degree_eq_fintype Hc t3c _ _).trans (by rw [hdeg t3c, if_pos ht3_ab])
    rw [if_pos rfl, if_neg htw, add_zero, ← degree_induce_component c t3c, h3] at h1; exact h1.symm
  have hdeg_s0 : G.degree s₀.1.1 = 4 := by
    have h1 := hdeg_G' s₀.1
    change ((G'.degree s₀.1 + if s₀.1.1 = t₃ then 1 else 0) + if s₀.1.1 = w₃ then 1 else 0) = G.degree s₀.1.1 at h1
    have hnotab : ¬(s₀ = a ∨ s₀ = b) := by
      intro h; have : s₀ ∈ s(t3c, w3c) := hsab_eq.symm ▸ (h.elim (fun h' => h' ▸ Sym2.mem_mk_left _ _) (fun h' => h' ▸ Sym2.mem_mk_right _ _))
      rcases Sym2.mem_iff.mp this with h' | h'; exact hs0m.2 h'; exact hs0m.1 h'
    have h4 : Hc.degree s₀ = 4 := (degree_eq_fintype Hc s₀ _ _).trans (by rw [hdeg s₀, if_neg hnotab])
    rw [if_neg (fun h => hs0m.2 (hfinj h)), if_neg (fun h => hs0m.1 (hfinj h)), add_zero, add_zero,
      ← degree_induce_component c s₀, h4] at h1; exact h1.symm
  have ht3s0 : G.Adj t₃ s₀.1.1 := (hadj_ev s₀ t3c hs0m.2 hs0m.1 hs0m.2).symm
  have hNt3 : G.neighborFinset t₃ = {s₀.1.1, s₁.1.1, z₀.1.1, u} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr ht3s0
      · exact (mem_neighborFinset G _ _).mpr (hadj_ev s₁ t3c hs1m.2.2 hs1m.2.1 hs1m.2.2).symm
      · exact (mem_neighborFinset G _ _).mpr (hadj_ev z₀ t3c hz0m.2.2 hz0m.2.1 hz0m.2.2).symm
      · exact (mem_neighborFinset G _ _).mpr hut₃.symm
    · rw [G.card_neighborFinset_eq_degree, hdeg_t3,
        Finset.card_insert_of_notMem (by simp [hfinj.eq_iff, hs1m.1.symm, hz0m.1.symm, s₀.1.2.1]),
        Finset.card_insert_of_notMem (by simp [hfinj.eq_iff, hs1z, s₁.1.2.1]),
        Finset.card_pair z₀.1.2.1]
  have hNs0 : G.neighborFinset s₀.1.1 = {t₃, s₁.1.1, z₀.1.1, w₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr ht3s0.symm
      · exact (mem_neighborFinset G _ _).mpr (hadj_ev s₀ s₁ hs0m.2 hs0m.1 hs1m.1.symm)
      · exact (mem_neighborFinset G _ _).mpr (hadj_ev s₀ z₀ hs0m.2 hs0m.1 hz0m.1.symm)
      · exact (mem_neighborFinset G _ _).mpr (hadj_ev s₀ w3c hs0m.2 hs0m.1 hs0m.1)
    · rw [G.card_neighborFinset_eq_degree, hdeg_s0,
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hs1m.2.2 (hfinj h.symm), fun h => hz0m.2.2 (hfinj h.symm), htw⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hs1z (hfinj h), fun h => hs1m.2.1 (hfinj h)⟩),
        Finset.card_pair (fun h => hz0m.2.1 (hfinj h))]
  exact ⟨t₃, s₀.1.1, s₁.1.1, z₀.1.1, u, w₃, ht3s0, hdeg_t3, hdeg_s0,
    fun h => hs1z (hfinj h), hw3_ne.1.symm, hNt3, hNs0⟩

/-- **Complete 3-Way Classification of Exceptional Components of `bpC4Graph` (`c4_exc_comp_class`):**
Under `hconn, hnC1, hnC2, hnC5d2, hnC3`, EVERY connected component `c` of `bpC4Graph` with
`IsBPException (H_of c)` satisfies one of ONLY THREE types:
1. `t₃ ∈ c ∧ Odd (G.degree t₃)` (unique `c_t`), OR
2. `w₃ ∈ c ∧ Odd (G.degree w₃)` (unique `c_w`), OR
3. `t₁ ∈ c ∧ w₁ ∈ c ∧ ¬ IsK3 (H_of c)` (unique `c_12`, `K₅` or `K₅ - e`).
Hence there are AT MOST 3 exceptional components in `bpC4Graph`! -/
lemma c4_exc_comp_class {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hnC1 : ¬ HasC1 G) (hnC2 : ¬ HasC2 G) (hnC5d2 : ¬ HasC5Deg2Any G) (hnC3 : ¬ HasC3 G)
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (hexc : IsBPException ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c})) :
    (∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ = c ∧ Odd (G.degree t₃)) ∨
    (∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ = c ∧ Odd (G.degree w₃)) ∨
    ((∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c) ∧
     (∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ = c) ∧
     ¬ C3BPReductions.IsK3 ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c})) := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let Sc : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let Hc := G'.induce Sc
  let S : Set V := {z : V | ∃ hz : z ≠ u ∧ z ≠ v, G'.connectedComponentMk ⟨z, hz⟩ = c}
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have huS : u ∉ S := fun ⟨h, _⟩ => h.1 rfl
  have hvS : v ∉ S := fun ⟨h, _⟩ => h.2 rfl
  have h1_c_iff : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c ↔ G'.connectedComponentMk ⟨t₂, ht2_ne⟩ = c := by
    have hsound := ConnectedComponent.sound (show G'.Adj ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ from Or.inr (Or.inl rfl)).reachable
    exact ⟨fun h => hsound.symm.trans h, fun h => hsound.trans h⟩
  have h2_c_iff : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c ↔ G'.connectedComponentMk ⟨w₂, hw2_ne⟩ = c := by
    have hsound := ConnectedComponent.sound (show G'.Adj ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ from Or.inr (Or.inr rfl)).reachable
    exact ⟨fun h => hsound.symm.trans h, fun h => hsound.trans h⟩
  by_cases hT1 : G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c ∧ Odd (G.degree t₃)
  · exact Or.inl (fun _ => hT1)
  by_cases hT2 : G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c ∧ Odd (G.degree w₃)
  · exact Or.inr (Or.inl (fun _ => hT2))
  have ht3_ev : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, G'.connectedComponentMk ⟨t₃, ht3⟩ = c → Even (G.degree t₃) := fun _ h =>
    Nat.not_odd_iff_even.mp (fun ho => hT1 ⟨h, ho⟩)
  have hw3_ev : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, G'.connectedComponentMk ⟨w₃, hw3⟩ = c → Even (G.degree w₃) := fun _ h =>
    Nat.not_odd_iff_even.mp (fun ho => hT2 ⟨h, ho⟩)
  have hexc5 : C5HalfCleanCore.IsExcGraph Hc := isBPException_iff_c5IsExcGraph.mp hexc
  -- Helper: crossing edges leaving `S` MUST hit `{u, v}`!
  have hcross_uv : ∀ x y : V, G.Adj x y → x ∈ S → y ∉ S →
      (y = u ∧ (x = t₁ ∨ x = t₂ ∨ x = t₃)) ∨ (y = v ∧ (x = w₁ ∨ x = w₂ ∨ x = w₃)) := by
    intro x y hxy hxS hyS
    by_cases hyu : y = u
    · left; refine ⟨hyu, ?_⟩
      have hx : x ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u x).mpr (hyu ▸ hxy.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hxS hvS
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    by_cases hyv : y = v
    · right; refine ⟨hyv, ?_⟩
      have hx : x ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v x).mpr (hyv ▸ hxy.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hxS huS
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exfalso; rcases hxS with ⟨hx_ne, hx_c⟩
      exact hyS ⟨⟨hyu, hyv⟩, (ConnectedComponent.sound (show G'.Adj ⟨x, hx_ne⟩ ⟨y, hyu, hyv⟩ from Or.inl hxy).reachable).symm.trans hx_c⟩
  -- Helper: `K₃` or `K₅` cannot contain `t₃` or `w₃` (since even in `G` ⇒ odd in `Hc`)!
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  have hno_t3_of_evH : (∀ x : Sc, Even (Hc.degree x)) → G'.connectedComponentMk ⟨t₃, ht3_ne⟩ ≠ c := by
    intro hall h
    have hevG := ht3_ev ht3_ne h
    have hevH := hall ⟨⟨t₃, ht3_ne⟩, h⟩
    have hd := hdeg_G' ⟨t₃, ht3_ne⟩
    change ((G'.degree ⟨t₃, ht3_ne⟩ + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at hd
    rw [if_pos rfl, if_neg htw, add_zero, ← degree_induce_component c ⟨⟨t₃, ht3_ne⟩, h⟩] at hd
    have hEq : (G'.induce {z | G'.connectedComponentMk z = c}).degree ⟨⟨t₃, ht3_ne⟩, h⟩ =
        Hc.degree ⟨⟨t₃, ht3_ne⟩, h⟩ := degree_eq_fintype Hc ⟨⟨t₃, ht3_ne⟩, h⟩ _ _
    rw [hEq] at hd
    obtain ⟨k, hk⟩ := hevG; obtain ⟨m, hm⟩ := hevH; omega
  have hno_w3_of_evH : (∀ x : Sc, Even (Hc.degree x)) → G'.connectedComponentMk ⟨w₃, hw3_ne⟩ ≠ c := by
    intro hall h
    have hevG := hw3_ev hw3_ne h
    have hevH := hall ⟨⟨w₃, hw3_ne⟩, h⟩
    have hd := hdeg_G' ⟨w₃, hw3_ne⟩
    change ((G'.degree ⟨w₃, hw3_ne⟩ + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at hd
    rw [if_neg htw.symm, if_pos rfl, add_zero, ← degree_induce_component c ⟨⟨w₃, hw3_ne⟩, h⟩] at hd
    have hEq : (G'.induce {z | G'.connectedComponentMk z = c}).degree ⟨⟨w₃, hw3_ne⟩, h⟩ =
        Hc.degree ⟨⟨w₃, hw3_ne⟩, h⟩ := degree_eq_fintype Hc ⟨⟨w₃, hw3_ne⟩, h⟩ _ _
    rw [hEq] at hd
    obtain ⟨k, hk⟩ := hevG; obtain ⟨m, hm⟩ := hevH; omega
  -- Check `e₁ ∈ c` and `e₂ ∈ c`:
  by_cases he1 : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c
  · by_cases he2 : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c
    · -- Both `e₁, e₂ ∈ c`: rule out `K₃`, return Type 3!
      refine Or.inr (Or.inr ⟨fun _ => he1, fun _ => he2, fun hK3 => ?_⟩)
      have hall_ev : ∀ x : Sc, Even (Hc.degree x) := fun x => by
        have hd := (degree_ge_of_isBPException (Or.inl ⟨hK3.1, hK3.2⟩) x).1 ⟨hK3.1, hK3.2⟩
        exact even_degree_of_eq Hc x hd ⟨1, rfl⟩
      rcases c4_k3_gives_C1_or_C5d2 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ c hK3
          (fun _ => hno_t3_of_evH hall_ev) (fun _ => hno_w3_of_evH hall_ev) (Or.inl (fun _ => he1)) with hC1 | hC5
      · exact hnC1 hC1
      · exact hnC5d2 hC5
    · -- `e₁ ∈ c`, `e₂ ∉ c`:
      exfalso
      rcases hexc5 with hK3 | hK5 | hK5e
      · have hall_ev : ∀ x : Sc, Even (Hc.degree x) := fun x => by
          have hd := (degree_ge_of_isBPException (Or.inl ⟨hK3.1, hK3.2⟩) x).1 ⟨hK3.1, hK3.2⟩
          exact even_degree_of_eq Hc x hd ⟨1, rfl⟩
        rcases c4_k3_gives_C1_or_C5d2 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ c hK3
            (fun _ => hno_t3_of_evH hall_ev) (fun _ => hno_w3_of_evH hall_ev) (Or.inl (fun _ => he1)) with hC1 | hC5
        · exact hnC1 hC1
        · exact hnC5d2 hC5
      · exact hnC3 (c4_k5_or_k5e_e1_only_gives_C3 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ c
          (Or.inl hK5) (fun _ => he1) (fun _ => he2) ht3_ev hw3_ev)
      · exact hnC3 (c4_k5_or_k5e_e1_only_gives_C3 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ c
          (Or.inr hK5e) (fun _ => he1) (fun _ => he2) ht3_ev hw3_ev)
  · by_cases he2 : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c
    · -- `e₂ ∈ c`, `e₁ ∉ c`: symmetric via swapping `(u, t₁, t₂, t₃) ↔ (v, w₁, w₂, w₃)`!
      exfalso
      rcases hexc5 with hK3 | hK5 | hK5e
      · have hall_ev : ∀ x : Sc, Even (Hc.degree x) := fun x => by
          have hd := (degree_ge_of_isBPException (Or.inl ⟨hK3.1, hK3.2⟩) x).1 ⟨hK3.1, hK3.2⟩
          exact even_degree_of_eq Hc x hd ⟨1, rfl⟩
        rcases c4_k3_gives_C1_or_C5d2 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ c hK3
            (fun _ => hno_t3_of_evH hall_ev) (fun _ => hno_w3_of_evH hall_ev) (Or.inr (fun _ => he2)) with hC1 | hC5
        · exact hnC1 hC1
        · exact hnC5d2 hC5
      all_goals
        let G'_sw := bpC4Graph G v u w₁ w₂ t₁ t₂ hw₁₂ ht₁₂
        let eSw : {z : V // z ≠ u ∧ z ≠ v} ≃ {z : V // z ≠ v ∧ z ≠ u} :=
          { toFun := fun z => ⟨z.1, z.2.2, z.2.1⟩
            invFun := fun z => ⟨z.1, z.2.2, z.2.1⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        let hSw_iso : G' ≃g G'_sw :=
          { toEquiv := eSw
            map_rel_iff' := fun {a b} => by
              change (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(w₁, w₂) ∨ s(a.1, b.1) = s(t₁, t₂)) ↔
                (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(t₁, t₂) ∨ s(a.1, b.1) = s(w₁, w₂))
              exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
                fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩ }
        let c_sw : G'_sw.ConnectedComponent := G'_sw.connectedComponentMk (hSw_iso ⟨w₁, hw1_ne⟩)
        have hcomp_iff : ∀ x : {z : V // z ≠ u ∧ z ≠ v},
            G'_sw.connectedComponentMk (hSw_iso x) = c_sw ↔ G'.connectedComponentMk x = c := fun x => by
          rw [← he2]
          exact ⟨fun h => ConnectedComponent.sound (hSw_iso.reachable_iff.mp (ConnectedComponent.exact h)),
            fun h => ConnectedComponent.sound (hSw_iso.reachable_iff.mpr (ConnectedComponent.exact h))⟩
        have hHc_iso : Hc ≃g G'_sw.induce {x | G'_sw.connectedComponentMk x = c_sw} :=
          { toEquiv :=
              { toFun := fun x => ⟨hSw_iso x.1, (hcomp_iff x.1).mpr x.2⟩
                invFun := fun y => ⟨hSw_iso.symm y.1, (hcomp_iff (hSw_iso.symm y.1)).mp (by
                  have h1 : hSw_iso (hSw_iso.symm y.1) = y.1 := hSw_iso.apply_symm_apply y.1
                  rw [h1]; exact y.2)⟩
                left_inv := fun _ => Subtype.ext (hSw_iso.symm_apply_apply _)
                right_inv := fun _ => Subtype.ext (hSw_iso.apply_symm_apply _) }
            map_rel_iff' := fun {x y} => hSw_iso.map_rel_iff (a := x.1) (b := y.1) }
      · have hK5_sw : C5HalfCleanCore.IsK5 (G'_sw.induce {x | G'_sw.connectedComponentMk x = c_sw}) :=
          ⟨by rw [← Fintype.card_congr hHc_iso.toEquiv]; exact hK5.1,
           fun x y hxy => hHc_iso.symm.map_rel_iff.mp (hK5.2 _ _ (fun h => hxy (hHc_iso.symm.injective h)))⟩
        exact hnC3 (c4_k5_or_k5e_e1_only_gives_C3 huv.symm hdeg_v hdeg_u hNv hNu hnw hnt htw.symm he12.symm hw₁₂ ht₁₂ c_sw
          (Or.inl hK5_sw) (fun _ => rfl)
          (fun _ h => he1 ((hcomp_iff ⟨t₁, ht1_ne⟩).mp h))
          (fun _ h => hw3_ev hw3_ne ((hcomp_iff ⟨w₃, hw3_ne⟩).mp h))
          (fun _ h => ht3_ev ht3_ne ((hcomp_iff ⟨t₃, ht3_ne⟩).mp h)))
      · obtain ⟨hc5, a, b, hab, hadj⟩ := hK5e
        have hK5e_sw : C5HalfCleanCore.IsK5MinusE (G'_sw.induce {x | G'_sw.connectedComponentMk x = c_sw}) :=
          ⟨by rw [← Fintype.card_congr hHc_iso.toEquiv]; exact hc5,
           hHc_iso a, hHc_iso b, fun h => hab (hHc_iso.injective h),
           fun x y hxy => by
             rw [← hHc_iso.symm.map_rel_iff, hadj _ _ (fun h => hxy (hHc_iso.symm.injective h))]
             constructor <;> (intro h heq; apply h; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩)
             · exact Sym2.eq_iff.mpr (Or.inl ⟨by simpa using congrArg hHc_iso.symm h1, by simpa using congrArg hHc_iso.symm h2⟩)
             · exact Sym2.eq_iff.mpr (Or.inr ⟨by simpa using congrArg hHc_iso.symm h1, by simpa using congrArg hHc_iso.symm h2⟩)
             · exact Sym2.eq_iff.mpr (Or.inl ⟨by simpa using congrArg hHc_iso h1, by simpa using congrArg hHc_iso h2⟩)
             · exact Sym2.eq_iff.mpr (Or.inr ⟨by simpa using congrArg hHc_iso h1, by simpa using congrArg hHc_iso h2⟩)⟩
        exact hnC3 (c4_k5_or_k5e_e1_only_gives_C3 huv.symm hdeg_v hdeg_u hNv hNu hnw hnt htw.symm he12.symm hw₁₂ ht₁₂ c_sw
          (Or.inr hK5e_sw) (fun _ => rfl)
          (fun _ h => he1 ((hcomp_iff ⟨t₁, ht1_ne⟩).mp h))
          (fun _ h => hw3_ev hw3_ne ((hcomp_iff ⟨w₃, hw3_ne⟩).mp h))
          (fun _ h => ht3_ev ht3_ne ((hcomp_iff ⟨t₃, ht3_ne⟩).mp h)))
    · -- NEITHER `e₁` NOR `e₂` is in `c`!
      exfalso
      have ht1S : t₁ ∉ S := fun ⟨_, h⟩ => he1 h
      have ht2S : t₂ ∉ S := fun ⟨_, h⟩ => he1 (h1_c_iff.mpr h)
      have hw1S : w₁ ∉ S := fun ⟨_, h⟩ => he2 h
      have hw2S : w₂ ∉ S := fun ⟨_, h⟩ => he2 (h2_c_iff.mpr h)
      by_cases ht3 : G'.connectedComponentMk ⟨t₃, ht3_ne⟩ = c
      · by_cases hw3 : G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c
        · -- BOTH `t₃, w₃ ∈ c` (both even in `G`): `Hc` MUST be `K₅ - e` ⇒ `HasC3 G`!
          rcases hexc5 with hK3 | hK5 | hK5e
          · have hall_ev : ∀ x : Sc, Even (Hc.degree x) := fun x =>
              even_degree_of_eq Hc x ((degree_ge_of_isBPException (Or.inl ⟨hK3.1, hK3.2⟩) x).1 ⟨hK3.1, hK3.2⟩) ⟨1, rfl⟩
            exact hno_t3_of_evH hall_ev ht3
          · have hall_ev : ∀ x : Sc, Even (Hc.degree x) := fun x =>
              even_degree_of_eq Hc x ((degree_ge_of_isBPException (Or.inr (Or.inl ⟨hK5.1, hK5.2⟩)) x).2.1 ⟨hK5.1, hK5.2⟩) ⟨2, rfl⟩
            exact hno_t3_of_evH hall_ev ht3
          · exact hnC3 (c4_k5e_t3_w3_only_gives_C3 huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ c hK5e
              (ht3_ev ht3_ne ht3) (hw3_ev hw3_ne hw3) (fun _ => ht3) (fun _ => hw3) (fun _ => he1) (fun _ => he2))
        · -- ONLY `t₃ ∈ c` (even in `G`): `t₃ - u` is an EVEN BRIDGE ⇒ `HasC2 G`!
          have hw3S : w₃ ∉ S := fun ⟨_, h⟩ => hw3 h
          have hbr : ¬ (G.deleteEdges {s(t₃, u)}).Reachable t₃ u :=
            not_reachable_deleteEdge_of_cut (A := S) ⟨ht3_ne, ht3⟩ huS (fun x y hxy hxS hyS => by
              rcases hcross_uv x y hxy hxS hyS with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
              · exact absurd hxS ht1S
              · exact absurd hxS ht2S
              · exact ⟨rfl, rfl⟩
              · exact absurd hxS hw1S
              · exact absurd hxS hw2S
              · exact absurd hxS hw3S)
          exact hnC2 ⟨t₃, u, hut₃.symm, ht3_ev ht3_ne ht3, by rw [hdeg_u]; exact ⟨2, rfl⟩, hbr⟩
      · by_cases hw3 : G'.connectedComponentMk ⟨w₃, hw3_ne⟩ = c
        · -- ONLY `w₃ ∈ c` (even in `G`): `w₃ - v` is an EVEN BRIDGE ⇒ `HasC2 G`!
          have ht3S : t₃ ∉ S := fun ⟨_, h⟩ => ht3 h
          have hbr : ¬ (G.deleteEdges {s(w₃, v)}).Reachable w₃ v :=
            not_reachable_deleteEdge_of_cut (A := S) ⟨hw3_ne, hw3⟩ hvS (fun x y hxy hxS hyS => by
              rcases hcross_uv x y hxy hxS hyS with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
              · exact absurd hxS ht1S
              · exact absurd hxS ht2S
              · exact absurd hxS ht3S
              · exact absurd hxS hw1S
              · exact absurd hxS hw2S
              · exact ⟨rfl, rfl⟩)
          exact hnC2 ⟨w₃, v, hvw₃.symm, hw3_ev hw3_ne hw3, by rw [hdeg_v]; exact ⟨2, rfl⟩, hbr⟩
        · -- NONE of `t₁, t₂, t₃, w₁, w₂, w₃` is in `c`: contradicts `G.Connected`!
          have ht3S : t₃ ∉ S := fun ⟨_, h⟩ => ht3 h
          have hw3S : w₃ ∉ S := fun ⟨_, h⟩ => hw3 h
          obtain ⟨x0, hx0⟩ := c.exists_rep
          obtain ⟨w⟩ := hconn x0.1 u
          have hstay : ∀ {p q : V} (wp : G.Walk p q), p ∈ S → q ∈ S := by
            intro p q wp; induction wp with
            | nil => exact id
            | @cons p y q hpy wp' ih =>
              intro hpS; apply ih; by_contra hyS
              rcases hcross_uv p y hpy hpS hyS with ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl | rfl | rfl⟩
              · exact ht1S hpS
              · exact ht2S hpS
              · exact ht3S hpS
              · exact hw1S hpS
              · exact hw2S hpS
              · exact hw3S hpS
          exact huS (hstay w ⟨x0.2, hx0⟩)

/-- **No `K₃` component of `bpC4Graph` can contain BOTH virtual edges `e₁` and `e₂` (unconditional under `¬HasC5Deg2Any G`)!**
Even if `t₃ ∈ c` or `w₃ ∈ c`, the 3-vertex `K₃` must contain a common vertex `z ∈ {t₁, t₂} ∩ {w₁, w₂}`.
By `c4_distinct_facts`, `z ∉ {t₃, w₃}`, so `G.degree z = Hc.degree z = 2` and `(z, u, v)` is a `C5Deg2Any` triangle! -/
lemma c4_k3_not_both_ve {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnC5d2 : ¬ HasC5Deg2Any G)
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (hK3 : C3BPReductions.IsK3 ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (he1 : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c)
    (he2 : ∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ = c) :
    False := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let Sc : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let Hc := G'.induce Sc
  obtain ⟨hut₁, hut₂, _, hvw₁, hvw₂, _, ht1_ne, ht2_ne, _, hw1_ne, hw2_ne, _, ht1t3, ht2t3, hw1w3, hw2w3⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have h1c : G'.connectedComponentMk ⟨t₁, ht1_ne⟩ = c := he1 ht1_ne
  have h2c : G'.connectedComponentMk ⟨t₂, ht2_ne⟩ = c :=
    (ConnectedComponent.sound (show G'.Adj ⟨t₁, ht1_ne⟩ ⟨t₂, ht2_ne⟩ from Or.inr (Or.inl rfl)).reachable).symm.trans h1c
  have hw1c : G'.connectedComponentMk ⟨w₁, hw1_ne⟩ = c := he2 hw1_ne
  have hw2c : G'.connectedComponentMk ⟨w₂, hw2_ne⟩ = c :=
    (ConnectedComponent.sound (show G'.Adj ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ from Or.inr (Or.inr rfl)).reachable).symm.trans hw1c
  have hcard3 : Fintype.card Sc = 3 := hK3.1
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  -- Pigeonhole on the 3-element `Sc`: `{t₁, t₂}` and `{w₁, w₂}` must share a vertex `z`!
  have hshare : ∃ z : Sc, (z.1.1 = t₁ ∨ z.1.1 = t₂) ∧ (z.1.1 = w₁ ∨ z.1.1 = w₂) := by
    by_contra hno; push Not at hno
    let T : Finset Sc := {⟨⟨t₁, ht1_ne⟩, h1c⟩, ⟨⟨t₂, ht2_ne⟩, h2c⟩, ⟨⟨w₁, hw1_ne⟩, hw1c⟩, ⟨⟨w₂, hw2_ne⟩, hw2c⟩}
    have h4 : T.card = 4 := by
      have htw1 : (⟨⟨t₁, ht1_ne⟩, h1c⟩ : Sc) ≠ ⟨⟨w₁, hw1_ne⟩, hw1c⟩ := fun h =>
        (hno ⟨⟨t₁, ht1_ne⟩, h1c⟩ (Or.inl rfl)).1 (congrArg (fun p : Sc => p.1.1) h)
      have htw2 : (⟨⟨t₁, ht1_ne⟩, h1c⟩ : Sc) ≠ ⟨⟨w₂, hw2_ne⟩, hw2c⟩ := fun h =>
        (hno ⟨⟨t₁, ht1_ne⟩, h1c⟩ (Or.inl rfl)).2 (congrArg (fun p : Sc => p.1.1) h)
      have ht2w1 : (⟨⟨t₂, ht2_ne⟩, h2c⟩ : Sc) ≠ ⟨⟨w₁, hw1_ne⟩, hw1c⟩ := fun h =>
        (hno ⟨⟨t₂, ht2_ne⟩, h2c⟩ (Or.inr rfl)).1 (congrArg (fun p : Sc => p.1.1) h)
      have ht2w2 : (⟨⟨t₂, ht2_ne⟩, h2c⟩ : Sc) ≠ ⟨⟨w₂, hw2_ne⟩, hw2c⟩ := fun h =>
        (hno ⟨⟨t₂, ht2_ne⟩, h2c⟩ (Or.inr rfl)).2 (congrArg (fun p : Sc => p.1.1) h)
      have ht12s : (⟨⟨t₁, ht1_ne⟩, h1c⟩ : Sc) ≠ ⟨⟨t₂, ht2_ne⟩, h2c⟩ := fun h => ht₁₂ (congrArg (fun p : Sc => p.1.1) h)
      have hw12s : (⟨⟨w₁, hw1_ne⟩, hw1c⟩ : Sc) ≠ ⟨⟨w₂, hw2_ne⟩, hw2c⟩ := fun h => hw₁₂ (congrArg (fun p : Sc => p.1.1) h)
      rw [Finset.card_insert_of_notMem (by simp [ht12s, htw1, htw2]),
          Finset.card_insert_of_notMem (by simp [ht2w1, ht2w2]),
          Finset.card_pair hw12s]
    have hle : T.card ≤ Fintype.card Sc := Finset.card_le_univ T
    omega
  obtain ⟨z, hz_t, hz_w⟩ := hshare
  have hzt3 : z.1.1 ≠ t₃ := by rcases hz_t with h | h <;> rw [h]; exact ht1t3.symm; exact ht2t3.symm
  have hzw3 : z.1.1 ≠ w₃ := by rcases hz_w with h | h <;> rw [h]; exact hw1w3.symm; exact hw2w3.symm
  have huz : G.Adj u z.1.1 := by rcases hz_t with h | h <;> rw [h] <;> assumption
  have hvz : G.Adj v z.1.1 := by rcases hz_w with h | h <;> rw [h] <;> assumption
  have hdz_H : Hc.degree z = 2 := (degree_ge_of_isBPException (Or.inl ⟨hK3.1, hK3.2⟩) z).1 ⟨hK3.1, hK3.2⟩
  have hd := hdeg_G' z.1
  change ((G'.degree z.1 + if z.1.1 = t₃ then 1 else 0) + if z.1.1 = w₃ then 1 else 0) = G.degree z.1.1 at hd
  rw [if_neg hzt3, if_neg hzw3, add_zero, add_zero, ← degree_induce_component c z] at hd
  have hEq : (G'.induce {x | G'.connectedComponentMk x = c}).degree z = Hc.degree z := degree_eq_fintype Hc z _ _
  have hdz_G : G.degree z.1.1 = 2 := by rw [← hd, hEq, hdz_H]
  exact hnC5d2 ⟨z.1.1, u, v, huz.symm, huv, hvz, hdz_G, hdeg_u, Or.inr hdeg_v⟩

end Section5AClassification

/- ## Section 5B: Full `HCC4StepHyp` & Master `erdos_583_R2_H1_of_C3_C5` Bridge -/
section Section5BC4Bridge

open scoped Classical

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

end Section5BC4Bridge

end Erdos583.C5R2H1Bridge
