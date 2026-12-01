import C5R2H1BridgeBase3

/-! Prototype for Section 5A of `c5_r2_h1_bridge.lean`:
1. `c4_exc_comp_class`: Complete 3-way classification of EVERY exceptional component `c` of
   `bpC4Graph` under `hconn, hnC1, hnC2, hnC5d2, hnC3` (Type 1: `t₃ ∈ c ∧ Odd t₃`;
   Type 2: `w₃ ∈ c ∧ Odd w₃`; Type 3: `e₁ ∈ c ∧ e₂ ∈ c ∧ ¬ IsK3 (H_of c)`).
2. `c4_caseA_solve`: Complete Case A2/A1/A0 solver when `E_full = {c_12}` and not slack! -/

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

end Erdos583.C5R2H1Bridge
