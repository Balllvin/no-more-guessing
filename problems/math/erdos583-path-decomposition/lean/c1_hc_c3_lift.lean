import C1HCC3Aux

/-!
# Erdős Problem 583 — Complete `HalfClean` `C3` Lift (`halfClean_C3_lift`)

Imports `C1HCC3Aux` and proves the 100% unconditional `halfClean_C3_lift` theorem under `Δ(G) ≤ 5`
and `NoRule2 G B₀`, covering:
- **Case 0A & Case 0B** (`10v_tight` edge case, BOTH `¬e₂_in` and `e₂_in`, ZERO `exc_full` components!),
- **Connected `exc_full` `G'`** (`K₅` and `K₅ - e` via `c3_connected_exc_win`),
- **Disconnected `G'`** (0, 1, or 2 `exc_full` components via `excGraph_exists_piece_avoid` + `Q`-merges),
- **Standard 4-action `(KEEP/EXT, KEEP/EXT)` lift** for all 4 `(e₁_in, e₂_in)` cases!
-/

set_option linter.style.moduleDocstring false
set_option linter.style.longLine false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C6AllOdd Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions Erdos583.C1HCBase Erdos583.C1HCC3

namespace Erdos583.C1HCC3

/-- No exception graph (`K₃`, `K₅`, `K₅ - e`) can have two ADJACENT odd-degree vertices. -/
lemma not_isExcGraph_of_adj_odd {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {a b : W} (hab : H.Adj a b) (ha : Odd (H.degree a)) (hb : Odd (H.degree b)) :
    ¬IsExcGraph H := by
  rintro (hK3 | hK5 | ⟨hcard, oa, ob, hoab, hnadj, hfull⟩)
  · rw [isK3_degree hK3 a] at ha; exact absurd ha (by decide)
  · rw [isK5_degree hK5 a] at ha; exact absurd ha (by decide)
  · have hda := isK5MinusE_degree hcard hoab hnadj hfull a
    have hdb := isK5MinusE_degree hcard hoab hnadj hfull b
    have hao : a = oa ∨ a = ob := by
      by_contra h; rw [if_neg h] at hda; rw [hda] at ha; exact absurd ha (by decide)
    have hbo : b = oa ∨ b = ob := by
      by_contra h; rw [if_neg h] at hdb; rw [hdb] at hb; exact absurd hb (by decide)
    rcases hao with rfl | rfl <;> rcases hbo with rfl | rfl
    · exact hab.ne rfl
    · exact hnadj hab
    · exact hnadj hab.symm
    · exact hab.ne rfl

/-- Transport `IsExcGraph` across a graph isomorphism. -/
lemma isExcGraph_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : H₁ ≃g H₂) (h : IsExcGraph H₁) : IsExcGraph H₂ := by
  have hcard : Fintype.card V₂ = Fintype.card V₁ := Fintype.card_congr e.symm.toEquiv
  rcases h with ⟨hc, hfull⟩ | ⟨hc, hfull⟩ | ⟨hc, oa, ob, hoab, hnadj, hfull⟩
  · left; refine ⟨hcard.trans hc, fun x y hxy => ?_⟩
    exact e.symm.map_rel_iff.mp (hfull (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h)))
  · right; left; refine ⟨hcard.trans hc, fun x y hxy => ?_⟩
    exact e.symm.map_rel_iff.mp (hfull (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h)))
  · right; right
    refine ⟨hcard.trans hc, e oa, e ob, fun h => hoab (e.injective h),
      fun h => hnadj (e.map_rel_iff.mp h), fun x y hxy hne => ?_⟩
    have hne' : s(e.symm x, e.symm y) ≠ s(oa, ob) := by
      intro heq; apply hne
      have := congrArg (Sym2.map e) heq
      simpa using this
    exact e.symm.map_rel_iff.mp (hfull (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h)) hne')

/-- Transport `HalfCleanExc` across a graph isomorphism. -/
lemma halfCleanExc_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : H₁ ≃g H₂) (h : HalfCleanExc H₁) : HalfCleanExc H₂ := by
  have hdeg : ∀ x : V₁, H₂.degree (e x) = H₁.degree x := fun x => by
    rw [← H₂.card_neighborFinset_eq_degree, ← H₁.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_).symm
    · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact e.map_rel_iff.mpr hy
    · intro y hy; rw [mem_neighborFinset] at hy
      exact ⟨e.symm y, (mem_neighborFinset _ _ _).mpr (e.map_rel_iff.mp (by rwa [e.apply_symm_apply])), e.apply_symm_apply y⟩
  intro B₂ hB₂
  let B₁ : Finset V₁ := B₂.map e.symm.toEquiv.toEmbedding
  have hB₁_ev : ∀ x ∈ B₁, Even (H₁.degree x) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    change Even (H₁.degree (e.symm y))
    have h1 := hdeg (e.symm y); rw [e.apply_symm_apply] at h1
    rw [← h1]; exact hB₂ y hy
  obtain ⟨h1, h2⟩ := h B₁ hB₁_ev
  constructor
  · intro hnot
    apply halfCleanAt_of_iso e
    apply h1
    intro ⟨hexc1, hall1⟩
    apply hnot
    refine ⟨isExcGraph_of_iso e hexc1, fun y hy => ?_⟩
    have hy1 : Even (H₁.degree (e.symm y)) := by
      have := hdeg (e.symm y); rw [e.apply_symm_apply] at this; rwa [← this]
    have hmem := hall1 (e.symm y) hy1
    rcases Finset.mem_map.mp hmem with ⟨y', hy', heq⟩
    have : y' = y := e.symm.injective heq
    exact this ▸ hy'
  · obtain ⟨L₁, hcl₁, hbd₁⟩ := h2
    obtain ⟨hL₂_p, hend₂⟩ := iso_map_decomp e hcl₁.1
    refine ⟨L₁.map (iso_map_piece e), ⟨hL₂_p, ?_, ?_⟩, ?_⟩
    · intro y hodd
      have hodd1 : Odd (H₁.degree (e.symm y)) := by
        have := hdeg (e.symm y); rw [e.apply_symm_apply] at this; rwa [← this]
      have h := hend₂ (e.symm y); rw [e.apply_symm_apply] at h; rw [h]; exact hcl₁.2.1 _ hodd1
    · intro y hev
      have hev1 : Even (H₁.degree (e.symm y)) := by
        have := hdeg (e.symm y); rw [e.apply_symm_apply] at this; rwa [← this]
      have h := hend₂ (e.symm y); rw [e.apply_symm_apply] at h; rw [h]; exact hcl₁.2.2 _ hev1
    · have hcardB : B₁.card = B₂.card := Finset.card_map _
      have hcardS : (B₂ ∩ evenSupport H₂ (L₁.map (iso_map_piece e))).card =
          (B₁ ∩ evenSupport H₁ L₁).card := by
        refine Finset.card_bij (fun y _ => e.symm y) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
        · intro y hy
          obtain ⟨hyB, hyS⟩ := Finset.mem_inter.mp hy
          rw [mem_evenSupport] at hyS
          refine Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨y, hyB, rfl⟩, mem_evenSupport.mpr ⟨?_, ?_⟩⟩
          · have h1 := hdeg (e.symm y); rw [e.apply_symm_apply] at h1; rw [← h1]; exact hyS.1
          · have h := hend₂ (e.symm y); rw [e.apply_symm_apply] at h; rw [← h]; exact hyS.2
        · intro x hx
          obtain ⟨hxB, hxS⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_map.mp hxB with ⟨y, hyB, rfl⟩
          rw [mem_evenSupport] at hxS
          refine ⟨y, Finset.mem_inter.mpr ⟨hyB, mem_evenSupport.mpr ⟨?_, ?_⟩⟩, rfl⟩
          · have h1 := hdeg (e.symm y); rw [e.apply_symm_apply] at h1; rw [h1]; exact hxS.1
          · have h := hend₂ (e.symm y); rw [e.apply_symm_apply] at h; rw [h]; exact hxS.2
      rw [hcardS, ← hcardB]; exact hbd₁

/-- Case 0A of `halfClean_C3_lift`: `G.Adj t₃ c₂ ∧ Even (G.degree t₃) ∧ v ∉ B₀ ∧ t₃ ∈ B₀`!
Uses `B₀'' = B₀ \ {u, v, t₃}` with ZERO `exc_full` components! -/
theorem halfClean_C3_case0A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v)) (hNR2 : NoRule2 G B₀)
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    [DecidableRel (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Adj]
    (hcomp : ∀ C : (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).ConnectedComponent,
      HalfCleanExc ((bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).induce C.supp))
    (he1 : G.Adj t₃ c₂) (ht3_ev : Even (G.degree t₃)) (hv_nB : v ∉ B₀) (ht3_B : t₃ ∈ B₀) :
    HalfCleanAt G B₀ := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu.symm ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv.symm ▸ hz)
  have hu_B : u ∈ B₀ :=
    mem_B0_of_noRule2 hNR2 hdu huv (hu_adj t₃ (by simp)) hvt3 (by rw [hdv]; decide) ht3_ev
  -- Since `v ∉ B₀` and `u` is even, ALL of `c₁, c₂, w₃` are ODD in `G`!
  have hodd_of_v_nbr : ∀ w ∈ ({c₁, c₂, w₃} : Finset V), Odd (G.degree w) := by
    intro w hw
    have hw_ne_u : w ≠ u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exact huc1.symm; exact huc2.symm; exact huw3.symm
    have hvw : G.Adj v w := hv_adj w (by simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
    exact Nat.not_even_iff_odd.mp fun hev =>
      hv_nB (mem_B0_of_noRule2 hNR2 hdv huv.symm hvw hw_ne_u.symm (by rw [hdu]; decide) hev)
  have hc1_odd : Odd (G.degree c₁) := hodd_of_v_nbr c₁ (by simp)
  have hc2_odd : Odd (G.degree c₂) := hodd_of_v_nbr c₂ (by simp)
  have hw3_odd : Odd (G.degree w₃) := hodd_of_v_nbr w₃ (by simp)
  have hdeg_ex := bpC3Graph_degree_exact huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃
  let t3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃, hut3.symm, hvt3.symm⟩
  let c2' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₂, huc2.symm, hvc2.symm⟩
  let w3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨w₃, huw3.symm, hvw3.symm⟩
  let c1' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₁, huc1.symm, hvc1.symm⟩
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  let q2' : {z : V // z ≠ u ∧ z ≠ v} := if G.Adj c₁ w₃ then w3' else c1'
  have hq2'_val : q2'.1 = q₂ := by dsimp [q2', q₂]; split_ifs <;> rfl
  have hge1_t3 : 1 ≤ G.degree t₃ := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G t₃ u).mpr (hu_adj t₃ (by simp)).symm⟩
  have hge1_w3 : 1 ≤ G.degree w₃ := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G w₃ v).mpr (hv_adj w₃ (by simp)).symm⟩
  have hge2_c : ∀ c ∈ ({c₁, c₂} : Finset V), 2 ≤ G.degree c := fun c hc => by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset c := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hc with hc1 | hc2
      · rw [hc1]; rcases hw with rfl | rfl; exact (hu_adj c₁ (by simp)).symm; exact (hv_adj c₁ (by simp)).symm
      · rw [Finset.mem_singleton.mp hc2]
        rcases hw with rfl | rfl; exact (hu_adj c₂ (by simp)).symm; exact (hv_adj c₂ (by simp)).symm
    exact (Finset.card_pair huv_ne).symm ▸ Finset.card_le_card hsub
  have ht3'_odd : Odd (G'.degree t3') := by
    have h := hdeg_ex t3'; simp only [t3', if_pos he1, ↓reduceIte] at h
    rw [h, Nat.odd_iff]; rw [Nat.even_iff] at ht3_ev; omega
  have hc2'_odd : Odd (G'.degree c2') := by
    have h := hdeg_ex c2'; simp only [c2', hc2t3, if_pos he1, ↓reduceIte] at h
    have h2 := hge2_c c₂ (by simp)
    rw [h, Nat.odd_iff]; rw [Nat.odd_iff] at hc2_odd; omega
  have hq2'_ev : Even (G'.degree q2') := by
    by_cases he2 : G.Adj c₁ w₃
    · have hq : q2' = w3' := by dsimp [q2']; rw [if_pos he2]
      have h := hdeg_ex w3'; simp only [w3', htw.symm, hc2w3.symm, if_pos he2, ↓reduceIte] at h
      rw [hq, h, Nat.even_iff]; rw [Nat.odd_iff] at hw3_odd; omega
    · have hq : q2' = c1' := by dsimp [q2']; rw [if_neg he2]
      have h := hdeg_ex c1'; simp only [c1', hc1t3, hc12, hc₁w₃, if_neg he2, ↓reduceIte] at h
      have h2 := hge2_c c₁ (by simp)
      rw [hq, h, Nat.even_iff]; rw [Nat.odd_iff] at hc1_odd; omega
  -- Define `B₀'' = {z ∈ G' | z.1 ∈ B₀ ∧ z.1 ≠ t₃}`!
  let B₀'' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter (fun z => z.1 ∈ B₀ ∧ z.1 ≠ t₃)
  have hB0''_ev : ∀ z ∈ B₀'', Even (G'.degree z) := by
    intro z hz
    obtain ⟨hzB, hzt⟩ := (Finset.mem_filter.mp hz).2
    have hze := hB₀ z.1 hzB
    have hzc1 : z.1 ≠ c₁ := fun h => (Nat.not_even_iff_odd.mpr hc1_odd) (h ▸ hze)
    have hzc2 : z.1 ≠ c₂ := fun h => (Nat.not_even_iff_odd.mpr hc2_odd) (h ▸ hze)
    have hzw3 : z.1 ≠ w₃ := fun h => (Nat.not_even_iff_odd.mpr hw3_odd) (h ▸ hze)
    have hd := hdeg_ex z; simp only [hzt, hzc2, hzw3, hzc1, ↓reduceIte] at hd
    rw [hd]; exact hze
  -- ZERO `exc_full` components in `(G', B₀'')`!
  have hno_exc : ∀ C : G'.ConnectedComponent, ¬IsExcFullComp G' B₀'' C := by
    intro C ⟨hexcC, hallC⟩
    have hq2_odd : Odd (G.degree q₂) := by
      by_cases h : G.Adj c₁ w₃
      · have hq : q₂ = w₃ := by dsimp [q₂]; rw [if_pos h]
        rwa [hq]
      · have hq : q₂ = c₁ := by dsimp [q₂]; rw [if_neg h]
        rwa [hq]
    have hcomp_eq := bpC3Graph_comp_eq_q1_or_q2 hconn huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃
      ⟨hut3.symm, hvt3.symm⟩ ⟨huw3.symm, hvw3.symm⟩
    obtain ⟨x, hxC⟩ := C.nonempty_supp
    rcases hcomp_eq x with hr1 | hr2
    · -- `C = Comp(t3')`: `t3'` and `c2'` are TWO ADJACENT ODD VERTICES in `C`!
      have ht3_in : t3' ∈ C.supp := by
        have h1 : G'.connectedComponentMk x = C := hxC
        rw [← h1]; exact hr1.symm
      have hc2_in : c2' ∈ C.supp := by
        have hadj : G'.Adj t3' c2' := Or.inl he1
        have h1 : G'.connectedComponentMk t3' = C := ht3_in
        rw [← h1]; exact ConnectedComponent.eq.mpr hadj.symm.reachable
      have hadjC : (G'.induce C.supp).Adj ⟨t3', ht3_in⟩ ⟨c2', hc2_in⟩ := Or.inl he1
      have ht3C_odd : Odd ((G'.induce C.supp).degree ⟨t3', ht3_in⟩) := by
        rw [degree_induce_comp G' C ⟨t3', ht3_in⟩]; exact ht3'_odd
      have hc2C_odd : Odd ((G'.induce C.supp).degree ⟨c2', hc2_in⟩) := by
        rw [degree_induce_comp G' C ⟨c2', hc2_in⟩]; exact hc2'_odd
      exact not_isExcGraph_of_adj_odd hadjC ht3C_odd hc2C_odd hexcC
    · -- `C = Comp(q2')`: `q2'` is EVEN in `C` and `q2' ∉ B₀''`!
      have hq2_in : q2' ∈ C.supp := by
        have h1 : G'.connectedComponentMk x = C := hxC
        rw [← h1]
        by_cases he2 : G.Adj c₁ w₃
        · have hq : q2' = w3' := by dsimp [q2']; rw [if_pos he2]
          rw [hq]; exact hr2.symm
        · have hq : q2' = c1' := by dsimp [q2']; rw [if_neg he2]
          have hadj : G'.Adj w3' c1' := Or.inr (Or.inr Sym2.eq_swap)
          rw [hq]; exact (ConnectedComponent.eq.mpr hadj.symm.reachable).trans hr2.symm
      have hq2C_ev : Even ((G'.induce C.supp).degree ⟨q2', hq2_in⟩) := by
        rw [degree_induce_comp G' C ⟨q2', hq2_in⟩]; exact hq2'_ev
      have hmem := (Finset.mem_filter.mp (hallC ⟨q2', hq2_in⟩ hq2C_ev)).2.1
      have hq2_evG := hB₀ q2'.1 hmem
      rw [hq2'_val] at hq2_evG
      exact (Nat.not_even_iff_odd.mpr hq2_odd) hq2_evG
  have hq2_odd : Odd (G.degree q₂) := by
    by_cases h : G.Adj c₁ w₃
    · have hq : q₂ = w₃ := by dsimp [q₂]; rw [if_pos h]
      rwa [hq]
    · have hq : q₂ = c₁ := by dsimp [q₂]; rw [if_neg h]
      rwa [hq]
  classical
  obtain ⟨L', hcl', hbd', _, _⟩ :=
    halfCleanExc_disconn G' hcomp B₀'' hB0''_ev (fun C h => (hno_exc C h).elim) (fun C h => (hno_exc C h).elim)
  have hexc_zero : ((Finset.univ : Finset G'.ConnectedComponent).filter (fun C => IsExcFullComp G' B₀'' C)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro C _; exact hno_exc C
  rw [hexc_zero, add_zero] at hbd'
  have hB0_eq : B₀.card = B₀''.card + 2 := by
    have hbij : (B₀.filter (fun x => x ≠ u ∧ x ≠ t₃)).card = B₀''.card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1, fun h => hv_nB (h ▸ (Finset.mem_filter.mp hx).1)⟩)
        ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · intro x hx; obtain ⟨hxB, _, hxt⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, hxt⟩
      · rintro ⟨x, hxu, _⟩ hz; obtain ⟨hxB, hxt⟩ := (Finset.mem_filter.mp hz).2
        exact ⟨x, Finset.mem_filter.mpr ⟨hxB, hxu, hxt⟩, rfl⟩
    have hdisj : Disjoint (B₀.filter (fun x => x ≠ u ∧ x ≠ t₃)) ({u, t₃} : Finset V) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h2 with rfl | rfl; exact h1.2.1 rfl; exact h1.2.2 rfl
    have hu2 : B₀ = B₀.filter (fun x => x ≠ u ∧ x ≠ t₃) ∪ {u, t₃} := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; by_cases h1 : x = u; exact Or.inr (Or.inl h1)
        by_cases h2 : x = t₃; exact Or.inr (Or.inr h2); exact Or.inl ⟨hx, h1, h2⟩
      · rintro (⟨hx, _⟩ | rfl | rfl); exact hx; exact hu_B; exact ht3_B
    conv_lhs => rw [hu2]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hut3, hbij]
  have ht3_ec1 : endCount L' t3' = 1 := hcl'.2.1 t3' ht3'_odd
  -- Helper: check cleanliness on `z ∉ {u, v, t₃, q₂}`
  have hpar_other : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ t₃ → z.1 ≠ q₂ →
      (Even (G'.degree z) ↔ Even (G.degree z.1)) := by
    intro z hzt hzq2
    by_cases hzc2 : z.1 = c₂
    · have hz_eq : z = c2' := Subtype.ext hzc2
      rw [hzc2, hz_eq]
      exact ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hc2'_odd),
             fun h => absurd h (Nat.not_even_iff_odd.mpr hc2_odd)⟩
    · by_cases hzw3 : z.1 = w₃
      · have hne2 : ¬G.Adj c₁ w₃ := fun h => hzq2 (by dsimp [q₂]; rw [if_pos h]; exact hzw3)
        have h := hdeg_ex z; rw [if_neg hzt, if_neg hzc2, if_pos hzw3, if_neg hne2] at h
        change G'.degree z = _ at h; rw [h, hzw3]
      · by_cases hzc1 : z.1 = c₁
        · have he2 : G.Adj c₁ w₃ := by_contra fun h => hzq2 (by dsimp [q₂]; rw [if_neg h]; exact hzc1)
          have h := hdeg_ex z; rw [if_neg hzt, if_neg hzc2, if_neg hzw3, if_pos hzc1, if_pos he2] at h
          change G'.degree z = _ at h
          have h2 := hge2_c c₁ (by simp)
          rw [h, hzc1, Nat.even_iff, Nat.even_iff]; omega
        · have h := hdeg_ex z; rw [if_neg hzt, if_neg hzc2, if_neg hzw3, if_neg hzc1] at h
          change G'.degree z = _ at h; rw [h]
  rcases hcl'.2.2 q2' hq2'_ev with hq2_0 | hq2_2
  · -- **`ec'(q₂') = 0` → `c3_surgery_keep_keep`!** (`ec_G(u)=0, ec_G(v)=0, ec_G(t₃)=2, ec_G(q₂)=1`)
    obtain ⟨L, hL, hu0, hv0, hz_ec⟩ :=
      c3_surgery_keep_keep huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
    refine ⟨L, ⟨hL, ?_, ?_⟩, ?_⟩
    · intro x hodd
      by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
      by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
      let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
      have h := hz_ec z; rw [if_pos he1] at h
      by_cases hzt : x = t₃
      · rw [hzt] at hodd; exact absurd ht3_ev (Nat.not_even_iff_odd.mpr hodd)
      · by_cases hzq : x = q₂
        · change endCount L x = _ at h
          rw [if_neg hzt, if_pos hzq] at h
          have : z = q2' := Subtype.ext (hzq.trans hq2'_val.symm)
          rw [this, hq2_0] at h; exact h
        · change endCount L x = _ at h
          rw [if_neg hzt, if_neg hzq] at h
          have hfl := hpar_other z hzt hzq
          have hodd' : Odd (G'.degree z) := Nat.not_even_iff_odd.mp (mt hfl.mp (Nat.not_even_iff_odd.mpr hodd))
          rw [hcl'.2.1 z hodd'] at h; exact h
    · intro x hev
      by_cases hxu : x = u; · rw [hxu, hu0]; exact Or.inl rfl
      by_cases hxv : x = v; · rw [hxv, hv0]; exact Or.inl rfl
      let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
      have h := hz_ec z; rw [if_pos he1] at h
      by_cases hzt : x = t₃
      · change endCount L x = _ at h
        have hzq : x ≠ q₂ := by rw [hzt]; dsimp [q₂]; split_ifs; exact htw; exact hc1t3.symm
        rw [if_pos hzt, if_neg hzq] at h
        have : z = t3' := Subtype.ext hzt
        rw [this, ht3_ec1] at h; exact Or.inr h
      · by_cases hzq : x = q₂
        · exfalso; rw [hzq] at hev; exact (Nat.not_even_iff_odd.mpr hq2_odd) hev
        · change endCount L x = _ at h
          rw [if_neg hzt, if_neg hzq] at h; simp only [add_zero] at h
          rw [h]; exact hcl'.2.2 z ((hpar_other z hzt hzq).mpr hev)
    · -- `B₀ ∩ S_G = (B₀'' ∩ S') ∪ {t₃}` → card ≤ `|B₀'' ∩ S'| + 1`!
      have hS_le : (B₀ ∩ evenSupport G L).card ≤ (B₀'' ∩ evenSupport G' L').card + 1 := by
        have hsub : (B₀ ∩ evenSupport G L).erase t₃ ⊆ (B₀'' ∩ evenSupport G' L').image Subtype.val := by
          intro x hx
          obtain ⟨hxt, hxI⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxB, hxS⟩ := Finset.mem_inter.mp hxI
          have hxu : x ≠ u := fun h => by have := (mem_evenSupport.mp hxS).2; rw [h, hu0] at this; omega
          have hxv : x ≠ v := fun h => hv_nB (h ▸ hxB)
          let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
          have hzq : x ≠ q₂ := fun h => (Nat.not_even_iff_odd.mpr hq2_odd) (h ▸ hB₀ x hxB)
          have h := hz_ec z; rw [if_pos he1] at h; change endCount L x = _ at h
          rw [if_neg hxt, if_neg hzq] at h; simp only [add_zero] at h
          refine Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, hxt⟩,
            mem_evenSupport.mpr ⟨(hpar_other z hxt hzq).mpr (hB₀ x hxB), h ▸ (mem_evenSupport.mp hxS).2⟩⟩, rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_image_le (f := Subtype.val) (s := B₀'' ∩ evenSupport G' L')
        have h3 := Finset.card_erase_le (a := t₃) (s := B₀ ∩ evenSupport G L)
        by_cases hm : t₃ ∈ B₀ ∩ evenSupport G L
        · rw [Finset.card_erase_of_mem hm] at h1; omega
        · rw [Finset.erase_eq_of_notMem hm] at h1; omega
      omega
  · -- **`ec'(q₂') = 2` → `c3_surgery_ext_both_10` (if `¬e₂_in`) or `c3_surgery_ext_both_11_ge1_eq2` (if `e₂_in`)!**
    have hex_L : ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
        endCount L u = 2 ∧ endCount L v = 2 ∧
        (∀ z : {z : V // z ≠ u ∧ z ≠ v},
          endCount L z.1 = if z.1 = t₃ then endCount L' z - 1 else if z.1 = q₂ then 1 else endCount L' z) := by
      by_cases he2 : G.Adj c₁ w₃
      · have hq : q2' = w3' := by dsimp [q2']; rw [if_pos he2]
        have hdc1 : G'.degree c1' ≤ 3 := by
          have h := hdeg_ex c1'; dsimp only [c1'] at h
          rw [if_neg hc1t3, if_neg hc12, if_neg hc₁w₃, if_pos rfl, if_pos he2] at h
          change G'.degree c1' = _ at h; have := hΔ c₁; omega
        have hdc2 : G'.degree c2' ≤ 3 := by
          have h := hdeg_ex c2'; dsimp only [c2'] at h
          rw [if_neg hc2t3, if_pos rfl, if_pos he1] at h
          change G'.degree c2' = _ at h; have := hΔ c₂; omega
        obtain ⟨L, hL, hu2, hv2, hz⟩ :=
          c3_surgery_ext_both_11_ge1_eq2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2
            (t3' := t3') (w3' := w3') (c1' := c1') (c2' := c2') rfl rfl rfl rfl hdc1 hdc2 hcl'
            (by omega) (hq ▸ hq2_2)
        refine ⟨L, hL, hu2, hv2, fun z => ?_⟩
        simpa [q₂, if_pos he2] using hz z
      · have hq : q2' = c1' := by dsimp [q2']; rw [if_neg he2]
        obtain ⟨L, hL, hu2, hv2, hz⟩ :=
          c3_surgery_ext_both_10 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl'.1
            (by change 1 ≤ endCount L' t3'; omega) (by change endCount L' c1' = 2; rw [← hq]; exact hq2_2)
        refine ⟨L, hL, hu2, hv2, fun z => ?_⟩
        simpa [q₂, if_neg he2] using hz z
    obtain ⟨L, hL, hu2, hv2, hz_ec⟩ := hex_L
    refine ⟨L, ⟨hL, ?_, ?_⟩, ?_⟩
    · intro x hodd
      by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
      by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
      let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
      have h := hz_ec z; change endCount L x = _ at h
      by_cases hzt : x = t₃
      · rw [hzt] at hodd; exact absurd ht3_ev (Nat.not_even_iff_odd.mpr hodd)
      · by_cases hzq : x = q₂
        · rw [if_neg hzt, if_pos hzq] at h; exact h
        · rw [if_neg hzt, if_neg hzq] at h
          have hfl := hpar_other z hzt hzq
          rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt hfl.mp (Nat.not_even_iff_odd.mpr hodd)))
    · intro x hev
      by_cases hxu : x = u; · rw [hxu, hu2]; exact Or.inr rfl
      by_cases hxv : x = v; · rw [hxv, hv2]; exact Or.inr rfl
      let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
      have h := hz_ec z; change endCount L x = _ at h
      by_cases hzt : x = t₃
      · rw [if_pos hzt] at h
        have : z = t3' := Subtype.ext hzt
        rw [this, ht3_ec1] at h; exact Or.inl h
      · by_cases hzq : x = q₂
        · exfalso; rw [hzq] at hev; exact (Nat.not_even_iff_odd.mpr hq2_odd) hev
        · rw [if_neg hzt, if_neg hzq] at h
          rw [h]; exact hcl'.2.2 z ((hpar_other z hzt hzq).mpr hev)
    · -- `B₀ ∩ S_G = (B₀'' ∩ S') ∪ {u}` (since `v ∉ B₀` and `ec_G(t₃) = 0`)!
      have hS_le : (B₀ ∩ evenSupport G L).card ≤ (B₀'' ∩ evenSupport G' L').card + 1 := by
        have hsub : (B₀ ∩ evenSupport G L).erase u ⊆ (B₀'' ∩ evenSupport G' L').image Subtype.val := by
          intro x hx
          obtain ⟨hxu, hxI⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxB, hxS⟩ := Finset.mem_inter.mp hxI
          have hxv : x ≠ v := fun h => hv_nB (h ▸ hxB)
          let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
          have hxt : x ≠ t₃ := by
            intro h; have h1 := hz_ec z; change endCount L x = _ at h1; rw [if_pos h] at h1
            have : z = t3' := Subtype.ext h
            rw [this, ht3_ec1] at h1
            have h2 := (mem_evenSupport.mp hxS).2; rw [h1] at h2; omega
          have hzq : x ≠ q₂ := fun h => (Nat.not_even_iff_odd.mpr hq2_odd) (h ▸ hB₀ x hxB)
          have h := hz_ec z; change endCount L x = _ at h
          rw [if_neg hxt, if_neg hzq] at h
          refine Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, hxt⟩,
            mem_evenSupport.mpr ⟨(hpar_other z hxt hzq).mpr (hB₀ x hxB), h ▸ (mem_evenSupport.mp hxS).2⟩⟩, rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_image_le (f := Subtype.val) (s := B₀'' ∩ evenSupport G' L')
        by_cases hm : u ∈ B₀ ∩ evenSupport G L
        · rw [Finset.card_erase_of_mem hm] at h1; omega
        · rw [Finset.erase_eq_of_notMem hm] at h1; omega
      omega

set_option maxHeartbeats 2000000 in
/-- **Complete `HalfClean` `C3` Lift (`halfClean_C3_lift`):**
Under `Δ(G) ≤ 5`, `NoRule2 G B₀`, and `HalfCleanExc` on every connected component of
`G' = bpC3Graph G u v c₁ c₂ t₃ w₃`, proves `HalfCleanAt G B₀`! -/
theorem halfClean_C3_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v)) (hNR2 : NoRule2 G B₀)
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    [DecidableRel (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Adj]
    (hcomp : ∀ C : (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).ConnectedComponent,
      HalfCleanExc ((bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).induce C.supp)) :
    HalfCleanAt G B₀ := by
  -- Step 0A: `G.Adj t₃ c₂ ∧ Even (G.degree t₃) ∧ v ∉ B₀ ∧ t₃ ∈ B₀`
  by_cases h0A : G.Adj t₃ c₂ ∧ Even (G.degree t₃) ∧ v ∉ B₀ ∧ t₃ ∈ B₀
  · exact halfClean_C3_case0A hconn hΔ hB₀ hNR2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcomp
      h0A.1 h0A.2.1 h0A.2.2.1 h0A.2.2.2
  -- Step 0B: `G.Adj c₁ w₃ ∧ Even (G.degree w₃) ∧ u ∉ B₀ ∧ w₃ ∈ B₀` (exact mirror of Case 0A!)
  by_cases h0B : G.Adj c₁ w₃ ∧ Even (G.degree w₃) ∧ u ∉ B₀ ∧ w₃ ∈ B₀
  · let e := bpC3Graph_symm_iso (G := G) (u := u) (v := v) ht₃c₂ hc₁w₃
    classical
    have hNu_s : G.neighborFinset v = {u, c₂, c₁, w₃} := by
      rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hNv_s : G.neighborFinset u = {v, c₂, c₁, t₃} := by
      rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hcomp_s : ∀ C : (bpC3Graph G v u c₂ c₁ w₃ t₃ hc₁w₃.symm ht₃c₂.symm).ConnectedComponent,
        HalfCleanExc ((bpC3Graph G v u c₂ c₁ w₃ t₃ hc₁w₃.symm ht₃c₂.symm).induce C.supp) := by
      intro C
      obtain ⟨y, hyC⟩ := C.nonempty_supp
      let C0 := (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).connectedComponentMk (e.symm y)
      have hiso : (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).induce C0.supp ≃g
          (bpC3Graph G v u c₂ c₁ w₃ t₃ hc₁w₃.symm ht₃c₂.symm).induce C.supp :=
        { toFun := fun x => ⟨e x.1, by
            have hr : (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Reachable (e.symm y) x.1 :=
              ConnectedComponent.eq.mp x.2.symm
            have hr' : (bpC3Graph G v u c₂ c₁ w₃ t₃ hc₁w₃.symm ht₃c₂.symm).Reachable y (e x.1) := by
              simpa [e.apply_symm_apply] using hr.map e.toHom
            have h1 : (bpC3Graph G v u c₂ c₁ w₃ t₃ hc₁w₃.symm ht₃c₂.symm).connectedComponentMk y = C := hyC
            rw [← h1]; exact ConnectedComponent.eq.mpr hr'.symm⟩
          invFun := fun x => ⟨e.symm x.1, by
            have h1 : (bpC3Graph G v u c₂ c₁ w₃ t₃ hc₁w₃.symm ht₃c₂.symm).connectedComponentMk y = C := hyC
            have hr' : (bpC3Graph G v u c₂ c₁ w₃ t₃ hc₁w₃.symm ht₃c₂.symm).Reachable y x.1 :=
              ConnectedComponent.eq.mp (h1.trans x.2.symm)
            have hr : (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Reachable (e.symm y) (e.symm x.1) :=
              hr'.map e.symm.toHom
            exact ConnectedComponent.eq.mpr hr.symm⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
          map_rel_iff' := fun {a b} => e.map_rel_iff }
      exact halfCleanExc_of_iso hiso (hcomp C0)
    exact halfClean_C3_case0A hconn hΔ hB₀ hNR2 huv.symm hdv hdu hNu_s hNv_s htw.symm hc₁w₃.symm ht₃c₂.symm
      hcomp_s h0B.1.symm h0B.2.1 h0B.2.2.1 h0B.2.2.2
  -- Step 1: Main Case (`¬h0A ∧ ¬h0B`)!
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu.symm ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv.symm ▸ hz)
  have hdeg_ex := bpC3Graph_degree_exact huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃
  let t3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃, hut3.symm, hvt3.symm⟩
  let c2' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₂, huc2.symm, hvc2.symm⟩
  let w3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨w₃, huw3.symm, hvw3.symm⟩
  let c1' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₁, huc1.symm, hvc1.symm⟩
  let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  let q1' : {z : V // z ≠ u ∧ z ≠ v} := if G.Adj t₃ c₂ then t3' else c2'
  let q2' : {z : V // z ≠ u ∧ z ≠ v} := if G.Adj c₁ w₃ then w3' else c1'
  have hq1'_val : q1'.1 = q₁ := by dsimp [q1', q₁]; split_ifs <;> rfl
  have hq2'_val : q2'.1 = q₂ := by dsimp [q2', q₂]; split_ifs <;> rfl
  have hq12 : q₁ ≠ q₂ := by
    dsimp [q₁, q₂]; split_ifs; exact htw; exact hc1t3.symm; exact hc2w3; exact hc12.symm
  have hq12' : q1' ≠ q2' := fun h => hq12 (hq1'_val.symm.trans ((congrArg Subtype.val h).trans hq2'_val))
  have hge1_u : ∀ w ∈ ({v, c₁, c₂, t₃} : Finset V), 1 ≤ G.degree w := fun w hw => by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr (hu_adj w hw).symm⟩
  have hge1_v : ∀ w ∈ ({u, c₁, c₂, w₃} : Finset V), 1 ≤ G.degree w := fun w hw => by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G w v).mpr (hv_adj w hw).symm⟩
  have hge2_c : ∀ c ∈ ({c₁, c₂} : Finset V), 2 ≤ G.degree c := fun c hc => by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset c := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hc with hc1 | hc2
      · rw [hc1]; rcases hw with rfl | rfl; exact (hu_adj c₁ (by simp)).symm; exact (hv_adj c₁ (by simp)).symm
      · rw [Finset.mem_singleton.mp hc2]
        rcases hw with rfl | rfl; exact (hu_adj c₂ (by simp)).symm; exact (hv_adj c₂ (by simp)).symm
    exact (Finset.card_pair huv_ne).symm ▸ Finset.card_le_card hsub
  have hpar_flip : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      (z.1 = q₁ ∨ z.1 = q₂ → (Even (G'.degree z) ↔ Odd (G.degree z.1))) ∧
      (z.1 ≠ q₁ → z.1 ≠ q₂ → (Even (G'.degree z) ↔ Even (G.degree z.1))) := by
    intro z
    have hdg := hdeg_ex z
    constructor
    · intro hq
      rcases hq with hq | hq
      · dsimp [q₁] at hq
        by_cases he1 : G.Adj t₃ c₂
        · rw [if_pos he1] at hq; simp only [hq, if_pos he1, ↓reduceIte] at hdg
          have h1 := hge1_u t₃ (by simp); rw [hdg, hq, Nat.even_iff, Nat.odd_iff]; omega
        · rw [if_neg he1] at hq; simp only [hq, hc2t3, if_neg he1, ↓reduceIte] at hdg
          have h1 := hge1_u c₂ (by simp); rw [hdg, hq, Nat.even_iff, Nat.odd_iff]; omega
      · dsimp [q₂] at hq
        by_cases he2 : G.Adj c₁ w₃
        · rw [if_pos he2] at hq; simp only [hq, htw.symm, hc2w3.symm, if_pos he2, ↓reduceIte] at hdg
          have h1 := hge1_v w₃ (by simp); rw [hdg, hq, Nat.even_iff, Nat.odd_iff]; omega
        · rw [if_neg he2] at hq; simp only [hq, hc1t3, hc12, hc₁w₃, if_neg he2, ↓reduceIte] at hdg
          have h1 := hge1_u c₁ (by simp); rw [hdg, hq, Nat.even_iff, Nat.odd_iff]; omega
    · intro hnq1 hnq2
      by_cases hzt : z.1 = t₃
      · have hne1 : ¬G.Adj t₃ c₂ := fun h => hnq1 (by dsimp [q₁]; rw [if_pos h]; exact hzt)
        rw [if_pos hzt, if_neg hne1] at hdg; rw [hdg, hzt]
      · by_cases hzc2 : z.1 = c₂
        · have he1 : G.Adj t₃ c₂ := by_contra fun h => hnq1 (by dsimp [q₁]; rw [if_neg h]; exact hzc2)
          rw [if_neg hzt, if_pos hzc2, if_pos he1] at hdg
          have h2 := hge2_c c₂ (by simp); rw [hdg, hzc2, Nat.even_iff, Nat.even_iff]; omega
        · by_cases hzw : z.1 = w₃
          · have hne2 : ¬G.Adj c₁ w₃ := fun h => hnq2 (by dsimp [q₂]; rw [if_pos h]; exact hzw)
            rw [if_neg hzt, if_neg hzc2, if_pos hzw, if_neg hne2] at hdg; rw [hdg, hzw]
          · by_cases hzc1 : z.1 = c₁
            · have he2 : G.Adj c₁ w₃ := by_contra fun h => hnq2 (by dsimp [q₂]; rw [if_neg h]; exact hzc1)
              rw [if_neg hzt, if_neg hzc2, if_neg hzw, if_pos hzc1, if_pos he2] at hdg
              have h2 := hge2_c c₁ (by simp); rw [hdg, hzc1, Nat.even_iff, Nat.even_iff]; omega
            · rw [if_neg hzt, if_neg hzc2, if_neg hzw, if_neg hzc1] at hdg; rw [hdg]
  -- Define `B₀'` on `G'`: `q₁' ∈ B₀' ↔ (Odd q₁ ∧ v ∈ B₀)`, `q₂' ∈ B₀' ↔ (Odd q₂ ∧ u ∈ B₀)`, others `z.1 ∈ B₀`!
  let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ.filter fun z =>
    if z.1 = q₁ then Odd (G.degree z.1) ∧ v ∈ B₀
    else if z.1 = q₂ then Odd (G.degree z.1) ∧ u ∈ B₀
    else z.1 ∈ B₀
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    by_cases hz1 : z.1 = q₁
    · rw [if_pos hz1] at h; exact ((hpar_flip z).1 (Or.inl hz1)).mpr h.1
    · by_cases hz2 : z.1 = q₂
      · rw [if_neg hz1, if_pos hz2] at h; exact ((hpar_flip z).1 (Or.inr hz2)).mpr h.1
      · rw [if_neg hz1, if_neg hz2] at h; exact ((hpar_flip z).2 hz1 hz2).mpr (hB₀ z.1 h)
  -- Universal cardinality comparison helper: given ANY clean `L` of `G` and clean `L'` of `G'`
  -- whose `endCount`s match on `z ∉ {u, v, q₁, q₂}`!
  have hcard_bridge : ∀ (L : List (PathPiece G)) (L' : List (PathPiece G')),
      IsCleanDecomp G L → IsCleanDecomp G' L' →
      (∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ q₁ → z.1 ≠ q₂ → endCount L z.1 = endCount L' z) →
      ∀ (sl : ℕ), 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + sl →
      sl + 2 * ((if u ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if v ∈ B₀ ∩ evenSupport G L then 1 else 0) +
          (if q₁ ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if q₂ ∈ B₀ ∩ evenSupport G L then 1 else 0)) +
        (if q1' ∈ B₀' then 1 else 0) + (if q2' ∈ B₀' then 1 else 0) ≤
        2 * ((if q1' ∈ B₀' ∩ evenSupport G' L' then 1 else 0) + (if q2' ∈ B₀' ∩ evenSupport G' L' then 1 else 0)) +
        (if u ∈ B₀ then 1 else 0) + (if v ∈ B₀ then 1 else 0) +
        (if q₁ ∈ B₀ then 1 else 0) + (if q₂ ∈ B₀ then 1 else 0) →
      HalfCleanAt G B₀ := by
    intro L L' hcl hcl' hmatch sl hbd' hineq
    refine ⟨L, hcl, ?_⟩
    have hrest_B : (B₀.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card =
        (B₀'.filter (fun z => z ≠ q1' ∧ z ≠ q2')).card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2.1⟩)
        ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · intro x hx; obtain ⟨hxB, hxu, hxv, hx1, hx2⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [if_neg hx1, if_neg hx2]; exact hxB⟩,
          fun h => hx1 ((congrArg Subtype.val h).trans hq1'_val),
          fun h => hx2 ((congrArg Subtype.val h).trans hq2'_val)⟩
      · rintro ⟨x, hxu, hxv⟩ hz; obtain ⟨hzB, hz1, hz2⟩ := Finset.mem_filter.mp hz
        have hx1 : x ≠ q₁ := fun h => hz1 (Subtype.ext (h.trans hq1'_val.symm))
        have hx2 : x ≠ q₂ := fun h => hz2 (Subtype.ext (h.trans hq2'_val.symm))
        have hxB := (Finset.mem_filter.mp hzB).2; rw [if_neg hx1, if_neg hx2] at hxB
        exact ⟨x, Finset.mem_filter.mpr ⟨hxB, hxu, hxv, hx1, hx2⟩, rfl⟩
    have hrest_S : ((B₀ ∩ evenSupport G L).filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card =
        ((B₀' ∩ evenSupport G' L').filter (fun z => z ≠ q1' ∧ z ≠ q2')).card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2.1⟩)
        ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · intro x hx; obtain ⟨hxI, hxu, hxv, hx1, hx2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxB, hxS⟩ := Finset.mem_inter.mp hxI
        let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
        have hfl := (hpar_flip z).2 hx1 hx2
        refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [if_neg hx1, if_neg hx2]; exact hxB⟩,
            mem_evenSupport.mpr ⟨hfl.mpr (mem_evenSupport.mp hxS).1, (hmatch z hx1 hx2) ▸ (mem_evenSupport.mp hxS).2⟩⟩,
          fun h => hx1 ((congrArg Subtype.val h).trans hq1'_val),
          fun h => hx2 ((congrArg Subtype.val h).trans hq2'_val)⟩
      · rintro ⟨x, hxu, hxv⟩ hz; obtain ⟨hzI, hz1, hz2⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzB, hzS⟩ := Finset.mem_inter.mp hzI
        have hx1 : x ≠ q₁ := fun h => hz1 (Subtype.ext (h.trans hq1'_val.symm))
        have hx2 : x ≠ q₂ := fun h => hz2 (Subtype.ext (h.trans hq2'_val.symm))
        have hxB := (Finset.mem_filter.mp hzB).2; rw [if_neg hx1, if_neg hx2] at hxB
        let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
        have hfl := (hpar_flip z).2 hx1 hx2
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxB,
          mem_evenSupport.mpr ⟨hfl.mp (mem_evenSupport.mp hzS).1, (hmatch z hx1 hx2).symm ▸ (mem_evenSupport.mp hzS).2⟩⟩,
          hxu, hxv, hx1, hx2⟩, rfl⟩
    have hpart4 : ∀ (A : Finset V), A.card =
        (A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card +
        (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) +
        (if q₁ ∈ A then 1 else 0) + (if q₂ ∈ A then 1 else 0) := by
      intro A
      have hq1u : q₁ ≠ u := hq1'_val ▸ q1'.2.1; have hq1v : q₁ ≠ v := hq1'_val ▸ q1'.2.2
      have hq2u : q₂ ≠ u := hq2'_val ▸ q2'.2.1; have hq2v : q₂ ≠ v := hq2'_val ▸ q2'.2.2
      have hdisj : Disjoint (A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)) (A ∩ {u, v, q₁, q₂}) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h2.2 with rfl | rfl | rfl | rfl <;> [exact h1.2.1 rfl; exact h1.2.2.1 rfl; exact h1.2.2.2.1 rfl; exact h1.2.2.2.2 rfl]
      have hu4 : A = A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂) ∪ (A ∩ {u, v, q₁, q₂}) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        by_cases hA : x ∈ A <;> simp [hA]
        by_cases h1 : x = u; · exact Or.inr (Or.inl h1)
        by_cases h2 : x = v; · exact Or.inr (Or.inr (Or.inl h2))
        by_cases h3 : x = q₁; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        by_cases h4 : x = q₂; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
        exact Or.inl ⟨h1, h2, h3, h4⟩
      have h4c : (A ∩ {u, v, q₁, q₂}).card =
          (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) +
          (if q₁ ∈ A then 1 else 0) + (if q₂ ∈ A then 1 else 0) := by
        have hEq : A ∩ {u, v, q₁, q₂} = ({u, v, q₁, q₂} : Finset V).filter (· ∈ A) := by ext x; simp [and_comm]
        rw [hEq, Finset.card_filter, Finset.sum_insert (by simp [huv_ne, hq1u.symm, hq2u.symm]),
          Finset.sum_insert (by simp [hq1v.symm, hq2v.symm]), Finset.sum_insert (by simp [hq12]), Finset.sum_singleton]
        omega
      conv_lhs => rw [hu4]
      rw [Finset.card_union_of_disjoint hdisj, h4c]; omega
    have hpart2 : ∀ (A : Finset {z : V // z ≠ u ∧ z ≠ v}), A.card =
        (A.filter (fun z => z ≠ q1' ∧ z ≠ q2')).card + (if q1' ∈ A then 1 else 0) + (if q2' ∈ A then 1 else 0) := by
      intro A
      have hdisj : Disjoint (A.filter (fun z => z ≠ q1' ∧ z ≠ q2')) (A ∩ {q1', q2'}) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h2.2 with rfl | rfl; exact h1.2.1 rfl; exact h1.2.2 rfl
      have hu2 : A = A.filter (fun z => z ≠ q1' ∧ z ≠ q2') ∪ (A ∩ {q1', q2'}) := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        by_cases hA : z ∈ A <;> simp [hA]
        by_cases h1 : z = q1'; · exact Or.inr (Or.inl h1)
        by_cases h2 : z = q2'; · exact Or.inr (Or.inr h2)
        exact Or.inl ⟨h1, h2⟩
      have h2c : (A ∩ {q1', q2'}).card = (if q1' ∈ A then 1 else 0) + (if q2' ∈ A then 1 else 0) := by
        have hEq : A ∩ {q1', q2'} = ({q1', q2'} : Finset _).filter (· ∈ A) := by ext z; simp [and_comm]
        rw [hEq, Finset.card_filter, Finset.sum_insert (by simp [hq12']), Finset.sum_singleton]
      conv_lhs => rw [hu2]
      rw [Finset.card_union_of_disjoint hdisj, h2c]; omega
    have h1 := hpart4 B₀; have h2 := hpart4 (B₀ ∩ evenSupport G L)
    have h3 := hpart2 B₀'; have h4 := hpart2 (B₀' ∩ evenSupport G' L')
    omega
  -- Helper: key `NoRule2` + `¬h0A` + `¬h0B` membership facts for `q₁, q₂`!
  have hu_of_q1_ev : Even (G.degree q₁) → u ∈ B₀ := fun hev => by
    have hadj : G.Adj u q₁ := by dsimp [q₁]; split_ifs; exact hu_adj t₃ (by simp); exact hu_adj c₂ (by simp)
    exact mem_B0_of_noRule2 hNR2 hdu huv hadj (hq1'_val ▸ q1'.2.2).symm (by rw [hdv]; decide) hev
  have hv_of_q2_ev : Even (G.degree q₂) → v ∈ B₀ := fun hev => by
    have hadj : G.Adj v q₂ := by dsimp [q₂]; split_ifs; exact hv_adj w₃ (by simp); exact hv_adj c₁ (by simp)
    exact mem_B0_of_noRule2 hNR2 hdv huv.symm hadj (hq2'_val ▸ q2'.2.1).symm (by rw [hdu]; decide) hev
  have hv_of_q1_B : q₁ ∈ B₀ → v ∈ B₀ := fun hB => by
    by_cases he1 : G.Adj t₃ c₂
    · by_contra hvn; apply h0A
      have hq : q₁ = t₃ := by dsimp [q₁]; rw [if_pos he1]
      exact ⟨he1, hB₀ t₃ (hq ▸ hB), hvn, hq ▸ hB⟩
    · have hq : q₁ = c₂ := by dsimp [q₁]; rw [if_neg he1]
      exact mem_B0_of_noRule2 hNR2 hdv huv.symm (hv_adj c₂ (by simp)) huc2 (by rw [hdu]; decide) (hB₀ c₂ (hq ▸ hB))
  have hu_of_q2_B : q₂ ∈ B₀ → u ∈ B₀ := fun hB => by
    by_cases he2 : G.Adj c₁ w₃
    · by_contra hun; apply h0B
      have hq : q₂ = w₃ := by dsimp [q₂]; rw [if_pos he2]
      exact ⟨he2, hB₀ w₃ (hq ▸ hB), hun, hq ▸ hB⟩
    · have hq : q₂ = c₁ := by dsimp [q₂]; rw [if_neg he2]
      exact mem_B0_of_noRule2 hNR2 hdu huv (hu_adj c₁ (by simp)) hvc1 (by rw [hdv]; decide) (hB₀ c₁ (hq ▸ hB))
  have hq1'_mem_B0' : q1' ∈ B₀' ↔ Odd (G.degree q₁) ∧ v ∈ B₀ := by
    dsimp only [B₀']; rw [Finset.mem_filter, hq1'_val, if_pos rfl]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hq2'_mem_B0' : q2' ∈ B₀' ↔ Odd (G.degree q₂) ∧ u ∈ B₀ := by
    dsimp only [B₀']; rw [Finset.mem_filter, hq2'_val, if_neg hq12.symm, if_pos rfl]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  -- Helper: standard 4-way `(KEEP/EXT, KEEP/EXT)` solver for ANY clean `L'` with slack
  -- `sl ≤ (if Even q₁ ∧ q₁ ∉ B₀ ∧ v ∈ B₀ then 1 else 0) + (if Even q₂ ∧ q₂ ∉ B₀ ∧ u ∈ B₀ then 1 else 0)`!
  have hstd_solve : ∀ (L' : List (PathPiece G')) (sl : ℕ),
      IsCleanDecomp G' L' →
      2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + sl →
      sl ≤ (if Even (G.degree q₁) ∧ q₁ ∉ B₀ ∧ v ∈ B₀ then 1 else 0) +
           (if Even (G.degree q₂) ∧ q₂ ∉ B₀ ∧ u ∈ B₀ then 1 else 0) →
      HalfCleanAt G B₀ := by
    intro L' sl hcl' hbd' hsl
    -- Decide `act₁ := Odd (G.degree q₁) ∧ endCount L' q1' = 2` and `act₂ := Odd (G.degree q₂) ∧ endCount L' q2' = 2`!
    by_cases hact1 : Odd (G.degree q₁) ∧ endCount L' q1' = 2
    · by_cases hact2 : Odd (G.degree q₂) ∧ endCount L' q2' = 2
      · -- **`(EXT1, EXT2)`:** `ec_G(u)=2, ec_G(v)=2, ec_G(q₁)=1, ec_G(q₂)=1`!
        have hex_L : ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
            endCount L u = 2 ∧ endCount L v = 2 ∧
            (∀ z : {z : V // z ≠ u ∧ z ≠ v},
              endCount L z.1 = if z.1 = q₁ ∨ z.1 = q₂ then 1 else endCount L' z) := by
          by_cases he1 : G.Adj t₃ c₂
          · have hq1_eq : q₁ = t₃ := by dsimp [q₁]; rw [if_pos he1]
            have hq1t : q1' = t3' := by dsimp [q1']; rw [if_pos he1]
            by_cases he2 : G.Adj c₁ w₃
            · have hq2_eq : q₂ = w₃ := by dsimp [q₂]; rw [if_pos he2]
              have hq2w : q2' = w3' := by dsimp [q2']; rw [if_pos he2]
              have hdc1 : G'.degree c1' ≤ 3 := by
                have h := hdeg_ex c1'; dsimp only [c1'] at h
                rw [if_neg hc1t3, if_neg hc12, if_neg hc₁w₃, if_pos rfl, if_pos he2] at h
                change G'.degree c1' = _ at h; have := hΔ c₁; omega
              have hdc2 : G'.degree c2' ≤ 3 := by
                have h := hdeg_ex c2'; dsimp only [c2'] at h
                rw [if_neg hc2t3, if_pos rfl, if_pos he1] at h
                change G'.degree c2' = _ at h; have := hΔ c₂; omega
              obtain ⟨L, hL, hu2, hv2, hz⟩ :=
                c3_surgery_ext_both_11 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2
                  (t3' := t3') (w3' := w3') (c1' := c1') (c2' := c2') rfl rfl rfl rfl hdc1 hdc2 hcl'
                  (hq1t ▸ hact1.2) (hq2w ▸ hact2.2)
              refine ⟨L, hL, hu2, hv2, fun z => ?_⟩
              rw [hq1_eq, hq2_eq]; exact hz z
            · have hq2_eq : q₂ = c₁ := by dsimp [q₂]; rw [if_neg he2]
              have hq2c : q2' = c1' := by dsimp [q2']; rw [if_neg he2]
              obtain ⟨L, hL, hu2, hv2, hz⟩ :=
                c3_surgery_ext_both_10 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl'.1
                  (by have h1 : endCount L' t3' = 2 := hq1t ▸ hact1.2; change 1 ≤ endCount L' t3'; omega)
                  (by change endCount L' c1' = 2; rw [← hq2c]; exact hact2.2)
              refine ⟨L, hL, hu2, hv2, fun z => ?_⟩
              have h := hz z
              rw [hq1_eq, hq2_eq]
              by_cases hzt : z.1 = t₃
              · have hz2 : endCount L' z = 2 := by
                  rw [show z = q1' from Subtype.ext (hzt.trans (congrArg Subtype.val hq1t.symm))]; exact hact1.2
                rw [if_pos hzt, hz2] at h
                rw [h, if_pos (Or.inl hzt)]
              · by_cases hzc : z.1 = c₁
                · rw [if_neg hzt, if_pos hzc] at h
                  rw [h, if_pos (Or.inr hzc)]
                · rw [if_neg hzt, if_neg hzc] at h
                  rw [h, if_neg (not_or.mpr ⟨hzt, hzc⟩)]
          · have hq1_eq : q₁ = c₂ := by dsimp [q₁]; rw [if_neg he1]
            have hq1c : q1' = c2' := by dsimp [q1']; rw [if_neg he1]
            by_cases he2 : G.Adj c₁ w₃
            · have hq2_eq : q₂ = w₃ := by dsimp [q₂]; rw [if_pos he2]
              have hq2w : q2' = w3' := by dsimp [q2']; rw [if_pos he2]
              obtain ⟨L, hL, hu2, hv2, hz⟩ :=
                c3_surgery_ext_both_01 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl'.1
                  (by change endCount L' c2' = 2; rw [← hq1c]; exact hact1.2)
                  (by have h2 : endCount L' w3' = 2 := hq2w ▸ hact2.2; change 1 ≤ endCount L' w3'; omega)
              refine ⟨L, hL, hu2, hv2, fun z => ?_⟩
              have h := hz z
              rw [hq1_eq, hq2_eq]
              by_cases hzw : z.1 = w₃
              · have hz2 : endCount L' z = 2 := by
                  rw [show z = q2' from Subtype.ext (hzw.trans (congrArg Subtype.val hq2w.symm))]; exact hact2.2
                rw [if_pos hzw, hz2] at h
                rw [h, if_pos (Or.inr hzw)]
              · by_cases hzc : z.1 = c₂
                · rw [if_neg hzw, if_pos hzc] at h
                  rw [h, if_pos (Or.inl hzc)]
                · rw [if_neg hzw, if_neg hzc] at h
                  rw [h, if_neg (not_or.mpr ⟨hzc, hzw⟩)]
            · have hq2_eq : q₂ = c₁ := by dsimp [q₂]; rw [if_neg he2]
              have hq2c : q2' = c1' := by dsimp [q2']; rw [if_neg he2]
              obtain ⟨L, hL, hu2, hv2, hz⟩ :=
                c3_surgery_ext_both_00 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl'.1
                  (by change endCount L' c2' = 2; rw [← hq1c]; exact hact1.2)
                  (by change endCount L' c1' = 2; rw [← hq2c]; exact hact2.2)
              refine ⟨L, hL, hu2, hv2, fun z => ?_⟩
              rw [hq1_eq, hq2_eq]; exact hz z
        obtain ⟨L, hL, hu2, hv2, hz_ec⟩ := hex_L
        have hcl : IsCleanDecomp G L := by
          refine ⟨hL, ?_, ?_⟩
          · intro x hodd
            by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
            by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount L x = _ at h
            by_cases hq : x = q₁ ∨ x = q₂
            · rw [if_pos hq] at h; exact h
            · rw [if_neg hq] at h; push Not at hq
              rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hq.1 hq.2).mp (Nat.not_even_iff_odd.mpr hodd)))
          · intro x hev
            by_cases hxu : x = u; · rw [hxu, hu2]; exact Or.inr rfl
            by_cases hxv : x = v; · rw [hxv, hv2]; exact Or.inr rfl
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount L x = _ at h
            by_cases hq : x = q₁ ∨ x = q₂
            · exfalso; rcases hq with rfl | rfl
              · exact (Nat.not_even_iff_odd.mpr hact1.1) hev
              · exact (Nat.not_even_iff_odd.mpr hact2.1) hev
            · rw [if_neg hq] at h; push Not at hq
              rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hq.1 hq.2).mpr hev)
        refine hcard_bridge L L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rwa [if_neg (not_or.mpr ⟨h1, h2⟩)] at this) sl hbd' ?_
        have hnev1 : ¬Even (G.degree q₁) := Nat.not_even_iff_odd.mpr hact1.1
        have hnev2 : ¬Even (G.degree q₂) := Nat.not_even_iff_odd.mpr hact2.1
        have hsl0 : sl = 0 := by
          rw [if_neg (fun h => hnev1 h.1), if_neg (fun h => hnev2 h.1)] at hsl; omega
        have hq1_nB : q₁ ∉ B₀ := fun h => hnev1 (hB₀ q₁ h)
        have hq2_nB : q₂ ∉ B₀ := fun h => hnev2 (hB₀ q₂ h)
        have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => hq1_nB (Finset.mem_inter.mp h).1
        have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => hq2_nB (Finset.mem_inter.mp h).1
        have hq1'_S : q1' ∈ evenSupport G' L' :=
          mem_evenSupport.mpr ⟨((hpar_flip q1').1 (Or.inl hq1'_val)).mpr (hq1'_val ▸ hact1.1), hact1.2⟩
        have hq2'_S : q2' ∈ evenSupport G' L' :=
          mem_evenSupport.mpr ⟨((hpar_flip q2').1 (Or.inr hq2'_val)).mpr (hq2'_val ▸ hact2.1), hact2.2⟩
        have huS : u ∈ B₀ ∩ evenSupport G L ↔ u ∈ B₀ := by
          rw [Finset.mem_inter, mem_evenSupport, hdu, hu2]; simp [show Even 4 by decide]
        have hvS : v ∈ B₀ ∩ evenSupport G L ↔ v ∈ B₀ := by
          rw [Finset.mem_inter, mem_evenSupport, hdv, hv2]; simp [show Even 4 by decide]
        have h1' : q1' ∈ B₀' ∩ evenSupport G' L' ↔ v ∈ B₀ := by
          rw [Finset.mem_inter, hq1'_mem_B0']; simp [hact1.1, hq1'_S]
        have h2' : q2' ∈ B₀' ∩ evenSupport G' L' ↔ u ∈ B₀ := by
          rw [Finset.mem_inter, hq2'_mem_B0']; simp [hact2.1, hq2'_S]
        simp only [hsl0, hq1_nB, hq2_nB, hq1_nS, hq2_nS, huS, hvS, h1', h2', hq1'_mem_B0', hq2'_mem_B0',
          hact1.1, hact2.1, true_and, ↓reduceIte]
        omega
      · -- **`(EXT1, KEEP2)`:** `ec_G(u)=0, ec_G(v)=2, ec_G(q₁)=1, ec_G(q₂)=ec'(q₂')+1`!
        obtain ⟨Q, L_rest, hL, _, _, _, _, hu0, hv2, hz_ec⟩ :=
          c3_surgery_ext1_keep2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
            (by exact (show (⟨if G.Adj t₃ c₂ then t₃ else c₂, _⟩ : {z : V // z ≠ u ∧ z ≠ v}) = q1' from Subtype.ext (by dsimp [q1']; split_ifs <;> rfl)).symm ▸ hact1.2)
        have hcl : IsCleanDecomp G (Q :: L_rest) := by
          refine ⟨hL, ?_, ?_⟩
          · intro x hodd
            by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
            by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount (Q :: L_rest) x = _ at h
            by_cases hz1 : x = q₁
            · rw [if_pos hz1] at h; exact h
            · by_cases hz2 : x = q₂
              · rw [if_neg hz1, if_pos hz2] at h
                have : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
                have hev' : Even (G'.degree q2') := ((hpar_flip q2').1 (Or.inr hq2'_val)).mpr (hq2'_val ▸ (hz2 ▸ hodd))
                rcases hcl'.2.2 q2' hev' with h0 | h2
                · rw [this, h0] at h; exact h
                · exact absurd ⟨hz2 ▸ hodd, h2⟩ hact2
              · rw [if_neg hz1, if_neg hz2] at h
                rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hz1 hz2).mp (Nat.not_even_iff_odd.mpr hodd)))
          · intro x hev
            by_cases hxu : x = u; · rw [hxu, hu0]; exact Or.inl rfl
            by_cases hxv : x = v; · rw [hxv, hv2]; exact Or.inr rfl
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount (Q :: L_rest) x = _ at h
            by_cases hz1 : x = q₁
            · rw [hz1] at hev; exact absurd hev (Nat.not_even_iff_odd.mpr hact1.1)
            · by_cases hz2 : x = q₂
              · rw [if_neg hz1, if_pos hz2] at h
                have hodd' : Odd (G'.degree z) :=
                  Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inr hz2)).mp h')) hev)
                rw [hcl'.2.1 z hodd'] at h; exact Or.inr h
              · rw [if_neg hz1, if_neg hz2] at h
                rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hz1 hz2).mpr hev)
        refine hcard_bridge (Q :: L_rest) L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rwa [if_neg h1, if_neg h2] at this) sl hbd' ?_
        have hnev1 : ¬Even (G.degree q₁) := Nat.not_even_iff_odd.mpr hact1.1
        have hq1_nB : q₁ ∉ B₀ := fun h => hnev1 (hB₀ q₁ h)
        have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G (Q :: L_rest) := fun h => hq1_nB (Finset.mem_inter.mp h).1
        have hu_nS : u ∉ B₀ ∩ evenSupport G (Q :: L_rest) := fun h => by
          have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hu0] at this; omega
        have hvS : v ∈ B₀ ∩ evenSupport G (Q :: L_rest) ↔ v ∈ B₀ := by
          rw [Finset.mem_inter, mem_evenSupport, hdv, hv2]; simp [show Even 4 by decide]
        have hq1'_S : q1' ∈ evenSupport G' L' :=
          mem_evenSupport.mpr ⟨((hpar_flip q1').1 (Or.inl hq1'_val)).mpr (hq1'_val ▸ hact1.1), hact1.2⟩
        have h1' : q1' ∈ B₀' ∩ evenSupport G' L' ↔ v ∈ B₀ := by
          rw [Finset.mem_inter, hq1'_mem_B0']; simp [hact1.1, hq1'_S]
        rw [if_neg (fun h => hnev1 h.1)] at hsl
        simp only [hq1_nB, hq1_nS, hu_nS, hvS, h1', hq1'_mem_B0', hact1.1, true_and, ↓reduceIte]
        by_cases hq2_ev : Even (G.degree q₂)
        · have hq2_nodd : ¬Odd (G.degree q₂) := Nat.not_odd_iff_even.mpr hq2_ev
          have hq2'_nB : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => hq2_nodd h.1
          have hq2'_nS : q2' ∉ B₀' ∩ evenSupport G' L' := fun h => hq2'_nB (Finset.mem_inter.mp h).1
          rw [if_neg hq2'_nB, if_neg hq2'_nS]
          by_cases hq2B : q₂ ∈ B₀
          · have huB := hu_of_q2_B hq2B
            rw [if_neg (fun h => h.2.1 hq2B)] at hsl
            have hle : (if q₂ ∈ B₀ ∩ evenSupport G (Q :: L_rest) then 1 else 0) ≤ 1 := by split_ifs <;> omega
            rw [if_pos huB, if_pos hq2B]; omega
          · have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G (Q :: L_rest) := fun h => hq2B (Finset.mem_inter.mp h).1
            rw [if_neg hq2B, if_neg hq2_nS]
            by_cases huB : u ∈ B₀
            · rw [if_pos ⟨hq2_ev, hq2B, huB⟩] at hsl; rw [if_pos huB]; omega
            · rw [if_neg (fun h => huB h.2.2)] at hsl; rw [if_neg huB]; omega
        · have hq2_odd : Odd (G.degree q₂) := Nat.not_even_iff_odd.mp hq2_ev
          have hq2_nB : q₂ ∉ B₀ := fun h => hq2_ev (hB₀ q₂ h)
          have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G (Q :: L_rest) := fun h => hq2_nB (Finset.mem_inter.mp h).1
          have hq2'_nS : q2' ∉ B₀' ∩ evenSupport G' L' := fun h =>
            hact2 ⟨hq2_odd, (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2⟩
          rw [if_neg (fun h => hq2_ev h.1)] at hsl
          simp only [hq2_nB, hq2_nS, hq2'_nS, hq2'_mem_B0', hq2_odd, true_and, ↓reduceIte]; omega
    · by_cases hact2 : Odd (G.degree q₂) ∧ endCount L' q2' = 2
      · -- **`(KEEP1, EXT2)`:** `ec_G(u)=2, ec_G(v)=0, ec_G(q₂)=1, ec_G(q₁)=ec'(q₁')+1`!
        obtain ⟨L, hL, hu2, hv0, hz_ec⟩ :=
          c3_surgery_keep1_ext2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
            (by exact (show (⟨if G.Adj c₁ w₃ then w₃ else c₁, _⟩ : {z : V // z ≠ u ∧ z ≠ v}) = q2' from Subtype.ext (by dsimp [q2']; split_ifs <;> rfl)).symm ▸ hact2.2)
        have hcl : IsCleanDecomp G L := by
          refine ⟨hL, ?_, ?_⟩
          · intro x hodd
            by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
            by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount L x = _ at h
            by_cases hz2 : x = q₂
            · rw [if_pos hz2] at h; exact h
            · by_cases hz1 : x = q₁
              · rw [if_neg hz2, if_pos hz1] at h
                have : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
                have hev' : Even (G'.degree q1') := ((hpar_flip q1').1 (Or.inl hq1'_val)).mpr (hq1'_val ▸ (hz1 ▸ hodd))
                rcases hcl'.2.2 q1' hev' with h0 | h2
                · rw [this, h0] at h; exact h
                · exact absurd ⟨hz1 ▸ hodd, h2⟩ hact1
              · rw [if_neg hz2, if_neg hz1] at h
                rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hz1 hz2).mp (Nat.not_even_iff_odd.mpr hodd)))
          · intro x hev
            by_cases hxu : x = u; · rw [hxu, hu2]; exact Or.inr rfl
            by_cases hxv : x = v; · rw [hxv, hv0]; exact Or.inl rfl
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount L x = _ at h
            by_cases hz2 : x = q₂
            · rw [hz2] at hev; exact absurd hev (Nat.not_even_iff_odd.mpr hact2.1)
            · by_cases hz1 : x = q₁
              · rw [if_neg hz2, if_pos hz1] at h
                have hodd' : Odd (G'.degree z) :=
                  Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inl hz1)).mp h')) hev)
                rw [hcl'.2.1 z hodd'] at h; exact Or.inr h
              · rw [if_neg hz2, if_neg hz1] at h
                rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hz1 hz2).mpr hev)
        refine hcard_bridge L L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rwa [if_neg h2, if_neg h1] at this) sl hbd' ?_
        have hnev2 : ¬Even (G.degree q₂) := Nat.not_even_iff_odd.mpr hact2.1
        have hq2_nB : q₂ ∉ B₀ := fun h => hnev2 (hB₀ q₂ h)
        have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => hq2_nB (Finset.mem_inter.mp h).1
        have hv_nS : v ∉ B₀ ∩ evenSupport G L := fun h => by
          have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hv0] at this; omega
        have huS : u ∈ B₀ ∩ evenSupport G L ↔ u ∈ B₀ := by
          rw [Finset.mem_inter, mem_evenSupport, hdu, hu2]; simp [show Even 4 by decide]
        have hq2'_S : q2' ∈ evenSupport G' L' :=
          mem_evenSupport.mpr ⟨((hpar_flip q2').1 (Or.inr hq2'_val)).mpr (hq2'_val ▸ hact2.1), hact2.2⟩
        have h2' : q2' ∈ B₀' ∩ evenSupport G' L' ↔ u ∈ B₀ := by
          rw [Finset.mem_inter, hq2'_mem_B0']; simp [hact2.1, hq2'_S]
        have h2_0 : (if Even (G.degree q₂) ∧ q₂ ∉ B₀ ∧ u ∈ B₀ then 1 else 0) = 0 :=
          if_neg (fun h => hnev2 h.1)
        rw [h2_0] at hsl
        simp only [hq2_nB, hq2_nS, hv_nS, huS, h2', hq2'_mem_B0', hact2.1, true_and, ↓reduceIte]
        by_cases hq1_ev : Even (G.degree q₁)
        · have hq1_nodd : ¬Odd (G.degree q₁) := Nat.not_odd_iff_even.mpr hq1_ev
          have hq1'_nB : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => hq1_nodd h.1
          have hq1'_nS : q1' ∉ B₀' ∩ evenSupport G' L' := fun h => hq1'_nB (Finset.mem_inter.mp h).1
          rw [if_neg hq1'_nB, if_neg hq1'_nS]
          by_cases hq1B : q₁ ∈ B₀
          · have hvB := hv_of_q1_B hq1B
            rw [if_neg (fun h => h.2.1 hq1B)] at hsl
            have hle : (if q₁ ∈ B₀ ∩ evenSupport G L then 1 else 0) ≤ 1 := by split_ifs <;> omega
            rw [if_pos hvB, if_pos hq1B]; omega
          · have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => hq1B (Finset.mem_inter.mp h).1
            rw [if_neg hq1B, if_neg hq1_nS]
            by_cases hvB : v ∈ B₀
            · rw [if_pos ⟨hq1_ev, hq1B, hvB⟩] at hsl; rw [if_pos hvB]; omega
            · rw [if_neg (fun h => hvB h.2.2)] at hsl; rw [if_neg hvB]; omega
        · have hq1_odd : Odd (G.degree q₁) := Nat.not_even_iff_odd.mp hq1_ev
          have hq1_nB : q₁ ∉ B₀ := fun h => hq1_ev (hB₀ q₁ h)
          have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => hq1_nB (Finset.mem_inter.mp h).1
          have hq1'_nS : q1' ∉ B₀' ∩ evenSupport G' L' := fun h =>
            hact1 ⟨hq1_odd, (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2⟩
          rw [if_neg (fun h => hq1_ev h.1)] at hsl
          simp only [hq1_nB, hq1_nS, hq1'_nS, hq1'_mem_B0', hq1_odd, true_and, ↓reduceIte]; omega
      · -- **`(KEEP1, KEEP2)`:** `ec_G(u)=0, ec_G(v)=0, ec_G(q₁)=ec'(q₁')+1, ec_G(q₂)=ec'(q₂')+1`!
        obtain ⟨L, hL, hu0, hv0, hz_ec⟩ :=
          c3_surgery_keep_keep huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
        have hcl : IsCleanDecomp G L := by
          refine ⟨hL, ?_, ?_⟩
          · intro x hodd
            by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
            by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount L x = _ at h
            by_cases hz1 : x = q₁
            · have hz2 : x ≠ q₂ := by rw [hz1]; exact hq12
              rw [if_pos hz1, if_neg hz2] at h
              have : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
              have hev' : Even (G'.degree q1') := ((hpar_flip q1').1 (Or.inl hq1'_val)).mpr (hq1'_val ▸ (hz1 ▸ hodd))
              rcases hcl'.2.2 q1' hev' with h0 | h2
              · rw [this, h0] at h; exact h
              · exact absurd ⟨hz1 ▸ hodd, h2⟩ hact1
            · by_cases hz2 : x = q₂
              · rw [if_neg hz1, if_pos hz2] at h
                have : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
                have hev' : Even (G'.degree q2') := ((hpar_flip q2').1 (Or.inr hq2'_val)).mpr (hq2'_val ▸ (hz2 ▸ hodd))
                rcases hcl'.2.2 q2' hev' with h0 | h2
                · rw [this, h0] at h; exact h
                · exact absurd ⟨hz2 ▸ hodd, h2⟩ hact2
              · rw [if_neg hz1, if_neg hz2] at h; simp only [add_zero] at h
                rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hz1 hz2).mp (Nat.not_even_iff_odd.mpr hodd)))
          · intro x hev
            by_cases hxu : x = u; · rw [hxu, hu0]; exact Or.inl rfl
            by_cases hxv : x = v; · rw [hxv, hv0]; exact Or.inl rfl
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount L x = _ at h
            by_cases hz1 : x = q₁
            · have hz2 : x ≠ q₂ := by rw [hz1]; exact hq12
              rw [if_pos hz1, if_neg hz2] at h
              have hodd' : Odd (G'.degree z) :=
                Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inl hz1)).mp h')) hev)
              rw [hcl'.2.1 z hodd'] at h; exact Or.inr (by omega)
            · by_cases hz2 : x = q₂
              · rw [if_neg hz1, if_pos hz2] at h
                have hodd' : Odd (G'.degree z) :=
                  Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inr hz2)).mp h')) hev)
                rw [hcl'.2.1 z hodd'] at h; exact Or.inr (by omega)
              · rw [if_neg hz1, if_neg hz2] at h; simp only [add_zero] at h
                rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hz1 hz2).mpr hev)
        refine hcard_bridge L L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rw [if_neg h1, if_neg h2] at this; omega) sl hbd' ?_
        have hu_nS : u ∉ B₀ ∩ evenSupport G L := fun h => by
          have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hu0] at this; omega
        have hv_nS : v ∉ B₀ ∩ evenSupport G L := fun h => by
          have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hv0] at this; omega
        rw [if_neg hu_nS, if_neg hv_nS]
        have hq1_le : (if q₁ ∈ B₀ ∩ evenSupport G L then 1 else 0) ≤ (if q₁ ∈ B₀ then 1 else 0) := by
          by_cases h : q₁ ∈ B₀ ∩ evenSupport G L
          · rw [if_pos h, if_pos (Finset.mem_inter.mp h).1]
          · rw [if_neg h]; split_ifs <;> omega
        have hq2_le : (if q₂ ∈ B₀ ∩ evenSupport G L then 1 else 0) ≤ (if q₂ ∈ B₀ then 1 else 0) := by
          by_cases h : q₂ ∈ B₀ ∩ evenSupport G L
          · rw [if_pos h, if_pos (Finset.mem_inter.mp h).1]
          · rw [if_neg h]; split_ifs <;> omega
        by_cases h1ev : Even (G.degree q₁) <;> by_cases h2ev : Even (G.degree q₂)
        · have huB := hu_of_q1_ev h1ev; have hvB := hv_of_q2_ev h2ev
          have h1nB : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr h1ev) h.1
          have h2nB : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr h2ev) h.1
          rw [if_neg h1nB, if_neg h2nB, if_pos huB, if_pos hvB]
          by_cases h1B : q₁ ∈ B₀ <;> by_cases h2B : q₂ ∈ B₀ <;>
            simp only [h1ev, h2ev, h1B, h2B, huB, hvB, not_true_eq_false, not_false_eq_true,
              and_true, and_false, ↓reduceIte] at hsl hq1_le hq2_le ⊢ <;>
            omega
        · have huB := hu_of_q1_ev h1ev
          have h2odd : Odd (G.degree q₂) := Nat.not_even_iff_odd.mp h2ev
          have h2nB : q₂ ∉ B₀ := fun h => h2ev (hB₀ q₂ h)
          have h2nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => h2nB (Finset.mem_inter.mp h).1
          have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr h1ev) h.1
          simp only [h1nB', h2nB, h2nS, huB, hq2'_mem_B0', h2odd, true_and, ↓reduceIte]
          have h2_0 : (if Even (G.degree q₂) ∧ q₂ ∉ B₀ ∧ u ∈ B₀ then 1 else 0) = 0 := if_neg (fun h => h2ev h.1)
          rw [h2_0] at hsl
          by_cases h1B : q₁ ∈ B₀
          · have hvB := hv_of_q1_B h1B
            rw [if_neg (fun h => h.2.1 h1B)] at hsl
            rw [if_pos h1B] at hq1_le; rw [if_pos hvB, if_pos h1B]; omega
          · rw [if_neg h1B, if_neg (fun h => h1B (Finset.mem_inter.mp h).1)]
            by_cases hvB : v ∈ B₀
            · rw [if_pos ⟨h1ev, h1B, hvB⟩] at hsl; rw [if_pos hvB]; omega
            · rw [if_neg (fun h => hvB h.2.2)] at hsl; rw [if_neg hvB]; omega
        · have hvB := hv_of_q2_ev h2ev
          have h1odd : Odd (G.degree q₁) := Nat.not_even_iff_odd.mp h1ev
          have h1nB : q₁ ∉ B₀ := fun h => h1ev (hB₀ q₁ h)
          have h1nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => h1nB (Finset.mem_inter.mp h).1
          have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr h2ev) h.1
          simp only [h2nB', h1nB, h1nS, hvB, hq1'_mem_B0', h1odd, true_and, ↓reduceIte]
          rw [if_neg (fun h => h1ev h.1)] at hsl
          by_cases h2B : q₂ ∈ B₀
          · have huB := hu_of_q2_B h2B
            rw [if_neg (fun h => h.2.1 h2B)] at hsl
            rw [if_pos h2B] at hq2_le; rw [if_pos huB, if_pos h2B]; omega
          · rw [if_neg h2B, if_neg (fun h => h2B (Finset.mem_inter.mp h).1)]
            by_cases huB : u ∈ B₀
            · rw [if_pos ⟨h2ev, h2B, huB⟩] at hsl; rw [if_pos huB]; omega
            · rw [if_neg (fun h => huB h.2.2)] at hsl; rw [if_neg huB]; omega
        · have h1odd : Odd (G.degree q₁) := Nat.not_even_iff_odd.mp h1ev
          have h2odd : Odd (G.degree q₂) := Nat.not_even_iff_odd.mp h2ev
          have h1nB : q₁ ∉ B₀ := fun h => h1ev (hB₀ q₁ h)
          have h2nB : q₂ ∉ B₀ := fun h => h2ev (hB₀ q₂ h)
          have h1nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => h1nB (Finset.mem_inter.mp h).1
          have h2nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => h2nB (Finset.mem_inter.mp h).1
          have h1_0 : (if Even (G.degree q₁) ∧ q₁ ∉ B₀ ∧ v ∈ B₀ then 1 else 0) = 0 := if_neg (fun h => h1ev h.1)
          have h2_0 : (if Even (G.degree q₂) ∧ q₂ ∉ B₀ ∧ u ∈ B₀ then 1 else 0) = 0 := if_neg (fun h => h2ev h.1)
          rw [h1_0, h2_0] at hsl
          simp only [h1nB, h2nB, h1nS, h2nS, hq1'_mem_B0', hq2'_mem_B0', h1odd, h2odd, true_and, ↓reduceIte]; omega
  -- Now dispatch `C₁ = C₂` (connected `G'`) vs `C₁ ≠ C₂` (2-component `G'`)!
  let C₁ := G'.connectedComponentMk q1'
  let C₂ := G'.connectedComponentMk q2'
  have hcomp_eq_all : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂ := by
    intro C
    obtain ⟨x, hxC⟩ := C.nonempty_supp
    have hx_eq : G'.connectedComponentMk x = C := hxC
    rcases bpC3Graph_comp_eq_q1_or_q2 hconn huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃
        ⟨hut3.symm, hvt3.symm⟩ ⟨huw3.symm, hvw3.symm⟩ x with hr1 | hr2
    · left; rw [← hx_eq]; dsimp only [C₁]
      by_cases he1 : G.Adj t₃ c₂
      · have hq : q1' = t3' := by dsimp [q1']; rw [if_pos he1]
        rw [hq]; exact hr1
      · have hq : q1' = c2' := by dsimp [q1']; rw [if_neg he1]
        have hadj : G'.Adj t3' c2' := Or.inr (Or.inl rfl)
        rw [hq]; exact hr1.trans (ConnectedComponent.eq.mpr hadj.reachable)
    · right; rw [← hx_eq]; dsimp only [C₂]
      by_cases he2 : G.Adj c₁ w₃
      · have hq : q2' = w3' := by dsimp [q2']; rw [if_pos he2]
        rw [hq]; exact hr2
      · have hq : q2' = c1' := by dsimp [q2']; rw [if_neg he2]
        have hadj : G'.Adj w3' c1' := Or.inr (Or.inr Sym2.eq_swap)
        rw [hq]; exact hr2.trans (ConnectedComponent.eq.mpr hadj.reachable)
  by_cases hC12 : C₁ = C₂
  · -- **Subcase M1: `G'` is CONNECTED (`∀ C, C = C₁`)!**
    by_cases hef1 : IsExcFullComp G' B₀' C₁
    · -- `G'` is isomorphic to `G'.induce C₁.supp` (since `C₁.supp = Set.univ`!) → `c3_connected_exc_win`!
      have hall_C1 : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z ∈ C₁.supp := fun z => by
        rcases hcomp_eq_all (G'.connectedComponentMk z) with h | h
        · exact h
        · exact h.trans hC12.symm
      let e_univ : G'.induce C₁.supp ≃g G' :=
        { toFun := Subtype.val
          invFun := fun z => ⟨z, hall_C1 z⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have hexcG' : IsExcGraph G' := isExcGraph_of_iso e_univ hef1.1
      have hfull_B0' : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, Even (G'.degree z) →
          (if z.1 = q₁ then Odd (G.degree z.1) ∧ v ∈ B₀
           else if z.1 = q₂ then Odd (G.degree z.1) ∧ u ∈ B₀
           else z.1 ∈ B₀) := by
        intro z hz
        have hzC : Even ((G'.induce C₁.supp).degree ⟨z, hall_C1 z⟩) := by
          rw [degree_induce_comp G' C₁ ⟨z, hall_C1 z⟩]; exact hz
        exact (Finset.mem_filter.mp (hef1.2 ⟨z, hall_C1 z⟩ hzC)).2
      exact c3_connected_exc_win hΔ hB₀ hNR2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hexcG' h0A h0B hfull_B0'
    · -- Connected `G'`, NOT `exc_full` → `sl = 0` → `hstd_solve`!
      have hno_exc : ∀ C : G'.ConnectedComponent, ¬IsExcFullComp G' B₀' C := fun C hC =>
        hef1 ((hcomp_eq_all C).elim (fun h => h ▸ hC) (fun h => (h.trans hC12.symm) ▸ hC))
      classical
      obtain ⟨L', hcl', hbd', _, _⟩ :=
        halfCleanExc_disconn G' hcomp B₀' hB0'_ev (fun C h => (hno_exc C h).elim) (fun C h => (hno_exc C h).elim)
      have hexc_zero : ((Finset.univ : Finset G'.ConnectedComponent).filter (fun C => IsExcFullComp G' B₀' C)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro C _; exact hno_exc C
      rw [hexc_zero, add_zero] at hbd'
      exact hstd_solve L' 0 hcl' hbd' (Nat.zero_le _)
  · -- **Subcase M2: `G'` is DISCONNECTED (`C₁ ≠ C₂`, exact 2 components `{C₁, C₂}`)!**
    -- Key `exc_full` implication for `Even q₁` / `Even q₂`:
    have hv_of_q1_ev_exc : Even (G.degree q₁) → IsExcGraph (G'.induce C₁.supp) → v ∈ B₀ := by
      intro hev1 hexc1
      by_cases he1 : G.Adj t₃ c₂
      · by_contra hvn
        have hc2_odd : Odd (G.degree c₂) := Nat.not_even_iff_odd.mp fun hev2 =>
          hvn (mem_B0_of_noRule2 hNR2 hdv huv.symm (hv_adj c₂ (by simp)) huc2 (by rw [hdu]; decide) hev2)
        have ht3_in : t3' ∈ C₁.supp := by
          have : q1' = t3' := by dsimp [q1']; rw [if_pos he1]
          rw [← this]; rfl
        have hc2_in : c2' ∈ C₁.supp := by
          have hadj : G'.Adj t3' c2' := Or.inl he1
          have h1 : G'.connectedComponentMk t3' = C₁ := ht3_in
          rw [← h1]; exact ConnectedComponent.eq.mpr hadj.symm.reachable
        have ht3_odd' : Odd ((G'.induce C₁.supp).degree ⟨t3', ht3_in⟩) := by
          rw [degree_induce_comp G' C₁ ⟨t3', ht3_in⟩]
          have h := hdeg_ex t3'; dsimp only [t3'] at h; rw [if_pos rfl, if_pos he1] at h
          have h1 := hge1_u t₃ (by simp)
          have ht3_ev : Even (G.degree t₃) := by
            have hq : q₁ = t₃ := by dsimp [q₁]; rw [if_pos he1]
            rwa [hq] at hev1
          rw [h, Nat.odd_iff]; rw [Nat.even_iff] at ht3_ev; omega
        have hc2_odd' : Odd ((G'.induce C₁.supp).degree ⟨c2', hc2_in⟩) := by
          rw [degree_induce_comp G' C₁ ⟨c2', hc2_in⟩]
          have h := hdeg_ex c2'; dsimp only [c2'] at h; rw [if_neg hc2t3, if_pos rfl, if_pos he1] at h
          have h2 := hge2_c c₂ (by simp)
          rw [h, Nat.odd_iff]; rw [Nat.odd_iff] at hc2_odd; omega
        exact not_isExcGraph_of_adj_odd (a := ⟨t3', ht3_in⟩) (b := ⟨c2', hc2_in⟩) (Or.inl he1) ht3_odd' hc2_odd' hexc1
      · have hq : q₁ = c₂ := by dsimp [q₁]; rw [if_neg he1]
        exact mem_B0_of_noRule2 hNR2 hdv huv.symm (hv_adj c₂ (by simp)) huc2 (by rw [hdu]; decide) (hq ▸ hev1)
    have hu_of_q2_ev_exc : Even (G.degree q₂) → IsExcGraph (G'.induce C₂.supp) → u ∈ B₀ := by
      intro hev2 hexc2
      by_cases he2 : G.Adj c₁ w₃
      · by_contra hun
        have hc1_odd : Odd (G.degree c₁) := Nat.not_even_iff_odd.mp fun hev1 =>
          hun (mem_B0_of_noRule2 hNR2 hdu huv (hu_adj c₁ (by simp)) hvc1 (by rw [hdv]; decide) hev1)
        have hw3_in : w3' ∈ C₂.supp := by
          have : q2' = w3' := by dsimp [q2']; rw [if_pos he2]
          rw [← this]; rfl
        have hc1_in : c1' ∈ C₂.supp := by
          have hadj : G'.Adj w3' c1' := Or.inl he2.symm
          have h1 : G'.connectedComponentMk w3' = C₂ := hw3_in
          rw [← h1]; exact ConnectedComponent.eq.mpr hadj.symm.reachable
        have hw3_odd' : Odd ((G'.induce C₂.supp).degree ⟨w3', hw3_in⟩) := by
          rw [degree_induce_comp G' C₂ ⟨w3', hw3_in⟩]
          have h := hdeg_ex w3'; dsimp only [w3'] at h; rw [if_neg htw.symm, if_neg hc2w3.symm, if_pos rfl, if_pos he2] at h
          have h1 := hge1_v w₃ (by simp)
          have hw3_ev : Even (G.degree w₃) := by
            have hq : q₂ = w₃ := by dsimp [q₂]; rw [if_pos he2]
            rwa [hq] at hev2
          rw [h, Nat.odd_iff]; rw [Nat.even_iff] at hw3_ev; omega
        have hc1_odd' : Odd ((G'.induce C₂.supp).degree ⟨c1', hc1_in⟩) := by
          rw [degree_induce_comp G' C₂ ⟨c1', hc1_in⟩]
          have h := hdeg_ex c1'; dsimp only [c1'] at h; rw [if_neg hc1t3, if_neg hc12, if_neg hc₁w₃, if_pos rfl, if_pos he2] at h
          have h2 := hge2_c c₁ (by simp)
          rw [h, Nat.odd_iff]; rw [Nat.odd_iff] at hc1_odd; omega
        exact not_isExcGraph_of_adj_odd (a := ⟨w3', hw3_in⟩) (b := ⟨c1', hc1_in⟩) (Or.inl he2.symm) hw3_odd' hc1_odd' hexc2
      · have hq : q₂ = c₁ := by dsimp [q₂]; rw [if_neg he2]
        exact mem_B0_of_noRule2 hNR2 hdu huv (hu_adj c₁ (by simp)) hvc1 (by rw [hdv]; decide) (hq ▸ hev2)
    -- Choose custom decompositions on `C₁` and `C₂` via `excGraph_exists_piece_avoid`!
    let bad1' : {z : V // z ≠ u ∧ z ≠ v} := if G.Adj t₃ c₂ then c2' else t3'
    let bad2' : {z : V // z ≠ u ∧ z ≠ v} := if G.Adj c₁ w₃ then c1' else w3'
    have hbad1_in : bad1' ∈ C₁.supp := by
      have hadj : G'.Adj q1' bad1' := by
        dsimp [q1', bad1']; split_ifs; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inl Sym2.eq_swap)
      exact ConnectedComponent.eq.mpr hadj.symm.reachable
    have hbad2_in : bad2' ∈ C₂.supp := by
      have hadj : G'.Adj q2' bad2' := by
        dsimp [q2', bad2']; split_ifs; exact Or.inr (Or.inr Sym2.eq_swap); exact Or.inr (Or.inr rfl)
      exact ConnectedComponent.eq.mpr hadj.symm.reachable
    have hq1_ne_bad1 : (⟨q1', rfl⟩ : C₁.supp) ≠ ⟨bad1', hbad1_in⟩ := by
      intro h; have h1 := congrArg (fun x : C₁.supp => x.1.1) h
      dsimp [q1', bad1'] at h1; split_ifs at h1; exact ht₃c₂ h1; exact ht₃c₂.symm h1
    have hq2_ne_bad2 : (⟨q2', rfl⟩ : C₂.supp) ≠ ⟨bad2', hbad2_in⟩ := by
      intro h; have h1 := congrArg (fun x : C₂.supp => x.1.1) h
      dsimp [q2', bad2'] at h1; split_ifs at h1; exact hc₁w₃.symm h1; exact hc₁w₃ h1
    -- For ANY component `C` with `IsExcFullComp G' B₀' C`, build custom decomp!
    have hcustom_ex : ∀ C : G'.ConnectedComponent, IsExcFullComp G' B₀' C →
        ∃ Lc : List (PathPiece (G'.induce C.supp)),
          IsCleanDecomp (G'.induce C.supp) Lc ∧
          2 * ((Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀')) ∩ evenSupport (G'.induce C.supp) Lc).card ≤
            (Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀')).card + 1 ∧
          (∀ hC1 : C = C₁,
            (Even ((G'.induce C.supp).degree ⟨q1', hC1 ▸ rfl⟩) → ⟨q1', hC1 ▸ rfl⟩ ∈ evenSupport (G'.induce C.supp) Lc) ∧
            ∃ P ∈ Lc, (q1' = P.fst.1 ∨ q1' = P.snd.1) ∧ (⟨bad1', hC1 ▸ hbad1_in⟩ : C.supp) ∉ P.walk.support) ∧
          (∀ hC2 : C = C₂,
            (Even ((G'.induce C.supp).degree ⟨q2', hC2 ▸ rfl⟩) → ⟨q2', hC2 ▸ rfl⟩ ∈ evenSupport (G'.induce C.supp) Lc) ∧
            ∃ P ∈ Lc, (q2' = P.fst.1 ∨ q2' = P.snd.1) ∧ (⟨bad2', hC2 ▸ hbad2_in⟩ : C.supp) ∉ P.walk.support) := by
      intro C hef
      have hB0C_eq : Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀') =
          Finset.univ.filter (fun x : C.supp => Even ((G'.induce C.supp).degree x)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx => by rw [degree_induce_comp G' C x]; exact hB0'_ev x.1 hx, fun hx => hef.2 x hx⟩
      rcases hcomp_eq_all C with rfl | rfl
      · obtain ⟨Lc, hclC, hbdC, hqS, P, hP, hPend, hPnb⟩ := excGraph_exists_piece_avoid hef.1 hq1_ne_bad1
        refine ⟨Lc, hclC, ?_, fun _ => ⟨hqS, P, hP, ?_, hPnb⟩, fun h => absurd h hC12⟩
        · rw [hB0C_eq]; exact (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_right)).trans hbdC
        · rcases hPend with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
      · obtain ⟨Lc, hclC, hbdC, hqS, P, hP, hPend, hPnb⟩ := excGraph_exists_piece_avoid hef.1 hq2_ne_bad2
        refine ⟨Lc, hclC, ?_, fun h => absurd h.symm hC12, fun _ => ⟨hqS, P, hP, ?_, hPnb⟩⟩
        · rw [hB0C_eq]; exact (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_right)).trans hbdC
        · rcases hPend with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
    classical
    let custom : ∀ C : G'.ConnectedComponent, IsExcFullComp G' B₀' C → List (PathPiece (G'.induce C.supp)) :=
      fun C hef => Classical.choose (hcustom_ex C hef)
    have hcustom_spec : ∀ C hef,
        IsCleanDecomp (G'.induce C.supp) (custom C hef) ∧
        2 * ((Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀')) ∩ evenSupport (G'.induce C.supp) (custom C hef)).card ≤
          (Finset.univ.filter (fun x : C.supp => x.1 ∈ B₀')).card + 1 ∧
        (∀ hC1 : C = C₁,
          (Even ((G'.induce C.supp).degree ⟨q1', hC1 ▸ rfl⟩) → ⟨q1', hC1 ▸ rfl⟩ ∈ evenSupport (G'.induce C.supp) (custom C hef)) ∧
          ∃ P ∈ custom C hef, (q1' = P.fst.1 ∨ q1' = P.snd.1) ∧ (⟨bad1', hC1 ▸ hbad1_in⟩ : C.supp) ∉ P.walk.support) ∧
        (∀ hC2 : C = C₂,
          (Even ((G'.induce C.supp).degree ⟨q2', hC2 ▸ rfl⟩) → ⟨q2', hC2 ▸ rfl⟩ ∈ evenSupport (G'.induce C.supp) (custom C hef)) ∧
          ∃ P ∈ custom C hef, (q2' = P.fst.1 ∨ q2' = P.snd.1) ∧ (⟨bad2', hC2 ▸ hbad2_in⟩ : C.supp) ∉ P.walk.support) :=
      fun C hef => Classical.choose_spec (hcustom_ex C hef)
    obtain ⟨L', hcl', hbd', hsupp_comp, hmem_custom⟩ :=
      halfCleanExc_disconn G' hcomp B₀' hB0'_ev custom (fun C hef => ⟨(hcustom_spec C hef).1, (hcustom_spec C hef).2.1⟩)
    -- Bound the number of `exc_full` components by `(if ef1 then 1 else 0) + (if ef2 then 1 else 0)`!
    have hexc_card : ((Finset.univ : Finset G'.ConnectedComponent).filter (fun C => IsExcFullComp G' B₀' C)).card =
        (if IsExcFullComp G' B₀' C₁ then 1 else 0) + (if IsExcFullComp G' B₀' C₂ then 1 else 0) := by
      have hEq : (Finset.univ : Finset G'.ConnectedComponent) = {C₁, C₂} := by
        ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hcomp_eq_all C
      rw [hEq, Finset.card_filter, Finset.sum_pair hC12]
    rw [hexc_card] at hbd'
    -- Extract lifted mergeable pieces `P₁ ∈ L'` (when `ef1`) and `P₂ ∈ L'` (when `ef2`)!
    have hC1_disj_C2 : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z ∈ C₁.supp → z ∈ C₂.supp → False := fun z h1 h2 =>
      hC12 (h1.symm.trans h2)
    have hnot_C1_c1w3 : c1' ∉ C₁.supp ∧ w3' ∉ C₁.supp := by
      have hc1_C2 : c1' ∈ C₂.supp := by
        by_cases he2 : G.Adj c₁ w₃
        · exact (show bad2' = c1' by dsimp [bad2']; rw [if_pos he2]) ▸ hbad2_in
        · exact (show q2' = c1' by dsimp [q2']; rw [if_neg he2]) ▸ rfl
      have hw3_C2 : w3' ∈ C₂.supp := by
        by_cases he2 : G.Adj c₁ w₃
        · exact (show q2' = w3' by dsimp [q2']; rw [if_pos he2]) ▸ rfl
        · exact (show bad2' = w3' by dsimp [bad2']; rw [if_neg he2]) ▸ hbad2_in
      exact ⟨fun h => hC1_disj_C2 c1' h hc1_C2, fun h => hC1_disj_C2 w3' h hw3_C2⟩
    have hnot_C2_c2t3 : c2' ∉ C₂.supp ∧ t3' ∉ C₂.supp := by
      have hc2_C1 : c2' ∈ C₁.supp := by
        by_cases he1 : G.Adj t₃ c₂
        · exact (show bad1' = c2' by dsimp [bad1']; rw [if_pos he1]) ▸ hbad1_in
        · exact (show q1' = c2' by dsimp [q1']; rw [if_neg he1]) ▸ rfl
      have ht3_C1 : t3' ∈ C₁.supp := by
        by_cases he1 : G.Adj t₃ c₂
        · exact (show q1' = t3' by dsimp [q1']; rw [if_pos he1]) ▸ rfl
        · exact (show bad1' = t3' by dsimp [bad1']; rw [if_neg he1]) ▸ hbad1_in
      exact ⟨fun h => hC1_disj_C2 c2' hc2_C1 h, fun h => hC1_disj_C2 t3' ht3_C1 h⟩
    have hget_P1 : ∀ (hef1 : IsExcFullComp G' B₀' C₁),
        (Odd (G.degree q₁) → q1' ∈ B₀' ∩ evenSupport G' L') ∧
        ∃ P₁ ∈ L', (∀ z ∈ P₁.walk.support, z ∈ C₁.supp) ∧
          (q₁ = P₁.fst.1 ∨ q₁ = P₁.snd.1) ∧ (q₂ ≠ P₁.fst.1 ∧ q₂ ≠ P₁.snd.1) ∧
          s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet ∧
          s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet ∧
          (∀ x ∈ P₁.walk.support,
            (x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃) ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃)) → x.1 = q₁) := by
      intro hef1
      obtain ⟨hq1S_C, Q₁, hQ1_mem, hQ1_end, hQ1_nb⟩ := (hcustom_spec C₁ hef1).2.2.1 rfl
      let P₁ := PathPiece.map (indHom G' C₁.supp) Subtype.val_injective Q₁
      have hP1_mem : P₁ ∈ L' := hmem_custom C₁ hef1 Q₁ hQ1_mem
      have hP1_supp : ∀ z ∈ P₁.walk.support, z ∈ C₁.supp := by
        intro z hz; simp only [P₁, PathPiece.map, Walk.support_map, List.mem_map] at hz
        rcases hz with ⟨x, _, rfl⟩; exact x.2
      have hP1_nb : bad1' ∉ P₁.walk.support := by
        intro h; simp only [P₁, PathPiece.map, Walk.support_map, List.mem_map] at h
        rcases h with ⟨x, hx, hxv⟩
        have hxeq : x = ⟨bad1', hbad1_in⟩ := Subtype.ext hxv
        rw [hxeq] at hx; exact hQ1_nb hx
      constructor
      · intro hodd1
        have hev1' : Even (G'.degree q1') := ((hpar_flip q1').1 (Or.inl hq1'_val)).mpr (hq1'_val ▸ hodd1)
        have hevC : Even ((G'.induce C₁.supp).degree ⟨q1', rfl⟩) := by
          rw [degree_induce_comp G' C₁ ⟨q1', rfl⟩]; exact hev1'
        have hq1B' : q1' ∈ B₀' := hef1.2 ⟨q1', rfl⟩ hevC
        have hq1SC := hq1S_C hevC
        -- Since `q1' ∈ evenSupport (G'.induce C₁.supp) (custom C₁ hef1)`, its endCount in `custom C₁ hef1` is 2,
        -- hence in `L'` is ≥ 2, so `= 2` by cleanliness!
        have hec2 : endCount L' q1' = 2 := by
          have h2C : endCount (custom C₁ hef1) ⟨q1', rfl⟩ = 2 := (mem_evenSupport.mp hq1SC).2
          obtain ⟨A, B, R0, hperm0, hAe, hBe⟩ := exists_two_pieces_ending_at (by omega : 2 ≤ endCount (custom C₁ hef1) ⟨q1', rfl⟩)
          have hA_in : PathPiece.map (indHom G' C₁.supp) Subtype.val_injective A ∈ L' :=
            hmem_custom C₁ hef1 A (hperm0.symm.subset (by simp))
          have hB_in : PathPiece.map (indHom G' C₁.supp) Subtype.val_injective B ∈ L' :=
            hmem_custom C₁ hef1 B (hperm0.symm.subset (by simp))
          have hne_AB : PathPiece.map (indHom G' C₁.supp) Subtype.val_injective A ≠
              PathPiece.map (indHom G' C₁.supp) Subtype.val_injective B := by
            intro heq
            have hpd := pairwiseEdgeDisj_of_perm hperm0 (hcustom_spec C₁ hef1).1.1.1
            rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
            have hdisj := hpd.1 B (by simp)
            have hne_edges : A.walk.edges ≠ [] := by
              intro hnil; exact A.ne_ends (SimpleGraph.Walk.eq_of_length_eq_zero (by rw [← SimpleGraph.Walk.length_edges, hnil]; rfl))
            obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil A.walk.edges hne_edges
            have he0A : e0 ∈ A.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr he0
            have he0B : e0 ∈ B.walk.toSubgraph.edgeSet := by
              have h1 : Sym2.map Subtype.val e0 ∈ (PathPiece.map (indHom G' C₁.supp) Subtype.val_injective A).walk.toSubgraph.edgeSet := by
                simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
                exact ⟨e0, he0, rfl⟩
              rw [heq] at h1
              simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map] at h1
              rcases h1 with ⟨e1, he1, heq1⟩
              exact (Walk.mem_edges_toSubgraph _).mpr ((Sym2.map.injective Subtype.val_injective heq1) ▸ he1)
            exact Set.disjoint_left.mp hdisj he0A he0B
          obtain ⟨R1, hp1⟩ := list_mem_perm_cons hA_in
          have hB_R1 : PathPiece.map (indHom G' C₁.supp) Subtype.val_injective B ∈ R1 := by
            rcases List.mem_cons.mp (hp1.subset hB_in) with h | h
            · exact absurd h.symm hne_AB
            · exact h
          obtain ⟨R2, hp2⟩ := list_mem_perm_cons hB_R1
          have hp12 : L'.Perm (PathPiece.map (indHom G' C₁.supp) Subtype.val_injective A ::
              PathPiece.map (indHom G' C₁.supp) Subtype.val_injective B :: R2) := hp1.trans (hp2.cons _)
          have hge2 : 2 ≤ endCount L' q1' := by
            rw [endCount_of_perm hp12, endCount_cons_eq, endCount_cons_eq]
            have h1 : q1' = (PathPiece.map (indHom G' C₁.supp) Subtype.val_injective A).fst ∨
                q1' = (PathPiece.map (indHom G' C₁.supp) Subtype.val_injective A).snd := by
              rcases hAe with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
            have h2 : q1' = (PathPiece.map (indHom G' C₁.supp) Subtype.val_injective B).fst ∨
                q1' = (PathPiece.map (indHom G' C₁.supp) Subtype.val_injective B).snd := by
              rcases hBe with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
            rw [if_pos h1, if_pos h2]; omega
          rcases hcl'.2.2 q1' hev1' with h0 | h2; omega; exact h2
        exact Finset.mem_inter.mpr ⟨hq1B', mem_evenSupport.mpr ⟨hev1', hec2⟩⟩
      · refine ⟨P₁, hP1_mem, hP1_supp, ?_, ?_, ?_, ?_, ?_⟩
        · rcases hQ1_end with h | h
          · exact Or.inl (hq1'_val.symm.trans (congrArg Subtype.val h))
          · exact Or.inr (hq1'_val.symm.trans (congrArg Subtype.val h))
        · constructor
          · intro h
            have hmem := hP1_supp P₁.fst (Walk.start_mem_support P₁.walk)
            have heq : P₁.fst = q2' := Subtype.ext (h.symm.trans hq2'_val.symm)
            rw [heq] at hmem; exact hC1_disj_C2 q2' hmem rfl
          · intro h
            have hmem := hP1_supp P₁.snd (Walk.end_mem_support P₁.walk)
            have heq : P₁.snd = q2' := Subtype.ext (h.symm.trans hq2'_val.symm)
            rw [heq] at hmem; exact hC1_disj_C2 q2' hmem rfl
        · rintro ⟨e, he, heq⟩
          have hbad_mem : bad1'.1 ∈ Sym2.map Subtype.val e := by
            rw [heq]; by_cases h : G.Adj t₃ c₂
            · have hb : bad1'.1 = c₂ := by dsimp [bad1']; rw [if_pos h]
              rw [hb]; simp
            · have hb : bad1'.1 = t₃ := by dsimp [bad1']; rw [if_neg h]
              rw [hb]; simp
          induction e using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, Sym2.mem_iff] at hbad_mem
          have hab := (Walk.mem_edges_toSubgraph _).mp he
          rcases hbad_mem with ha | hb
          · have h1 : a = bad1' := Subtype.ext ha.symm
            exact hP1_nb (h1 ▸ Walk.fst_mem_support_of_mem_edges _ hab)
          · have h1 : b = bad1' := Subtype.ext hb.symm
            exact hP1_nb (h1 ▸ Walk.snd_mem_support_of_mem_edges _ hab)
        · rintro ⟨e, he, heq⟩
          have hc1_mem : c₁ ∈ Sym2.map Subtype.val e := heq ▸ (by simp)
          induction e using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, Sym2.mem_iff] at hc1_mem
          have hab := (Walk.mem_edges_toSubgraph _).mp he
          rcases hc1_mem with ha | hb
          · have h1 : a = c1' := Subtype.ext ha.symm
            exact hnot_C1_c1w3.1 (h1 ▸ hP1_supp a (Walk.fst_mem_support_of_mem_edges _ hab))
          · have h1 : b = c1' := Subtype.ext hb.symm
            exact hnot_C1_c1w3.1 (h1 ▸ hP1_supp b (Walk.snd_mem_support_of_mem_edges _ hab))
        · intro x hx hcond
          rcases hcond with h | h | ⟨ha, h⟩ | ⟨ha, h⟩
          · have h1 : x = c1' := Subtype.ext h
            exact absurd (h1 ▸ hP1_supp x hx) hnot_C1_c1w3.1
          · by_cases he1 : G.Adj t₃ c₂
            · have hb : bad1' = c2' := by dsimp [bad1']; rw [if_pos he1]
              have h1 : x = bad1' := hb.symm ▸ (Subtype.ext h : x = c2')
              exact absurd (h1 ▸ hx) hP1_nb
            · rw [h]; dsimp [q₁]; rw [if_neg he1]
          · rw [h]; dsimp [q₁]; rw [if_pos ha]
          · have h1 : x = w3' := Subtype.ext h
            exact absurd (h1 ▸ hP1_supp x hx) hnot_C1_c1w3.2
    have hget_P2 : ∀ (hef2 : IsExcFullComp G' B₀' C₂),
        (Odd (G.degree q₂) → q2' ∈ B₀' ∩ evenSupport G' L') ∧
        ∃ P₂ ∈ L', (∀ z ∈ P₂.walk.support, z ∈ C₂.supp) ∧
          (q₂ = P₂.fst.1 ∨ q₂ = P₂.snd.1) ∧ (q₁ ≠ P₂.fst.1 ∧ q₁ ≠ P₂.snd.1) ∧
          s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet ∧
          s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet ∧
          (∀ x ∈ P₂.walk.support,
            (x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃) ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃)) → x.1 = q₂) := by
      intro hef2
      obtain ⟨hq2S_C, Q₂, hQ2_mem, hQ2_end, hQ2_nb⟩ := (hcustom_spec C₂ hef2).2.2.2 rfl
      let P₂ := PathPiece.map (indHom G' C₂.supp) Subtype.val_injective Q₂
      have hP2_mem : P₂ ∈ L' := hmem_custom C₂ hef2 Q₂ hQ2_mem
      have hP2_supp : ∀ z ∈ P₂.walk.support, z ∈ C₂.supp := by
        intro z hz; simp only [P₂, PathPiece.map, Walk.support_map, List.mem_map] at hz
        rcases hz with ⟨x, _, rfl⟩; exact x.2
      have hP2_nb : bad2' ∉ P₂.walk.support := by
        intro h; simp only [P₂, PathPiece.map, Walk.support_map, List.mem_map] at h
        rcases h with ⟨x, hx, hxv⟩
        have hxeq : x = ⟨bad2', hbad2_in⟩ := Subtype.ext hxv
        rw [hxeq] at hx; exact hQ2_nb hx
      constructor
      · intro hodd2
        have hev2' : Even (G'.degree q2') := ((hpar_flip q2').1 (Or.inr hq2'_val)).mpr (hq2'_val ▸ hodd2)
        have hevC : Even ((G'.induce C₂.supp).degree ⟨q2', rfl⟩) := by
          rw [degree_induce_comp G' C₂ ⟨q2', rfl⟩]; exact hev2'
        have hq2B' : q2' ∈ B₀' := hef2.2 ⟨q2', rfl⟩ hevC
        have hq2SC := hq2S_C hevC
        have hec2 : endCount L' q2' = 2 := by
          have h2C : endCount (custom C₂ hef2) ⟨q2', rfl⟩ = 2 := (mem_evenSupport.mp hq2SC).2
          obtain ⟨A, B, R0, hperm0, hAe, hBe⟩ := exists_two_pieces_ending_at (by omega : 2 ≤ endCount (custom C₂ hef2) ⟨q2', rfl⟩)
          have hA_in := hmem_custom C₂ hef2 A (hperm0.symm.subset (by simp))
          have hB_in := hmem_custom C₂ hef2 B (hperm0.symm.subset (by simp))
          have hne_AB : PathPiece.map (indHom G' C₂.supp) Subtype.val_injective A ≠
              PathPiece.map (indHom G' C₂.supp) Subtype.val_injective B := by
            intro heq
            have hpd := pairwiseEdgeDisj_of_perm hperm0 (hcustom_spec C₂ hef2).1.1.1
            rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
            have hdisj := hpd.1 B (by simp)
            have hne_edges : A.walk.edges ≠ [] := by
              intro hnil; exact A.ne_ends (SimpleGraph.Walk.eq_of_length_eq_zero (by rw [← SimpleGraph.Walk.length_edges, hnil]; rfl))
            obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil A.walk.edges hne_edges
            have he0A : e0 ∈ A.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr he0
            have he0B : e0 ∈ B.walk.toSubgraph.edgeSet := by
              have h1 : Sym2.map Subtype.val e0 ∈ (PathPiece.map (indHom G' C₂.supp) Subtype.val_injective A).walk.toSubgraph.edgeSet := by
                simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
                exact ⟨e0, he0, rfl⟩
              rw [heq] at h1
              simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map] at h1
              rcases h1 with ⟨e1, he1, heq1⟩
              exact (Walk.mem_edges_toSubgraph _).mpr ((Sym2.map.injective Subtype.val_injective heq1) ▸ he1)
            exact Set.disjoint_left.mp hdisj he0A he0B
          obtain ⟨R1, hp1⟩ := list_mem_perm_cons hA_in
          have hB_R1 : PathPiece.map (indHom G' C₂.supp) Subtype.val_injective B ∈ R1 := by
            rcases List.mem_cons.mp (hp1.subset hB_in) with h | h; exact absurd h.symm hne_AB; exact h
          obtain ⟨R2, hp2⟩ := list_mem_perm_cons hB_R1
          have hp12 := hp1.trans (hp2.cons _)
          have hge2 : 2 ≤ endCount L' q2' := by
            rw [endCount_of_perm hp12, endCount_cons_eq, endCount_cons_eq]
            have h1 : q2' = (PathPiece.map (indHom G' C₂.supp) Subtype.val_injective A).fst ∨
                q2' = (PathPiece.map (indHom G' C₂.supp) Subtype.val_injective A).snd := by
              rcases hAe with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
            have h2 : q2' = (PathPiece.map (indHom G' C₂.supp) Subtype.val_injective B).fst ∨
                q2' = (PathPiece.map (indHom G' C₂.supp) Subtype.val_injective B).snd := by
              rcases hBe with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
            rw [if_pos h1, if_pos h2]; omega
          rcases hcl'.2.2 q2' hev2' with h0 | h2; omega; exact h2
        exact Finset.mem_inter.mpr ⟨hq2B', mem_evenSupport.mpr ⟨hev2', hec2⟩⟩
      · refine ⟨P₂, hP2_mem, hP2_supp, ?_, ?_, ?_, ?_, ?_⟩
        · rcases hQ2_end with h | h
          · exact Or.inl (hq2'_val.symm.trans (congrArg Subtype.val h))
          · exact Or.inr (hq2'_val.symm.trans (congrArg Subtype.val h))
        · constructor
          · intro h
            have hmem := hP2_supp P₂.fst (Walk.start_mem_support P₂.walk)
            have heq : P₂.fst = q1' := Subtype.ext (h.symm.trans hq1'_val.symm)
            rw [heq] at hmem; exact hC1_disj_C2 q1' rfl hmem
          · intro h
            have hmem := hP2_supp P₂.snd (Walk.end_mem_support P₂.walk)
            have heq : P₂.snd = q1' := Subtype.ext (h.symm.trans hq1'_val.symm)
            rw [heq] at hmem; exact hC1_disj_C2 q1' rfl hmem
        · rintro ⟨e, he, heq⟩
          have hc2_mem : c₂ ∈ Sym2.map Subtype.val e := heq ▸ (by simp)
          induction e using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, Sym2.mem_iff] at hc2_mem
          have hab := (Walk.mem_edges_toSubgraph _).mp he
          rcases hc2_mem with ha | hb
          · have h1 : a = c2' := Subtype.ext ha.symm
            exact hnot_C2_c2t3.1 (h1 ▸ hP2_supp a (Walk.fst_mem_support_of_mem_edges _ hab))
          · have h1 : b = c2' := Subtype.ext hb.symm
            exact hnot_C2_c2t3.1 (h1 ▸ hP2_supp b (Walk.snd_mem_support_of_mem_edges _ hab))
        · rintro ⟨e, he, heq⟩
          have hbad_mem : bad2'.1 ∈ Sym2.map Subtype.val e := by
            rw [heq]; by_cases h : G.Adj c₁ w₃
            · have hb : bad2'.1 = c₁ := by dsimp [bad2']; rw [if_pos h]
              rw [hb]; simp
            · have hb : bad2'.1 = w₃ := by dsimp [bad2']; rw [if_neg h]
              rw [hb]; simp
          induction e using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, Sym2.mem_iff] at hbad_mem
          have hab := (Walk.mem_edges_toSubgraph _).mp he
          rcases hbad_mem with ha | hb
          · have h1 : a = bad2' := Subtype.ext ha.symm
            exact hP2_nb (h1 ▸ Walk.fst_mem_support_of_mem_edges _ hab)
          · have h1 : b = bad2' := Subtype.ext hb.symm
            exact hP2_nb (h1 ▸ Walk.snd_mem_support_of_mem_edges _ hab)
        · intro x hx hcond
          rcases hcond with h | h | ⟨ha, h⟩ | ⟨ha, h⟩
          · by_cases he2 : G.Adj c₁ w₃
            · have hb : bad2' = c1' := by dsimp [bad2']; rw [if_pos he2]
              have h1 : x = bad2' := hb.symm ▸ (Subtype.ext h : x = c1')
              exact absurd (h1 ▸ hx) hP2_nb
            · rw [h]; dsimp [q₂]; rw [if_neg he2]
          · have h1 : x = c2' := Subtype.ext h
            exact absurd (h1 ▸ hP2_supp x hx) hnot_C2_c2t3.1
          · have h1 : x = t3' := Subtype.ext h
            exact absurd (h1 ▸ hP2_supp x hx) hnot_C2_c2t3.2
          · rw [h]; dsimp [q₂]; rw [if_pos ha]
    -- Now dispatch on `m₁ := ef1 ∧ (Odd q₁ ∨ q₁ ∈ B₀)` and `m₂ := ef2 ∧ (Odd q₂ ∨ q₂ ∈ B₀)`!
    let sl := (if IsExcFullComp G' B₀' C₁ then 1 else 0) + (if IsExcFullComp G' B₀' C₂ then 1 else 0)
    by_cases hm1 : IsExcFullComp G' B₀' C₁ ∧ (Odd (G.degree q₁) ∨ q₁ ∈ B₀)
    · obtain ⟨hq1_oddS, P₁, hP1_mem, hP1_supp, hP1_end, hP1_nq2, hP1_ne1, hP1_ne2, hP1_av⟩ := hget_P1 hm1.1
      by_cases hm2 : IsExcFullComp G' B₀' C₂ ∧ (Odd (G.degree q₂) ∨ q₂ ∈ B₀)
      · -- **`m₁ ∧ m₂` → `c3_surgery_keep_keep_merge_both` (`-2 + -2 = -4` obliterates `sl = 2`)!**
        obtain ⟨hq2_oddS, P₂, hP2_mem, hP2_supp, hP2_end, _, hP2_ne1, hP2_ne2, hP2_av⟩ := hget_P2 hm2.1
        have hP12_ne : P₁ ≠ P₂ := fun h =>
          hC1_disj_C2 P₁.fst (hP1_supp _ (Walk.start_mem_support _)) (h ▸ hP2_supp _ (Walk.start_mem_support _))
        have hP12_disj : ∀ x ∈ P₁.walk.support, x ∉ P₂.walk.support := fun x h1 h2 =>
          hC1_disj_C2 x (hP1_supp x h1) (hP2_supp x h2)
        obtain ⟨R1, hp1⟩ := list_mem_perm_cons hP1_mem
        have hP2_R1 : P₂ ∈ R1 := by
          rcases List.mem_cons.mp (hp1.subset hP2_mem) with h | h; exact absurd h.symm hP12_ne; exact h
        obtain ⟨R2, hp2⟩ := list_mem_perm_cons hP2_R1
        have hperm12 : L'.Perm (P₁ :: P₂ :: R2) := hp1.trans (hp2.cons P₁)
        obtain ⟨L, hL, hu0, hv0, hz_ec⟩ :=
          c3_surgery_keep_keep_merge_both huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
            hperm12 hP1_end hP2_end hP1_ne1 hP1_ne2 hP2_ne1 hP2_ne2 hP1_av hP2_av hP12_disj
        have hcl : IsCleanDecomp G L := by
          refine ⟨hL, ?_, ?_⟩
          · intro x hodd
            by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
            by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount L x = _ at h
            by_cases hz1 : x = q₁
            · rw [if_pos (Or.inl hz1)] at h
              have : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
              have hS := hq1_oddS (hz1 ▸ hodd)
              rw [this, (mem_evenSupport.mp (Finset.mem_inter.mp hS).2).2] at h; exact h
            · by_cases hz2 : x = q₂
              · rw [if_pos (Or.inr hz2)] at h
                have : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
                have hS := hq2_oddS (hz2 ▸ hodd)
                rw [this, (mem_evenSupport.mp (Finset.mem_inter.mp hS).2).2] at h; exact h
              · rw [if_neg (not_or.mpr ⟨hz1, hz2⟩)] at h
                rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hz1 hz2).mp (Nat.not_even_iff_odd.mpr hodd)))
          · intro x hev
            by_cases hxu : x = u; · rw [hxu, hu0]; exact Or.inl rfl
            by_cases hxv : x = v; · rw [hxv, hv0]; exact Or.inl rfl
            let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            have h := hz_ec z; change endCount L x = _ at h
            by_cases hz1 : x = q₁ ∨ x = q₂
            · rw [if_pos hz1] at h
              have hodd' : Odd (G'.degree z) :=
                Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 hz1).mp h')) hev)
              rw [hcl'.2.1 z hodd'] at h; exact Or.inl h
            · rw [if_neg hz1] at h; push Not at hz1
              rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hz1.1 hz1.2).mpr hev)
        refine hcard_bridge L L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rwa [if_neg (not_or.mpr ⟨h1, h2⟩)] at this) sl hbd' ?_
        have hsl2 : sl = 2 := by dsimp [sl]; rw [if_pos hm1.1, if_pos hm2.1]
        have hu_nS : u ∉ B₀ ∩ evenSupport G L := fun h => by
          have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hu0] at this; omega
        have hv_nS : v ∉ B₀ ∩ evenSupport G L := fun h => by
          have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hv0] at this; omega
        have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => by
          have hS := mem_evenSupport.mp (Finset.mem_inter.mp h).2
          have h1 := hz_ec q1'; rw [hq1'_val, if_pos (Or.inl rfl)] at h1
          have hodd' : Odd (G'.degree q1') :=
            Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip q1').1 (Or.inl hq1'_val)).mp h')) (hq1'_val ▸ hS.1))
          rw [hcl'.2.1 q1' hodd'] at h1; rw [h1] at hS; exact absurd hS.2 (by decide)
        have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => by
          have hS := mem_evenSupport.mp (Finset.mem_inter.mp h).2
          have h1 := hz_ec q2'; rw [hq2'_val, if_pos (Or.inr rfl)] at h1
          have hodd' : Odd (G'.degree q2') :=
            Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip q2').1 (Or.inr hq2'_val)).mp h')) (hq2'_val ▸ hS.1))
          rw [hcl'.2.1 q2' hodd'] at h1; rw [h1] at hS; exact absurd hS.2 (by decide)
        rw [hsl2, if_neg hu_nS, if_neg hv_nS, if_neg hq1_nS, if_neg hq2_nS]
        rcases hm1.2 with h1o | h1B <;> rcases hm2.2 with h2o | h2B
        · have h1S := hq1_oddS h1o; have h2S := hq2_oddS h2o
          rw [if_pos (Finset.mem_inter.mp h1S).1, if_pos h1S, if_pos (Finset.mem_inter.mp h2S).1, if_pos h2S]; omega
        · have h1S := hq1_oddS h1o; have huB := hu_of_q2_B h2B
          have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₂ h2B)
          rw [if_pos (Finset.mem_inter.mp h1S).1, if_pos h1S, if_neg h2nB', if_pos huB, if_pos h2B]; omega
        · have h2S := hq2_oddS h2o; have hvB := hv_of_q1_B h1B
          have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₁ h1B)
          rw [if_neg h1nB', if_pos (Finset.mem_inter.mp h2S).1, if_pos h2S, if_pos hvB, if_pos h1B]; omega
        · have huB := hu_of_q1_ev (hB₀ q₁ h1B); have hvB := hv_of_q2_ev (hB₀ q₂ h2B)
          have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₁ h1B)
          have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₂ h2B)
          rw [if_neg h1nB', if_neg h2nB', if_pos huB, if_pos hvB, if_pos h1B, if_pos h2B]; omega
      · -- **`m₁ ∧ ¬m₂`:** either `Odd q₂ ∧ ec'(q₂') = 2` (`keep1_ext2_merge1`) or `keep_keep_merge1`!
        by_cases hact2 : Odd (G.degree q₂) ∧ endCount L' q2' = 2
        · have hnef2 : ¬IsExcFullComp G' B₀' C₂ := fun h => hm2 ⟨h, Or.inl hact2.1⟩
          have hsl1 : sl = 1 := by dsimp [sl]; rw [if_pos hm1.1, if_neg hnef2]
          have hP1_av3 : ∀ x ∈ P₁.walk.support,
              (x.1 = c₂ ∨ x.1 = c₁ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃)) → x.1 = q₁ := fun x hx hc =>
            hP1_av x hx (by rcases hc with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)))
          obtain ⟨L, hL, hu2, hv0, hz_ec⟩ :=
            c3_surgery_keep1_ext2_merge1 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
              (by exact (show (⟨if G.Adj c₁ w₃ then w₃ else c₁, _⟩ : {z : V // z ≠ u ∧ z ≠ v}) = q2' from Subtype.ext (by dsimp [q2']; split_ifs <;> rfl)).symm ▸ hact2.2)
              hP1_mem hP1_end hP1_nq2 hP1_ne1 hP1_ne2 hP1_av3
          have hcl : IsCleanDecomp G L := by
            refine ⟨hL, ?_, ?_⟩
            · intro x hodd
              by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
              by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
              let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
              have h := hz_ec z; change endCount L x = _ at h
              by_cases hz2 : x = q₂; · rw [if_pos hz2] at h; exact h
              · by_cases hz1 : x = q₁
                · rw [if_neg hz2, if_pos hz1] at h
                  have : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
                  rw [this, (mem_evenSupport.mp (Finset.mem_inter.mp (hq1_oddS (hz1 ▸ hodd))).2).2] at h; exact h
                · rw [if_neg hz2, if_neg hz1] at h
                  rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hz1 hz2).mp (Nat.not_even_iff_odd.mpr hodd)))
            · intro x hev
              by_cases hxu : x = u; · rw [hxu, hu2]; exact Or.inr rfl
              by_cases hxv : x = v; · rw [hxv, hv0]; exact Or.inl rfl
              let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
              have h := hz_ec z; change endCount L x = _ at h
              by_cases hz2 : x = q₂; · rw [hz2] at hev; exact absurd hev (Nat.not_even_iff_odd.mpr hact2.1)
              · by_cases hz1 : x = q₁
                · rw [if_neg hz2, if_pos hz1] at h
                  have hodd' : Odd (G'.degree z) :=
                    Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inl hz1)).mp h')) hev)
                  rw [hcl'.2.1 z hodd'] at h; exact Or.inl h
                · rw [if_neg hz2, if_neg hz1] at h
                  rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hz1 hz2).mpr hev)
          refine hcard_bridge L L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rwa [if_neg h2, if_neg h1] at this) sl hbd' ?_
          have hv_nS : v ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hv0] at this; omega
          have huS : u ∈ B₀ ∩ evenSupport G L ↔ u ∈ B₀ := by
            rw [Finset.mem_inter, mem_evenSupport, hdu, hu2]; simp [show Even 4 by decide]
          have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => by
            have hS := mem_evenSupport.mp (Finset.mem_inter.mp h).2
            have h1 := hz_ec q1'; rw [hq1'_val, if_neg hq12, if_pos rfl] at h1
            have hodd' : Odd (G'.degree q1') :=
              Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip q1').1 (Or.inl hq1'_val)).mp h')) (hq1'_val ▸ hS.1))
            rw [hcl'.2.1 q1' hodd'] at h1; rw [h1] at hS; exact absurd hS.2 (by decide)
          have hq2_nB : q₂ ∉ B₀ := fun h => (Nat.not_even_iff_odd.mpr hact2.1) (hB₀ q₂ h)
          have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => hq2_nB (Finset.mem_inter.mp h).1
          have hq2'_S : q2' ∈ evenSupport G' L' :=
            mem_evenSupport.mpr ⟨((hpar_flip q2').1 (Or.inr hq2'_val)).mpr (hq2'_val ▸ hact2.1), hact2.2⟩
          have h2' : q2' ∈ B₀' ∩ evenSupport G' L' ↔ u ∈ B₀ := by
            rw [Finset.mem_inter, hq2'_mem_B0']; simp [hact2.1, hq2'_S]
          simp only [hsl1, hv_nS, huS, hq1_nS, hq2_nB, hq2_nS, h2', hq2'_mem_B0', hact2.1, true_and, ↓reduceIte]
          rcases hm1.2 with h1o | h1B
          · have h1S := hq1_oddS h1o
            rw [if_pos (Finset.mem_inter.mp h1S).1, if_pos h1S]; omega
          · have hvB := hv_of_q1_B h1B
            have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₁ h1B)
            rw [if_neg h1nB', if_pos hvB, if_pos h1B]; omega
        · -- `m₁ ∧ ¬m₂ ∧ ¬hact2` → `c3_surgery_keep_keep_merge1`!
          obtain ⟨L, hL, hu0, hv0, hz_ec⟩ :=
            c3_surgery_keep_keep_merge1 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
              hP1_mem hP1_end hP1_ne1 hP1_ne2 hP1_av
          have hcl : IsCleanDecomp G L := by
            refine ⟨hL, ?_, ?_⟩
            · intro x hodd
              by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
              by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
              let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
              have h := hz_ec z; change endCount L x = _ at h
              by_cases hz1 : x = q₁
              · rw [if_pos hz1] at h
                have : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
                rw [this, (mem_evenSupport.mp (Finset.mem_inter.mp (hq1_oddS (hz1 ▸ hodd))).2).2] at h; exact h
              · by_cases hz2 : x = q₂
                · rw [if_neg hz1, if_pos hz2] at h
                  have : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
                  have hev' : Even (G'.degree q2') := ((hpar_flip q2').1 (Or.inr hq2'_val)).mpr (hq2'_val ▸ (hz2 ▸ hodd))
                  rcases hcl'.2.2 q2' hev' with h0 | h2
                  · rw [this, h0] at h; exact h
                  · exact absurd ⟨hz2 ▸ hodd, h2⟩ hact2
                · rw [if_neg hz1, if_neg hz2] at h
                  rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hz1 hz2).mp (Nat.not_even_iff_odd.mpr hodd)))
            · intro x hev
              by_cases hxu : x = u; · rw [hxu, hu0]; exact Or.inl rfl
              by_cases hxv : x = v; · rw [hxv, hv0]; exact Or.inl rfl
              let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
              have h := hz_ec z; change endCount L x = _ at h
              by_cases hz1 : x = q₁
              · rw [if_pos hz1] at h
                have hodd' : Odd (G'.degree z) :=
                  Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inl hz1)).mp h')) hev)
                rw [hcl'.2.1 z hodd'] at h; exact Or.inl h
              · by_cases hz2 : x = q₂
                · rw [if_neg hz1, if_pos hz2] at h
                  have hodd' : Odd (G'.degree z) :=
                    Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inr hz2)).mp h')) hev)
                  rw [hcl'.2.1 z hodd'] at h; exact Or.inr h
                · rw [if_neg hz1, if_neg hz2] at h
                  rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hz1 hz2).mpr hev)
          refine hcard_bridge L L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rwa [if_neg h1, if_neg h2] at this) sl hbd' ?_
          have hu_nS : u ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hu0] at this; omega
          have hv_nS : v ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hv0] at this; omega
          have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => by
            have hS := mem_evenSupport.mp (Finset.mem_inter.mp h).2
            have h1 := hz_ec q1'; rw [hq1'_val, if_pos rfl] at h1
            have hodd' : Odd (G'.degree q1') :=
              Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip q1').1 (Or.inl hq1'_val)).mp h')) (hq1'_val ▸ hS.1))
            rw [hcl'.2.1 q1' hodd'] at h1; rw [h1] at hS; exact absurd hS.2 (by decide)
          rw [if_neg hu_nS, if_neg hv_nS, if_neg hq1_nS]
          have hq2_le : (if q₂ ∈ B₀ ∩ evenSupport G L then 1 else 0) ≤ (if q₂ ∈ B₀ then 1 else 0) := by
            by_cases h : q₂ ∈ B₀ ∩ evenSupport G L
            · rw [if_pos h, if_pos (Finset.mem_inter.mp h).1]
            · rw [if_neg h]; split_ifs <;> omega
          by_cases hef2 : IsExcFullComp G' B₀' C₂
          · -- Then `¬(Odd q₂ ∨ q₂ ∈ B₀)` → `Even q₂ ∧ q₂ ∉ B₀` AND `u ∈ B₀` (by `hu_of_q2_ev_exc`) AND `v ∈ B₀`!
            have hq2_ev : Even (G.degree q₂) := Nat.not_odd_iff_even.mp (fun h => hm2 ⟨hef2, Or.inl h⟩)
            have hq2_nB : q₂ ∉ B₀ := fun h => hm2 ⟨hef2, Or.inr h⟩
            have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => hq2_nB (Finset.mem_inter.mp h).1
            have huB := hu_of_q2_ev_exc hq2_ev hef2.1
            have hvB := hv_of_q2_ev hq2_ev
            have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr hq2_ev) h.1
            have hsl2 : sl = 2 := by dsimp [sl]; rw [if_pos hm1.1, if_pos hef2]
            rw [hsl2, if_neg hq2_nB, if_neg hq2_nS, if_neg h2nB', if_pos huB, if_pos hvB]
            rcases hm1.2 with h1o | h1B
            · have h1S := hq1_oddS h1o; rw [if_pos (Finset.mem_inter.mp h1S).1, if_pos h1S]; omega
            · have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₁ h1B)
              rw [if_neg h1nB', if_pos h1B]; omega
          · have hsl1 : sl = 1 := by dsimp [sl]; rw [if_pos hm1.1, if_neg hef2]
            rw [hsl1]
            rcases hm1.2 with h1o | h1B
            · have h1S := hq1_oddS h1o
              rw [if_pos (Finset.mem_inter.mp h1S).1, if_pos h1S]
              by_cases hq2_ev : Even (G.degree q₂)
              · have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr hq2_ev) h.1
                rw [if_neg h2nB']
                by_cases hq2B : q₂ ∈ B₀
                · have huB := hu_of_q2_B hq2B
                  rw [if_pos hq2B] at hq2_le; rw [if_pos huB, if_pos hq2B]; omega
                · rw [if_neg hq2B, if_neg (fun h => hq2B (Finset.mem_inter.mp h).1)]; omega
              · have h2o : Odd (G.degree q₂) := Nat.not_even_iff_odd.mp hq2_ev
                have h2nB : q₂ ∉ B₀ := fun h => hq2_ev (hB₀ q₂ h)
                have h2nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => h2nB (Finset.mem_inter.mp h).1
                simp only [h2nB, h2nS, hq2'_mem_B0', h2o, true_and, ↓reduceIte]; omega
            · have huB := hu_of_q1_ev (hB₀ q₁ h1B)
              have hvB := hv_of_q1_B h1B
              have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₁ h1B)
              rw [if_neg h1nB', if_pos huB, if_pos hvB, if_pos h1B]
              by_cases hq2_ev : Even (G.degree q₂)
              · have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr hq2_ev) h.1
                rw [if_neg h2nB']; split_ifs at hq2_le ⊢ <;> omega
              · have h2o : Odd (G.degree q₂) := Nat.not_even_iff_odd.mp hq2_ev
                have h2nB : q₂ ∉ B₀ := fun h => hq2_ev (hB₀ q₂ h)
                have h2nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => h2nB (Finset.mem_inter.mp h).1
                simp only [h2nB, h2nS, hq2'_mem_B0', h2o, true_and, huB, ↓reduceIte]; omega
    · by_cases hm2 : IsExcFullComp G' B₀' C₂ ∧ (Odd (G.degree q₂) ∨ q₂ ∈ B₀)
      · -- **`¬m₁ ∧ m₂`:** either `Odd q₁ ∧ ec'(q₁') = 2` (`ext1_keep2_merge2`) or `keep_keep_merge2`!
        obtain ⟨hq2_oddS, P₂, hP2_mem, _, hP2_end, hP2_nq1, hP2_ne1, hP2_ne2, hP2_av⟩ := hget_P2 hm2.1
        by_cases hact1 : Odd (G.degree q₁) ∧ endCount L' q1' = 2
        · have hnef1 : ¬IsExcFullComp G' B₀' C₁ := fun h => hm1 ⟨h, Or.inl hact1.1⟩
          have hsl1 : sl = 1 := by dsimp [sl]; rw [if_neg hnef1, if_pos hm2.1]
          have hP2_av3 : ∀ x ∈ P₂.walk.support,
              (x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃)) → x.1 = q₂ := fun x hx hc =>
            hP2_av x hx (by rcases hc with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))
          obtain ⟨L, hL, hu0, hv2, hz_ec⟩ :=
            c3_surgery_ext1_keep2_merge2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
              (by exact (show (⟨if G.Adj t₃ c₂ then t₃ else c₂, _⟩ : {z : V // z ≠ u ∧ z ≠ v}) = q1' from Subtype.ext (by dsimp [q1']; split_ifs <;> rfl)).symm ▸ hact1.2)
              hP2_mem hP2_end hP2_nq1 hP2_ne1 hP2_ne2 hP2_av3
          have hcl : IsCleanDecomp G L := by
            refine ⟨hL, ?_, ?_⟩
            · intro x hodd
              by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
              by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
              let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
              have h := hz_ec z; change endCount L x = _ at h
              by_cases hz1 : x = q₁; · rw [if_pos hz1] at h; exact h
              · by_cases hz2 : x = q₂
                · rw [if_neg hz1, if_pos hz2] at h
                  have : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
                  rw [this, (mem_evenSupport.mp (Finset.mem_inter.mp (hq2_oddS (hz2 ▸ hodd))).2).2] at h; exact h
                · rw [if_neg hz1, if_neg hz2] at h
                  rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hz1 hz2).mp (Nat.not_even_iff_odd.mpr hodd)))
            · intro x hev
              by_cases hxu : x = u; · rw [hxu, hu0]; exact Or.inl rfl
              by_cases hxv : x = v; · rw [hxv, hv2]; exact Or.inr rfl
              let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
              have h := hz_ec z; change endCount L x = _ at h
              by_cases hz1 : x = q₁; · rw [hz1] at hev; exact absurd hev (Nat.not_even_iff_odd.mpr hact1.1)
              · by_cases hz2 : x = q₂
                · rw [if_neg hz1, if_pos hz2] at h
                  have hodd' : Odd (G'.degree z) :=
                    Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inr hz2)).mp h')) hev)
                  rw [hcl'.2.1 z hodd'] at h; exact Or.inl h
                · rw [if_neg hz1, if_neg hz2] at h
                  rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hz1 hz2).mpr hev)
          refine hcard_bridge L L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rwa [if_neg h1, if_neg h2] at this) sl hbd' ?_
          have hu_nS : u ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hu0] at this; omega
          have hvS : v ∈ B₀ ∩ evenSupport G L ↔ v ∈ B₀ := by
            rw [Finset.mem_inter, mem_evenSupport, hdv, hv2]; simp [show Even 4 by decide]
          have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => by
            have hS := mem_evenSupport.mp (Finset.mem_inter.mp h).2
            have h1 := hz_ec q2'; rw [hq2'_val, if_neg hq12.symm, if_pos rfl] at h1
            have hodd' : Odd (G'.degree q2') :=
              Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip q2').1 (Or.inr hq2'_val)).mp h')) (hq2'_val ▸ hS.1))
            rw [hcl'.2.1 q2' hodd'] at h1; rw [h1] at hS; exact absurd hS.2 (by decide)
          have hq1_nB : q₁ ∉ B₀ := fun h => (Nat.not_even_iff_odd.mpr hact1.1) (hB₀ q₁ h)
          have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => hq1_nB (Finset.mem_inter.mp h).1
          have hq1'_S : q1' ∈ evenSupport G' L' :=
            mem_evenSupport.mpr ⟨((hpar_flip q1').1 (Or.inl hq1'_val)).mpr (hq1'_val ▸ hact1.1), hact1.2⟩
          have h1' : q1' ∈ B₀' ∩ evenSupport G' L' ↔ v ∈ B₀ := by
            rw [Finset.mem_inter, hq1'_mem_B0']; simp [hact1.1, hq1'_S]
          simp only [hsl1, hu_nS, hvS, hq2_nS, hq1_nB, hq1_nS, h1', hq1'_mem_B0', hact1.1, true_and, ↓reduceIte]
          rcases hm2.2 with h2o | h2B
          · have h2S := hq2_oddS h2o
            rw [if_pos (Finset.mem_inter.mp h2S).1, if_pos h2S]; omega
          · have huB := hu_of_q2_B h2B
            have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₂ h2B)
            rw [if_neg h2nB', if_pos huB, if_pos h2B]; omega
        · -- `¬m₁ ∧ m₂ ∧ ¬hact1` → `c3_surgery_keep_keep_merge2`!
          obtain ⟨L, hL, hu0, hv0, hz_ec⟩ :=
            c3_surgery_keep_keep_merge2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
              hP2_mem hP2_end hP2_ne1 hP2_ne2 hP2_av
          have hcl : IsCleanDecomp G L := by
            refine ⟨hL, ?_, ?_⟩
            · intro x hodd
              by_cases hxu : x = u; · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
              by_cases hxv : x = v; · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
              let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
              have h := hz_ec z; change endCount L x = _ at h
              by_cases hz2 : x = q₂
              · rw [if_pos hz2] at h
                have : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
                rw [this, (mem_evenSupport.mp (Finset.mem_inter.mp (hq2_oddS (hz2 ▸ hodd))).2).2] at h; exact h
              · by_cases hz1 : x = q₁
                · rw [if_neg hz2, if_pos hz1] at h
                  have : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
                  have hev' : Even (G'.degree q1') := ((hpar_flip q1').1 (Or.inl hq1'_val)).mpr (hq1'_val ▸ (hz1 ▸ hodd))
                  rcases hcl'.2.2 q1' hev' with h0 | h2
                  · rw [this, h0] at h; exact h
                  · exact absurd ⟨hz1 ▸ hodd, h2⟩ hact1
                · rw [if_neg hz2, if_neg hz1] at h
                  rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt ((hpar_flip z).2 hz1 hz2).mp (Nat.not_even_iff_odd.mpr hodd)))
            · intro x hev
              by_cases hxu : x = u; · rw [hxu, hu0]; exact Or.inl rfl
              by_cases hxv : x = v; · rw [hxv, hv0]; exact Or.inl rfl
              let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
              have h := hz_ec z; change endCount L x = _ at h
              by_cases hz2 : x = q₂
              · rw [if_pos hz2] at h
                have hodd' : Odd (G'.degree z) :=
                  Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inr hz2)).mp h')) hev)
                rw [hcl'.2.1 z hodd'] at h; exact Or.inl h
              · by_cases hz1 : x = q₁
                · rw [if_neg hz2, if_pos hz1] at h
                  have hodd' : Odd (G'.degree z) :=
                    Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip z).1 (Or.inl hz1)).mp h')) hev)
                  rw [hcl'.2.1 z hodd'] at h; exact Or.inr h
                · rw [if_neg hz2, if_neg hz1] at h
                  rw [h]; exact hcl'.2.2 z (((hpar_flip z).2 hz1 hz2).mpr hev)
          refine hcard_bridge L L' hcl hcl' (fun z h1 h2 => by have := hz_ec z; rwa [if_neg h2, if_neg h1] at this) sl hbd' ?_
          have hu_nS : u ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hu0] at this; omega
          have hv_nS : v ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hv0] at this; omega
          have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => by
            have hS := mem_evenSupport.mp (Finset.mem_inter.mp h).2
            have h1 := hz_ec q2'; rw [hq2'_val, if_pos rfl] at h1
            have hodd' : Odd (G'.degree q2') :=
              Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr (((hpar_flip q2').1 (Or.inr hq2'_val)).mp h')) (hq2'_val ▸ hS.1))
            rw [hcl'.2.1 q2' hodd'] at h1; rw [h1] at hS; exact absurd hS.2 (by decide)
          rw [if_neg hu_nS, if_neg hv_nS, if_neg hq2_nS]
          have hq1_le : (if q₁ ∈ B₀ ∩ evenSupport G L then 1 else 0) ≤ (if q₁ ∈ B₀ then 1 else 0) := by
            by_cases h : q₁ ∈ B₀ ∩ evenSupport G L
            · rw [if_pos h, if_pos (Finset.mem_inter.mp h).1]
            · rw [if_neg h]; split_ifs <;> omega
          by_cases hef1 : IsExcFullComp G' B₀' C₁
          · have hq1_ev : Even (G.degree q₁) := Nat.not_odd_iff_even.mp (fun h => hm1 ⟨hef1, Or.inl h⟩)
            have hq1_nB : q₁ ∉ B₀ := fun h => hm1 ⟨hef1, Or.inr h⟩
            have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => hq1_nB (Finset.mem_inter.mp h).1
            have hvB := hv_of_q1_ev_exc hq1_ev hef1.1
            have huB := hu_of_q1_ev hq1_ev
            have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr hq1_ev) h.1
            have hsl2 : sl = 2 := by dsimp [sl]; rw [if_pos hef1, if_pos hm2.1]
            rw [hsl2, if_neg hq1_nB, if_neg hq1_nS, if_neg h1nB', if_pos huB, if_pos hvB]
            rcases hm2.2 with h2o | h2B
            · have h2S := hq2_oddS h2o; rw [if_pos (Finset.mem_inter.mp h2S).1, if_pos h2S]; omega
            · have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₂ h2B)
              rw [if_neg h2nB', if_pos h2B]; omega
          · have hsl1 : sl = 1 := by dsimp [sl]; rw [if_neg hef1, if_pos hm2.1]
            rw [hsl1]
            rcases hm2.2 with h2o | h2B
            · have h2S := hq2_oddS h2o
              rw [if_pos (Finset.mem_inter.mp h2S).1, if_pos h2S]
              by_cases hq1_ev : Even (G.degree q₁)
              · have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr hq1_ev) h.1
                rw [if_neg h1nB']
                by_cases hq1B : q₁ ∈ B₀
                · have hvB := hv_of_q1_B hq1B
                  rw [if_pos hq1B] at hq1_le; rw [if_pos hvB, if_pos hq1B]; omega
                · rw [if_neg hq1B, if_neg (fun h => hq1B (Finset.mem_inter.mp h).1)]; omega
              · have h1o : Odd (G.degree q₁) := Nat.not_even_iff_odd.mp hq1_ev
                have h1nB : q₁ ∉ B₀ := fun h => hq1_ev (hB₀ q₁ h)
                have h1nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => h1nB (Finset.mem_inter.mp h).1
                simp only [h1nB, h1nS, hq1'_mem_B0', h1o, true_and, ↓reduceIte]; omega
            · have hvB := hv_of_q2_ev (hB₀ q₂ h2B)
              have huB := hu_of_q2_B h2B
              have h2nB' : q2' ∉ B₀' := by rw [hq2'_mem_B0']; exact fun h => (Nat.not_even_iff_odd.mpr h.1) (hB₀ q₂ h2B)
              rw [if_neg h2nB', if_pos huB, if_pos hvB, if_pos h2B]
              by_cases hq1_ev : Even (G.degree q₁)
              · have h1nB' : q1' ∉ B₀' := by rw [hq1'_mem_B0']; exact fun h => (Nat.not_odd_iff_even.mpr hq1_ev) h.1
                rw [if_neg h1nB']; split_ifs at hq1_le ⊢ <;> omega
              · have h1o : Odd (G.degree q₁) := Nat.not_even_iff_odd.mp hq1_ev
                have h1nB : q₁ ∉ B₀ := fun h => hq1_ev (hB₀ q₁ h)
                have h1nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => h1nB (Finset.mem_inter.mp h).1
                simp only [h1nB, h1nS, hq1'_mem_B0', h1o, true_and, hvB, ↓reduceIte]; omega
      · -- **`¬m₁ ∧ ¬m₂`:** every `exc_full` component has `Even qᵢ ∧ qᵢ ∉ B₀` AND opposite vertex in `B₀` → `hstd_solve`!
        refine hstd_solve L' sl hcl' hbd' ?_
        have h1 : (if IsExcFullComp G' B₀' C₁ then 1 else 0) ≤
            if Even (G.degree q₁) ∧ q₁ ∉ B₀ ∧ v ∈ B₀ then 1 else 0 := by
          by_cases hef1 : IsExcFullComp G' B₀' C₁
          · have hev1 : Even (G.degree q₁) := Nat.not_odd_iff_even.mp (fun h => hm1 ⟨hef1, Or.inl h⟩)
            have hnB1 : q₁ ∉ B₀ := fun h => hm1 ⟨hef1, Or.inr h⟩
            rw [if_pos hef1, if_pos ⟨hev1, hnB1, hv_of_q1_ev_exc hev1 hef1.1⟩]
          · rw [if_neg hef1]; omega
        have h2 : (if IsExcFullComp G' B₀' C₂ then 1 else 0) ≤
            if Even (G.degree q₂) ∧ q₂ ∉ B₀ ∧ u ∈ B₀ then 1 else 0 := by
          by_cases hef2 : IsExcFullComp G' B₀' C₂
          · have hev2 : Even (G.degree q₂) := Nat.not_odd_iff_even.mp (fun h => hm2 ⟨hef2, Or.inl h⟩)
            have hnB2 : q₂ ∉ B₀ := fun h => hm2 ⟨hef2, Or.inr h⟩
            rw [if_pos hef2, if_pos ⟨hev2, hnB2, hu_of_q2_ev_exc hev2 hef2.1⟩]
          · rw [if_neg hef2]; omega
        omega

end Erdos583.C1HCC3