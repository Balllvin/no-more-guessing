import C1FractionalAndC5Elim
import C3BPReductions
import C2FourRegTri244
import C3CycleKillExt

/-!
# Erdős Problem 583 — Universal `HasCleanFractional` Toolkit (ALL `Δ`, `H1` & `H2`) (Coworker 1)

Weapons built on `C1FractionalAndC5Elim.HasCleanFractional → PTreeStrong / PTree` across ALL `Δ`:
1. **Automorphism Orbit-Averaging Mega-Theorem (`hasCleanFractional_of_aut_orbits`,
   `hasCleanFractional_of_aut_orbit`, `hasCleanFractional_of_vertex_transitive`,
   `pTreeStrong_of_aut_orbit`, `pTree_of_aut_orbit`):**
   If a graph `B` has a SINGLE clean decomposition `L` whose even support covers at most half of
   every `Aut(B)`-orbit on `evenVerts B` (in particular, if `B` is vertex-transitive on
   `evenVerts B` and `2 * (evenSupport B L).card ≤ (evenVerts B).card`), then averaging `L` over
   `Aut(B)` unconditionally yields `HasCleanFractional B`, `PTreeStrong B`, and `PTree B`!
2. **Complete Cut-Vertex Gluing Closure (`hasCleanFractional_cutVertex`):**
   All 4 parity cases (`even-even` via sorted-aligned coupling of length `m₁ * m₂`,
   `even-odd` / `odd-even` via Cartesian product, `odd-odd` via Cartesian product merging 1 pair).
3. **Series (`C1`) and Even-Bridge (`C2`) Fractional Lifts:**
   - `hasCleanFractional_series_lift`
   - `hasCleanFractional_bp_C2_bridge_lift`
4. **Sealed `C_k` (`k ≥ 4`) and `K₅ - e` Fractional Lifts:**
   - `hasCleanFractional_ck_block_lift`
   - `hasCleanFractional_k5e_lift`
5. **`{2, 3, 3}` and `{2, 4, 4}` Triangle Fractional Lifts:**
   - `hasCleanFractional_tri233_reduction`
   - `hasCleanFractional_tri244_of_non_adj_nbrs`
-/

set_option linter.style.moduleDocstring false
set_option linter.style.longLine false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C1SeriesInline Erdos583.C3Deg2Inline Erdos583.C6AllOdd
open Erdos583.C5CleanPair Erdos583.C1FractionalAndC5Elim
open Erdos583.C3BPReductions Erdos583.C3CycleKill Erdos583.C3CycleKillExt
open Erdos583.C3Delta4Close Erdos583.C2H1Subcubic Erdos583.C2FourRegTri244

namespace Erdos583.C1FractionalToolkit

/-! ## 0. Pure List Combinatorics Helpers for Fractional Couplings -/

/-- `countP` splits additively across `filter p` and `filter (!p ·)`. -/
private lemma countP_filter_add_not {α : Type*} (L : List α) (p q : α → Bool) :
    (L.filter p).countP q + (L.filter (fun x => !p x)).countP q = L.countP q := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

/-- `countP` on `L.flatMap (List.replicate m)` equals `m * L.countP q`. -/
private lemma countP_flatMap_replicate {α : Type*} (L : List α) (m : ℕ) (q : α → Bool) :
    (L.flatMap (List.replicate m)).countP q = m * L.countP q := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
    cases hq : q a
    · have h0 : (List.replicate m a).countP q = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rw [(List.mem_replicate.mp hx).2, hq]
        decide
      rw [h0]; simp
    · have hm : (List.replicate m a).countP q = m := by
        rw [List.countP_eq_length.mpr (fun x hx => by rw [(List.mem_replicate.mp hx).2, hq]),
          List.length_replicate]
      rw [hm]; simp; ring

/-- Length of `L.flatMap (List.replicate m)` equals `L.length * m`. -/
private lemma length_flatMap_replicate {α : Type*} (L : List α) (m : ℕ) :
    (L.flatMap (List.replicate m)).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.length_cons]
    ring

/-- Aligned-coupling bound: if `A₁ = X₁ ++ Y₁` (`p₁ = false` on `Y₁`) and `A₂ = X₂ ++ Y₂`
(`p₂ = false` on `Y₂`), then `(A₁.zip A₂).countP (fun ab => p₁ ab.1 || p₂ ab.2) ≤ max X₁.length X₂.length`. -/
private lemma countP_zip_or_le {α β : Type*}
    (X₁ Y₁ : List α) (X₂ Y₂ : List β) (p₁ : α → Bool) (p₂ : β → Bool)
    (hY₁ : ∀ a ∈ Y₁, p₁ a = false) (hY₂ : ∀ b ∈ Y₂, p₂ b = false) :
    ((X₁ ++ Y₁).zip (X₂ ++ Y₂)).countP (fun ab => p₁ ab.1 || p₂ ab.2) ≤
      max X₁.length X₂.length := by
  induction X₁ generalizing X₂ Y₁ Y₂ with
  | nil =>
    induction X₂ generalizing Y₁ with
    | nil =>
      simp only [List.nil_append, List.length_nil, max_self, Nat.le_zero]
      rw [List.countP_eq_zero]
      intro ab hab
      have h1 : ab.1 ∈ Y₁ := (List.of_mem_zip hab).1
      have h2 : ab.2 ∈ Y₂ := (List.of_mem_zip hab).2
      simp [hY₁ ab.1 h1, hY₂ ab.2 h2]
    | cons b X₂' ih₂ =>
      cases Y₁ with
      | nil => simp
      | cons a Y₁' =>
        simp only [List.nil_append, List.cons_append, List.zip_cons_cons, List.countP_cons,
          List.length_nil, List.length_cons]
        have hrec := ih₂ Y₁' (fun x hx => hY₁ x (List.mem_cons_of_mem a hx))
        simp only [List.nil_append, List.length_nil, Nat.zero_max] at hrec ⊢
        split_ifs <;> omega
  | cons a X₁' ih =>
    cases X₂ with
    | nil =>
      cases Y₂ with
      | nil => simp
      | cons b Y₂' =>
        simp only [List.nil_append, List.cons_append, List.zip_cons_cons, List.countP_cons,
          List.length_nil, List.length_cons]
        have hrec := ih Y₁ [] Y₂' hY₁ (fun y hy => hY₂ y (List.mem_cons_of_mem b hy))
        simp only [List.nil_append, List.length_nil, Nat.max_zero] at hrec ⊢
        split_ifs <;> omega
    | cons b X₂' =>
      simp only [List.cons_append, List.zip_cons_cons, List.countP_cons, List.length_cons]
      have hrec := ih Y₁ X₂' Y₂ hY₁ hY₂
      split_ifs <;> omega

/-- `countP` of a first-coordinate predicate on `A₁.zip A₂` equals `A₁.countP q₁` when lengths match. -/
private lemma countP_zip_fst {α β : Type*} (A₁ : List α) (A₂ : List β)
    (hlen : A₁.length = A₂.length) (q₁ : α → Bool) :
    (A₁.zip A₂).countP (fun ab => q₁ ab.1) = A₁.countP q₁ := by
  change (A₁.zip A₂).countP (q₁ ∘ Prod.fst) = A₁.countP q₁
  rw [← List.countP_map, List.map_fst_zip (le_of_eq hlen)]

/-- `countP` of a second-coordinate predicate on `A₁.zip A₂` equals `A₂.countP q₂` when lengths match. -/
private lemma countP_zip_snd {α β : Type*} (A₁ : List α) (A₂ : List β)
    (hlen : A₁.length = A₂.length) (q₂ : β → Bool) :
    (A₁.zip A₂).countP (fun ab => q₂ ab.2) = A₂.countP q₂ := by
  change (A₁.zip A₂).countP (q₂ ∘ Prod.snd) = A₂.countP q₂
  rw [← List.countP_map, List.map_snd_zip (le_of_eq hlen.symm)]

/-- `countP` of a first-coordinate predicate on `Ls₁.flatMap (fun a => Ls₂.map (Prod.mk a))`. -/
private lemma countP_prod_fst {α β : Type*} (Ls₁ : List α) (Ls₂ : List β) (q₁ : α → Bool) :
    (Ls₁.flatMap (fun a => Ls₂.map (Prod.mk a))).countP (fun ab => q₁ ab.1) =
      Ls₂.length * Ls₁.countP q₁ := by
  induction Ls₁ with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_cons, ih, List.countP_map]
    cases hq : q₁ a
    · have h0 : Ls₂.countP ((fun ab : α × β => q₁ ab.1) ∘ Prod.mk a) = 0 := by
        rw [List.countP_eq_zero]; intro b _; simp [hq]
      rw [h0]; simp
    · have hm : Ls₂.countP ((fun ab : α × β => q₁ ab.1) ∘ Prod.mk a) = Ls₂.length :=
        List.countP_eq_length.mpr (fun b _ => by simp [hq])
      rw [hm]; simp; ring

/-- `countP` of a second-coordinate predicate on `Ls₁.flatMap (fun a => Ls₂.map (Prod.mk a))`. -/
private lemma countP_prod_snd {α β : Type*} (Ls₁ : List α) (Ls₂ : List β) (q₂ : β → Bool) :
    (Ls₁.flatMap (fun a => Ls₂.map (Prod.mk a))).countP (fun ab => q₂ ab.2) =
      Ls₁.length * Ls₂.countP q₂ := by
  induction Ls₁ with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.countP_append, List.length_cons, ih, List.countP_map]
    have hEq : Ls₂.countP ((fun ab : α × β => q₂ ab.2) ∘ Prod.mk a) = Ls₂.countP q₂ := by
      refine List.countP_congr (fun b _ => by simp)
    rw [hEq]; ring

/-- Length of Cartesian product `Ls₁.flatMap (fun a => Ls₂.map (Prod.mk a))`. -/
private lemma length_prod {α β : Type*} (Ls₁ : List α) (Ls₂ : List β) :
    (Ls₁.flatMap (fun a => Ls₂.map (Prod.mk a))).length = Ls₁.length * Ls₂.length := by
  induction Ls₁ with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

/-! ## 1. Automorphism Orbit-Averaging Mega-Theorem (ALL `Δ`) -/

/-- The finset of even-degree vertices of a finite simple graph `B`. -/
def evenVerts {W : Type*} [Fintype W] (B : SimpleGraph W) [DecidableRel B.Adj] : Finset W :=
  Finset.univ.filter (fun v : W => Even (B.degree v))

lemma mem_evenVerts {W : Type*} [Fintype W] {B : SimpleGraph W} [DecidableRel B.Adj] {v : W} :
    v ∈ evenVerts B ↔ Even (B.degree v) := by
  simp [evenVerts]

/-- Automorphisms preserve vertex degrees. -/
private lemma degree_iso {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (φ : B ≃g B) (x : W) :
    B.degree (φ x) = B.degree x := by
  rw [← B.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun y _ => φ y) ?_ ?_ ?_).symm
  · intro y hy
    exact (mem_neighborFinset B (φ x) (φ y)).mpr (φ.map_rel_iff.mpr ((mem_neighborFinset B x y).mp hy))
  · intro y₁ _ y₂ _ h; exact φ.injective h
  · intro z hz
    refine ⟨φ.symm z, (mem_neighborFinset B x (φ.symm z)).mpr ?_, by simp⟩
    have h1 := (mem_neighborFinset B (φ x) z).mp hz
    have h2 := φ.symm.map_rel_iff.mpr h1
    simpa using h2

/-- The `Aut(B)`-orbit of a vertex `v` in a finite simple graph `B`. -/
noncomputable def autOrbit {W : Type*} [Fintype W] (B : SimpleGraph W) (v : W) : Finset W := by
  classical
  exact Finset.univ.filter (fun u : W => ∃ φ : B ≃g B, φ v = u)

lemma mem_autOrbit {W : Type*} [Fintype W] (B : SimpleGraph W) (v u : W) :
    u ∈ autOrbit B v ↔ ∃ φ : B ≃g B, φ v = u := by
  classical
  simp [autOrbit]

lemma self_mem_autOrbit {W : Type*} [Fintype W] (B : SimpleGraph W) (v : W) :
    v ∈ autOrbit B v :=
  (mem_autOrbit B v v).mpr ⟨SimpleGraph.Iso.refl, rfl⟩

lemma map_mem_autOrbit_iff {W : Type*} [Fintype W] (B : SimpleGraph W)
    (v u : W) (φ : B ≃g B) :
    φ u ∈ autOrbit B v ↔ u ∈ autOrbit B v := by
  simp only [mem_autOrbit]
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ.trans φ.symm, by simp [hψ]⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ.trans φ, by simp [hψ]⟩

/-- Transporting a clean path decomposition along an automorphism `φ : B ≃g B` preserves
`IsCleanDecomp` and shifts `evenSupport` by `φ.symm`. -/
private lemma clean_aut_map {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (φ : B ≃g B) {L : List (PathPiece B)} (hL : IsCleanDecomp B L) :
    IsCleanDecomp B (L.map (PathPiece.map φ.toHom φ.injective)) ∧
    ∀ v : W, (v ∈ evenSupport B (L.map (PathPiece.map φ.toHom φ.injective)) ↔
      φ.symm v ∈ evenSupport B L) := by
  let L' := L.map (PathPiece.map φ.toHom φ.injective)
  have hdeg : ∀ x : W, B.degree (φ x) = B.degree x := fun x => degree_iso B φ x
  have hdeg_symm : ∀ v : W, B.degree (φ.symm v) = B.degree v := fun v => by
    have h := hdeg (φ.symm v)
    rw [φ.apply_symm_apply] at h
    exact h.symm
  have hend : ∀ v : W, endCount L' v = endCount L (φ.symm v) := by
    intro v
    have h := endCount_map_apply φ.toHom φ.injective L (φ.symm v)
    simpa [L'] using h
  have hDecomp : IsPathListDecomp B L' := by
    refine ⟨hL.1.1.map φ.toHom φ.injective, ?_⟩
    rw [edgeUnion_map, hL.1.2]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e0, he0, heq⟩
      induction e0 using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact φ.map_rel_iff.mpr he0
      · exact (φ.map_rel_iff.mpr he0).symm
    · intro hab
      refine ⟨s(φ.symm a, φ.symm b), φ.symm.map_rel_iff.mpr hab, ?_⟩
      simp
  have hClean : IsCleanDecomp B L' := by
    refine ⟨hDecomp, ?_, ?_⟩
    · intro v hodd
      rw [hend v]
      exact hL.2.1 (φ.symm v) (by rw [hdeg_symm v]; exact hodd)
    · intro v hev
      rw [hend v]
      exact hL.2.2 (φ.symm v) (by rw [hdeg_symm v]; exact hev)
  refine ⟨hClean, fun v => ?_⟩
  rw [mem_evenSupport, mem_evenSupport, hend v, hdeg_symm v]

/-- **Orbit-Wise Automorphism Averaging Theorem (`hasCleanFractional_of_aut_orbits`, ALL `Δ`!):**
If a finite simple graph `B` admits a SINGLE clean path decomposition `L` whose even support hits
at most half of every `Aut(B)`-orbit on `evenVerts B`, then averaging `L` over `Aut(B)` gives
**`HasCleanFractional B`**! -/
theorem hasCleanFractional_of_aut_orbits {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (L : List (PathPiece B)) (hL : IsCleanDecomp B L)
    (horbit : ∀ v ∈ evenVerts B,
      2 * (autOrbit B v ∩ evenSupport B L).card ≤ (autOrbit B v).card) :
    HasCleanFractional B := by
  classical
  have hfin : Finite (B ≃g B) :=
    Finite.of_injective (fun φ : B ≃g B => (φ : W → W))
      (fun φ ψ h => RelIso.ext (congrFun h))
  let _ : Fintype (B ≃g B) := Fintype.ofFinite (B ≃g B)
  let G_aut : Finset (B ≃g B) := Finset.univ
  let Ls : List (List (PathPiece B)) :=
    G_aut.toList.map (fun φ => L.map (PathPiece.map φ.toHom φ.injective))
  refine ⟨Ls, ?_, ?_, ?_⟩
  · intro hnil
    have hmem : SimpleGraph.Iso.refl ∈ G_aut.toList :=
      Finset.mem_toList.mpr (Finset.mem_univ _)
    have : L.map (PathPiece.map SimpleGraph.Iso.refl.toHom SimpleGraph.Iso.refl.injective) ∈ Ls :=
      List.mem_map_of_mem hmem
    rw [hnil] at this
    exact List.not_mem_nil this
  · intro M hM
    rcases List.mem_map.mp hM with ⟨φ, _, rfl⟩
    exact (clean_aut_map B φ hL).1
  · intro v hv_ev
    have hv : v ∈ evenVerts B := mem_evenVerts.mpr hv_ev
    have hlen : Ls.length = G_aut.card := by
      simp [Ls, Finset.length_toList]
    rw [hlen]
    let S : Finset W := evenSupport B L
    let cnt : W → ℕ := fun u => (G_aut.filter (fun φ : B ≃g B => φ.symm u ∈ S)).card
    have hcnt_eq : Ls.countP (fun M => decide (v ∈ evenSupport B M)) = cnt v := by
      rw [List.countP_map]
      have hcongr : G_aut.toList.countP
          ((fun M => decide (v ∈ evenSupport B M)) ∘
            (fun φ : B ≃g B => L.map (PathPiece.map φ.toHom φ.injective))) =
          G_aut.toList.countP (fun φ : B ≃g B => decide (φ.symm v ∈ S)) := by
        refine List.countP_congr (fun φ _ => ?_)
        simp only [Function.comp_apply, decide_eq_true_eq]
        exact (clean_aut_map B φ hL).2 v
      rw [hcongr, List.countP_eq_length_filter]
      have hnd : (G_aut.toList.filter (fun φ : B ≃g B => decide (φ.symm v ∈ S))).Nodup :=
        (Finset.nodup_toList G_aut).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext φ
      simp [G_aut]
    rw [hcnt_eq]
    have hcnt_const : ∀ u ∈ autOrbit B v, cnt u = cnt v := by
      intro u hu
      obtain ⟨ψ, hψ⟩ := (mem_autOrbit B v u).mp hu
      refine Finset.card_bij (fun (φ : B ≃g B) _ => φ.trans ψ.symm) ?_ ?_ ?_
      · intro φ hφ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G_aut] at hφ ⊢
        have hsymm : (φ.trans ψ.symm).symm v = φ.symm u := by
          simp [← hψ]
        rwa [hsymm]
      · intro φ₁ _ φ₂ _ h
        ext x
        have hx := congrArg (fun g : B ≃g B => ψ (g x)) h
        simpa using hx
      · intro φ hφ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G_aut] at hφ
        refine ⟨φ.trans ψ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G_aut]
          have hsymm : (φ.trans ψ).symm u = φ.symm v := by
            simp [← hψ]
          rwa [hsymm]
        · ext x; simp
    have hdouble : (autOrbit B v).card * cnt v = G_aut.card * (autOrbit B v ∩ S).card := by
      have hL_sum : (autOrbit B v).card * cnt v = ∑ u ∈ autOrbit B v, cnt u := by
        rw [Finset.sum_congr rfl hcnt_const, Finset.sum_const, smul_eq_mul]
      rw [hL_sum]
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ φ : B ≃g B,
          (∑ u ∈ autOrbit B v, if φ.symm u ∈ S then 1 else 0) = (autOrbit B v ∩ S).card := by
        intro φ
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu
          exact Finset.mem_inter.mpr ⟨(map_mem_autOrbit_iff B v u φ.symm).mpr hu.1, hu.2⟩
        · intro u₁ _ u₂ _ h; exact φ.symm.injective h
        · intro y hy
          rw [Finset.mem_inter] at hy
          refine ⟨φ y, Finset.mem_filter.mpr ⟨(map_mem_autOrbit_iff B v y φ).mpr hy.1, ?_⟩, ?_⟩
          · simpa using hy.2
          · simp
      rw [Finset.sum_congr rfl (fun φ _ => hinner φ), Finset.sum_const, smul_eq_mul]
    have horb_pos : 0 < (autOrbit B v).card :=
      Finset.card_pos.mpr ⟨v, self_mem_autOrbit B v⟩
    have hbound := horbit v hv
    have hmul : (autOrbit B v).card * (2 * cnt v) ≤ (autOrbit B v).card * G_aut.card := by
      calc (autOrbit B v).card * (2 * cnt v)
          = 2 * ((autOrbit B v).card * cnt v) := by ring
        _ = 2 * (G_aut.card * (autOrbit B v ∩ S).card) := by rw [hdouble]
        _ = G_aut.card * (2 * (autOrbit B v ∩ S).card) := by ring
        _ ≤ G_aut.card * (autOrbit B v).card := Nat.mul_le_mul_left _ hbound
        _ = (autOrbit B v).card * G_aut.card := by ring
    exact Nat.le_of_mul_le_mul_left hmul horb_pos

/-- **Vertex-Transitive on `evenVerts B` Mega-Theorem (`hasCleanFractional_of_aut_orbit`, ALL `Δ`!):**
If `Aut(B)` acts transitively on `evenVerts B` and `B` admits a SINGLE clean path decomposition `L`
with `2 * (evenSupport B L).card ≤ (evenVerts B).card`, then **`HasCleanFractional B`**! -/
theorem hasCleanFractional_of_aut_orbit {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (htrans : ∀ u ∈ evenVerts B, ∀ v ∈ evenVerts B, ∃ φ : B ≃g B, φ u = v)
    (L : List (PathPiece B)) (hL : IsCleanDecomp B L)
    (hcard : 2 * (evenSupport B L).card ≤ (evenVerts B).card) :
    HasCleanFractional B := by
  refine hasCleanFractional_of_aut_orbits B L hL ?_
  intro v hv
  have horb_eq : autOrbit B v = evenVerts B := by
    ext u
    rw [mem_autOrbit]
    constructor
    · rintro ⟨φ, rfl⟩
      rw [mem_evenVerts] at hv ⊢
      rw [degree_iso B φ v]
      exact hv
    · intro hu
      exact htrans v hv u hu
  have hsub : evenSupport B L ⊆ evenVerts B := by
    intro u hu
    rw [mem_evenSupport] at hu
    exact mem_evenVerts.mpr hu.1
  rw [horb_eq, Finset.inter_eq_right.mpr hsub]
  exact hcard

/-- Immediate corollary: `Aut(B)` transitive on `evenVerts B` + single half-support clean
decomposition ⇒ **`PTreeStrong B`** (ALL `Δ`!). -/
theorem pTreeStrong_of_aut_orbit {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    (htrans : ∀ u ∈ evenVerts B, ∀ v ∈ evenVerts B, ∃ φ : B ≃g B, φ u = v)
    (L : List (PathPiece B)) (hL : IsCleanDecomp B L)
    (hcard : 2 * (evenSupport B L).card ≤ (evenVerts B).card) :
    PTreeStrong B :=
  hasCleanFractional_implies_pTreeStrong hpos_ev
    (hasCleanFractional_of_aut_orbit B htrans L hL hcard)

/-- Immediate corollary: 2-connected + `Aut(B)` transitive on `evenVerts B` + single half-support
clean decomposition ⇒ **`PTree B`** (ALL `Δ`!). -/
theorem pTree_of_aut_orbit {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : Erdos583.C5BlockReduction.IsTwoConnected B)
    (htrans : ∀ u ∈ evenVerts B, ∀ v ∈ evenVerts B, ∃ φ : B ≃g B, φ u = v)
    (L : List (PathPiece B)) (hL : IsCleanDecomp B L)
    (hcard : 2 * (evenSupport B L).card ≤ (evenVerts B).card) :
    PTree B :=
  hasCleanFractional_implies_pTree_of_twoConnected h2c
    (hasCleanFractional_of_aut_orbit B htrans L hL hcard)

/-- Immediate corollary: ANY vertex-transitive graph with a single half-support clean decomposition
satisfies **`HasCleanFractional B`** (ALL `Δ`!). -/
theorem hasCleanFractional_of_vertex_transitive {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hvt : ∀ u v : W, ∃ φ : B ≃g B, φ u = v)
    (L : List (PathPiece B)) (hL : IsCleanDecomp B L)
    (hcard : 2 * (evenSupport B L).card ≤ (evenVerts B).card) :
    HasCleanFractional B :=
  hasCleanFractional_of_aut_orbit B (fun u _ v _ => hvt u v) L hL hcard

/-! ## 2. Complete Cut-Vertex Gluing Closure of `HasCleanFractional` (ALL 4 Parities, ALL `Δ`) -/

/-- **Complete Cut-Vertex Gluing Closure of `HasCleanFractional` (ALL 4 Parities, Arbitrary `Δ`!):**
If `G` is glued from `G₁ = G.induce S₁` and `G₂ = G.induce S₂` at a cut-vertex `c`
(`S₁ ∪ S₂ = Set.univ`, `S₁ ∩ S₂ = {c}`, and no edges between `S₁ \ {c}` and `S₂ \ {c}`), then
**`HasCleanFractional G₁ → HasCleanFractional G₂ → HasCleanFractional G`**! -/
theorem hasCleanFractional_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S₁ S₂ : Set V) [Fintype S₁] [Fintype S₂] (c : V)
    (hc₁ : c ∈ S₁) (hc₂ : c ∈ S₂)
    (hcov : ∀ v : V, v ∈ S₁ ∨ v ∈ S₂)
    (hinter : ∀ v : V, v ∈ S₁ → v ∈ S₂ → v = c)
    (hno_cross : ∀ u v : V, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    [DecidableRel (G.induce S₁).Adj] [DecidableRel (G.induce S₂).Adj]
    (hcf₁ : HasCleanFractional (G.induce S₁)) (hcf₂ : HasCleanFractional (G.induce S₂)) :
    HasCleanFractional G := by
  classical
  let G₁ := G.induce S₁
  let G₂ := G.induce S₂
  let f₁ : G₁ →g G := indHom G S₁
  let f₂ : G₂ →g G := indHom G S₂
  have hf₁ : Function.Injective f₁ := Subtype.val_injective
  have hf₂ : Function.Injective f₂ := Subtype.val_injective
  let c₁ : S₁ := ⟨c, hc₁⟩
  let c₂ : S₂ := ⟨c, hc₂⟩
  -- Degree relations
  have hdeg_c : G.degree c = G₁.degree c₁ + G₂.degree c₂ := by
    rw [← G.card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree,
      ← G₂.card_neighborFinset_eq_degree]
    have hdisj : Disjoint ((G₁.neighborFinset c₁).image Subtype.val)
        ((G₂.neighborFinset c₂).image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨u1, hu1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨u2, hu2, heq⟩
      have huc : u1.val = c := hinter u1.val u1.property (heq ▸ u2.property)
      exact ((mem_neighborFinset G₁ c₁ u1).mp hu1).ne (Subtype.ext huc.symm)
    have hunion : G.neighborFinset c =
        ((G₁.neighborFinset c₁).image Subtype.val) ∪ ((G₂.neighborFinset c₂).image Subtype.val) := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hcx
        rcases hno_cross c x hcx with ⟨_, hx1⟩ | ⟨_, hx2⟩
        · exact Or.inl ⟨⟨x, hx1⟩, hcx, rfl⟩
        · exact Or.inr ⟨⟨x, hx2⟩, hcx, rfl⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩); exact hu; exact hu
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hdeg_S₁ : ∀ u : S₁, u.val ≠ c → G.degree u.val = G₁.degree u := by
    intro u huc
    rw [← G.card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun (w : S₁) _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_).symm
    · intro w hw; exact (mem_neighborFinset G u.val w.val).mpr ((mem_neighborFinset G₁ u w).mp hw)
    · intro z hz
      have huz : G.Adj u.val z := (mem_neighborFinset G u.val z).mp hz
      rcases hno_cross u.val z huz with ⟨_, hz1⟩ | ⟨hu2, _⟩
      · exact ⟨⟨z, hz1⟩, (mem_neighborFinset G₁ u ⟨z, hz1⟩).mpr huz, rfl⟩
      · exact absurd (hinter u.val u.property hu2) huc
  have hdeg_S₂ : ∀ u : S₂, u.val ≠ c → G.degree u.val = G₂.degree u := by
    intro u huc
    rw [← G.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun (w : S₂) _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_).symm
    · intro w hw; exact (mem_neighborFinset G u.val w.val).mpr ((mem_neighborFinset G₂ u w).mp hw)
    · intro z hz
      have huz : G.Adj u.val z := (mem_neighborFinset G u.val z).mp hz
      rcases hno_cross u.val z huz with ⟨hu1, _⟩ | ⟨_, hz2⟩
      · exact absurd (hinter u.val hu1 u.property) huc
      · exact ⟨⟨z, hz2⟩, (mem_neighborFinset G₂ u ⟨z, hz2⟩).mpr huz, rfl⟩
  -- Helper: glue `(L₁, L₂)` merging `m` pairs at `c`
  have hglue : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂)),
      IsPathListDecomp G₁ L₁ → IsPathListDecomp G₂ L₂ →
      ∀ (m : ℕ), m ≤ endCount L₁ c₁ → m ≤ endCount L₂ c₂ →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        endCount L c + 2 * m = endCount L₁ c₁ + endCount L₂ c₂ ∧
        (∀ u : S₁, u.val ≠ c → endCount L u.val = endCount L₁ u) ∧
        (∀ u : S₂, u.val ≠ c → endCount L u.val = endCount L₂ u) := by
    intro L₁ L₂ hD₁ hD₂ m hm₁ hm₂
    let M₁ : List (PathPiece G) := L₁.map (PathPiece.map f₁ hf₁)
    let M₂ : List (PathPiece G) := L₂.map (PathPiece.map f₂ hf₂)
    have hM₁_end : ∀ u : S₁, endCount M₁ u.val = endCount L₁ u := fun u => endCount_map_apply f₁ hf₁ L₁ u
    have hM₂_end : ∀ u : S₂, endCount M₂ u.val = endCount L₂ u := fun u => endCount_map_apply f₂ hf₂ L₂ u
    have hM₁_out : ∀ v : V, v ∉ S₁ → endCount M₁ v = 0 := fun v hv =>
      endCount_map_of_notMem_range f₁ hf₁ L₁ (by rintro ⟨u, hu⟩; exact hv (hu ▸ u.property))
    have hM₂_out : ∀ v : V, v ∉ S₂ → endCount M₂ v = 0 := fun v hv =>
      endCount_map_of_notMem_range f₂ hf₂ L₂ (by rintro ⟨u, hu⟩; exact hv (hu ▸ u.property))
    have hsupp₁ : ∀ P ∈ M₁, ∀ v ∈ P.walk.support, v ∈ S₁ := by
      intro P hP v hv
      rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
      rw [PathPiece.map_support, List.mem_map] at hv
      rcases hv with ⟨u, _, rfl⟩; exact u.property
    have hsupp₂ : ∀ P ∈ M₂, ∀ v ∈ P.walk.support, v ∈ S₂ := by
      intro P hP v hv
      rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
      rw [PathPiece.map_support, List.mem_map] at hv
      rcases hv with ⟨u, _, rfl⟩; exact u.property
    have hdisj₁₂ : Disjoint (edgeUnion M₁) (edgeUnion M₂) := by
      rw [edgeUnion_map, edgeUnion_map, hD₁.2, hD₂.2, Set.disjoint_left]
      intro e he1 he2
      rcases he1 with ⟨e1, h1, rfl⟩
      rcases he2 with ⟨e2, h2, heq⟩
      induction e1 using Sym2.ind with | _ r1 s1 =>
      induction e2 using Sym2.ind with | _ r2 s2 =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨hr, hs⟩ | ⟨hr, hs⟩
      · change r2.val = r1.val at hr; change s2.val = s1.val at hs
        have hrc : r1.val = c := hinter r1.val r1.property (hr ▸ r2.property)
        have hsc : s1.val = c := hinter s1.val s1.property (hs ▸ s2.property)
        exact h1.ne (hrc.trans hsc.symm)
      · change r2.val = s1.val at hr; change s2.val = r1.val at hs
        have hrc : r1.val = c := hinter r1.val r1.property (hs ▸ s2.property)
        have hsc : s1.val = c := hinter s1.val s1.property (hr ▸ r2.property)
        exact h1.ne (hrc.trans hsc.symm)
    have hunion₁₂ : edgeUnion M₁ ∪ edgeUnion M₂ = G.edgeSet := by
      rw [edgeUnion_map, edgeUnion_map, hD₁.2, hD₂.2]
      ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨e0, he0, heq⟩ | ⟨e0, he0, heq⟩)
        all_goals (
          induction e0 using Sym2.ind with | _ r s =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he0; exact he0.symm)
      · intro hpq
        rcases hno_cross p q hpq with ⟨hp1, hq1⟩ | ⟨hp2, hq2⟩
        · exact Or.inl ⟨s(⟨p, hp1⟩, ⟨q, hq1⟩), hpq, rfl⟩
        · exact Or.inr ⟨s(⟨p, hp2⟩, ⟨q, hq2⟩), hpq, rfl⟩
    obtain ⟨L, hpd, hu, _, _, hec, hoth⟩ :=
      exists_merge_at c S₁ S₂ hinter M₁ M₂ (hD₁.1.map f₁ hf₁) (hD₂.1.map f₂ hf₂)
        hdisj₁₂ hsupp₁ hsupp₂ m (by rwa [hM₁_end c₁]) (by rwa [hM₂_end c₂])
    refine ⟨L, ⟨hpd, hu.trans hunion₁₂⟩, ?_, ?_, ?_⟩
    · rw [hM₁_end c₁, hM₂_end c₂] at hec; exact hec
    · intro u huc
      have hu_not2 : u.val ∉ S₂ := fun h => huc (hinter u.val u.property h)
      rw [hoth u.val huc, hM₁_end u, hM₂_out u.val hu_not2, add_zero]
    · intro u huc
      have hu_not1 : u.val ∉ S₁ := fun h => huc (hinter u.val h u.property)
      rw [hoth u.val huc, hM₁_out u.val hu_not1, hM₂_end u, zero_add]
  -- Helper: check `IsCleanDecomp G L` from glued `L`
  have hclean_of_glue : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂)) (L : List (PathPiece G)),
      IsCleanDecomp G₁ L₁ → IsCleanDecomp G₂ L₂ → IsPathListDecomp G L →
      (∀ u : S₁, u.val ≠ c → endCount L u.val = endCount L₁ u) →
      (∀ u : S₂, u.val ≠ c → endCount L u.val = endCount L₂ u) →
      (Odd (G.degree c) → endCount L c = 1) →
      (Even (G.degree c) → endCount L c = 0 ∨ endCount L c = 2) →
      IsCleanDecomp G L := by
    intro L₁ L₂ L hc₁' hc₂' hDL h1 h2 hc_odd hc_even
    refine ⟨hDL, ?_, ?_⟩
    · intro v hodd
      by_cases hvc : v = c
      · subst hvc; exact hc_odd hodd
      · rcases hcov v with hv1 | hv2
        · rw [h1 ⟨v, hv1⟩ hvc]; exact hc₁'.2.1 ⟨v, hv1⟩ (by rwa [← hdeg_S₁ ⟨v, hv1⟩ hvc])
        · rw [h2 ⟨v, hv2⟩ hvc]; exact hc₂'.2.1 ⟨v, hv2⟩ (by rwa [← hdeg_S₂ ⟨v, hv2⟩ hvc])
    · intro v hev
      by_cases hvc : v = c
      · subst hvc; exact hc_even hev
      · rcases hcov v with hv1 | hv2
        · rw [h1 ⟨v, hv1⟩ hvc]; exact hc₁'.2.2 ⟨v, hv1⟩ (by rwa [← hdeg_S₁ ⟨v, hv1⟩ hvc])
        · rw [h2 ⟨v, hv2⟩ hvc]; exact hc₂'.2.2 ⟨v, hv2⟩ (by rwa [← hdeg_S₂ ⟨v, hv2⟩ hvc])
  -- Helper: for ANY clean `(L₁, L₂)` produce a clean glued `L` with canonical `endCount L c`!
  have hpair_glue : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂)),
      IsCleanDecomp G₁ L₁ → IsCleanDecomp G₂ L₂ →
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧
        (∀ u : S₁, u.val ≠ c → endCount L u.val = endCount L₁ u) ∧
        (∀ u : S₂, u.val ≠ c → endCount L u.val = endCount L₂ u) ∧
        (Even (G₁.degree c₁) → Even (G₂.degree c₂) →
          (endCount L c = 2 ↔ (endCount L₁ c₁ = 2 ∨ endCount L₂ c₂ = 2))) ∧
        (Odd (G₁.degree c₁) → Odd (G₂.degree c₂) → endCount L c = 0) := by
    intro L₁ L₂ hL₁ hL₂
    rcases Nat.even_or_odd (G₁.degree c₁) with h1_ev | h1_odd <;>
      rcases Nat.even_or_odd (G₂.degree c₂) with h2_ev | h2_odd
    · -- Even-Even: merge 1 if both = 2, else 0
      have hc_ev : Even (G.degree c) := by rw [hdeg_c]; exact h1_ev.add h2_ev
      have hm_ex : ∃ m : ℕ, m ≤ endCount L₁ c₁ ∧ m ≤ endCount L₂ c₂ ∧
          (endCount L₁ c₁ + endCount L₂ c₂ - 2 * m = 0 ∨ endCount L₁ c₁ + endCount L₂ c₂ - 2 * m = 2) ∧
          (endCount L₁ c₁ + endCount L₂ c₂ - 2 * m = 2 ↔ endCount L₁ c₁ = 2 ∨ endCount L₂ c₂ = 2) := by
        rcases hL₁.2.2 c₁ h1_ev with h1 | h1 <;> rcases hL₂.2.2 c₂ h2_ev with h2 | h2
        · exact ⟨0, by omega, by omega, Or.inl (by omega), by omega⟩
        · exact ⟨0, by omega, by omega, Or.inr (by omega), by omega⟩
        · exact ⟨0, by omega, by omega, Or.inr (by omega), by omega⟩
        · exact ⟨1, by omega, by omega, Or.inr (by omega), by omega⟩
      obtain ⟨m, hm1, hm2, hval, hiff⟩ := hm_ex
      obtain ⟨L, hDL, hec, h1, h2⟩ := hglue L₁ L₂ hL₁.1 hL₂.1 m hm1 hm2
      refine ⟨L, hclean_of_glue L₁ L₂ L hL₁ hL₂ hDL h1 h2
        (fun h => absurd hc_ev (Nat.not_even_iff_odd.mpr h)) (fun _ => by omega),
        h1, h2, fun _ _ => by omega, fun h _ => absurd h1_ev (Nat.not_even_iff_odd.mpr h)⟩
    · -- Even-Odd: merge 1 if `c₁ = 2`, else 0 → `endCount L c = 1`
      have hc_odd : Odd (G.degree c) := by rw [hdeg_c]; exact h1_ev.add_odd h2_odd
      have h2_1 : endCount L₂ c₂ = 1 := hL₂.2.1 c₂ h2_odd
      have hm_ex : ∃ m : ℕ, m ≤ endCount L₁ c₁ ∧ m ≤ endCount L₂ c₂ ∧
          endCount L₁ c₁ + endCount L₂ c₂ = 1 + 2 * m := by
        rcases hL₁.2.2 c₁ h1_ev with h1 | h1
        · exact ⟨0, by omega, by omega, by omega⟩
        · exact ⟨1, by omega, by omega, by omega⟩
      obtain ⟨m, hm1, hm2, heq⟩ := hm_ex
      obtain ⟨L, hDL, hec, h1, h2⟩ := hglue L₁ L₂ hL₁.1 hL₂.1 m hm1 hm2
      refine ⟨L, hclean_of_glue L₁ L₂ L hL₁ hL₂ hDL h1 h2 (fun _ => by omega)
        (fun h => absurd h (Nat.not_even_iff_odd.mpr hc_odd)),
        h1, h2, fun _ h => absurd h (Nat.not_even_iff_odd.mpr h2_odd),
        fun h _ => absurd h1_ev (Nat.not_even_iff_odd.mpr h)⟩
    · -- Odd-Even: merge 1 if `c₂ = 2`, else 0 → `endCount L c = 1`
      have hc_odd : Odd (G.degree c) := by rw [hdeg_c]; exact h1_odd.add_even h2_ev
      have h1_1 : endCount L₁ c₁ = 1 := hL₁.2.1 c₁ h1_odd
      have hm_ex : ∃ m : ℕ, m ≤ endCount L₁ c₁ ∧ m ≤ endCount L₂ c₂ ∧
          endCount L₁ c₁ + endCount L₂ c₂ = 1 + 2 * m := by
        rcases hL₂.2.2 c₂ h2_ev with h2 | h2
        · exact ⟨0, by omega, by omega, by omega⟩
        · exact ⟨1, by omega, by omega, by omega⟩
      obtain ⟨m, hm1, hm2, heq⟩ := hm_ex
      obtain ⟨L, hDL, hec, h1, h2⟩ := hglue L₁ L₂ hL₁.1 hL₂.1 m hm1 hm2
      refine ⟨L, hclean_of_glue L₁ L₂ L hL₁ hL₂ hDL h1 h2 (fun _ => by omega)
        (fun h => absurd h (Nat.not_even_iff_odd.mpr hc_odd)),
        h1, h2, fun h _ => absurd h (Nat.not_even_iff_odd.mpr h1_odd),
        fun _ h => absurd h2_ev (Nat.not_even_iff_odd.mpr h)⟩
    · -- Odd-Odd: merge 1 → `endCount L c = 0`!
      have hc_ev : Even (G.degree c) := by rw [hdeg_c]; exact h1_odd.add_odd h2_odd
      have h1_1 : endCount L₁ c₁ = 1 := hL₁.2.1 c₁ h1_odd
      have h2_1 : endCount L₂ c₂ = 1 := hL₂.2.1 c₂ h2_odd
      obtain ⟨L, hDL, hec, h1, h2⟩ := hglue L₁ L₂ hL₁.1 hL₂.1 1 (by omega) (by omega)
      refine ⟨L, hclean_of_glue L₁ L₂ L hL₁ hL₂ hDL h1 h2
        (fun h => absurd hc_ev (Nat.not_even_iff_odd.mpr h)) (fun _ => Or.inl (by omega)),
        h1, h2, fun h _ => absurd h (Nat.not_even_iff_odd.mpr h1_odd),
        fun _ _ => by omega⟩
  obtain ⟨Ls₁, hLs₁_ne, hLs₁_cl, hLs₁_bd⟩ := hcf₁
  obtain ⟨Ls₂, hLs₂_ne, hLs₂_cl, hLs₂_bd⟩ := hcf₂
  -- Function lifting a pair `(L₁, L₂)` of clean decompositions via `Classical.choose`
  let liftPair : List (PathPiece G₁) × List (PathPiece G₂) → List (PathPiece G) :=
    fun p =>
      if h : IsCleanDecomp G₁ p.1 ∧ IsCleanDecomp G₂ p.2 then
        Classical.choose (hpair_glue p.1 p.2 h.1 h.2)
      else []
  have hliftPair : ∀ L₁ L₂, IsCleanDecomp G₁ L₁ → IsCleanDecomp G₂ L₂ →
      let L := liftPair (L₁, L₂)
      IsCleanDecomp G L ∧
      (∀ u : S₁, u.val ≠ c → endCount L u.val = endCount L₁ u) ∧
      (∀ u : S₂, u.val ≠ c → endCount L u.val = endCount L₂ u) ∧
      (Even (G₁.degree c₁) → Even (G₂.degree c₂) →
        (endCount L c = 2 ↔ (endCount L₁ c₁ = 2 ∨ endCount L₂ c₂ = 2))) ∧
      (Odd (G₁.degree c₁) → Odd (G₂.degree c₂) → endCount L c = 0) := by
    intro L₁ L₂ h1 h2
    simp only [liftPair, dif_pos (And.intro h1 h2)]
    exact Classical.choose_spec (hpair_glue L₁ L₂ h1 h2)
  have hm₁_pos : 0 < Ls₁.length := List.length_pos_of_ne_nil hLs₁_ne
  have hm₂_pos : 0 < Ls₂.length := List.length_pos_of_ne_nil hLs₂_ne
  -- Split by whether BOTH `c₁, c₂` are even (aligned coupling) vs otherwise (Cartesian product)!
  by_cases hboth_ev : Even (G₁.degree c₁) ∧ Even (G₂.degree c₂)
  · rcases hboth_ev with ⟨h1_ev, h2_ev⟩
    let p₁ : List (PathPiece G₁) → Bool := fun L₁ => decide (c₁ ∈ evenSupport G₁ L₁)
    let p₂ : List (PathPiece G₂) → Bool := fun L₂ => decide (c₂ ∈ evenSupport G₂ L₂)
    let P₁ := Ls₁.filter p₁
    let Z₁ := Ls₁.filter (fun L₁ => !p₁ L₁)
    let P₂ := Ls₂.filter p₂
    let Z₂ := Ls₂.filter (fun L₂ => !p₂ L₂)
    let X₁ := P₁.flatMap (List.replicate Ls₂.length)
    let Y₁ := Z₁.flatMap (List.replicate Ls₂.length)
    let X₂ := P₂.flatMap (List.replicate Ls₁.length)
    let Y₂ := Z₂.flatMap (List.replicate Ls₁.length)
    let A₁ := X₁ ++ Y₁
    let A₂ := X₂ ++ Y₂
    have hA₁_eq : A₁ = (P₁ ++ Z₁).flatMap (List.replicate Ls₂.length) := by
      simp [A₁, X₁, Y₁, List.flatMap_append]
    have hA₂_eq : A₂ = (P₂ ++ Z₂).flatMap (List.replicate Ls₁.length) := by
      simp [A₂, X₂, Y₂, List.flatMap_append]
    have hPZ₁_len : (P₁ ++ Z₁).length = Ls₁.length := by
      rw [List.length_append, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      have h := countP_filter_add_not Ls₁ p₁ (fun _ => true)
      simp only [List.countP_true] at h
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      exact h
    have hPZ₂_len : (P₂ ++ Z₂).length = Ls₂.length := by
      rw [List.length_append, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      have h := countP_filter_add_not Ls₂ p₂ (fun _ => true)
      simp only [List.countP_true] at h
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      exact h
    have hA₁_len : A₁.length = Ls₁.length * Ls₂.length := by
      rw [hA₁_eq, length_flatMap_replicate, hPZ₁_len]
    have hA₂_len : A₂.length = Ls₁.length * Ls₂.length := by
      rw [hA₂_eq, length_flatMap_replicate, hPZ₂_len, mul_comm]
    have hA_len : A₁.length = A₂.length := hA₁_len.trans hA₂_len.symm
    have hA₁_mem : ∀ L₁ ∈ A₁, L₁ ∈ Ls₁ := by
      intro L₁ hL₁
      rw [hA₁_eq, List.mem_flatMap] at hL₁
      rcases hL₁ with ⟨M, hM, hrep⟩
      rw [(List.mem_replicate.mp hrep).2]
      rcases List.mem_append.mp hM with hP | hZ
      · exact (List.mem_filter.mp hP).1
      · exact (List.mem_filter.mp hZ).1
    have hA₂_mem : ∀ L₂ ∈ A₂, L₂ ∈ Ls₂ := by
      intro L₂ hL₂
      rw [hA₂_eq, List.mem_flatMap] at hL₂
      rcases hL₂ with ⟨M, hM, hrep⟩
      rw [(List.mem_replicate.mp hrep).2]
      rcases List.mem_append.mp hM with hP | hZ
      · exact (List.mem_filter.mp hP).1
      · exact (List.mem_filter.mp hZ).1
    let pairs := A₁.zip A₂
    let Ls := pairs.map liftPair
    have hpairs_len : pairs.length = Ls₁.length * Ls₂.length := by
      rw [List.length_zip, hA₁_len, hA₂_len, min_self]
    refine ⟨Ls, ?_, ?_, ?_⟩
    · intro hnil
      have h0 : Ls.length = 0 := by rw [hnil]; rfl
      rw [List.length_map, hpairs_len] at h0
      exact absurd h0 (Nat.mul_ne_zero (Nat.ne_of_gt hm₁_pos) (Nat.ne_of_gt hm₂_pos))
    · intro L hL
      rcases List.mem_map.mp hL with ⟨⟨L₁, L₂⟩, hmem, rfl⟩
      have h1 := hLs₁_cl L₁ (hA₁_mem L₁ (List.of_mem_zip hmem).1)
      have h2 := hLs₂_cl L₂ (hA₂_mem L₂ (List.of_mem_zip hmem).2)
      exact (hliftPair L₁ L₂ h1 h2).1
    · intro v hv
      rw [List.length_map, hpairs_len, List.countP_map]
      by_cases hvc : v = c
      · rw [hvc]
        have hcongr : pairs.countP ((fun L => decide (c ∈ evenSupport G L)) ∘ liftPair) =
            pairs.countP (fun ab => p₁ ab.1 || p₂ ab.2) := by
          refine List.countP_congr (fun ab hab => ?_)
          have h1 := hLs₁_cl ab.1 (hA₁_mem ab.1 (List.of_mem_zip hab).1)
          have h2 := hLs₂_cl ab.2 (hA₂_mem ab.2 (List.of_mem_zip hab).2)
          have hspec := hliftPair ab.1 ab.2 h1 h2
          simp only [Function.comp_apply, p₁, p₂, Bool.or_eq_true, decide_eq_true_eq,
            mem_evenSupport]
          have hce : Even (G.degree c) := by rw [hdeg_c]; exact h1_ev.add h2_ev
          have hiff := hspec.2.2.2.1 h1_ev h2_ev
          simp only [hce, h1_ev, h2_ev, true_and]
          exact hiff
        rw [hcongr]
        have hY₁ : ∀ L₁ ∈ Y₁, p₁ L₁ = false := by
          intro L₁ hL₁
          rw [List.mem_flatMap] at hL₁
          rcases hL₁ with ⟨M, hM, hrep⟩
          rw [(List.mem_replicate.mp hrep).2]
          have hMp := (List.mem_filter.mp hM).2
          simpa using hMp
        have hY₂ : ∀ L₂ ∈ Y₂, p₂ L₂ = false := by
          intro L₂ hL₂
          rw [List.mem_flatMap] at hL₂
          rcases hL₂ with ⟨M, hM, hrep⟩
          rw [(List.mem_replicate.mp hrep).2]
          have hMp := (List.mem_filter.mp hM).2
          simpa using hMp
        have hle : pairs.countP (fun ab => p₁ ab.1 || p₂ ab.2) ≤ max X₁.length X₂.length :=
          countP_zip_or_le X₁ Y₁ X₂ Y₂ p₁ p₂ hY₁ hY₂
        have hX₁_len : X₁.length = Ls₁.countP p₁ * Ls₂.length := by
          rw [length_flatMap_replicate, ← List.countP_eq_length_filter]
        have hX₂_len : X₂.length = Ls₂.countP p₂ * Ls₁.length := by
          rw [length_flatMap_replicate, ← List.countP_eq_length_filter]
        have hb1 : 2 * Ls₁.countP p₁ ≤ Ls₁.length := hLs₁_bd c₁ h1_ev
        have hb2 : 2 * Ls₂.countP p₂ ≤ Ls₂.length := hLs₂_bd c₂ h2_ev
        have hmul1 : 2 * X₁.length ≤ Ls₁.length * Ls₂.length := by
          rw [hX₁_len]
          calc 2 * (Ls₁.countP p₁ * Ls₂.length)
              = (2 * Ls₁.countP p₁) * Ls₂.length := by ring
            _ ≤ Ls₁.length * Ls₂.length := Nat.mul_le_mul_right _ hb1
        have hmul2 : 2 * X₂.length ≤ Ls₁.length * Ls₂.length := by
          rw [hX₂_len]
          calc 2 * (Ls₂.countP p₂ * Ls₁.length)
              = (2 * Ls₂.countP p₂) * Ls₁.length := by ring
            _ ≤ Ls₂.length * Ls₁.length := Nat.mul_le_mul_right _ hb2
            _ = Ls₁.length * Ls₂.length := by ring
        omega
      · rcases hcov v with hv1 | hv2
        · let u : S₁ := ⟨v, hv1⟩
          have hu_ev : Even (G₁.degree u) := by
            rwa [← hdeg_S₁ u hvc]
          have hcongr : pairs.countP ((fun L => decide (v ∈ evenSupport G L)) ∘ liftPair) =
              pairs.countP (fun ab => decide (u ∈ evenSupport G₁ ab.1)) := by
            refine List.countP_congr (fun ab hab => ?_)
            have h1 := hLs₁_cl ab.1 (hA₁_mem ab.1 (List.of_mem_zip hab).1)
            have h2 := hLs₂_cl ab.2 (hA₂_mem ab.2 (List.of_mem_zip hab).2)
            have hspec := hliftPair ab.1 ab.2 h1 h2
            simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
            rw [hdeg_S₁ u hvc, hspec.2.1 u hvc]
          rw [hcongr]
          dsimp only [pairs]
          rw [countP_zip_fst A₁ A₂ hA_len (fun L₁ => decide (u ∈ evenSupport G₁ L₁)), hA₁_eq,
            countP_flatMap_replicate, List.countP_append, countP_filter_add_not]
          have hb := hLs₁_bd u hu_ev
          calc 2 * (Ls₂.length * Ls₁.countP (fun L₁ => decide (u ∈ evenSupport G₁ L₁)))
              = Ls₂.length * (2 * Ls₁.countP (fun L₁ => decide (u ∈ evenSupport G₁ L₁))) := by ring
            _ ≤ Ls₂.length * Ls₁.length := Nat.mul_le_mul_left _ hb
            _ = Ls₁.length * Ls₂.length := by ring
        · let u : S₂ := ⟨v, hv2⟩
          have hu_ev : Even (G₂.degree u) := by
            rwa [← hdeg_S₂ u hvc]
          have hcongr : pairs.countP ((fun L => decide (v ∈ evenSupport G L)) ∘ liftPair) =
              pairs.countP (fun ab => decide (u ∈ evenSupport G₂ ab.2)) := by
            refine List.countP_congr (fun ab hab => ?_)
            have h1 := hLs₁_cl ab.1 (hA₁_mem ab.1 (List.of_mem_zip hab).1)
            have h2 := hLs₂_cl ab.2 (hA₂_mem ab.2 (List.of_mem_zip hab).2)
            have hspec := hliftPair ab.1 ab.2 h1 h2
            simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
            rw [hdeg_S₂ u hvc, hspec.2.2.1 u hvc]
          rw [hcongr]
          dsimp only [pairs]
          rw [countP_zip_snd A₁ A₂ hA_len (fun L₂ => decide (u ∈ evenSupport G₂ L₂)), hA₂_eq,
            countP_flatMap_replicate, List.countP_append, countP_filter_add_not]
          have hb := hLs₂_bd u hu_ev
          calc 2 * (Ls₁.length * Ls₂.countP (fun L₂ => decide (u ∈ evenSupport G₂ L₂)))
              = Ls₁.length * (2 * Ls₂.countP (fun L₂ => decide (u ∈ evenSupport G₂ L₂))) := by ring
            _ ≤ Ls₁.length * Ls₂.length := Nat.mul_le_mul_left _ hb
  · -- Not both even: either `G.degree c` is ODD (so `c ∉ evenVerts G`), OR both odd (so `endCount L c = 0`)!
    let pairs := Ls₁.flatMap (fun L₁ => Ls₂.map (Prod.mk L₁))
    let Ls := pairs.map liftPair
    have hpairs_len : pairs.length = Ls₁.length * Ls₂.length := length_prod Ls₁ Ls₂
    have hpairs_mem : ∀ ab ∈ pairs, ab.1 ∈ Ls₁ ∧ ab.2 ∈ Ls₂ := by
      intro ab hab
      rw [List.mem_flatMap] at hab
      rcases hab with ⟨L₁, h1, h2⟩
      rw [List.mem_map] at h2
      rcases h2 with ⟨L₂, h2, rfl⟩
      exact ⟨h1, h2⟩
    refine ⟨Ls, ?_, ?_, ?_⟩
    · intro hnil
      have h0 : Ls.length = 0 := by rw [hnil]; rfl
      rw [List.length_map, hpairs_len] at h0
      exact absurd h0 (Nat.mul_ne_zero (Nat.ne_of_gt hm₁_pos) (Nat.ne_of_gt hm₂_pos))
    · intro L hL
      rcases List.mem_map.mp hL with ⟨⟨L₁, L₂⟩, hmem, rfl⟩
      have h12 := hpairs_mem (L₁, L₂) hmem
      exact (hliftPair L₁ L₂ (hLs₁_cl L₁ h12.1) (hLs₂_cl L₂ h12.2)).1
    · intro v hv
      rw [List.length_map, hpairs_len, List.countP_map]
      by_cases hvc : v = c
      · rw [hvc]
        have hc_ev : Even (G.degree c) := hvc ▸ hv
        have h1_odd : Odd (G₁.degree c₁) := by
          rcases Nat.even_or_odd (G₁.degree c₁) with h1e | h1o
          · exfalso
            rcases Nat.even_or_odd (G₂.degree c₂) with h2e | h2o
            · exact hboth_ev ⟨h1e, h2e⟩
            · have : Odd (G.degree c) := by rw [hdeg_c]; exact h1e.add_odd h2o
              exact (Nat.not_even_iff_odd.mpr this) hc_ev
          · exact h1o
        have h2_odd : Odd (G₂.degree c₂) := by
          rcases Nat.even_or_odd (G₂.degree c₂) with h2e | h2o
          · exfalso
            have : Odd (G.degree c) := by rw [hdeg_c]; exact h1_odd.add_even h2e
            exact (Nat.not_even_iff_odd.mpr this) hc_ev
          · exact h2o
        have h0 : pairs.countP ((fun L => decide (c ∈ evenSupport G L)) ∘ liftPair) = 0 := by
          rw [List.countP_eq_zero]
          rintro ⟨L₁, L₂⟩ hab
          have h12 := hpairs_mem (L₁, L₂) hab
          have hspec := hliftPair L₁ L₂ (hLs₁_cl L₁ h12.1) (hLs₂_cl L₂ h12.2)
          have hec0 := hspec.2.2.2.2 h1_odd h2_odd
          simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
          omega
        rw [h0]; simp
      · rcases hcov v with hv1 | hv2
        · let u : S₁ := ⟨v, hv1⟩
          have hu_ev : Even (G₁.degree u) := by
            rwa [← hdeg_S₁ u hvc]
          have hcongr : pairs.countP ((fun L => decide (v ∈ evenSupport G L)) ∘ liftPair) =
              pairs.countP (fun ab => decide (u ∈ evenSupport G₁ ab.1)) := by
            refine List.countP_congr (fun ab hab => ?_)
            have h12 := hpairs_mem ab hab
            have hspec := hliftPair ab.1 ab.2 (hLs₁_cl ab.1 h12.1) (hLs₂_cl ab.2 h12.2)
            simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
            rw [hdeg_S₁ u hvc, hspec.2.1 u hvc]
          rw [hcongr]
          dsimp only [pairs]
          rw [countP_prod_fst Ls₁ Ls₂ (fun L₁ => decide (u ∈ evenSupport G₁ L₁))]
          have hb := hLs₁_bd u hu_ev
          calc 2 * (Ls₂.length * Ls₁.countP (fun L₁ => decide (u ∈ evenSupport G₁ L₁)))
              = Ls₂.length * (2 * Ls₁.countP (fun L₁ => decide (u ∈ evenSupport G₁ L₁))) := by ring
            _ ≤ Ls₂.length * Ls₁.length := Nat.mul_le_mul_left _ hb
            _ = Ls₁.length * Ls₂.length := by ring
        · let u : S₂ := ⟨v, hv2⟩
          have hu_ev : Even (G₂.degree u) := by
            rwa [← hdeg_S₂ u hvc]
          have hcongr : pairs.countP ((fun L => decide (v ∈ evenSupport G L)) ∘ liftPair) =
              pairs.countP (fun ab => decide (u ∈ evenSupport G₂ ab.2)) := by
            refine List.countP_congr (fun ab hab => ?_)
            have h12 := hpairs_mem ab hab
            have hspec := hliftPair ab.1 ab.2 (hLs₁_cl ab.1 h12.1) (hLs₂_cl ab.2 h12.2)
            simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
            rw [hdeg_S₂ u hvc, hspec.2.2.1 u hvc]
          rw [hcongr]
          dsimp only [pairs]
          rw [countP_prod_snd Ls₁ Ls₂ (fun L₂ => decide (u ∈ evenSupport G₂ L₂))]
          have hb := hLs₂_bd u hu_ev
          calc 2 * (Ls₁.length * Ls₂.countP (fun L₂ => decide (u ∈ evenSupport G₂ L₂)))
              = Ls₁.length * (2 * Ls₂.countP (fun L₂ => decide (u ∈ evenSupport G₂ L₂))) := by ring
            _ ≤ Ls₁.length * Ls₂.length := Nat.mul_le_mul_left _ hb

/-! ## 3. Series (`C1`) and Even-Bridge (`C2`) Fractional Lifts (ALL `Δ`) -/

/-- **Unconditional Series-Contraction (`C1`) Lift for `HasCleanFractional` (ALL `Δ`):**
Suppressing a degree-2 vertex `w` with non-adjacent neighbors `a ≠ b` lifts `HasCleanFractional`
with `endCount L w = 0` in every decomposition! -/
theorem hasCleanFractional_series_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    [DecidableRel (contractDeg2 G w a b haw hbw hab).Adj]
    (hcf' : HasCleanFractional (contractDeg2 G w a b haw hbw hab)) :
    HasCleanFractional G := by
  classical
  let G' := contractDeg2 G w a b haw hbw hab
  have hw_deg : G.degree w = 2 := by
    have hnbr : G.neighborFinset w = {a, b} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hdeg2 z, fun h => h.elim (fun hz => hz ▸ hwa) (fun hz => hz ▸ hwb)⟩
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hab]
  have hw_even : Even (G.degree w) := ⟨1, by omega⟩
  have lift_one : ∀ (L' : List (PathPiece G')), IsCleanDecomp G' L' →
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧ endCount L w = 0 ∧
        ∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x := by
    intro L' hc'
    obtain ⟨L, hL, hLw, hLx⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hc'.1
    refine ⟨L, ⟨hL, ?_, ?_⟩, hLw, hLx⟩
    · intro v hodd
      have hvw : v ≠ w := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) hw_even
      rw [hLx ⟨v, hvw⟩]
      exact hc'.2.1 ⟨v, hvw⟩ (by rw [C5CleanPair.degree_contractDeg2 hwa hwb hnab hdeg2 ⟨v, hvw⟩]; exact hodd)
    · intro v hev
      by_cases hvw : v = w
      · subst hvw; exact Or.inl hLw
      · rw [hLx ⟨v, hvw⟩]
        exact hc'.2.2 ⟨v, hvw⟩ (by rw [C5CleanPair.degree_contractDeg2 hwa hwb hnab hdeg2 ⟨v, hvw⟩]; exact hev)
  obtain ⟨Ls', hLs'_ne, hLs'_cl, hLs'_bd⟩ := hcf'
  let f : List (PathPiece G') → List (PathPiece G) := fun L' =>
    if h : IsCleanDecomp G' L' then Classical.choose (lift_one L' h) else []
  have hf_spec : ∀ L' ∈ Ls',
      IsCleanDecomp G (f L') ∧ endCount (f L') w = 0 ∧
      ∀ x : {z : V // z ≠ w}, endCount (f L') x.val = endCount L' x := by
    intro L' hL'
    have hcl : IsCleanDecomp G' L' := hLs'_cl L' hL'
    dsimp only [f]
    rw [dif_pos hcl]
    exact Classical.choose_spec (lift_one L' hcl)
  refine ⟨Ls'.map f, by simp [hLs'_ne], ?_, ?_⟩
  · intro L hL
    rcases List.mem_map.mp hL with ⟨L', hL', rfl⟩
    exact (hf_spec L' hL').1
  · intro v hv
    rw [List.length_map, List.countP_map]
    by_cases hvw : v = w
    · rw [hvw]
      have h0 : Ls'.countP ((fun L => decide (w ∈ evenSupport G L)) ∘ f) = 0 := by
        rw [List.countP_eq_zero]
        intro L' hL'
        have hw0 := (hf_spec L' hL').2.1
        simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
        omega
      rw [h0]; simp
    · let x : {z : V // z ≠ w} := ⟨v, hvw⟩
      have hx_ev : Even (G'.degree x) := by
        rw [C5CleanPair.degree_contractDeg2 hwa hwb hnab hdeg2 x]
        exact hv
      have hcongr : Ls'.countP ((fun L => decide (v ∈ evenSupport G L)) ∘ f) =
          Ls'.countP (fun L' => decide (x ∈ evenSupport G' L')) := by
        refine List.countP_congr (fun L' hL' => ?_)
        simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
        rw [(hf_spec L' hL').2.2 x, C5CleanPair.degree_contractDeg2 hwa hwb hnab hdeg2 x]
      rw [hcongr]
      exact hLs'_bd x hx_ev

/-- **Unconditional Even-Bridge (`C2`) Lift for `HasCleanFractional` (ALL `Δ`):**
Merging across an even-degree cut-edge `s(u, v)` lifts `HasCleanFractional` on both sides to
`HasCleanFractional G` (with `endCount L u = endCount L v = 0` in every merged decomposition)! -/
theorem hasCleanFractional_bp_C2_bridge_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hbr : IsEvenBridge G u v)
    (P : V → Prop) [DecidablePred P]
    (hu : P u) (hv : ¬ P v)
    (hsep : ∀ x y : V, G.Adj x y → P x → ¬ P y → x = u ∧ y = v)
    [DecidableRel (G.induce {x : V | P x}).Adj]
    [DecidableRel (G.induce {x : V | ¬ P x}).Adj]
    (hcf₁ : HasCleanFractional (G.induce {x : V | P x}))
    (hcf₂ : HasCleanFractional (G.induce {x : V | ¬ P x})) :
    HasCleanFractional G := by
  classical
  let G₁ := G.induce {x : V | P x}
  let G₂ := G.induce {x : V | ¬ P x}
  have hdeg₁ : G₁.degree ⟨u, hu⟩ + 1 = G.degree u ∧
      ∀ x : {x : V // P x}, x.1 ≠ u → G₁.degree x = G.degree x.1 := by
    constructor
    · rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have himg : ((G₁.neighborFinset ⟨u, hu⟩).image Subtype.val).card =
          (G₁.neighborFinset ⟨u, hu⟩).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [← himg]
      have hv_not : v ∉ (G₁.neighborFinset ⟨u, hu⟩).image Subtype.val := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hxv; exact hv (hxv ▸ x.2)
      rw [← Finset.card_insert_of_notMem hv_not]
      congr 1; ext z
      simp only [Finset.mem_insert, Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩); exact hbr.1; exact hx
      · intro huz
        by_cases hPz : P z
        · exact Or.inr ⟨⟨z, hPz⟩, huz, rfl⟩
        · exact Or.inl (hsep u z huz hu hPz).2
    · intro x hxu
      rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (w : {x : V // P x}) _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro w hw; exact (mem_neighborFinset G x.1 w.1).mpr ((mem_neighborFinset G₁ x w).mp hw)
      · intro z hz
        have hxz : G.Adj x.1 z := (mem_neighborFinset G x.1 z).mp hz
        by_cases hPz : P z
        · exact ⟨⟨z, hPz⟩, (mem_neighborFinset G₁ x ⟨z, hPz⟩).mpr hxz, rfl⟩
        · exact absurd (hsep x.1 z hxz x.2 hPz).1 hxu
  have hdeg₂ : G₂.degree ⟨v, hv⟩ + 1 = G.degree v ∧
      ∀ x : {x : V // ¬ P x}, x.1 ≠ v → G₂.degree x = G.degree x.1 := by
    constructor
    · rw [← G₂.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have himg : ((G₂.neighborFinset ⟨v, hv⟩).image Subtype.val).card =
          (G₂.neighborFinset ⟨v, hv⟩).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [← himg]
      have hu_not : u ∉ (G₂.neighborFinset ⟨v, hv⟩).image Subtype.val := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hxu; exact x.2 (hxu ▸ hu)
      rw [← Finset.card_insert_of_notMem hu_not]
      congr 1; ext z
      simp only [Finset.mem_insert, Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩); exact hbr.1.symm; exact hx
      · intro hvz
        by_cases hPz : P z
        · exact Or.inl (hsep z v hvz.symm hPz hv).1
        · exact Or.inr ⟨⟨z, hPz⟩, hvz, rfl⟩
    · intro x hxv
      rw [← G₂.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (w : {x : V // ¬ P x}) _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro w hw; exact (mem_neighborFinset G x.1 w.1).mpr ((mem_neighborFinset G₂ x w).mp hw)
      · intro z hz
        have hxz : G.Adj x.1 z := (mem_neighborFinset G x.1 z).mp hz
        by_cases hPz : P z
        · exact absurd (hsep z x.1 hxz.symm hPz x.2).2 hxv
        · exact ⟨⟨z, hPz⟩, (mem_neighborFinset G₂ x ⟨z, hPz⟩).mpr hxz, rfl⟩
  have hu_odd : Odd (G₁.degree ⟨u, hu⟩) := by
    have h1 : G₁.degree ⟨u, hu⟩ + 1 = G.degree u := hdeg₁.1
    obtain ⟨k, hk⟩ := hbr.2.1; exact ⟨k - 1, by omega⟩
  have hv_odd : Odd (G₂.degree ⟨v, hv⟩) := by
    have h2 : G₂.degree ⟨v, hv⟩ + 1 = G.degree v := hdeg₂.1
    obtain ⟨k, hk⟩ := hbr.2.2.1; exact ⟨k - 1, by omega⟩
  have lift_clean : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂)),
      IsCleanDecomp G₁ L₁ → IsCleanDecomp G₂ L₂ →
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧
        endCount L u = 0 ∧ endCount L v = 0 ∧
        (∀ x : {x : V // P x}, x.1 ≠ u → endCount L x.1 = endCount L₁ x) ∧
        (∀ x : {x : V // ¬ P x}, x.1 ≠ v → endCount L x.1 = endCount L₂ x) := by
    intro L₁ L₂ h1 h2
    obtain ⟨L, hL, _, heu, hev, hrest₁, hrest₂⟩ :=
      bp_C2_bridge_lift hbr P hu hv hsep h1.1 h2.1
    have hL_u0 : endCount L u = 0 := by have := h1.2.1 ⟨u, hu⟩ hu_odd; omega
    have hL_v0 : endCount L v = 0 := by have := h2.2.1 ⟨v, hv⟩ hv_odd; omega
    have hclean : IsCleanDecomp G L := by
      refine ⟨hL, ?_, ?_⟩
      · intro z hz_odd
        by_cases hz : P z
        · have hzu : z ≠ u := fun h => Nat.not_even_iff_odd.mpr hz_odd (h ▸ hbr.2.1)
          rw [hrest₁ ⟨z, hz⟩ hzu]
          exact h1.2.1 ⟨z, hz⟩ (by rw [hdeg₁.2 ⟨z, hz⟩ hzu]; exact hz_odd)
        · have hzv : z ≠ v := fun h => Nat.not_even_iff_odd.mpr hz_odd (h ▸ hbr.2.2.1)
          rw [hrest₂ ⟨z, hz⟩ hzv]
          exact h2.2.1 ⟨z, hz⟩ (by rw [hdeg₂.2 ⟨z, hz⟩ hzv]; exact hz_odd)
      · intro z hz_ev
        by_cases hzu : z = u
        · rw [hzu]; exact Or.inl hL_u0
        · by_cases hzv : z = v
          · rw [hzv]; exact Or.inl hL_v0
          · by_cases hz : P z
            · rw [hrest₁ ⟨z, hz⟩ hzu]
              exact h1.2.2 ⟨z, hz⟩ (by rw [hdeg₁.2 ⟨z, hz⟩ hzu]; exact hz_ev)
            · rw [hrest₂ ⟨z, hz⟩ hzv]
              exact h2.2.2 ⟨z, hz⟩ (by rw [hdeg₂.2 ⟨z, hz⟩ hzv]; exact hz_ev)
    exact ⟨L, hclean, hL_u0, hL_v0, hrest₁, hrest₂⟩
  obtain ⟨Ls₁, hLs₁_ne, hLs₁_cl, hLs₁_bd⟩ := hcf₁
  obtain ⟨Ls₂, hLs₂_ne, hLs₂_cl, hLs₂_bd⟩ := hcf₂
  let liftPair : List (PathPiece G₁) × List (PathPiece G₂) → List (PathPiece G) := fun p =>
    if h : IsCleanDecomp G₁ p.1 ∧ IsCleanDecomp G₂ p.2 then
      Classical.choose (lift_clean p.1 p.2 h.1 h.2)
    else []
  let pairs := Ls₁.flatMap (fun L₁ => Ls₂.map (Prod.mk L₁))
  have hpairs_len : pairs.length = Ls₁.length * Ls₂.length := length_prod Ls₁ Ls₂
  have hpairs_mem : ∀ ab ∈ pairs, ab.1 ∈ Ls₁ ∧ ab.2 ∈ Ls₂ := by
    intro ab hab
    rw [List.mem_flatMap] at hab
    rcases hab with ⟨L₁, h1, h2⟩
    rw [List.mem_map] at h2
    rcases h2 with ⟨L₂, h2, rfl⟩
    exact ⟨h1, h2⟩
  have hspec : ∀ ab ∈ pairs,
      IsCleanDecomp G (liftPair ab) ∧
      endCount (liftPair ab) u = 0 ∧ endCount (liftPair ab) v = 0 ∧
      (∀ x : {x : V // P x}, x.1 ≠ u → endCount (liftPair ab) x.1 = endCount ab.1 x) ∧
      (∀ x : {x : V // ¬ P x}, x.1 ≠ v → endCount (liftPair ab) x.1 = endCount ab.2 x) := by
    intro ab hab
    have h12 := hpairs_mem ab hab
    have hcl : IsCleanDecomp G₁ ab.1 ∧ IsCleanDecomp G₂ ab.2 := ⟨hLs₁_cl _ h12.1, hLs₂_cl _ h12.2⟩
    dsimp only [liftPair]
    rw [dif_pos hcl]
    exact Classical.choose_spec (lift_clean ab.1 ab.2 hcl.1 hcl.2)
  have hm₁_pos : 0 < Ls₁.length := List.length_pos_of_ne_nil hLs₁_ne
  have hm₂_pos : 0 < Ls₂.length := List.length_pos_of_ne_nil hLs₂_ne
  refine ⟨pairs.map liftPair, ?_, ?_, ?_⟩
  · intro hnil
    have h0 : (pairs.map liftPair).length = 0 := by rw [hnil]; rfl
    rw [List.length_map, hpairs_len] at h0
    exact absurd h0 (Nat.mul_ne_zero (Nat.ne_of_gt hm₁_pos) (Nat.ne_of_gt hm₂_pos))
  · intro L hL
    rcases List.mem_map.mp hL with ⟨ab, hab, rfl⟩
    exact (hspec ab hab).1
  · intro z hz
    rw [List.length_map, hpairs_len, List.countP_map]
    by_cases hzu : z = u
    · rw [hzu]
      have h0 : pairs.countP ((fun L => decide (u ∈ evenSupport G L)) ∘ liftPair) = 0 := by
        rw [List.countP_eq_zero]
        intro ab hab
        have hu0 := (hspec ab hab).2.1
        simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]; omega
      rw [h0]; simp
    · by_cases hzv : z = v
      · rw [hzv]
        have h0 : pairs.countP ((fun L => decide (v ∈ evenSupport G L)) ∘ liftPair) = 0 := by
          rw [List.countP_eq_zero]
          intro ab hab
          have hv0 := (hspec ab hab).2.2.1
          simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]; omega
        rw [h0]; simp
      · by_cases hPz : P z
        · let x : {x : V // P x} := ⟨z, hPz⟩
          have hx_ev : Even (G₁.degree x) := by
            rw [hdeg₁.2 x hzu]; exact hz
          have hcongr : pairs.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ liftPair) =
              pairs.countP (fun ab => decide (x ∈ evenSupport G₁ ab.1)) := by
            refine List.countP_congr (fun ab hab => ?_)
            simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
            rw [hdeg₁.2 x hzu, (hspec ab hab).2.2.2.1 x hzu]
          rw [hcongr]
          dsimp only [pairs]
          rw [countP_prod_fst Ls₁ Ls₂ (fun L₁ => decide (x ∈ evenSupport G₁ L₁))]
          have hb := hLs₁_bd x hx_ev
          calc 2 * (Ls₂.length * Ls₁.countP (fun L₁ => decide (x ∈ evenSupport G₁ L₁)))
              = Ls₂.length * (2 * Ls₁.countP (fun L₁ => decide (x ∈ evenSupport G₁ L₁))) := by ring
            _ ≤ Ls₂.length * Ls₁.length := Nat.mul_le_mul_left _ hb
            _ = Ls₁.length * Ls₂.length := by ring
        · let x : {x : V // ¬ P x} := ⟨z, hPz⟩
          have hx_ev : Even (G₂.degree x) := by
            rw [hdeg₂.2 x hzv]; exact hz
          have hcongr : pairs.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ liftPair) =
              pairs.countP (fun ab => decide (x ∈ evenSupport G₂ ab.2)) := by
            refine List.countP_congr (fun ab hab => ?_)
            simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
            rw [hdeg₂.2 x hzv, (hspec ab hab).2.2.2.2 x hzv]
          rw [hcongr]
          dsimp only [pairs]
          rw [countP_prod_snd Ls₁ Ls₂ (fun L₂ => decide (x ∈ evenSupport G₂ L₂))]
          have hb := hLs₂_bd x hx_ev
          calc 2 * (Ls₁.length * Ls₂.countP (fun L₂ => decide (x ∈ evenSupport G₂ L₂)))
              = Ls₁.length * (2 * Ls₂.countP (fun L₂ => decide (x ∈ evenSupport G₂ L₂))) := by ring
            _ ≤ Ls₁.length * Ls₂.length := Nat.mul_le_mul_left _ hb

/-! ## 4. Sealed `C_k` (`k ≥ 4`) and `K₅ - e` Fractional Lifts (ALL `Δ`) -/

/-- **General `C_k` (`k ≥ 4`) Sealed-Block Lift for `HasCleanFractional` (ALL `Δ`):**
Doubling `Ls'` with the two vertex-disjoint cycle splits `C₁` (`{p₁, q₁}`) and `C₂` (`{p₂, q₂}`)
lifts `HasCleanFractional (contractBlock G S a b)` cleanly to `HasCleanFractional G`! -/
theorem hasCleanFractional_ck_block_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b x₀ x₁ : V}
    (B : IsSealedCycleBlock G S a b x₀ x₁)
    [DecidableRel (contractBlock G S a b B.ha_not B.hb_not B.hab).Adj]
    (hcf' : HasCleanFractional (contractBlock G S a b B.ha_not B.hb_not B.hab)) :
    HasCleanFractional G := by
  let G' := contractBlock G S a b B.ha_not B.hb_not B.hab
  obtain ⟨Ls', hLs'_ne, hLs'_cl, hLs'_bd⟩ := hcf'
  obtain ⟨p₁, q₁, p₂, q₂, C₁, C₂, hpq1, hpq2, hp1S, hq1S, hp2S, hq2S,
    h13, h14, h23, h24, hC1_pw, hC1_u, hC1_end, hC2_pw, hC2_u, hC2_end, _, _⟩ :=
    B.exists_two_disjoint_cycle_splits
  have lift_one : ∀ {L' : List (PathPiece G')} {C : List (PathPiece G)} {p q : V},
      IsCleanDecomp G' L' →
      C.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) →
      edgeUnion C = B.cIn.toSubgraph.edgeSet →
      (∀ z : V, endCount C z = (if z = p then 2 else 0) + (if z = q then 2 else 0)) →
      p ≠ q → p ∈ S → q ∈ S →
      IsCleanDecomp G (L'.map B.liftPiece ++ C) ∧
      (∀ z ∈ S, (z ∈ evenSupport G (L'.map B.liftPiece ++ C) ↔ z = p ∨ z = q)) ∧
      (∀ z : V, (hz : z ∉ S) →
        (z ∈ evenSupport G (L'.map B.liftPiece ++ C) ↔ ⟨z, hz⟩ ∈ evenSupport G' L')) := by
    intro L' C p q hc' hC_pw hC_u hC_end hpq hpS hqS
    obtain ⟨hL_pw, hL_disj, hL_u⟩ := B.liftList_decomp hc'.1
    have hDecomp : IsPathListDecomp G (L'.map B.liftPiece ++ C) := by
      refine ⟨?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_append]
        refine ⟨hL_pw, hC_pw, fun P hP Q hQ => ?_⟩
        rw [Set.disjoint_left]
        intro e heP heQ
        have he1 : e ∈ edgeUnion (L'.map B.liftPiece) := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
        have he2 : e ∈ B.cIn.toSubgraph.edgeSet := by
          rw [← hC_u]; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
        exact Set.disjoint_left.mp hL_disj he1 he2
      · rw [C5BlockReduction.edgeUnion_append, hC_u, hL_u]
    have hend_L := B.endCount_liftList L'
    have hClean : IsCleanDecomp G (L'.map B.liftPiece ++ C) := by
      refine ⟨hDecomp, ?_, ?_⟩
      · intro v hodd
        have hv_not : v ∉ S := fun hvS =>
          (Nat.not_even_iff_odd.mpr hodd) (B.even_degree_of_mem hvS)
        have hvp : v ≠ p := fun h => hv_not (h ▸ hpS)
        have hvq : v ≠ q := fun h => hv_not (h ▸ hqS)
        rw [C5BlockReduction.endCount_append, hend_L.2 ⟨v, hv_not⟩, hC_end v, if_neg hvp, if_neg hvq,
          add_zero, add_zero]
        exact hc'.2.1 ⟨v, hv_not⟩ (by rw [B.degree_contractBlock ⟨v, hv_not⟩]; exact hodd)
      · intro v hev
        rw [C5BlockReduction.endCount_append, hC_end v]
        by_cases hvS : v ∈ S
        · rw [hend_L.1 v hvS, zero_add]
          by_cases hvp : v = p
          · subst hvp; simp [hpq]
          · by_cases hvq : v = q
            · subst hvq; simp [hvp]
            · simp [hvp, hvq]
        · have hvp : v ≠ p := fun h => hvS (h ▸ hpS)
          have hvq : v ≠ q := fun h => hvS (h ▸ hqS)
          rw [hend_L.2 ⟨v, hvS⟩, if_neg hvp, if_neg hvq, add_zero, add_zero]
          exact hc'.2.2 ⟨v, hvS⟩ (by rw [B.degree_contractBlock ⟨v, hvS⟩]; exact hev)
    refine ⟨hClean, ?_, ?_⟩
    · intro z hzS
      rw [mem_evenSupport, C5BlockReduction.endCount_append, hend_L.1 z hzS, zero_add, hC_end z]
      have hev := B.even_degree_of_mem hzS
      constructor
      · intro h
        by_cases hzp : z = p
        · exact Or.inl hzp
        · by_cases hzq : z = q
          · exact Or.inr hzq
          · simp [hzp, hzq] at h
      · rintro (rfl | rfl)
        · exact ⟨hev, by simp [hpq]⟩
        · exact ⟨hev, by simp [hpq.symm]⟩
    · intro z hzS
      have hzp : z ≠ p := fun h => hzS (h ▸ hpS)
      have hzq : z ≠ q := fun h => hzS (h ▸ hqS)
      rw [mem_evenSupport, mem_evenSupport, C5BlockReduction.endCount_append, hend_L.2 ⟨z, hzS⟩, hC_end z,
        if_neg hzp, if_neg hzq, add_zero, add_zero, B.degree_contractBlock ⟨z, hzS⟩]
  let f₁ : List (PathPiece G') → List (PathPiece G) := fun L' => L'.map B.liftPiece ++ C₁
  let f₂ : List (PathPiece G') → List (PathPiece G) := fun L' => L'.map B.liftPiece ++ C₂
  let Ls := Ls'.map f₁ ++ Ls'.map f₂
  refine ⟨Ls, ?_, ?_, ?_⟩
  · intro hnil
    have h0 : Ls.length = 0 := by rw [hnil]; rfl
    simp [Ls] at h0
    exact hLs'_ne h0
  · intro L hL
    rcases List.mem_append.mp hL with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨L', hL', rfl⟩
      exact (lift_one (hLs'_cl L' hL') hC1_pw hC1_u hC1_end hpq1 hp1S hq1S).1
    · rcases List.mem_map.mp h2 with ⟨L', hL', rfl⟩
      exact (lift_one (hLs'_cl L' hL') hC2_pw hC2_u hC2_end hpq2 hp2S hq2S).1
  · intro z hz
    rw [List.length_append, List.length_map, List.length_map,
      List.countP_append, List.countP_map, List.countP_map]
    by_cases hzS : z ∈ S
    · have h1 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₁) =
          if z = p₁ ∨ z = q₁ then Ls'.length else 0 := by
        split_ifs with h
        · exact List.countP_eq_length.mpr (fun L' hL' => by
            simp only [Function.comp_apply, decide_eq_true_eq]
            exact (lift_one (hLs'_cl L' hL') hC1_pw hC1_u hC1_end hpq1 hp1S hq1S).2.1 z hzS |>.mpr h)
        · rw [List.countP_eq_zero]
          intro L' hL'
          simp only [Function.comp_apply, decide_eq_true_eq]
          intro hmem
          exact h (((lift_one (hLs'_cl L' hL') hC1_pw hC1_u hC1_end hpq1 hp1S hq1S).2.1 z hzS).mp hmem)
      have h2 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₂) =
          if z = p₂ ∨ z = q₂ then Ls'.length else 0 := by
        split_ifs with h
        · exact List.countP_eq_length.mpr (fun L' hL' => by
            simp only [Function.comp_apply, decide_eq_true_eq]
            exact (lift_one (hLs'_cl L' hL') hC2_pw hC2_u hC2_end hpq2 hp2S hq2S).2.1 z hzS |>.mpr h)
        · rw [List.countP_eq_zero]
          intro L' hL'
          simp only [Function.comp_apply, decide_eq_true_eq]
          intro hmem
          exact h (((lift_one (hLs'_cl L' hL') hC2_pw hC2_u hC2_end hpq2 hp2S hq2S).2.1 z hzS).mp hmem)
      rw [h1, h2]
      split_ifs with hA hB
      · exfalso
        rcases hA with rfl | rfl <;> rcases hB with h | h
        · exact h13 h
        · exact h14 h
        · exact h23 h
        · exact h24 h
      · omega
      · omega
      · omega
    · have hz_ev' : Even (G'.degree ⟨z, hzS⟩) := by
        rw [B.degree_contractBlock ⟨z, hzS⟩]; exact hz
      have h1 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₁) =
          Ls'.countP (fun L' => decide (⟨z, hzS⟩ ∈ evenSupport G' L')) := by
        refine List.countP_congr (fun L' hL' => ?_)
        simp only [Function.comp_apply, decide_eq_true_eq]
        exact (lift_one (hLs'_cl L' hL') hC1_pw hC1_u hC1_end hpq1 hp1S hq1S).2.2 z hzS
      have h2 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₂) =
          Ls'.countP (fun L' => decide (⟨z, hzS⟩ ∈ evenSupport G' L')) := by
        refine List.countP_congr (fun L' hL' => ?_)
        simp only [Function.comp_apply, decide_eq_true_eq]
        exact (lift_one (hLs'_cl L' hL') hC2_pw hC2_u hC2_end hpq2 hp2S hq2S).2.2 z hzS
      rw [h1, h2]
      have hb : 2 * Ls'.countP (fun L' => decide (⟨z, hzS⟩ ∈ evenSupport G' L')) ≤ Ls'.length :=
        hLs'_bd ⟨z, hzS⟩ hz_ev'
      omega

/-- **Unconditional `K₅ - e` 2-Edge-Attachment Lift for `HasCleanFractional` (ALL `Δ`):**
Doubling `Ls'` with `K.cycSplit01` (`{x₀, x₁}`) and `K.cycSplit23` (`{x₂, x₃}`) lifts
`HasCleanFractional (contractK5e G ...)` cleanly to `HasCleanFractional G`! -/
theorem hasCleanFractional_k5e_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₀ x₁ x₂ x₃ x₄ a b : V}
    (K : IsK5eAttachment G x₀ x₁ x₂ x₃ x₄ a b)
    [DecidableRel (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab).Adj]
    (hcf' : HasCleanFractional (contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab)) :
    HasCleanFractional G := by
  let G' := contractK5e G x₀ x₁ x₂ x₃ x₄ a b K.ha_not K.hb_not K.hab
  let S := k5eSet x₀ x₁ x₂ x₃ x₄
  obtain ⟨Ls', hLs'_ne, hLs'_cl, hLs'_bd⟩ := hcf'
  have lift_one : ∀ {L' : List (PathPiece G')} {C : List (PathPiece G)} {p q : V},
      IsCleanDecomp G' L' →
      C.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) →
      edgeUnion C = remCycEdges x₀ x₁ x₂ x₃ x₄ →
      (∀ z : V, endCount C z = (if z = p then 2 else 0) + (if z = q then 2 else 0)) →
      p ≠ q → p ∈ S → q ∈ S →
      IsCleanDecomp G (L'.map K.liftPiece ++ C) ∧
      (∀ z ∈ S, (z ∈ evenSupport G (L'.map K.liftPiece ++ C) ↔ z = p ∨ z = q)) ∧
      (∀ z : V, (hz : z ∉ S) →
        (z ∈ evenSupport G (L'.map K.liftPiece ++ C) ↔ ⟨z, hz⟩ ∈ evenSupport G' L')) := by
    intro L' C p q hc' hC_pw hC_u hC_end hpq hpS hqS
    obtain ⟨hL_pw, hL_disj, hL_u⟩ := K.liftList_decomp hc'.1
    have hDecomp : IsPathListDecomp G (L'.map K.liftPiece ++ C) := by
      refine ⟨?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_append]
        refine ⟨hL_pw, hC_pw, fun P hP Q hQ => ?_⟩
        rw [Set.disjoint_left]
        intro e heP heQ
        have he1 : e ∈ edgeUnion (L'.map K.liftPiece) := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
        have he2 : e ∈ remCycEdges x₀ x₁ x₂ x₃ x₄ := by
          rw [← hC_u]; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
        exact Set.disjoint_left.mp hL_disj he1 he2
      · rw [C5BlockReduction.edgeUnion_append, hC_u, hL_u]
    have hend_L := K.endCount_liftList L'
    have hClean : IsCleanDecomp G (L'.map K.liftPiece ++ C) := by
      refine ⟨hDecomp, ?_, ?_⟩
      · intro v hodd
        have hv_not : v ∉ S := fun hvS =>
          (Nat.not_even_iff_odd.mpr hodd) (K.even_degree_of_mem hvS)
        have hvp : v ≠ p := fun h => hv_not (h ▸ hpS)
        have hvq : v ≠ q := fun h => hv_not (h ▸ hqS)
        rw [C5BlockReduction.endCount_append, hend_L.2 ⟨v, hv_not⟩, hC_end v, if_neg hvp, if_neg hvq,
          add_zero, add_zero]
        exact hc'.2.1 ⟨v, hv_not⟩ (by rw [K.degree_contractK5e ⟨v, hv_not⟩]; exact hodd)
      · intro v hev
        rw [C5BlockReduction.endCount_append, hC_end v]
        by_cases hvS : v ∈ S
        · rw [hend_L.1 v hvS, zero_add]
          by_cases hvp : v = p
          · subst hvp; simp [hpq]
          · by_cases hvq : v = q
            · subst hvq; simp [hvp]
            · simp [hvp, hvq]
        · have hvp : v ≠ p := fun h => hvS (h ▸ hpS)
          have hvq : v ≠ q := fun h => hvS (h ▸ hqS)
          rw [hend_L.2 ⟨v, hvS⟩, if_neg hvp, if_neg hvq, add_zero, add_zero]
          exact hc'.2.2 ⟨v, hvS⟩ (by rw [K.degree_contractK5e ⟨v, hvS⟩]; exact hev)
    refine ⟨hClean, ?_, ?_⟩
    · intro z hzS
      rw [mem_evenSupport, C5BlockReduction.endCount_append, hend_L.1 z hzS, zero_add, hC_end z]
      have hev := K.even_degree_of_mem hzS
      constructor
      · intro h
        by_cases hzp : z = p
        · exact Or.inl hzp
        · by_cases hzq : z = q
          · exact Or.inr hzq
          · simp [hzp, hzq] at h
      · rintro (rfl | rfl)
        · exact ⟨hev, by simp [hpq]⟩
        · exact ⟨hev, by simp [hpq.symm]⟩
    · intro z hzS
      have hzp : z ≠ p := fun h => hzS (h ▸ hpS)
      have hzq : z ≠ q := fun h => hzS (h ▸ hqS)
      rw [mem_evenSupport, mem_evenSupport, C5BlockReduction.endCount_append, hend_L.2 ⟨z, hzS⟩, hC_end z,
        if_neg hzp, if_neg hzq, add_zero, add_zero, K.degree_contractK5e ⟨z, hzS⟩]
  obtain ⟨h01_pw, h01_u, h01_end⟩ := K.cycSplit01_props
  obtain ⟨h23_pw, h23_u, h23_end⟩ := K.cycSplit23_props
  have hx0S : x₀ ∈ S := by simp [S, k5eSet]
  have hx1S : x₁ ∈ S := by simp [S, k5eSet]
  have hx2S : x₂ ∈ S := by simp [S, k5eSet]
  have hx3S : x₃ ∈ S := by simp [S, k5eSet]
  let f₁ : List (PathPiece G') → List (PathPiece G) := fun L' => L'.map K.liftPiece ++ K.cycSplit01
  let f₂ : List (PathPiece G') → List (PathPiece G) := fun L' => L'.map K.liftPiece ++ K.cycSplit23
  let Ls := Ls'.map f₁ ++ Ls'.map f₂
  refine ⟨Ls, ?_, ?_, ?_⟩
  · intro hnil
    have h0 : Ls.length = 0 := by rw [hnil]; rfl
    simp [Ls] at h0
    exact hLs'_ne h0
  · intro L hL
    rcases List.mem_append.mp hL with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨L', hL', rfl⟩
      exact (lift_one (hLs'_cl L' hL') h01_pw h01_u h01_end K.ne01 hx0S hx1S).1
    · rcases List.mem_map.mp h2 with ⟨L', hL', rfl⟩
      exact (lift_one (hLs'_cl L' hL') h23_pw h23_u h23_end K.ne23 hx2S hx3S).1
  · intro z hz
    rw [List.length_append, List.length_map, List.length_map,
      List.countP_append, List.countP_map, List.countP_map]
    by_cases hzS : z ∈ S
    · have h1 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₁) =
          if z = x₀ ∨ z = x₁ then Ls'.length else 0 := by
        split_ifs with h
        · exact List.countP_eq_length.mpr (fun L' hL' => by
            simp only [Function.comp_apply, decide_eq_true_eq]
            exact (lift_one (hLs'_cl L' hL') h01_pw h01_u h01_end K.ne01 hx0S hx1S).2.1 z hzS |>.mpr h)
        · rw [List.countP_eq_zero]
          intro L' hL'
          simp only [Function.comp_apply, decide_eq_true_eq]
          intro hmem
          exact h (((lift_one (hLs'_cl L' hL') h01_pw h01_u h01_end K.ne01 hx0S hx1S).2.1 z hzS).mp hmem)
      have h2 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₂) =
          if z = x₂ ∨ z = x₃ then Ls'.length else 0 := by
        split_ifs with h
        · exact List.countP_eq_length.mpr (fun L' hL' => by
            simp only [Function.comp_apply, decide_eq_true_eq]
            exact (lift_one (hLs'_cl L' hL') h23_pw h23_u h23_end K.ne23 hx2S hx3S).2.1 z hzS |>.mpr h)
        · rw [List.countP_eq_zero]
          intro L' hL'
          simp only [Function.comp_apply, decide_eq_true_eq]
          intro hmem
          exact h (((lift_one (hLs'_cl L' hL') h23_pw h23_u h23_end K.ne23 hx2S hx3S).2.1 z hzS).mp hmem)
      rw [h1, h2]
      split_ifs with hA hB
      · exfalso
        rcases hA with rfl | rfl <;> rcases hB with h | h
        · exact K.ne02 h
        · exact K.ne03 h
        · exact K.ne12 h
        · exact K.ne13 h
      · omega
      · omega
      · omega
    · have hz_ev' : Even (G'.degree ⟨z, hzS⟩) := by
        rw [K.degree_contractK5e ⟨z, hzS⟩]; exact hz
      have h1 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₁) =
          Ls'.countP (fun L' => decide (⟨z, hzS⟩ ∈ evenSupport G' L')) := by
        refine List.countP_congr (fun L' hL' => ?_)
        simp only [Function.comp_apply, decide_eq_true_eq]
        exact (lift_one (hLs'_cl L' hL') h01_pw h01_u h01_end K.ne01 hx0S hx1S).2.2 z hzS
      have h2 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₂) =
          Ls'.countP (fun L' => decide (⟨z, hzS⟩ ∈ evenSupport G' L')) := by
        refine List.countP_congr (fun L' hL' => ?_)
        simp only [Function.comp_apply, decide_eq_true_eq]
        exact (lift_one (hLs'_cl L' hL') h23_pw h23_u h23_end K.ne23 hx2S hx3S).2.2 z hzS
      rw [h1, h2]
      have hb : 2 * Ls'.countP (fun L' => decide (⟨z, hzS⟩ ∈ evenSupport G' L')) ≤ Ls'.length :=
        hLs'_bd ⟨z, hzS⟩ hz_ev'
      omega

/-! ## 5. `{2, 3, 3}` and `{2, 4, 4}` Triangle Fractional Lifts (ALL `Δ`) -/

/-- **Unconditional `{2, 3, 3}`-Triangle Lift for `HasCleanFractional` (Arbitrary `Δ`):**
Contracting ANY `{deg 2, deg 3, deg 3}` triangle `{w, a, b}` (`x ≠ y`) preserves `endCount` on
every vertex of `TriVert a b` (while `a, b` are odd), lifting `HasCleanFractional` pointwise! -/
theorem hasCleanFractional_tri233_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    {w a b x y : V} (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : B.Adj a b)
    (hax : B.Adj a x) (hby : B.Adj b y)
    (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hNw : ∀ z, B.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, B.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, B.Adj b z → z = w ∨ z = a ∨ z = y)
    [DecidableRel (contractTri233 B w a b x y hxw hyw).Adj]
    (hcf' : HasCleanFractional (contractTri233 B w a b x y hxw hyw)) :
    HasCleanFractional B := by
  classical
  let B' := contractTri233 B w a b x y hxw hyw
  let w' : TriVert a b := ⟨w, hwa.ne, hwb.ne⟩
  have hdeg_eq : ∀ u : TriVert a b, B'.degree u = B.degree u.val := by
    intro u
    convert degree_contractTri233 hwa hwb hab.ne hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb u
  have hdeg_a : B.degree a = 3 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hN : B.neighborFinset a = {w, b, x} := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNa z, fun h => by
        rcases h with rfl | rfl | rfl; exact hwa.symm; exact hab; exact hax⟩
    rw [hN, Finset.card_insert_of_notMem (by simp [hwb.ne, hxw.symm]), Finset.card_pair hxb.symm]
  have hdeg_b : B.degree b = 3 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hN : B.neighborFinset b = {w, a, y} := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNb z, fun h => by
        rcases h with rfl | rfl | rfl; exact hwb.symm; exact hab.symm; exact hby⟩
    rw [hN, Finset.card_insert_of_notMem (by simp [hwa.ne, hyw.symm]), Finset.card_pair hya.symm]
  have hlift : ∀ L' : List (PathPiece B'), IsCleanDecomp B' L' →
      ∃ L : List (PathPiece B),
        IsCleanDecomp B L ∧
        ∀ z : TriVert a b, endCount L z.val = endCount L' z := by
    intro L' hc'
    have hstep : ∃ L : List (PathPiece B),
        IsPathListDecomp B L ∧
        endCount L a = 1 ∧ endCount L b = 1 ∧
        ∀ z : TriVert a b, endCount L z.val = endCount L' z := by
      rcases endCount_w_eq_zero_or_two hwa.ne hwb.ne hxy hxa hxb hya hyb hc'.1 with hew0 | hew2
      · obtain ⟨L, hDec, _, hea, heb, hew, hoth⟩ :=
          liftTri233_A hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hc'.1
        refine ⟨L, hDec, hea, heb, fun z => ?_⟩
        by_cases hzw : z = w'
        · subst hzw; rw [hew, hew0]
        · exact hoth z hzw
      · obtain ⟨L, hDec, hea, heb, hew, hoth⟩ :=
          liftTri233_B hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hc'.1
        refine ⟨L, hDec, hea, heb, fun z => ?_⟩
        by_cases hzw : z = w'
        · subst hzw; rw [hew, hew2]
        · exact hoth z hzw
    obtain ⟨L, hDec, hea, heb, hall⟩ := hstep
    refine ⟨L, ⟨hDec, ?_, ?_⟩, hall⟩
    · intro v hodd
      by_cases hva : v = a
      · rwa [hva]
      · by_cases hvb : v = b
        · rwa [hvb]
        · rw [hall ⟨v, hva, hvb⟩]
          exact hc'.2.1 ⟨v, hva, hvb⟩ (by rwa [hdeg_eq])
    · intro v hev
      have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hev; exact absurd hev (by decide)
      have hvb : v ≠ b := fun h => by rw [h, hdeg_b] at hev; exact absurd hev (by decide)
      rw [hall ⟨v, hva, hvb⟩]
      exact hc'.2.2 ⟨v, hva, hvb⟩ (by rwa [hdeg_eq])
  obtain ⟨Ls', hLs'_ne, hLs'_cl, hLs'_bd⟩ := hcf'
  let f : List (PathPiece B') → List (PathPiece B) := fun L' =>
    if h : IsCleanDecomp B' L' then Classical.choose (hlift L' h) else []
  have hf_spec : ∀ L' ∈ Ls',
      IsCleanDecomp B (f L') ∧ ∀ z : TriVert a b, endCount (f L') z.val = endCount L' z := by
    intro L' hL'
    have hcl : IsCleanDecomp B' L' := hLs'_cl L' hL'
    dsimp only [f]
    rw [dif_pos hcl]
    exact Classical.choose_spec (hlift L' hcl)
  refine ⟨Ls'.map f, by simp [hLs'_ne], ?_, ?_⟩
  · intro L hL
    rcases List.mem_map.mp hL with ⟨L', hL', rfl⟩
    exact (hf_spec L' hL').1
  · intro v hv_ev
    rw [List.length_map, List.countP_map]
    have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hv_ev; exact absurd hv_ev (by decide)
    have hvb : v ≠ b := fun h => by rw [h, hdeg_b] at hv_ev; exact absurd hv_ev (by decide)
    let v' : TriVert a b := ⟨v, hva, hvb⟩
    have hv'_ev : Even (B'.degree v') := by
      rw [hdeg_eq]; exact hv_ev
    have hcongr : Ls'.countP ((fun L => decide (v ∈ evenSupport B L)) ∘ f) =
        Ls'.countP (fun L' => decide (v' ∈ evenSupport B' L')) := by
      refine List.countP_congr (fun L' hL' => ?_)
      simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
      rw [(hf_spec L' hL').2 v', hdeg_eq]
    rw [hcongr]
    exact hLs'_bd v' hv'_ev

/-! ### Private Helpers for `{2, 4, 4}` Triangle Fractional Lift -/

private lemma extend_piece_two_edges' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {b w a : V} (hb : b = P.fst ∨ b = P.snd)
    (hbw : G.Adj b w) (hwa : G.Adj w a) (hab : a ≠ b)
    (hw_not : w ∉ P.walk.support) (ha_not : a ∉ P.walk.support) :
    ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = insert s(b, w) (insert s(w, a) P.walk.toSubgraph.edgeSet) ∧
      ∀ v : V, (if v = Q.fst ∨ v = Q.snd then (1 : ℕ) else 0) + (if v = b then 1 else 0) =
        (if v = P.fst ∨ v = P.snd then 1 else 0) + (if v = a then 1 else 0) := by
  rcases hb with rfl | rfl
  · let w' : G.Walk a P.snd := Walk.cons hwa.symm (Walk.cons hbw.symm P.walk)
    have hw'_path : w'.IsPath := by
      refine Walk.IsPath.cons (Walk.IsPath.cons P.isPath hw_not) ?_
      rw [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hwa.ne.symm, ha_not⟩
    have ha_ne_snd : a ≠ P.snd := fun h => ha_not (h ▸ Walk.end_mem_support P.walk)
    refine ⟨⟨a, P.snd, w', hw'_path, ha_ne_snd⟩, ?_, fun v => ?_⟩
    · ext e; simp only [w', Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons,
        Set.mem_insert_iff, Sym2.eq_swap (a := a) (b := w), Sym2.eq_swap (a := w) (b := P.fst)]
      tauto
    · by_cases hv1 : v = P.fst
      · subst hv1; simp [hab.symm, P.ne_ends]
      · by_cases hv2 : v = a
        · subst hv2; simp [hv1, ha_ne_snd]
        · by_cases hv3 : v = P.snd
          · subst hv3; simp [hv1, hv2]
          · simp [hv1, hv2, hv3]
  · let w' : G.Walk P.fst a := (P.walk.concat hbw).concat hwa
    have hw'_path : w'.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_concat, Walk.support_concat, List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
      · rw [List.nodup_append]
        refine ⟨P.isPath.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy; exact hw_not hx
      · simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact ha_not hx
        · exact hwa.ne.symm hx
    have hfst_ne_a : P.fst ≠ a := fun h => ha_not (h ▸ Walk.start_mem_support P.walk)
    refine ⟨⟨P.fst, a, w', hw'_path, hfst_ne_a⟩, ?_, fun v => ?_⟩
    · ext e
      simp only [w', Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
        List.mem_append, List.mem_singleton, Set.mem_insert_iff]
      tauto
    · by_cases hv1 : v = P.snd
      · subst hv1; simp [hab.symm, P.ne_ends.symm]
      · by_cases hv2 : v = a
        · subst hv2; simp [hv1, hfst_ne_a.symm]
        · by_cases hv3 : v = P.fst
          · subst hv3; simp [hv1, hv2]
          · simp [hv1, hv2, hv3]

private lemma at_most_one_piece_contains_deg2' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hpd : PairwiseEdgeDisj L)
    {a : V} (ha_deg2 : G.degree a = 2) (ha_end0 : endCount L a = 0) :
    ∀ {P₁ P₂ : PathPiece G}, P₁ ∈ L → P₂ ∈ L → P₁ ≠ P₂ →
      a ∈ P₁.walk.support → a ∉ P₂.walk.support := by
  intro P₁ P₂ h1 h2 hne ha1 ha2
  have hnot_end : ∀ P ∈ L, a ≠ P.fst ∧ a ≠ P.snd := by
    intro P hP
    by_contra h
    have hpos : 0 < endCount L a := by
      rw [endCount, List.countP_pos_iff]
      refine ⟨P, hP, decide_eq_true ?_⟩
      tauto
    omega
  have htwo_at : ∀ P : PathPiece G, a ∈ P.walk.support → a ≠ P.fst → a ≠ P.snd →
      2 ≤ (P.walk.edges.toFinset.filter (fun e => a ∈ e)).card := by
    intro P haP haf has
    have hsplit : P.walk = (P.walk.takeUntil a haP).append (P.walk.dropUntil a haP) :=
      (Walk.take_spec P.walk haP).symm
    let pL := P.walk.takeUntil a haP
    let pR := P.walk.dropUntil a haP
    have hpL_e : ∃ u₁, s(a, u₁) ∈ pL.edges := by
      cases hr : pL.reverse with
      | nil => exact absurd rfl haf
      | @cons _ u₁ _ hau₁ _ =>
        refine ⟨u₁, ?_⟩
        rw [← List.mem_reverse, ← Walk.edges_reverse, hr, Walk.edges_cons]
        exact List.mem_cons_self
    have hpR_e : ∃ u₂, s(a, u₂) ∈ pR.edges := by
      cases hr : pR with
      | nil => exact absurd rfl has
      | @cons _ u₂ _ hau₂ _ => exact ⟨u₂, by rw [Walk.edges_cons]; exact List.mem_cons_self⟩
    obtain ⟨u₁, hu₁⟩ := hpL_e
    obtain ⟨u₂, hu₂⟩ := hpR_e
    have hnd : (pL.edges ++ pR.edges).Nodup := by
      rw [← Walk.edges_append, ← hsplit]; exact P.isPath.isTrail.edges_nodup
    have hne_e : s(a, u₁) ≠ s(a, u₂) := fun h =>
      List.disjoint_of_nodup_append hnd hu₁ (h ▸ hu₂)
    have hsub : ({s(a, u₁), s(a, u₂)} : Finset (Sym2 V)) ⊆ P.walk.edges.toFinset.filter (fun e => a ∈ e) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Finset.mem_filter, List.mem_toFinset, hsplit, Walk.edges_append, List.mem_append]
      rcases he with rfl | rfl
      · exact ⟨Or.inl hu₁, Sym2.mem_mk_left a u₁⟩
      · exact ⟨Or.inr hu₂, Sym2.mem_mk_left a u₂⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hne_e] at hle
  have h_c1 := htwo_at P₁ ha1 (hnot_end P₁ h1).1 (hnot_end P₁ h1).2
  have h_c2 := htwo_at P₂ ha2 (hnot_end P₂ h2).1 (hnot_end P₂ h2).2
  have hdisj12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    have hpw : ∀ (M : List (PathPiece G)), PairwiseEdgeDisj M →
        ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
      intro M; induction M with
      | nil => intro _ _ h; simp at h
      | cons Q rest ih =>
        intro hpdM A hA B hB hAB
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpdM
        rcases List.mem_cons.mp hA with rfl | hAr <;> rcases List.mem_cons.mp hB with rfl | hBr
        · exact absurd rfl hAB
        · exact hpdM.1 B hBr
        · exact (hpdM.1 A hAr).symm
        · exact ih hpdM.2 A hAr B hBr hAB
    exact hpw L hpd P₁ h1 P₂ h2 hne
  have hfdj : Disjoint (P₁.walk.edges.toFinset.filter (fun e => a ∈ e))
      (P₂.walk.edges.toFinset.filter (fun e => a ∈ e)) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    simp only [Finset.mem_filter, List.mem_toFinset] at he1 he2
    exact Set.disjoint_left.mp hdisj12 ((Walk.mem_edges_toSubgraph P₁.walk).mpr he1.1)
      ((Walk.mem_edges_toSubgraph P₂.walk).mpr he2.1)
  have hsub_all : (P₁.walk.edges.toFinset.filter (fun e => a ∈ e)) ∪
      (P₂.walk.edges.toFinset.filter (fun e => a ∈ e)) ⊆
      (G.neighborFinset a).image (fun y => s(a, y)) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he.elim (fun h => Walk.adj_of_mem_edges P₁.walk h.1)
      (fun h => Walk.adj_of_mem_edges P₂.walk h.1)
    have ham : a ∈ s(u, v) := he.elim (fun h => h.2) (fun h => h.2)
    simp only [Sym2.mem_iff] at ham
    rcases ham with rfl | rfl
    · exact Finset.mem_image.mpr ⟨v, (mem_neighborFinset G a v).mpr huv, rfl⟩
    · exact Finset.mem_image.mpr ⟨u, (mem_neighborFinset G a u).mpr huv.symm, Sym2.eq_swap⟩
  have hcard_nb : ((G.neighborFinset a).image (fun y => s(a, y))).card ≤ 2 := by
    calc ((G.neighborFinset a).image (fun y => s(a, y))).card
        ≤ (G.neighborFinset a).card := Finset.card_image_le
      _ = G.degree a := G.card_neighborFinset_eq_degree a
      _ = 2 := ha_deg2
  have hle := Finset.card_le_card hsub_all
  rw [Finset.card_union_of_disjoint hfdj] at hle
  omega

private lemma exists_two_pieces_ending_at' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hpd : PairwiseEdgeDisj L)
    {b : V} (hb2 : endCount L b = 2) :
    ∃ R₁ R₂ : PathPiece G, R₁ ∈ L ∧ R₂ ∈ L ∧ R₁ ≠ R₂ ∧
      (b = R₁.fst ∨ b = R₁.snd) ∧ (b = R₂.fst ∨ b = R₂.snd) := by
  have hpos1 : 0 < L.countP (fun P => decide (b = P.fst ∨ b = P.snd)) := by
    change 0 < endCount L b; omega
  obtain ⟨R₁, L1, hR1_b, hL1_sub, hR1_L, hpd1_fn, _, _, hend1⟩ := extract_piece L _ hpos1
  have hR1_end : b = R₁.fst ∨ b = R₁.snd := of_decide_eq_true hR1_b
  have hpos2 : 0 < L1.countP (fun P => decide (b = P.fst ∨ b = P.snd)) := by
    have h1 := hend1 b; rw [hb2, if_pos hR1_end] at h1
    change 0 < endCount L1 b; omega
  obtain ⟨R₂, _, hR2_b, _, hR2_L1, _, _, _, _⟩ := extract_piece L1 _ hpos2
  have hR2_end : b = R₂.fst ∨ b = R₂.snd := of_decide_eq_true hR2_b
  have hdisj : Disjoint R₁.walk.toSubgraph.edgeSet R₂.walk.toSubgraph.edgeSet := by
    have h1 := (hpd1_fn hpd).2
    have hsub : R₂.walk.toSubgraph.edgeSet ⊆ edgeUnion L1 :=
      fun e he => Set.mem_iUnion₂.mpr ⟨R₂, hR2_L1, he⟩
    exact h1.mono_right hsub
  have hne : R₁ ≠ R₂ := by
    intro h; subst h
    have hne_e : R₁.walk.edges ≠ [] := by
      intro h0; exact R₁.ne_ends (Walk.eq_of_length_eq_zero (by rw [← Walk.length_edges, h0]; rfl))
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil R₁.walk.edges hne_e
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph R₁.walk).mpr he)
      ((Walk.mem_edges_toSubgraph R₁.walk).mpr he)
  exact ⟨R₁, R₂, hR1_L, hL1_sub R₂ hR2_L1, hne, hR1_end, hR2_end⟩

/-- **Unconditional `{2, 4, 4}`-Triangle Lift for `HasCleanFractional` (Arbitrary `Δ`!):**
Given ANY `HasCleanFractional` family `Ls₁` (length `m`) on `tri244Contract B w a b x₁ x₂`:
un-suppress `a'` to get `Ls''` on `B'' = B - w - ab` (`endCount a' = 0` everywhere, `k := count(b' = 2) ≤ m/2`).
Partition `Ls''` into `Bs` (`b' = 2`, length `k`), `As_head := As.take k` (`b' = 0`, length `k`),
and `As_tail := As.drop k` (`b' = 0`, length `m - 2k`):
- Every `L'' ∈ Bs` emits **2 copies of `S2B(L'')`** (`w = 0, a = 2, b = 2`),
- Every `L'' ∈ As_head` emits **2 copies of `S1(L'')`** (`w = 2, a = 0, b = 0`),
- Every `L'' ∈ As_tail` emits **`S1(L'')` + `S2A(L'')`** (`w = 1, a = 1, b = 1`).
Total length `2m`: `count(w) = count(a) = count(b) = m ≤ (2m)/2`, and EVERY other even vertex `u`
has exact count `2 * count_{Ls₁}(u) ≤ m = (2m)/2`! -/
theorem hasCleanFractional_tri244_of_non_adj_nbrs {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    {w a b x₁ x₂ : V}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : B.Adj a b)
    (hNw : ∀ z, B.Adj w z → z = a ∨ z = b)
    (hax₁ : B.Adj a x₁) (hax₂ : B.Adj a x₂)
    (hx₁w : x₁ ≠ w) (hx₂w : x₂ ≠ w) (hx₁b : x₁ ≠ b) (hx₂b : x₂ ≠ b) (hx₁₂ : x₁ ≠ x₂)
    (hNa : ∀ z, B.Adj a z → z = w ∨ z = b ∨ z = x₁ ∨ z = x₂)
    (hnx₁₂ : ¬B.Adj x₁ x₂)
    (hb_deg4 : B.degree b = 4)
    [DecidableRel (tri244Del B w a b hwa.ne.symm hwb.ne.symm).Adj]
    [DecidableRel (tri244Contract B w a b x₁ x₂ hwa.ne.symm hwb.ne.symm hx₁w hx₂w hax₁.ne hax₂.ne hx₁₂).Adj]
    (hcf₁ : HasCleanFractional (tri244Contract B w a b x₁ x₂ hwa.ne.symm hwb.ne.symm hx₁w hx₂w hax₁.ne hax₂.ne hx₁₂)) :
    HasCleanFractional B := by
  classical
  let S : Set V := {v : V | v ≠ w}
  let a' : S := ⟨a, hwa.ne.symm⟩
  let b' : S := ⟨b, hwb.ne.symm⟩
  let x₁' : S := ⟨x₁, hx₁w⟩
  let x₂' : S := ⟨x₂, hx₂w⟩
  let B'' : SimpleGraph S := tri244Del B w a b hwa.ne.symm hwb.ne.symm
  let B₁ := tri244Contract B w a b x₁ x₂ hwa.ne.symm hwb.ne.symm hx₁w hx₂w hax₁.ne hax₂.ne hx₁₂
  have ha'x₁' : B''.Adj a' x₁' := ⟨hax₁, by
    intro h; simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hx₁b (congrArg Subtype.val h2)
    · exact hab.ne (congrArg Subtype.val h1)⟩
  have ha'x₂' : B''.Adj a' x₂' := ⟨hax₂, by
    intro h; simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hx₂b (congrArg Subtype.val h2)
    · exact hab.ne (congrArg Subtype.val h1)⟩
  have hnx₁'x₂' : ¬B''.Adj x₁' x₂' := fun h => hnx₁₂ h.1
  have hNa' : ∀ z : S, B''.Adj a' z → z = x₁' ∨ z = x₂' := by
    intro z hz
    rcases hNa z.val hz.1 with h | h | h | h
    · exact absurd h z.property
    · exfalso; apply hz.2; exact congrArg (s(a', ·)) (Subtype.ext h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hdeg_a'' : B''.degree a' = 2 := by
    rw [← B''.card_neighborFinset_eq_degree]
    have hnb : B''.neighborFinset a' = {x₁', x₂'} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNa' z, fun h => h.elim (fun h => h ▸ ha'x₁') (fun h => h ▸ ha'x₂')⟩
    rw [hnb, Finset.card_pair (fun h => hx₁₂ (congrArg Subtype.val h))]
  have hdeg_w : B.degree w = 2 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hnb : B.neighborFinset w = {a, b} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNw z, fun h => h.elim (fun h => h ▸ hwa) (fun h => h ▸ hwb)⟩
    rw [hnb, Finset.card_pair hab.ne]
  have hdeg_a : B.degree a = 4 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hnb : B.neighborFinset a = {w, b, x₁, x₂} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNa z, by rintro (rfl | rfl | rfl | rfl); exact hwa.symm; exact hab; exact hax₁; exact hax₂⟩
    rw [hnb, Finset.card_insert_of_notMem (by simp [hwb.ne, hx₁w.symm, hx₂w.symm]),
      Finset.card_insert_of_notMem (by simp [hx₁b.symm, hx₂b.symm]),
      Finset.card_pair hx₁₂]
  have hdeg_B'' : ∀ u : S, B''.degree u + (if u = a' ∨ u = b' then 2 else 0) = B.degree u.val := by
    intro u
    rw [← B''.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    by_cases hua : u = a'
    · subst hua; rw [B''.card_neighborFinset_eq_degree, hdeg_a'', B.card_neighborFinset_eq_degree, hdeg_a]; simp
    · by_cases hub : u = b'
      · subst hub
        have hnb : (B''.neighborFinset b').image Subtype.val = ((B.neighborFinset b).erase w).erase a := by
          ext z
          simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
          constructor
          · rintro ⟨v, ⟨hbv, hne⟩, rfl⟩
            refine ⟨?_, v.property, hbv⟩
            intro hza; apply hne
            have hv_a : v = a' := Subtype.ext hza
            rw [hv_a]; exact Set.mem_singleton_iff.mpr Sym2.eq_swap
          · rintro ⟨hza, hzw, hbz⟩
            refine ⟨⟨z, hzw⟩, ⟨hbz, ?_⟩, rfl⟩
            intro heq
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hab.ne.symm (congrArg Subtype.val h1)
            · exact hza (congrArg Subtype.val h2)
        have hwa_in : w ∈ B.neighborFinset b := (mem_neighborFinset B b w).mpr hwb.symm
        have ha_in : a ∈ (B.neighborFinset b).erase w :=
          Finset.mem_erase.mpr ⟨hwa.ne.symm, (mem_neighborFinset B b a).mpr hab.symm⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hnb,
          Finset.card_erase_of_mem ha_in, Finset.card_erase_of_mem hwa_in,
          B.card_neighborFinset_eq_degree, hb_deg4]
        simp
      · have hnb : (B''.neighborFinset u).image Subtype.val = B.neighborFinset u.val := by
          ext z; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨v, ⟨huv, _⟩, rfl⟩; exact huv
          · intro huz
            have hzw : z ≠ w := fun h => by
              subst h
              rcases hNw u.val huz.symm with h1 | h1
              · exact hua (Subtype.ext h1)
              · exact hub (Subtype.ext h1)
            refine ⟨⟨z, hzw⟩, ⟨huz, ?_⟩, rfl⟩
            intro heq
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hua h1
            · exact hub h1
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hnb]
        simp [hua, hub]
  have hdeg_b'' : B''.degree b' = 2 := by
    have := hdeg_B'' b'; rw [if_pos (Or.inr rfl), show b'.val = b from rfl, hb_deg4] at this; omega
  have hb'_ev : Even (B''.degree b') := ⟨1, hdeg_b''⟩
  have hb'_ne_a' : b' ≠ a' := fun h => hab.ne.symm (congrArg Subtype.val h)
  -- Step 1: Lift `HasCleanFractional B₁` to `Ls''` on `B''` with `endCount L'' a' = 0` everywhere!
  have lift_B₁_to_B'' : ∀ L₁ : List (PathPiece B₁), IsCleanDecomp B₁ L₁ →
      ∃ L'' : List (PathPiece B''),
        IsCleanDecomp B'' L'' ∧ endCount L'' a' = 0 ∧
        ∀ u : {z : S // z ≠ a'}, endCount L'' u.val = endCount L₁ u := by
    intro L₁ hc₁
    obtain ⟨L'', hL'', hLa', hLu⟩ := subdivide_deg2_list ha'x₁' ha'x₂' hnx₁'x₂' hNa' hc₁.1
    refine ⟨L'', ⟨hL'', ?_, ?_⟩, hLa', hLu⟩
    · intro v hodd
      have hva' : v ≠ a' := fun h => by rw [h, hdeg_a''] at hodd; exact absurd hodd (by decide)
      rw [hLu ⟨v, hva'⟩]
      exact hc₁.2.1 ⟨v, hva'⟩ (by rw [C5CleanPair.degree_contractDeg2 ha'x₁' ha'x₂' hnx₁'x₂' hNa' ⟨v, hva'⟩]; exact hodd)
    · intro v hev
      by_cases hva' : v = a'
      · subst hva'; exact Or.inl hLa'
      · rw [hLu ⟨v, hva'⟩]
        exact hc₁.2.2 ⟨v, hva'⟩ (by rw [C5CleanPair.degree_contractDeg2 ha'x₁' ha'x₂' hnx₁'x₂' hNa' ⟨v, hva'⟩]; exact hev)
  obtain ⟨Ls₁, hLs₁_ne, hLs₁_cl, hLs₁_bd⟩ := hcf₁
  let toB'' : List (PathPiece B₁) → List (PathPiece B'') := fun L₁ =>
    if h : IsCleanDecomp B₁ L₁ then Classical.choose (lift_B₁_to_B'' L₁ h) else []
  let Ls'' : List (List (PathPiece B'')) := Ls₁.map toB''
  have hLs''_spec : ∀ L₁ ∈ Ls₁,
      IsCleanDecomp B'' (toB'' L₁) ∧ endCount (toB'' L₁) a' = 0 ∧
      ∀ u : {z : S // z ≠ a'}, endCount (toB'' L₁) u.val = endCount L₁ u := by
    intro L₁ hL₁
    have hc : IsCleanDecomp B₁ L₁ := hLs₁_cl L₁ hL₁
    dsimp only [toB'']
    rw [dif_pos hc]
    exact Classical.choose_spec (lift_B₁_to_B'' L₁ hc)
  have hLs''_cl : ∀ L'' ∈ Ls'', IsCleanDecomp B'' L'' ∧ endCount L'' a' = 0 := by
    intro L'' hL''
    rcases List.mem_map.mp hL'' with ⟨L₁, hL₁, rfl⟩
    exact ⟨(hLs''_spec L₁ hL₁).1, (hLs''_spec L₁ hL₁).2.1⟩
  have hLs''_bd : ∀ u : S, u ≠ a' → Even (B''.degree u) →
      2 * Ls''.countP (fun L'' => decide (u ∈ evenSupport B'' L'')) ≤ Ls''.length := by
    intro u hua' hu_ev
    rw [List.length_map, List.countP_map]
    let u₁ : {z : S // z ≠ a'} := ⟨u, hua'⟩
    have hu₁_ev : Even (B₁.degree u₁) := by
      rw [C5CleanPair.degree_contractDeg2 ha'x₁' ha'x₂' hnx₁'x₂' hNa' u₁]
      exact hu_ev
    have hcongr : Ls₁.countP ((fun L'' => decide (u ∈ evenSupport B'' L'')) ∘ toB'') =
        Ls₁.countP (fun L₁ => decide (u₁ ∈ evenSupport B₁ L₁)) := by
      refine List.countP_congr (fun L₁ hL₁ => ?_)
      simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]
      rw [(hLs''_spec L₁ hL₁).2.2 u₁, C5CleanPair.degree_contractDeg2 ha'x₁' ha'x₂' hnx₁'x₂' hNa' u₁]
    rw [hcongr]
    exact hLs₁_bd u₁ hu₁_ev
  -- Embedding `f : B'' →g B`
  let f : B'' →g B := ⟨Subtype.val, fun h => h.1⟩
  have hf : Function.Injective f := Subtype.val_injective
  have hmap_B'' : ∀ L'' : List (PathPiece B''), IsPathListDecomp B'' L'' →
      let M : List (PathPiece B) := L''.map (PathPiece.map f hf)
      PairwiseEdgeDisj M ∧
      (∀ P ∈ M, w ∉ P.walk.support) ∧
      edgeUnion M = B.edgeSet \ {s(a, b), s(a, w), s(b, w)} ∧
      endCount M w = 0 ∧
      (∀ u : S, endCount M u.val = endCount L'' u) := by
    intro L'' hD M
    have hnotw : ∀ P ∈ M, w ∉ P.walk.support := by
      intro P hP hwm
      rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
      rw [PathPiece.map_support, List.mem_map] at hwm
      rcases hwm with ⟨u, _, huw⟩; exact u.property huw
    have hunion : edgeUnion M = B.edgeSet \ {s(a, b), s(a, w), s(b, w)} := by
      rw [edgeUnion_map, hD.2]
      ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_image, Set.mem_sdiff, SimpleGraph.mem_edgeSet, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨e0, he0, heq⟩
        induction e0 using Sym2.ind with | _ r s =>
        rcases he0 with ⟨he0, hne_ab⟩
        simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        have hpq : B.Adj p q := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he0; exact he0.symm
        have hpw : p ≠ w := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact r.property; exact s.property
        have hqw : q ≠ w := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact s.property; exact r.property
        refine ⟨hpq, ?_, ?_, ?_⟩
        · intro h; apply hne_ab
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h2, Subtype.ext h1⟩)
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h2, Subtype.ext h1⟩)
        · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hqw h2; exact hpw h1
        · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hqw h2; exact hpw h1
      · rintro ⟨hpq, hne1, hne2, hne3⟩
        have hpw : p ≠ w := fun h => by
          subst h; rcases hNw q hpq with rfl | rfl
          · exact hne2 Sym2.eq_swap
          · exact hne3 Sym2.eq_swap
        have hqw : q ≠ w := fun h => by
          subst h; rcases hNw p hpq.symm with rfl | rfl
          · exact hne2 rfl
          · exact hne3 rfl
        refine ⟨s(⟨p, hpw⟩, ⟨q, hqw⟩), ⟨hpq, ?_⟩, rfl⟩
        intro heq; apply hne1
        simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
    exact ⟨hD.1.map f hf, hnotw, hunion,
      endCount_map_of_notMem_range f hf L'' (by rintro ⟨u, hu⟩; exact u.property hu),
      fun u => endCount_map_apply f hf L'' u⟩
  -- Step 2: Build the TWO lifts `liftS1` (for `b' = 0`: `w=2, a=0, b=0`) and `liftS2` (for ANY `b' ∈ {0, 2}`: `w=0, a=2, b=2`)!
  have hex_S1 : ∀ L'' : List (PathPiece B''), IsCleanDecomp B'' L'' → endCount L'' a' = 0 → endCount L'' b' = 0 →
      ∃ L : List (PathPiece B),
        IsCleanDecomp B L ∧
        endCount L w = 2 ∧ endCount L a = 0 ∧ endCount L b = 0 ∧
        ∀ u : S, u ≠ a' → u ≠ b' → endCount L u.val = endCount L'' u := by
    intro L'' hc'' ha0 hb0
    let M₁ := L''.map (PathPiece.map f hf)
    obtain ⟨hM₁_pd, hM₁_notw, hM₁_u, hM₁_w, hM₁_end⟩ := hmap_B'' L'' hc''.1
    have hax₁_in_M₁ : s(a, x₁) ∈ edgeUnion M₁ := by
      rw [hM₁_u]; refine ⟨hax₁, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hx₁b h2; exact hab.ne h1
      · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hx₁w h2; exact hwa.ne.symm h1
      · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hwa.ne.symm h1
    have hpos_Q : 0 < M₁.countP (fun P => decide (a ∈ P.walk.support)) := by
      rcases Set.mem_iUnion₂.mp hax₁_in_M₁ with ⟨Q, hQ, heQ⟩
      rw [List.countP_pos_iff]
      exact ⟨Q, hQ, decide_eq_true (Walk.fst_mem_support_of_mem_edges Q.walk ((Walk.mem_edges_toSubgraph Q.walk).mp heQ))⟩
    obtain ⟨Q, M₁_rest, hQa_d, _, hQ_M₁, hpd₁_fn, hu₁, _, hend₁⟩ := extract_piece M₁ _ hpos_Q
    obtain ⟨hpd_M₁r, hdisj_Q⟩ := hpd₁_fn hM₁_pd
    have hQa : a ∈ Q.walk.support := of_decide_eq_true hQa_d
    have hQw : w ∉ Q.walk.support := hM₁_notw Q hQ_M₁
    let T_cyc : B.Walk a a := Walk.cons hab (Walk.cons hwb.symm (Walk.cons hwa Walk.nil))
    have hT_cyc : T_cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨by rw [Walk.isPath_def]; simp [hwb.ne.symm, hwa.ne, hab.ne.symm], ?_⟩
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hwa.ne.symm h1
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hwa.ne.symm h1; exact hwb.ne.symm h2
    have hT_e : T_cyc.toSubgraph.edgeSet = {s(a, b), s(a, w), s(b, w)} := by
      ext e; simp only [T_cyc, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := w) (b := a)]
      constructor
      · rintro (rfl | rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)
    have hT_supp : ∀ u, u ∈ T_cyc.support ↔ u = a ∨ u = b ∨ u = w := fun u => by
      simp [T_cyc, or_comm, or_left_comm]
    have hQ_disj_T : Disjoint Q.walk.toSubgraph.edgeSet T_cyc.toSubgraph.edgeSet := by
      have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion M₁ := by rw [hu₁]; exact Set.subset_union_left
      refine Disjoint.mono_left hQsub ?_
      rw [hM₁_u, hT_e]; exact disjoint_sdiff_self_left
    obtain ⟨x, hx, hxT, hfirst⟩ := exists_first_hit Q.walk {u | u ∈ T_cyc.support} ⟨a, hQa, by simp [T_cyc]⟩
    have hxw_e : s(x, w) ∈ T_cyc.edges := by
      rcases (hT_supp x).mp hxT with hxa | hxb | hxw
      · rw [hxa]; simp [T_cyc, Sym2.eq_swap (a := w) (b := a)]
      · rw [hxb]; simp [T_cyc]
      · exact absurd (hxw ▸ hx) hQw
    have hw_not_drop : w ∉ (Q.walk.dropUntil x hx).support := fun hm =>
      hQw (Walk.support_dropUntil_subset_support Q.walk hx hm)
    obtain ⟨Q₁, Q₂, hQ₁₂_disj, hQ₁₂_u, hQ₁₂_end⟩ :=
      cycle_path_first_hit_split Q T_cyc hT_cyc hQ_disj_T hx hfirst hxw_e hw_not_drop
    let L₁ : List (PathPiece B) := Q₁ :: Q₂ :: M₁_rest
    have hL₁_pd : PairwiseEdgeDisj L₁ := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, hpd_M₁r⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hPm
        · exact hQ₁₂_disj
        · have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₁_rest :=
            fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
          have hQ₁sub : Q₁.walk.toSubgraph.edgeSet ⊆ Q.walk.toSubgraph.edgeSet ∪ T_cyc.toSubgraph.edgeSet := by
            rw [← hQ₁₂_u]; exact Set.subset_union_left
          refine Disjoint.mono hQ₁sub hPsub ?_
          rw [Set.disjoint_union_left]
          refine ⟨hdisj_Q, ?_⟩
          have hMr_sub : edgeUnion M₁_rest ⊆ edgeUnion M₁ := by rw [hu₁]; exact Set.subset_union_right
          exact Disjoint.mono_right hMr_sub (by rw [hM₁_u, hT_e]; exact disjoint_sdiff_self_right)
      · intro P hPm
        have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₁_rest :=
          fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
        have hQ₂sub : Q₂.walk.toSubgraph.edgeSet ⊆ Q.walk.toSubgraph.edgeSet ∪ T_cyc.toSubgraph.edgeSet := by
          rw [← hQ₁₂_u]; exact Set.subset_union_right
        refine Disjoint.mono hQ₂sub hPsub ?_
        rw [Set.disjoint_union_left]
        refine ⟨hdisj_Q, ?_⟩
        have hMr_sub : edgeUnion M₁_rest ⊆ edgeUnion M₁ := by rw [hu₁]; exact Set.subset_union_right
        exact Disjoint.mono_right hMr_sub (by rw [hM₁_u, hT_e]; exact disjoint_sdiff_self_right)
    have hL₁_u : edgeUnion L₁ = B.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hQ₁₂_u]
      have hre : Q.walk.toSubgraph.edgeSet ∪ T_cyc.toSubgraph.edgeSet ∪ edgeUnion M₁_rest =
          T_cyc.toSubgraph.edgeSet ∪ (Q.walk.toSubgraph.edgeSet ∪ edgeUnion M₁_rest) := by
        ext e; simp only [Set.mem_union]; tauto
      rw [hre, ← hu₁, hM₁_u, hT_e, Set.union_sdiff_cancel]
      intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl; exact hab; exact hwa.symm; exact hwb.symm
    have hL₁_end : ∀ v : V, endCount L₁ v = endCount M₁ v + (if v = w then 2 else 0) := by
      intro v
      have h1 := hend₁ v
      have h2 := hQ₁₂_end v
      simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq] at h2
      simp only [L₁, endCount_cons]
      omega
    have hc₁ : IsCleanDecomp B L₁ := by
      refine ⟨⟨hL₁_pd, hL₁_u⟩, ?_, ?_⟩
      · intro v hodd
        have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
        have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hodd; exact absurd hodd (by decide)
        have hvb : v ≠ b := fun h => by rw [h, hb_deg4] at hodd; exact absurd hodd (by decide)
        rw [hL₁_end v, if_neg hvw, add_zero, hM₁_end ⟨v, hvw⟩]
        have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
          have h := hdeg_B'' ⟨v, hvw⟩
          rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
          exact h
        exact hc''.2.1 ⟨v, hvw⟩ (by rw [hd]; exact hodd)
      · intro v hev
        by_cases hvw : v = w
        · right; rw [hL₁_end v, hvw, hM₁_w, if_pos rfl]
        · rw [hL₁_end v, if_neg hvw, add_zero, hM₁_end ⟨v, hvw⟩]
          have hd : Even (B''.degree ⟨v, hvw⟩) := by
            have h := hdeg_B'' ⟨v, hvw⟩
            dsimp only at h
            rcases hev with ⟨m, hm⟩
            split_ifs at h
            · exact ⟨m - 1, by omega⟩
            · exact ⟨m, by omega⟩
          exact hc''.2.2 ⟨v, hvw⟩ hd
    refine ⟨L₁, hc₁, ?_, ?_, ?_, ?_⟩
    · rw [hL₁_end w, hM₁_w, if_pos rfl]
    · rw [hL₁_end a, if_neg hwa.ne.symm, add_zero, hM₁_end a', ha0]
    · rw [hL₁_end b, if_neg hwb.ne.symm, add_zero, hM₁_end b', hb0]
    · intro u _ _
      rw [hL₁_end u.val, if_neg u.property, add_zero, hM₁_end u]
  have hex_S2 : ∀ L'' : List (PathPiece B''), IsCleanDecomp B'' L'' → endCount L'' a' = 0 →
      ∃ L : List (PathPiece B),
        IsCleanDecomp B L ∧
        endCount L w = 0 ∧ endCount L a = 2 ∧ endCount L b = 2 ∧
        ∀ u : S, u ≠ a' → u ≠ b' → endCount L u.val = endCount L'' u := by
    intro L'' hc'' ha0
    let M₂ := L''.map (PathPiece.map f hf)
    obtain ⟨hM₂_pd, hM₂_notw, hM₂_u, hM₂_w, hM₂_end⟩ := hmap_B'' L'' hc''.1
    rcases hc''.2.2 b' hb'_ev with hb0 | hb2
    · -- Subcase A (`e''(b') = 0`): add `[a — b]` and `[a — w — b]`!
      let Qab : PathPiece B := ⟨a, b, Walk.cons hab Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), hab.ne⟩
      let Qawb : PathPiece B := ⟨a, b, Walk.cons hwa.symm (Walk.cons hwb Walk.nil),
        by rw [Walk.isPath_def]; simp [hwa.ne.symm, hab.ne, hwb.ne], hab.ne⟩
      have hQab_e : Qab.walk.toSubgraph.edgeSet = {s(a, b)} := by ext e; simp [Qab]
      have hQawb_e : Qawb.walk.toSubgraph.edgeSet = {s(a, w), s(b, w)} := by
        ext e; simp only [Qawb, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_swap (a := w) (b := b)]
      have hne_ab_aw : s(a, b) ≠ s(a, w) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hwb.ne.symm h2; exact hwa.ne.symm h1
      have hne_ab_bw : s(a, b) ≠ s(b, w) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hwa.ne.symm h1
      have hpd : PairwiseEdgeDisj (Qab :: Qawb :: M₂) := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hM₂_pd⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPm
          · rw [hQab_e, hQawb_e, Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hne_ab_aw, hne_ab_bw⟩
          · have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₂ :=
              fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
            refine Disjoint.mono_right hPsub ?_
            rw [hQab_e, hM₂_u, Set.disjoint_singleton_left]; simp
        · intro P hPm
          have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₂ :=
            fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
          refine Disjoint.mono_right hPsub ?_
          rw [hQawb_e, hM₂_u, Set.disjoint_insert_left, Set.disjoint_singleton_left]; simp
      have hu : edgeUnion (Qab :: Qawb :: M₂) = B.edgeSet := by
        rw [edgeUnion_cons, edgeUnion_cons, hQab_e, hQawb_e, hM₂_u]
        have hre : ({s(a, b)} : Set (Sym2 V)) ∪ ({s(a, w), s(b, w)} ∪ (B.edgeSet \ {s(a, b), s(a, w), s(b, w)})) =
            {s(a, b), s(a, w), s(b, w)} ∪ (B.edgeSet \ {s(a, b), s(a, w), s(b, w)}) := by
          ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | (rfl | rfl) | h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inr h
          · rintro ((rfl | rfl | rfl) | h)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr rfl))
            · exact Or.inr (Or.inr h)
        rw [hre, Set.union_sdiff_cancel]
        intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl; exact hab; exact hwa.symm; exact hwb.symm
      have hend : ∀ v : V, endCount (Qab :: Qawb :: M₂) v =
          endCount M₂ v + (if v = a ∨ v = b then 2 else 0) := by
        intro v; rw [endCount_cons, endCount_cons]; simp [Qab, Qawb]; split_ifs <;> omega
      refine ⟨Qab :: Qawb :: M₂, ⟨⟨hpd, hu⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro v hodd
        have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
        have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hodd; exact absurd hodd (by decide)
        have hvb : v ≠ b := fun h => by rw [h, hb_deg4] at hodd; exact absurd hodd (by decide)
        rw [hend v, if_neg (by tauto), add_zero, hM₂_end ⟨v, hvw⟩]
        have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
          have h := hdeg_B'' ⟨v, hvw⟩
          rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
          exact h
        exact hc''.2.1 ⟨v, hvw⟩ (by rw [hd]; exact hodd)
      · intro v hev
        by_cases hvw : v = w
        · left; rw [hend v, hvw, hM₂_w, if_neg (by simp [hwa.ne, hwb.ne])]
        · by_cases hva : v = a
          · right; rw [hend v, hva, hM₂_end a', ha0, if_pos (Or.inl rfl)]
          · by_cases hvb : v = b
            · right; rw [hend v, hvb, hM₂_end b', hb0, if_pos (Or.inr rfl)]
            · rw [hend v, if_neg (by tauto), add_zero, hM₂_end ⟨v, hvw⟩]
              have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
                have h := hdeg_B'' ⟨v, hvw⟩
                rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
                exact h
              exact hc''.2.2 ⟨v, hvw⟩ (by rw [hd]; exact hev)
      · rw [hend w, hM₂_w, if_neg (by simp [hwa.ne, hwb.ne])]
      · rw [hend a, hM₂_end a', ha0, if_pos (Or.inl rfl)]
      · rw [hend b, hM₂_end b', hb0, if_pos (Or.inr rfl)]
      · intro u hua hub
        have hua' : u.val ≠ a := fun h => hua (Subtype.ext h)
        have hub' : u.val ≠ b := fun h => hub (Subtype.ext h)
        rw [hend u.val, hM₂_end u, if_neg (by tauto), add_zero]
    · -- Subcase B (`e''(b') = 2`): extend piece `R` avoiding `a` by `b — w — a`, plus `[a — b]`!
      obtain ⟨R₁'', R₂'', hR₁_L, hR₂_L, hR₁₂_ne, hR₁_b, hR₂_b⟩ :=
        exists_two_pieces_ending_at' hc''.1.1 hb2
      have hex_good : ∃ R'' ∈ L'', (b' = R''.fst ∨ b' = R''.snd) ∧ a' ∉ R''.walk.support := by
        by_cases ha1 : a' ∉ R₁''.walk.support
        · exact ⟨R₁'', hR₁_L, hR₁_b, ha1⟩
        · push Not at ha1
          exact ⟨R₂'', hR₂_L, hR₂_b,
            at_most_one_piece_contains_deg2' hc''.1.1 hdeg_a'' ha0 hR₁_L hR₂_L hR₁₂_ne ha1⟩
      obtain ⟨R'', hR''_L, hR''_b, hR''_nota⟩ := hex_good
      have hpos_R : 0 < M₂.countP (fun P => decide ((b = P.fst ∨ b = P.snd) ∧ a ∉ P.walk.support)) := by
        rw [List.countP_pos_iff]
        refine ⟨PathPiece.map f hf R'', List.mem_map_of_mem hR''_L, decide_eq_true ⟨?_, ?_⟩⟩
        · rcases hR''_b with h | h
          · left; exact congrArg Subtype.val h
          · right; exact congrArg Subtype.val h
        · rw [PathPiece.map_support, List.mem_map]; rintro ⟨u, hu, hua⟩
          exact hR''_nota ((Subtype.ext hua : u = a') ▸ hu)
      obtain ⟨R, M₂_rest, hR_pred, _, hR_M₂, hpd₂_fn, hu₂, _, hend₂⟩ := extract_piece M₂ _ hpos_R
      obtain ⟨hpd_M₂r, hdisj_R⟩ := hpd₂_fn hM₂_pd
      have hR_b : b = R.fst ∨ b = R.snd := (of_decide_eq_true hR_pred).1
      have hR_nota : a ∉ R.walk.support := (of_decide_eq_true hR_pred).2
      have hR_notw : w ∉ R.walk.support := hM₂_notw R hR_M₂
      obtain ⟨R', hR'_e, hR'_end⟩ :=
        extend_piece_two_edges' R hR_b hwb.symm hwa hab.ne hR_notw hR_nota
      let Qab : PathPiece B := ⟨a, b, Walk.cons hab Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), hab.ne⟩
      have hQab_e : Qab.walk.toSubgraph.edgeSet = {s(a, b)} := by ext e; simp [Qab]
      have hne_ab_bw : s(a, b) ≠ s(b, w) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hwa.ne.symm h1
      have hne_ab_wa : s(a, b) ≠ s(w, a) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hwa.ne.symm h1; exact hwb.ne.symm h2
      have hpd : PairwiseEdgeDisj (Qab :: R' :: M₂_rest) := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hpd_M₂r⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPm
          · rw [hQab_e, hR'_e, Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_insert_iff,
              not_or, not_or]
            refine ⟨hne_ab_bw, hne_ab_wa, fun hm => ?_⟩
            have : s(a, b) ∈ edgeUnion M₂ := by rw [hu₂]; exact Or.inl hm
            rw [hM₂_u] at this; simp at this
          · have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₂_rest :=
              fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
            have hMr : edgeUnion M₂_rest ⊆ edgeUnion M₂ := by rw [hu₂]; exact Set.subset_union_right
            refine Disjoint.mono_right (hPsub.trans hMr) ?_
            rw [hQab_e, hM₂_u, Set.disjoint_singleton_left]; simp
        · intro P hPm
          have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₂_rest :=
            fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
          have hMr : edgeUnion M₂_rest ⊆ edgeUnion M₂ := by rw [hu₂]; exact Set.subset_union_right
          refine Disjoint.mono_right hPsub ?_
          rw [hR'_e, Set.disjoint_insert_left, Set.disjoint_insert_left]
          refine ⟨fun hm => ?_, fun hm => ?_, hdisj_R⟩
          · have := hMr hm; rw [hM₂_u] at this; simp at this
          · have := hMr hm; rw [hM₂_u] at this; simp [Sym2.eq_swap (a := w) (b := a)] at this
      have hu : edgeUnion (Qab :: R' :: M₂_rest) = B.edgeSet := by
        rw [edgeUnion_cons, edgeUnion_cons, hQab_e, hR'_e]
        ext e
        have h1 : edgeUnion M₂ = B.edgeSet \ {s(a, b), s(a, w), s(b, w)} := hM₂_u
        rw [hu₂] at h1
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_swap (a := w) (b := a)]
        constructor
        · rintro (rfl | (rfl | rfl | hR) | hMr)
          · exact hab
          · exact hwb.symm
          · exact hwa.symm
          · exact (h1.subset (Or.inl hR)).1
          · exact (h1.subset (Or.inr hMr)).1
        · intro he
          by_cases he1 : e = s(a, b)
          · exact Or.inl he1
          · by_cases he2 : e = s(b, w)
            · exact Or.inr (Or.inl (Or.inl he2))
            · by_cases he3 : e = s(a, w)
              · exact Or.inr (Or.inl (Or.inr (Or.inl he3)))
              · have hm : e ∈ B.edgeSet \ {s(a, b), s(a, w), s(b, w)} := by
                  refine ⟨he, ?_⟩
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  exact ⟨he1, he3, he2⟩
                rw [← h1] at hm
                rcases hm with hR | hMr
                · exact Or.inr (Or.inl (Or.inr (Or.inr hR)))
                · exact Or.inr (Or.inr hMr)
      have hend : ∀ v : V, endCount (Qab :: R' :: M₂_rest) v =
          endCount M₂ v + (if v = a then 2 else 0) := by
        intro v
        rw [endCount_cons, endCount_cons]
        have h1 := hend₂ v
        have h2 := hR'_end v
        have hQab_v : (if v = Qab.fst ∨ v = Qab.snd then (1 : ℕ) else 0) =
            (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
          by_cases hva : v = a
          · subst hva; simp [Qab, hab.ne]
          · by_cases hvb : v = b
            · subst hvb; simp [Qab, hva]
            · simp [Qab, hva, hvb]
        rw [hQab_v]
        by_cases hva : v = a
        · rw [hva] at h1 h2 ⊢; simp only [↓reduceIte, hab.ne] at h1 h2 ⊢; omega
        · by_cases hvb : v = b
          · rw [hvb] at h1 h2 ⊢; simp only [↓reduceIte, hab.ne.symm] at h1 h2 ⊢; omega
          · simp only [hva, hvb, ↓reduceIte] at h1 h2 ⊢; omega
      refine ⟨Qab :: R' :: M₂_rest, ⟨⟨hpd, hu⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro v hodd
        have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
        have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hodd; exact absurd hodd (by decide)
        have hvb : v ≠ b := fun h => by rw [h, hb_deg4] at hodd; exact absurd hodd (by decide)
        rw [hend v, if_neg hva, add_zero, hM₂_end ⟨v, hvw⟩]
        have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
          have h := hdeg_B'' ⟨v, hvw⟩
          rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
          exact h
        exact hc''.2.1 ⟨v, hvw⟩ (by rw [hd]; exact hodd)
      · intro v hev
        by_cases hvw : v = w
        · left; rw [hend v, hvw, hM₂_w, if_neg hwa.ne]
        · by_cases hva : v = a
          · right; rw [hend v, hva, hM₂_end a', ha0, if_pos rfl]
          · by_cases hvb : v = b
            · right; rw [hend v, hvb, hM₂_end b', hb2, if_neg hab.ne.symm, add_zero]
            · rw [hend v, if_neg hva, add_zero, hM₂_end ⟨v, hvw⟩]
              have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
                have h := hdeg_B'' ⟨v, hvw⟩
                rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
                exact h
              exact hc''.2.2 ⟨v, hvw⟩ (by rw [hd]; exact hev)
      · rw [hend w, hM₂_w, if_neg hwa.ne]
      · rw [hend a, hM₂_end a', ha0, if_pos rfl]
      · rw [hend b, hM₂_end b', hb2, if_neg hab.ne.symm, add_zero]
      · intro u hua _
        have hua' : u.val ≠ a := fun h => hua (Subtype.ext h)
        rw [hend u.val, hM₂_end u, if_neg hua', add_zero]
  -- Step 3: Assemble the balanced length-`2m` family `Ls` from `Bs`, `As_head`, `As_tail`!
  let liftS1 : List (PathPiece B'') → List (PathPiece B) := fun L'' =>
    if h : IsCleanDecomp B'' L'' ∧ endCount L'' a' = 0 ∧ endCount L'' b' = 0 then
      Classical.choose (hex_S1 L'' h.1 h.2.1 h.2.2)
    else []
  let liftS2 : List (PathPiece B'') → List (PathPiece B) := fun L'' =>
    if h : IsCleanDecomp B'' L'' ∧ endCount L'' a' = 0 then
      Classical.choose (hex_S2 L'' h.1 h.2)
    else []
  have hS1_spec : ∀ L'' ∈ Ls'', endCount L'' b' = 0 →
      IsCleanDecomp B (liftS1 L'') ∧
      endCount (liftS1 L'') w = 2 ∧ endCount (liftS1 L'') a = 0 ∧ endCount (liftS1 L'') b = 0 ∧
      ∀ u : S, u ≠ a' → u ≠ b' → endCount (liftS1 L'') u.val = endCount L'' u := by
    intro L'' hL'' hb0
    have hcl := hLs''_cl L'' hL''
    simp only [liftS1, dif_pos (And.intro hcl.1 (And.intro hcl.2 hb0))]
    exact Classical.choose_spec (hex_S1 L'' hcl.1 hcl.2 hb0)
  have hS2_spec : ∀ L'' ∈ Ls'',
      IsCleanDecomp B (liftS2 L'') ∧
      endCount (liftS2 L'') w = 0 ∧ endCount (liftS2 L'') a = 2 ∧ endCount (liftS2 L'') b = 2 ∧
      ∀ u : S, u ≠ a' → u ≠ b' → endCount (liftS2 L'') u.val = endCount L'' u := by
    intro L'' hL''
    have hcl := hLs''_cl L'' hL''
    simp only [liftS2, dif_pos hcl]
    exact Classical.choose_spec (hex_S2 L'' hcl.1 hcl.2)
  let pb : List (PathPiece B'') → Bool := fun L'' => decide (b' ∈ evenSupport B'' L'')
  let Bs := Ls''.filter pb
  let As := Ls''.filter (fun L'' => !pb L'')
  let k := Bs.length
  let As_head := As.take k
  let As_tail := As.drop k
  have hk_bound : 2 * k ≤ Ls''.length := by
    have h := hLs''_bd b' hb'_ne_a' hb'_ev
    simpa [k, Bs, pb, ← List.countP_eq_length_filter] using h
  have hBA_len : Bs.length + As.length = Ls''.length := by
    have h := countP_filter_add_not Ls'' pb (fun _ => true)
    simp only [List.countP_true] at h
    exact h
  have hk_le_As : k ≤ As.length := by omega
  have hAs_head_len : As_head.length = k := List.length_take_of_le hk_le_As
  have hAs_tail_len : As_tail.length = As.length - k := List.length_drop
  have hAs_split : As_head ++ As_tail = As := List.take_append_drop k As
  have hAs_mem : ∀ L'' ∈ As, L'' ∈ Ls'' ∧ endCount L'' b' = 0 := by
    intro L'' hL''
    have hmem := (List.mem_filter.mp hL'').1
    have hnp := (List.mem_filter.mp hL'').2
    have hcl := (hLs''_cl L'' hmem).1
    refine ⟨hmem, ?_⟩
    rcases hcl.2.2 b' hb'_ev with h0 | h2
    · exact h0
    · exfalso
      simp only [pb, Bool.not_eq_true', decide_eq_false_iff_not, mem_evenSupport] at hnp
      exact hnp ⟨hb'_ev, h2⟩
  have hAs_head_mem : ∀ L'' ∈ As_head, L'' ∈ Ls'' ∧ endCount L'' b' = 0 := fun L'' h =>
    hAs_mem L'' (List.mem_of_mem_take h)
  have hAs_tail_mem : ∀ L'' ∈ As_tail, L'' ∈ Ls'' ∧ endCount L'' b' = 0 := fun L'' h =>
    hAs_mem L'' (List.mem_of_mem_drop h)
  have hBs_mem : ∀ L'' ∈ Bs, L'' ∈ Ls'' := fun L'' h => (List.mem_filter.mp h).1
  let Ls : List (List (PathPiece B)) :=
    Bs.map liftS2 ++ Bs.map liftS2 ++
    As_head.map liftS1 ++ As_head.map liftS1 ++
    As_tail.map liftS1 ++ As_tail.map liftS2
  have hLs_len : Ls.length = 2 * Ls''.length := by
    simp only [Ls, List.length_append, List.length_map, hAs_head_len, hAs_tail_len]
    omega
  refine ⟨Ls, ?_, ?_, ?_⟩
  · intro hnil
    have h0 : Ls.length = 0 := by rw [hnil]; rfl
    rw [hLs_len] at h0
    have hne : Ls''.length ≠ 0 := by simp [Ls'', hLs₁_ne]
    omega
  · intro L hL
    simp only [Ls, List.mem_append, List.mem_map] at hL
    rcases hL with (((((⟨L'', h, rfl⟩ | ⟨L'', h, rfl⟩) | ⟨L'', h, rfl⟩) | ⟨L'', h, rfl⟩) | ⟨L'', h, rfl⟩) | ⟨L'', h, rfl⟩)
    · exact (hS2_spec L'' (hBs_mem L'' h)).1
    · exact (hS2_spec L'' (hBs_mem L'' h)).1
    · exact (hS1_spec L'' (hAs_head_mem L'' h).1 (hAs_head_mem L'' h).2).1
    · exact (hS1_spec L'' (hAs_head_mem L'' h).1 (hAs_head_mem L'' h).2).1
    · exact (hS1_spec L'' (hAs_tail_mem L'' h).1 (hAs_tail_mem L'' h).2).1
    · exact (hS2_spec L'' (hAs_tail_mem L'' h).1).1
  · intro v hv
    rw [hLs_len]
    simp only [Ls, List.countP_append, List.countP_map]
    by_cases hvw : v = w
    · rw [hvw]
      have h0_Bs : Bs.countP ((fun L => decide (w ∈ evenSupport B L)) ∘ liftS2) = 0 := by
        rw [List.countP_eq_zero]; intro L'' hL''
        have hw0 := (hS2_spec L'' (hBs_mem L'' hL'')).2.1
        simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]; omega
      have h0_At2 : As_tail.countP ((fun L => decide (w ∈ evenSupport B L)) ∘ liftS2) = 0 := by
        rw [List.countP_eq_zero]; intro L'' hL''
        have hw0 := (hS2_spec L'' (hAs_tail_mem L'' hL'').1).2.1
        simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]; omega
      have hle_Ah : As_head.countP ((fun L => decide (w ∈ evenSupport B L)) ∘ liftS1) ≤ k := by
        rw [← hAs_head_len]; exact List.countP_le_length
      have hle_At1 : As_tail.countP ((fun L => decide (w ∈ evenSupport B L)) ∘ liftS1) ≤ As.length - k := by
        rw [← hAs_tail_len]; exact List.countP_le_length
      rw [h0_Bs, h0_At2]; omega
    · by_cases hva : v = a
      · rw [hva]
        have h0_Ah : As_head.countP ((fun L => decide (a ∈ evenSupport B L)) ∘ liftS1) = 0 := by
          rw [List.countP_eq_zero]; intro L'' hL''
          have ha0 := (hS1_spec L'' (hAs_head_mem L'' hL'').1 (hAs_head_mem L'' hL'').2).2.2.1
          simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]; omega
        have h0_At1 : As_tail.countP ((fun L => decide (a ∈ evenSupport B L)) ∘ liftS1) = 0 := by
          rw [List.countP_eq_zero]; intro L'' hL''
          have ha0 := (hS1_spec L'' (hAs_tail_mem L'' hL'').1 (hAs_tail_mem L'' hL'').2).2.2.1
          simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]; omega
        have hle_Bs : Bs.countP ((fun L => decide (a ∈ evenSupport B L)) ∘ liftS2) ≤ k :=
          List.countP_le_length
        have hle_At2 : As_tail.countP ((fun L => decide (a ∈ evenSupport B L)) ∘ liftS2) ≤ As.length - k := by
          rw [← hAs_tail_len]; exact List.countP_le_length
        rw [h0_Ah, h0_At1]; omega
      · by_cases hvb : v = b
        · rw [hvb]
          have h0_Ah : As_head.countP ((fun L => decide (b ∈ evenSupport B L)) ∘ liftS1) = 0 := by
            rw [List.countP_eq_zero]; intro L'' hL''
            have hb0 := (hS1_spec L'' (hAs_head_mem L'' hL'').1 (hAs_head_mem L'' hL'').2).2.2.2.1
            simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]; omega
          have h0_At1 : As_tail.countP ((fun L => decide (b ∈ evenSupport B L)) ∘ liftS1) = 0 := by
            rw [List.countP_eq_zero]; intro L'' hL''
            have hb0 := (hS1_spec L'' (hAs_tail_mem L'' hL'').1 (hAs_tail_mem L'' hL'').2).2.2.2.1
            simp only [Function.comp_apply, decide_eq_true_eq, mem_evenSupport]; omega
          have hle_Bs : Bs.countP ((fun L => decide (b ∈ evenSupport B L)) ∘ liftS2) ≤ k :=
            List.countP_le_length
          have hle_At2 : As_tail.countP ((fun L => decide (b ∈ evenSupport B L)) ∘ liftS2) ≤ As.length - k := by
            rw [← hAs_tail_len]; exact List.countP_le_length
          rw [h0_Ah, h0_At1]; omega
        · -- `v ∉ {w, a, b}`: every `L'' ∈ Ls''` appears TWICE with exact same `endCount` at `v`!
          let u : S := ⟨v, hvw⟩
          have hua' : u ≠ a' := fun h => hva (congrArg Subtype.val h)
          have hub' : u ≠ b' := fun h => hvb (congrArg Subtype.val h)
          have hdeg_u : B''.degree u = B.degree v := by
            have h := hdeg_B'' u
            rw [if_neg (by tauto), add_zero] at h
            exact h
          have hu_ev : Even (B''.degree u) := by
            rw [hdeg_u]; exact hv
          let qu : List (PathPiece B'') → Bool := fun L'' => decide (u ∈ evenSupport B'' L'')
          have hEq_Bs : Bs.countP ((fun L => decide (v ∈ evenSupport B L)) ∘ liftS2) = Bs.countP qu := by
            refine List.countP_congr (fun L'' hL'' => ?_)
            simp only [Function.comp_apply, qu, decide_eq_true_eq, mem_evenSupport]
            rw [(hS2_spec L'' (hBs_mem L'' hL'')).2.2.2.2 u hua' hub', hdeg_u]
          have hEq_Ah : As_head.countP ((fun L => decide (v ∈ evenSupport B L)) ∘ liftS1) = As_head.countP qu := by
            refine List.countP_congr (fun L'' hL'' => ?_)
            simp only [Function.comp_apply, qu, decide_eq_true_eq, mem_evenSupport]
            rw [(hS1_spec L'' (hAs_head_mem L'' hL'').1 (hAs_head_mem L'' hL'').2).2.2.2.2 u hua' hub', hdeg_u]
          have hEq_At1 : As_tail.countP ((fun L => decide (v ∈ evenSupport B L)) ∘ liftS1) = As_tail.countP qu := by
            refine List.countP_congr (fun L'' hL'' => ?_)
            simp only [Function.comp_apply, qu, decide_eq_true_eq, mem_evenSupport]
            rw [(hS1_spec L'' (hAs_tail_mem L'' hL'').1 (hAs_tail_mem L'' hL'').2).2.2.2.2 u hua' hub', hdeg_u]
          have hEq_At2 : As_tail.countP ((fun L => decide (v ∈ evenSupport B L)) ∘ liftS2) = As_tail.countP qu := by
            refine List.countP_congr (fun L'' hL'' => ?_)
            simp only [Function.comp_apply, qu, decide_eq_true_eq, mem_evenSupport]
            rw [(hS2_spec L'' (hAs_tail_mem L'' hL'').1).2.2.2.2 u hua' hub', hdeg_u]
          rw [hEq_Bs, hEq_Ah, hEq_At1, hEq_At2]
          have hAs_cnt : As_head.countP qu + As_tail.countP qu = As.countP qu := by
            rw [← List.countP_append, hAs_split]
          have hTot_cnt : Bs.countP qu + As.countP qu = Ls''.countP qu :=
            countP_filter_add_not Ls'' pb qu
          have hb_u : 2 * Ls''.countP qu ≤ Ls''.length := hLs''_bd u hua' hu_ev
          omega

end Erdos583.C1FractionalToolkit
