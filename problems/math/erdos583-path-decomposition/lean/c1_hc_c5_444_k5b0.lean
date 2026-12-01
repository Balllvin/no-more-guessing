import C1HCC5444K5a

/-!
# HalfClean `C5_444` Part 2B: `K₅` 2-out Del + Master `halfClean_C5_444_lift`

Exports in `Erdos583.C1HCC5`:
1. `exc_deg_le3_two_end_decomp`: unified 2-ending decomp of `K₃` or `K₅ - e` at any vertex of degree `≤ 3`.
2. `halfClean_C5_444_K5_2out_del`: `G.Adj x y`, `d(x) = d(y) = 5`, `x' ≠ y' ∧ G.Adj x' y'`.
3. `halfClean_C5_444_lift`: master `C5_444` lift theorem under `NoRule2`, `¬HasC3`, `¬HasC4`, `Δ ≤ 5`, `|V| ≥ 6`.
-/

open SimpleGraph Finset
open Erdos583.C5BlockReduction Erdos583.C5CleanPair
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C1HCBase
open Erdos583.C1HCC3

namespace Erdos583.C1HCC5

lemma union_rearr_4p {α : Type*} (A B T1 T2' E T3 R : Set α) :
    (A ∪ T1) ∪ ((B ∪ T2') ∪ (E ∪ (T3 ∪ R))) =
      (((A ∪ B) ∪ R) ∪ ((T1 ∪ (E ∪ T2')) ∪ T3)) := by
  ext e; simp only [Set.mem_union]; tauto

lemma union_rearr_2comp {α : Type*} (A B T1 T2 T3 R1 R2 : Set α) :
    (A ∪ T1) ∪ ((B ∪ T2) ∪ (T3 ∪ (R1 ∪ R2))) =
      (((A ∪ (B ∪ R1)) ∪ R2) ∪ ((T1 ∪ T2) ∪ T3)) := by
  ext e; simp only [Set.mem_union]; tauto

lemma union_rearr_3t {α : Type*} (A B T1 T2 T3 R : Set α) :
    (A ∪ T1) ∪ ((B ∪ T2) ∪ (T3 ∪ R)) = ((A ∪ B ∪ R) ∪ ((T1 ∪ T2) ∪ T3)) := by
  ext e; simp only [Set.mem_union]; tauto

lemma union_rearr_2p {α : Type*} (A B T1 T2 T3 R : Set α) :
    (A ∪ T1) ∪ ((B ∪ T2) ∪ (T3 ∪ R)) = ((A ∪ (B ∪ R)) ∪ ((T1 ∪ T2) ∪ T3)) := by
  ext e; simp only [Set.mem_union]; tauto

private lemma sym2_ne' {α : Type*} {a b c d : α} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    s(a, b) ≠ s(c, d) := fun h => by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1.elim (fun h => h rfl) (fun h => h rfl)
  · exact h2.elim (fun h => h rfl) (fun h => h rfl)

/-- **Unified `K₃` / `K₅ - e` 2-Ending Decomposition at Any Vertex of Degree `≤ 3`:**
Used to resolve Gap #2 (`Cx ≠ Cy` and both components `exc_full`) in `halfClean_C5_444_K5_2out_del`! -/
lemma exc_deg_le3_two_end_decomp {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hexc : IsExcGraph H) (x0 : W) (hdx0 : H.degree x0 ≤ 3) :
    ∃ (P1 P2 : PathPiece H) (R : List (PathPiece H)) (s0 : W),
      IsPathListDecomp H (P1 :: P2 :: R) ∧
      P1.snd = x0 ∧ P2.snd = x0 ∧
      (∀ z : W, z ≠ x0 → Odd (H.degree z) → endCount (P1 :: P2 :: R) z = 1) ∧
      (∀ z : W, z ≠ x0 → Even (H.degree z) →
        (endCount (P1 :: P2 :: R) z = 0 ∨ endCount (P1 :: P2 :: R) z = 2) ∧
        (0 < endCount (P1 :: P2 :: R) z → z = s0)) ∧
      endCount R x0 = (if Even (H.degree x0) then 0 else 1) ∧
      (Finset.univ.filter (fun z : W => Even (H.degree z))).card = 3 := by
  rcases hexc with hK3 | hK5 | hK5me
  · -- `H = K₃`: extract `a₁, a₂` (`W = {x0, a₁, a₂}`) and apply `K3_ec2_decomp`!
    have hcard3 : Fintype.card W = 3 := hK3.1
    have hrem : (Finset.univ.erase x0).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, hcard3]
    obtain ⟨a₁, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase x0).card)
    have hx1 : x0 ≠ a₁ := (Finset.mem_erase.mp ha1).1.symm
    have hrem2 : ((Finset.univ.erase x0).erase a₁).card = 1 := by
      rw [Finset.card_erase_of_mem ha1, hrem]
    obtain ⟨a₂, ha2⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase x0).erase a₁).card)
    have h12 : a₁ ≠ a₂ := (Finset.mem_erase.mp ha2).1.symm
    have hx2 : x0 ≠ a₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha2)).1.symm
    have hK := K3_ec2_decomp hK3 hx1 hx2 h12
    set P1 := mkP1 (hK3.2 a₁ x0 hx1.symm)
    set P2 := mkP2 (hK3.2 a₁ a₂ h12) (hK3.2 a₂ x0 hx2.symm) hx1.symm
    refine ⟨P1, P2, [], a₁, hK.1.1, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro z _ hodd; rw [isK3_degree hK3 z] at hodd; exact absurd hodd (by decide)
    · intro z hzx hev
      refine ⟨hK.1.2.2 z hev, fun hpos => ?_⟩
      have hz_sup : z ∈ evenSupport H [P1, P2] := by
        simp only [evenSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hev, (hK.1.2.2 z hev).resolve_left (by omega)⟩
      rw [hK.2] at hz_sup; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_sup
      exact hz_sup.resolve_right hzx
    · rw [isK3_degree hK3 x0, if_pos (by decide)]; rfl
    · have hall : Finset.univ.filter (fun z : W => Even (H.degree z)) = Finset.univ := by
        ext z; simp [isK3_degree hK3 z]
      rw [hall, Finset.card_univ, hcard3]
  · -- `H = K₅`: impossible since `H.degree x0 = 4 > 3`!
    have := isK5_degree hK5 x0; omega
  · -- `H = K₅ - e`: `x0 ∈ {o₁, o₂}` (degree 3); WLOG `o₁ = x0`, apply `K5MinusE_ec3_decomp`!
    obtain ⟨hc5, u₁, u₂, hu12, hnu, hfull_u⟩ := hK5me
    have hx_o : x0 = u₁ ∨ x0 = u₂ := by
      have hdx := isK5MinusE_degree hc5 hu12 hnu hfull_u x0
      by_contra h; push Not at h
      rw [if_neg (fun h' => h'.elim h.1 h.2)] at hdx; omega
    have hswap : ∃ o₂ : W, x0 ≠ o₂ ∧ ¬H.Adj x0 o₂ ∧ ∀ a b : W, a ≠ b → s(a, b) ≠ s(x0, o₂) → H.Adj a b := by
      rcases hx_o with rfl | rfl
      · exact ⟨u₂, hu12, hnu, hfull_u⟩
      · exact ⟨u₁, hu12.symm, fun h => hnu h.symm, fun a b hab hne =>
          hfull_u a b hab (fun h => hne (h.trans Sym2.eq_swap))⟩
    obtain ⟨o₂, ho12, hno, hfull⟩ := hswap
    have ho2_in : o₂ ∈ Finset.univ.erase x0 := Finset.mem_erase.mpr ⟨ho12.symm, Finset.mem_univ _⟩
    have hc3 : ((Finset.univ.erase x0).erase o₂).card = 3 := by
      rw [Finset.card_erase_of_mem ho2_in, Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, hc5]
    obtain ⟨e₁, he1⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase x0).erase o₂).card)
    have ho2e1 : o₂ ≠ e₁ := (Finset.mem_erase.mp he1).1.symm
    have ho1e1 : x0 ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he1)).1.symm
    have hc2 : (((Finset.univ.erase x0).erase o₂).erase e₁).card = 2 := by
      rw [Finset.card_erase_of_mem he1, hc3]
    obtain ⟨e₂, he2⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase x0).erase o₂).erase e₁).card)
    have he12 : e₁ ≠ e₂ := (Finset.mem_erase.mp he2).1.symm
    have ho2e2 : o₂ ≠ e₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he2)).1.symm
    have ho1e2 : x0 ≠ e₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he2))).1.symm
    have hc1 : ((((Finset.univ.erase x0).erase o₂).erase e₁).erase e₂).card = 1 := by
      rw [Finset.card_erase_of_mem he2, hc2]
    obtain ⟨e₃, he3⟩ := Finset.card_pos.mp (by omega : 0 < ((((Finset.univ.erase x0).erase o₂).erase e₁).erase e₂).card)
    have he23 : e₂ ≠ e₃ := (Finset.mem_erase.mp he3).1.symm
    have he13 : e₁ ≠ e₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he3)).1.symm
    have ho2e3 : o₂ ≠ e₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he3))).1.symm
    have ho1e3 : x0 ≠ e₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he3)))).1.symm
    have hK := K5MinusE_ec3_decomp hc5 ho12 hno hfull ho1e1 ho1e2 ho1e3 ho2e1 ho2e2 ho2e3 he12 he13 he23
    set adj' : ∀ {a b : W}, a ≠ b → s(a, b) ≠ s(x0, o₂) → H.Adj a b := fun h1 h2 => hfull _ _ h1 h2
    set p1 := mkP3 (adj' ho1e1 (sym2_ne' (Or.inr ho2e1.symm) (Or.inl ho12)))
      (adj' he12 (sym2_ne' (Or.inl ho1e1.symm) (Or.inl ho2e1.symm)))
      (adj' ho2e2.symm (sym2_ne' (Or.inl ho1e2.symm) (Or.inl ho2e2.symm))) ho1e2 ho12 ho2e1.symm
    set p2 := mkP3 (adj' ho1e2 (sym2_ne' (Or.inr ho2e2.symm) (Or.inl ho12)))
      (adj' he23 (sym2_ne' (Or.inl ho1e2.symm) (Or.inl ho2e2.symm)))
      (adj' he13.symm (sym2_ne' (Or.inl ho1e3.symm) (Or.inl ho2e3.symm))) ho1e3 ho1e1 he12.symm
    set p3 := mkP3 (adj' ho1e3 (sym2_ne' (Or.inr ho2e3.symm) (Or.inl ho12)))
      (adj' ho2e3.symm (sym2_ne' (Or.inl ho1e3.symm) (Or.inl ho2e3.symm)))
      (adj' ho2e1 (sym2_ne' (Or.inl ho12.symm) (Or.inr ho1e1.symm))) ho12 ho1e1 he13.symm
    let P1 : PathPiece H := ⟨p1.snd, p1.fst, p1.walk.reverse, p1.isPath.reverse, p1.ne_ends.symm⟩
    let P2 : PathPiece H := ⟨p2.snd, p2.fst, p2.walk.reverse, p2.isPath.reverse, p2.ne_ends.symm⟩
    have hP1e : P1.walk.toSubgraph.edgeSet = p1.walk.toSubgraph.edgeSet := by
      ext e; simp only [P1, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
    have hP2e : P2.walk.toSubgraph.edgeSet = p2.walk.toSubgraph.edgeSet := by
      ext e; simp only [P2, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
    have hec_eq : ∀ z : W, endCount [P1, P2, p3] z = endCount [p1, p2, p3] z := fun z => by
      simp only [endCount_cons_eq, endCount_nil, P1, P2]
      have h1 : (if z = p1.snd ∨ z = p1.fst then (1 : ℕ) else 0) = if z = p1.fst ∨ z = p1.snd then 1 else 0 :=
        if_congr or_comm rfl rfl
      have h2 : (if z = p2.snd ∨ z = p2.fst then (1 : ℕ) else 0) = if z = p2.fst ∨ z = p2.snd then 1 else 0 :=
        if_congr or_comm rfl rfl
      rw [h1, h2]
    refine ⟨P1, P2, [p3], e₁, ⟨?_, ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · have hpd := hK.1.1
      simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpd ⊢
      rw [hP1e, hP2e]; exact hpd
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, hP1e, hP2e]
      have hu := hK.1.2
      rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil] at hu; exact hu
    · intro z hzx hodd
      rw [hec_eq z, hK.2.1 z, if_neg hzx]
      have hdz := isK5MinusE_degree hc5 ho12 hno hfull z
      by_cases hzo2 : z = o₂
      · rw [if_pos hzo2]
      · rw [if_neg (fun h => h.elim hzx hzo2)] at hdz; rw [hdz] at hodd; exact absurd hodd (by decide)
    · intro z hzx hev
      rw [hec_eq z, hK.2.1 z, if_neg hzx]
      have hdz := isK5MinusE_degree hc5 ho12 hno hfull z
      have hzo2 : z ≠ o₂ := fun h => by rw [if_pos (Or.inr h)] at hdz; rw [hdz] at hev; exact absurd hev (by decide)
      rw [if_neg hzo2]
      by_cases hze1 : z = e₁
      · rw [if_pos hze1]; exact ⟨Or.inr rfl, fun _ => hze1⟩
      · rw [if_neg hze1]; exact ⟨Or.inl rfl, fun h => by omega⟩
    · have hdx3 : H.degree x0 = 3 := by
        have := isK5MinusE_degree hc5 ho12 hno hfull x0; rw [if_pos (Or.inl rfl)] at this; exact this
      rw [hdx3, if_neg (by decide), endCount_cons_eq, endCount_nil]
      simp [p3, mkP3]
    · have hev_eq : Finset.univ.filter (fun z : W => Even (H.degree z)) = (Finset.univ.erase x0).erase o₂ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have hdz := isK5MinusE_degree hc5 ho12 hno hfull z
        by_cases h1 : z = x0
        · rw [if_pos (Or.inl h1)] at hdz; rw [hdz]; simp [h1]; decide
        · by_cases h2 : z = o₂
          · rw [if_pos (Or.inr h2)] at hdz; rw [hdz]; simp [h2]; decide
          · rw [if_neg (fun h => h.elim h1 h2)] at hdz; rw [hdz]; simp [h1, h2]; decide
      rw [hev_eq, hc3]

set_option maxHeartbeats 1200000 in
/-- **Helper for `C5_444` Case 2B.3 (Case C):**
Given ANY clean decomposition `L'` of `G' = (G - K₅) - s(x'', y'')` satisfying
`2 * |B₀' ∩ S'| ≤ |B₀'| + 1` and `0 < G'.degree x'' ∨ 0 < G'.degree y''`, lifts `L'` to `HalfCleanAt G B₀`! -/
theorem halfClean_C5_444_K5_2out_del_given_L' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    {u v w x y x' y' : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4)
    (hxy_ne : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w)
    (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hwx : G.Adj w x) (hwy : G.Adj w y) (hxy : G.Adj x y)
    (hdx : G.degree x = 5) (hdy : G.degree y = 5)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hx'y' : G.Adj x' y')
    (hx'_out : x' ≠ u ∧ x' ≠ v ∧ x' ≠ w ∧ x' ≠ x ∧ x' ≠ y)
    (hy'_out : y' ≠ u ∧ y' ≠ v ∧ y' ≠ w ∧ y' ≠ x ∧ y' ≠ y)
    (hx'y'_ne : x' ≠ y')
    {p : V → Prop} [DecidablePred p] (hp_def : ∀ t, p t ↔ t ≠ u ∧ t ≠ v ∧ t ≠ w ∧ t ≠ x ∧ t ≠ y)
    {G' : SimpleGraph {t : V // p t}} [DecidableRel G'.Adj]
    (hsubG' : ∀ a b : {t : V // p t}, G'.Adj a b → G.Adj a.1 b.1)
    (hG'_deg : ∀ z : {t : V // p t}, G'.degree z =
      if z.1 = x' ∨ z.1 = y' then G.degree z.1 - 2 else G.degree z.1)
    (hG'_par : ∀ z : {t : V // p t}, Even (G'.degree z) ↔ Even (G.degree z.1))
    {K13 : Set (Sym2 V)}
    (hK13_def : K13 = {s(x', x), s(x, y), s(y, u), s(u, v), s(x', y'), s(y', y), s(y, w),
      s(w, x), s(x, v), s(x, u), s(u, w), s(w, v), s(v, y)})
    (hG_part : (Sym2.map Subtype.val '' G'.edgeSet) ∪ K13 = G.edgeSet)
    (hG'_disj_K13 : Disjoint (Sym2.map Subtype.val '' G'.edgeSet) K13)
    {B₀' : Finset {t : V // p t}} (hB0'_def : ∀ z : {t : V // p t}, z ∈ B₀' ↔ z.1 ∈ B₀)
    (hB0_card : B₀.card = B₀'.card + 3)
    {L' : List (PathPiece G')} (hcl' : IsCleanDecomp G' L')
    (hbd' : 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + 1)
    (hpos : 0 < G'.degree ⟨x', (hp_def x').mpr hx'_out⟩ ∨ 0 < G'.degree ⟨y', (hp_def y').mpr hy'_out⟩) :
    HalfCleanAt G B₀ := by
  have huv_ne : u ≠ v := huv.ne; have hvw_ne : v ≠ w := hvw.ne; have hwu_ne : w ≠ u := hwu.ne
  have hx_nB : x ∉ B₀ := fun h => by have := hB₀ x h; rw [hdx] at this; exact absurd this (by decide)
  have hy_nB : y ∉ B₀ := fun h => by have := hB₀ y h; rw [hdy] at this; exact absurd this (by decide)
  have himg_disj : ∀ S1 S2 : Set (Sym2 {t : V // p t}), Disjoint S1 S2 →
      Disjoint (Sym2.map Subtype.val '' S1) (Sym2.map Subtype.val '' S2) := fun S1 S2 hd =>
    Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hd
  -- Unified finish lemma: adds ONLY `{v}` to `evenSupport`!
  have hfinish : ∀ (L : List (PathPiece G)) (a' : V) (ha' : p a'), IsPathListDecomp G L →
      (∀ t : V, (ht : p t) → t ≠ a' → endCount L t = endCount L' ⟨t, ht⟩) →
      endCount L u = 0 → endCount L v = 2 → endCount L w = 0 →
      endCount L x = 1 → endCount L y = 1 →
      (endCount L a' = endCount L' ⟨a', ha'⟩ ∨ (endCount L a' = 0 ∧ Even (G.degree a'))) →
      HalfCleanAt G B₀ := by
    intro L a' ha' hL hec_out hecu hecv hecw hecx hecy heca'
    refine ⟨L, ⟨hL, fun t hodd => ?_, fun t hev => ?_⟩, ?_⟩
    · by_cases h1 : t = u; · subst t; rw [hdu] at hodd; exact absurd hodd (by decide)
      by_cases h2 : t = v; · subst t; rw [hdv] at hodd; exact absurd hodd (by decide)
      by_cases h3 : t = w; · subst t; rw [hdw] at hodd; exact absurd hodd (by decide)
      by_cases h4 : t = x; · subst t; exact hecx
      by_cases h5 : t = y; · subst t; exact hecy
      have hpt : p t := (hp_def t).mpr ⟨h1, h2, h3, h4, h5⟩
      by_cases h6 : t = a'
      · subst t
        rcases heca' with h | ⟨_, hev⟩
        · rw [h]; exact hcl'.2.1 ⟨a', ha'⟩ (by rw [← Nat.not_even_iff_odd]; intro hev; exact (Nat.not_even_iff_odd.mpr hodd) ((hG'_par ⟨a', ha'⟩).mp hev))
        · exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
      · rw [hec_out t hpt h6]
        exact hcl'.2.1 ⟨t, hpt⟩ (by rw [← Nat.not_even_iff_odd]; intro hev; exact (Nat.not_even_iff_odd.mpr hodd) ((hG'_par ⟨t, hpt⟩).mp hev))
    · by_cases h1 : t = u; · subst t; exact Or.inl hecu
      by_cases h2 : t = v; · subst t; exact Or.inr hecv
      by_cases h3 : t = w; · subst t; exact Or.inl hecw
      by_cases h4 : t = x; · subst t; rw [hdx] at hev; exact absurd hev (by decide)
      by_cases h5 : t = y; · subst t; rw [hdy] at hev; exact absurd hev (by decide)
      have hpt : p t := (hp_def t).mpr ⟨h1, h2, h3, h4, h5⟩
      by_cases h6 : t = a'
      · subst t
        rcases heca' with h | ⟨h0, _⟩
        · rw [h]; exact hcl'.2.2 ⟨a', ha'⟩ ((hG'_par ⟨a', ha'⟩).mpr hev)
        · exact Or.inl h0
      · rw [hec_out t hpt h6]
        exact hcl'.2.2 ⟨t, hpt⟩ ((hG'_par ⟨t, hpt⟩).mpr hev)
    · have hsub : B₀ ∩ evenSupport G L ⊆ (B₀' ∩ evenSupport G' L').image Subtype.val ∪ {v} := by
        intro t ht
        simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases ht with ⟨htB, _, hec_pos⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, evenSupport, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases h1 : t = u; · subst t; omega
        by_cases h2 : t = v; · exact Or.inr h2
        by_cases h3 : t = w; · subst t; omega
        by_cases h4 : t = x; · exact absurd (h4 ▸ htB) hx_nB
        by_cases h5 : t = y; · exact absurd (h5 ▸ htB) hy_nB
        have hpt : p t := (hp_def t).mpr ⟨h1, h2, h3, h4, h5⟩
        by_cases h6 : t = a'
        · subst t
          rcases heca' with h | ⟨h0, _⟩
          · rw [h] at hec_pos
            exact Or.inl ⟨⟨a', ha'⟩, ⟨(hB0'_def ⟨a', ha'⟩).mpr htB, ⟨(hG'_par ⟨a', ha'⟩).mpr (hB₀ a' htB), hec_pos⟩⟩, rfl⟩
          · omega
        · rw [hec_out t hpt h6] at hec_pos
          exact Or.inl ⟨⟨t, hpt⟩, ⟨(hB0'_def ⟨t, hpt⟩).mpr htB, ⟨(hG'_par ⟨t, hpt⟩).mpr (hB₀ t htB), hec_pos⟩⟩, rfl⟩
      have hc1 : (B₀ ∩ evenSupport G L).card ≤ (B₀' ∩ evenSupport G' L').card + 1 := by
        calc (B₀ ∩ evenSupport G L).card
            ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val ∪ {v}).card := Finset.card_le_card hsub
          _ ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val).card + ({v} : Finset V).card := Finset.card_union_le _ _
          _ = (B₀' ∩ evenSupport G' L').card + 1 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton]
      omega
  -- **Parameterized `ec = 1` solver** for `(a, a', b, b') ∈ {(x, x', y, y'), (y, y', x, x')}`!
  have hsolve_ec1 : ∀ (a a' b b' : V),
      ((a = x ∧ a' = x' ∧ b = y ∧ b' = y') ∨ (a = y ∧ a' = y' ∧ b = x ∧ b' = x')) →
      ∀ (ha' : p a'), endCount L' ⟨a', ha'⟩ = 1 → HalfCleanAt G B₀ := by
    intro a a' b b' hsym ha' hec1
    have hab : G.Adj a b := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hxy; exact hxy.symm
    have hab_ne : a ≠ b := hab.ne
    have hau : G.Adj a u := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hux.symm; exact huy.symm
    have hav : G.Adj a v := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hvx.symm; exact hvy.symm
    have haw : G.Adj a w := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hwx.symm; exact hwy.symm
    have hbu : G.Adj b u := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact huy.symm; exact hux.symm
    have hbv : G.Adj b v := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hvy.symm; exact hvx.symm
    have hbw : G.Adj b w := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hwy.symm; exact hwx.symm
    have haa' : G.Adj a a' := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hxx'; exact hyy'
    have hbb' : G.Adj b b' := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hyy'; exact hxx'
    have ha'b' : G.Adj a' b' := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hx'y'; exact hx'y'.symm
    have ha'b'_ne : a' ≠ b' := ha'b'.ne
    have ha'_out : a' ≠ u ∧ a' ≠ v ∧ a' ≠ w ∧ a' ≠ a ∧ a' ≠ b := by
      rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact hx'_out
      · exact ⟨hy'_out.1, hy'_out.2.1, hy'_out.2.2.1, hy'_out.2.2.2.2, hy'_out.2.2.2.1⟩
    have hb'_out : b' ≠ u ∧ b' ≠ v ∧ b' ≠ w ∧ b' ≠ a ∧ b' ≠ b := by
      rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact hy'_out
      · exact ⟨hx'_out.1, hx'_out.2.1, hx'_out.2.2.1, hx'_out.2.2.2.2, hx'_out.2.2.2.1⟩
    have hau_ne : a ≠ u := hau.ne; have hav_ne : a ≠ v := hav.ne; have haw_ne : a ≠ w := haw.ne
    have hbu_ne : b ≠ u := hbu.ne; have hbv_ne : b ≠ v := hbv.ne; have hbw_ne : b ≠ w := hbw.ne
    let T1 : G.Walk a' v := Walk.cons haa'.symm (Walk.cons hab (Walk.cons hbu (Walk.cons huv Walk.nil)))
    let T2 : G.Walk a' v := Walk.cons ha'b' (Walk.cons hbb'.symm (Walk.cons hbw (Walk.cons haw.symm (Walk.cons hav Walk.nil))))
    let T3 : G.Walk a b := Walk.cons hau (Walk.cons hwu.symm (Walk.cons hvw.symm (Walk.cons hbv.symm Walk.nil)))
    have hT1_p : T1.IsPath := Walk.IsPath.mk' (by
      simp [T1, ha'_out.1, ha'_out.2.1, ha'_out.2.2.2.1, ha'_out.2.2.2.2, hab_ne, hau_ne, hav_ne, hbu_ne, hbv_ne, huv_ne])
    have hT2_p : T2.IsPath := Walk.IsPath.mk' (by
      simp [T2, ha'b'_ne, ha'_out.2.1, ha'_out.2.2.1, ha'_out.2.2.2.1, ha'_out.2.2.2.2,
        hb'_out.2.1, hb'_out.2.2.1, hb'_out.2.2.2.1, hb'_out.2.2.2.2, hbw_ne, hab_ne.symm, hbv_ne, haw_ne.symm, hvw_ne.symm, hav_ne])
    have hT3_p : T3.IsPath := Walk.IsPath.mk' (by
      simp [T3, hau_ne, haw_ne, hav_ne, hab_ne, hwu_ne.symm, huv_ne, hbu_ne.symm, hvw_ne.symm, hbw_ne.symm, hbv_ne.symm])
    have hT1_e : T1.toSubgraph.edgeSet = {s(a', a), s(a, b), s(b, u), s(u, v)} := by
      ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hT2_e : T2.toSubgraph.edgeSet = {s(a', b'), s(b', b), s(b, w), s(w, a), s(a, v)} := by
      ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hT3_e : T3.toSubgraph.edgeSet = {s(a, u), s(u, w), s(w, v), s(v, b)} := by
      ext e; simp only [T3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
      rw [hT1_e, hT2_e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl | rfl) (h | h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
          | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
          | exact ha'_out.1 h1 | exact ha'_out.2.1 h1 | exact ha'_out.2.2.1 h1 | exact ha'_out.2.2.2.1 h1 | exact ha'_out.2.2.2.2 h1
          | exact ha'_out.1 h1.symm | exact ha'_out.2.1 h1.symm | exact ha'_out.2.2.1 h1.symm | exact ha'_out.2.2.2.1 h1.symm | exact ha'_out.2.2.2.2 h1.symm
          | exact ha'_out.1 h2 | exact ha'_out.2.1 h2 | exact ha'_out.2.2.1 h2 | exact ha'_out.2.2.2.1 h2 | exact ha'_out.2.2.2.2 h2
          | exact ha'_out.1 h2.symm | exact ha'_out.2.1 h2.symm | exact ha'_out.2.2.1 h2.symm | exact ha'_out.2.2.2.1 h2.symm | exact ha'_out.2.2.2.2 h2.symm
          | exact hb'_out.1 h1 | exact hb'_out.2.1 h1 | exact hb'_out.2.2.1 h1 | exact hb'_out.2.2.2.1 h1 | exact hb'_out.2.2.2.2 h1
          | exact hb'_out.1 h1.symm | exact hb'_out.2.1 h1.symm | exact hb'_out.2.2.1 h1.symm | exact hb'_out.2.2.2.1 h1.symm | exact hb'_out.2.2.2.2 h1.symm
          | exact hb'_out.1 h2 | exact hb'_out.2.1 h2 | exact hb'_out.2.2.1 h2 | exact hb'_out.2.2.2.1 h2 | exact hb'_out.2.2.2.2 h2
          | exact hb'_out.1 h2.symm | exact hb'_out.2.1 h2.symm | exact hb'_out.2.2.1 h2.symm | exact hb'_out.2.2.2.1 h2.symm | exact hb'_out.2.2.2.2 h2.symm
    have hT13_d : Disjoint T1.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
      rw [hT1_e, hT3_e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
          | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
          | exact ha'_out.1 h1 | exact ha'_out.2.1 h1 | exact ha'_out.2.2.1 h1 | exact ha'_out.2.2.2.1 h1 | exact ha'_out.2.2.2.2 h1
    have hT23_d : Disjoint T2.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
      rw [hT2_e, hT3_e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
          | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
          | exact ha'_out.1 h1 | exact ha'_out.2.1 h1 | exact ha'_out.2.2.1 h1 | exact ha'_out.2.2.2.1 h1 | exact ha'_out.2.2.2.2 h1
          | exact hb'_out.1 h1 | exact hb'_out.2.1 h1 | exact hb'_out.2.2.1 h1 | exact hb'_out.2.2.2.1 h1 | exact hb'_out.2.2.2.2 h1
    have hT123_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet ∪ T3.toSubgraph.edgeSet = K13 := by
      rw [hT1_e, hT2_e, hT3_e, hK13_def]
      rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      · ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
    have hT1_sub : T1.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_left.trans Set.subset_union_left
    have hT2_sub : T2.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_right.trans Set.subset_union_left
    have hT3_sub : T3.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_right
    let a'' : {t : V // p t} := ⟨a', ha'⟩
    obtain ⟨P, R, hperm, hPa⟩ := exists_piece_ending_at (by rw [show a'' = ⟨a', ha'⟩ from rfl, hec1] : 1 ≤ endCount L' a'')
    obtain ⟨Q, hQs, hQe, hQsup⟩ := orient_snd P a'' hPa
    have hpd' : PairwiseEdgeDisj (P :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
    have hLR_p := liftSub_list_props hsubG' R hpd'.2
    let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
    have hQG_p := liftSub_piece_props hsubG' Q
    let QG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q
    let wQ : G.Walk Q.fst.1 a' := QG.walk.copy rfl (congrArg Subtype.val hQs)
    have hwQ_pr := walk_copy_props QG.walk rfl (congrArg Subtype.val hQs)
    have hwQ_e : wQ.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet :=
      hwQ_pr.2.1.trans (hQG_p.2.2.1.trans (congrArg _ hQe))
    have hwQ_sub : ∀ t ∈ wQ.support, p t := fun t ht => by
      obtain ⟨z0, _, rfl⟩ := (hQG_p.2.2.2 t).mp ((hwQ_pr.2.2 t).mp ht); exact z0.2
    obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail wQ (hwQ_pr.1.mpr QG.isPath) T1 hT1_p ha'_out.2.1 (fun t h1 h2 => by
      have hpt := (hp_def t).mp (hwQ_sub t h1)
      simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h | h <;> subst t
      · rfl
      · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.1; exact absurd rfl hpt.2.2.2.2
      · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.2; exact absurd rfl hpt.2.2.2.1
      · exact absurd rfl hpt.1
      · exact absurd rfl hpt.2.1)
    let M2 : PathPiece G := ⟨a', v, T2, hT2_p, ha'_out.2.1⟩
    let M3 : PathPiece G := ⟨a, b, T3, hT3_p, hab_ne⟩
    have hP_sub : P.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet P.walk ((Walk.mem_edges_toSubgraph _).mp he)
    have hR_sub : edgeUnion R ⊆ G'.edgeSet := fun e he => by
      obtain ⟨X, _, heX⟩ := Set.mem_iUnion₂.mp he; exact Walk.edges_subset_edgeSet X.walk ((Walk.mem_edges_toSubgraph _).mp heX)
    have hU_PR : P.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
      have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2; rw [edgeUnion_cons] at this; exact this
    have hPR_d : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion R) := by
      rw [Set.disjoint_left]; intro e h1 h2; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp h2
      exact Set.disjoint_left.mp (hpd'.1 X hXR) h1 heX
    have hS_T : ∀ (S : Set (Sym2 {t : V // p t})) (T : Set (Sym2 V)), S ⊆ G'.edgeSet → T ⊆ K13 →
        Disjoint (Sym2.map Subtype.val '' S) T := fun S T hS hT => hG'_disj_K13.mono (Set.image_mono hS) hT
    have hec_L : ∀ t : V, endCount (M1 :: M2 :: M3 :: LR) t =
        (if ht : p t then endCount L' ⟨t, ht⟩ else 0) +
          (if t = x then 1 else 0) + (if t = y then 1 else 0) + (if t = v then 2 else 0) := by
      intro t
      rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hLR_p.2.2 t]
      simp only [M2, M3]
      have hQf_v : Q.fst.1 ≠ v := ((hp_def Q.fst.1).mp Q.fst.2).2.1
      have h1 := if_or_eq_add t Q.fst.1 v hQf_v
      have h2 := if_or_eq_add t a' v ha'_out.2.1
      have h3 := if_or_eq_add t a b hab_ne
      have hab_xy : (if t = a then (1 : ℕ) else 0) + (if t = b then 1 else 0) =
          (if t = x then 1 else 0) + (if t = y then 1 else 0) := by
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; rfl; exact add_comm _ _
      rw [if_two_eq_add_one (t = v)]
      by_cases hpt : p t
      · rw [dif_pos hpt, dif_pos hpt, endCount_of_perm hperm, endCount_cons_eq, h1, h2, h3, hab_xy]
        have hP_if : (if (⟨t, hpt⟩ : {t : V // p t}) = P.fst ∨ ⟨t, hpt⟩ = P.snd then (1 : ℕ) else 0) =
            (if t = Q.fst.1 then 1 else 0) + (if t = a' then 1 else 0) := by
          have hQf_a' : Q.fst.1 ≠ a' := fun h => (hQs ▸ Q.ne_ends) (Subtype.ext h)
          have hiff : ((⟨t, hpt⟩ : {t : V // p t}) = P.fst ∨ ⟨t, hpt⟩ = P.snd) ↔ (t = Q.fst.1 ∨ t = a') := by
            rw [← hQsup.2 ⟨t, hpt⟩, hQs]
            constructor <;> rintro (h | h)
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (congrArg Subtype.val h)
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
          rw [if_congr hiff rfl rfl]; exact if_or_eq_add t Q.fst.1 a' hQf_a'
        rw [hP_if]; omega
      · have hQ_nt : t ≠ Q.fst.1 := fun h => hpt (by rw [h]; exact Q.fst.2)
        have ha'_nt : t ≠ a' := fun h => hpt (by rw [h]; exact ha')
        rw [dif_neg hpt, dif_neg hpt, h1, h2, h3, hab_xy, if_neg hQ_nt, if_neg ha'_nt]; omega
    refine hfinish (M1 :: M2 :: M3 :: LR) a' ha' ⟨?_, ?_⟩
      (fun t hpt _ => by
        have ht5 := (hp_def t).mp hpt
        rw [hec_L t, dif_pos hpt, if_neg ht5.2.2.2.1, if_neg ht5.2.2.2.2, if_neg ht5.2.1, add_zero, add_zero, add_zero])
      (by rw [hec_L u, dif_neg (fun h => ((hp_def u).mp h).1 rfl)]; simp [hxu.symm, hyu.symm, huv_ne])
      (by rw [hec_L v, dif_neg (fun h => ((hp_def v).mp h).2.1 rfl)]; simp [hxv.symm, hyv.symm])
      (by rw [hec_L w, dif_neg (fun h => ((hp_def w).mp h).2.2.1 rfl)]; simp [hxw.symm, hyw.symm, hvw_ne.symm])
      (by rw [hec_L x, dif_neg (fun h => ((hp_def x).mp h).2.2.2.1 rfl)]; simp [hxy_ne, hxv])
      (by rw [hec_L y, dif_neg (fun h => ((hp_def y).mp h).2.2.2.2 rfl)]; simp [hxy_ne.symm, hyv])
      (Or.inl (by
        have ha'5 := (hp_def a').mp ha'
        rw [hec_L a', dif_pos ha', if_neg ha'5.2.2.2.1, if_neg ha'5.2.2.2.2, if_neg ha'5.2.1, add_zero, add_zero, add_zero]))
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun X hX => ?_, ?_⟩
      · rcases List.mem_cons.mp hX with rfl | hX
        · rw [hM1e, hwQ_e, Set.disjoint_union_left]; exact ⟨hS_T _ _ hP_sub hT2_sub, hT12_d⟩
        rcases List.mem_cons.mp hX with rfl | hXR
        · rw [hM1e, hwQ_e, Set.disjoint_union_left]; exact ⟨hS_T _ _ hP_sub hT3_sub, hT13_d⟩
        · have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' edgeUnion R := fun e he =>
            hLR_p.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          rw [hM1e, hwQ_e, Set.disjoint_union_left]
          exact ⟨(himg_disj _ _ hPR_d).mono Set.Subset.rfl hXsub, (hS_T _ _ hR_sub hT1_sub).symm.mono Set.Subset.rfl hXsub⟩
      · rw [List.pairwise_cons]
        refine ⟨fun X hX => ?_, ?_⟩
        · rcases List.mem_cons.mp hX with rfl | hXR
          · exact hT23_d
          · have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' edgeUnion R := fun e he =>
              hLR_p.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            exact (hS_T _ _ hR_sub hT2_sub).symm.mono Set.Subset.rfl hXsub
        · rw [List.pairwise_cons]
          refine ⟨fun X hXR => ?_, hLR_p.1⟩
          have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' edgeUnion R := fun e he =>
            hLR_p.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          exact (hS_T _ _ hR_sub hT3_sub).symm.mono Set.Subset.rfl hXsub
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hwQ_e, hLR_p.2.1]
      have hM2e : M2.walk.toSubgraph.edgeSet = T2.toSubgraph.edgeSet := rfl
      have hM3e : M3.walk.toSubgraph.edgeSet = T3.toSubgraph.edgeSet := rfl
      rw [hM2e, hM3e, ← hG_part, ← hU_PR, ← hT123_u, Set.image_union]; exact union_rearr_a _ _ _ _ _
  -- **Parameterized `0 < G'.degree a''` solver** handling `ec ∈ {0, 1, 2}` (including 4-piece Book surgery)!
  have hsolve_pos : ∀ (a a' b b' : V),
      ((a = x ∧ a' = x' ∧ b = y ∧ b' = y') ∨ (a = y ∧ a' = y' ∧ b = x ∧ b' = x')) →
      ∀ (ha' : p a') (hb' : p b'), 0 < G'.degree ⟨a', ha'⟩ → HalfCleanAt G B₀ := by
    intro a a' b b' hsym ha' hb' hda_pos
    let a'' : {t : V // p t} := ⟨a', ha'⟩
    let b'' : {t : V // p t} := ⟨b', hb'⟩
    by_cases hpar_a : Even (G'.degree a'')
    · -- `Even (G'.degree a'')`: `ec'(a'') ∈ {0, 2}`!
      have hab : G.Adj a b := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hxy; exact hxy.symm
      have hab_ne : a ≠ b := hab.ne
      have hau : G.Adj a u := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hux.symm; exact huy.symm
      have hav : G.Adj a v := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hvx.symm; exact hvy.symm
      have haw : G.Adj a w := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hwx.symm; exact hwy.symm
      have hbu : G.Adj b u := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact huy.symm; exact hux.symm
      have hbv : G.Adj b v := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hvy.symm; exact hvx.symm
      have hbw : G.Adj b w := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hwy.symm; exact hwx.symm
      have haa' : G.Adj a a' := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hxx'; exact hyy'
      have hbb' : G.Adj b b' := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hyy'; exact hxx'
      have ha'b' : G.Adj a' b' := by rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hx'y'; exact hx'y'.symm
      have ha'b'_ne : a' ≠ b' := ha'b'.ne
      have ha'_out : a' ≠ u ∧ a' ≠ v ∧ a' ≠ w ∧ a' ≠ a ∧ a' ≠ b := by
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact hx'_out
        · exact ⟨hy'_out.1, hy'_out.2.1, hy'_out.2.2.1, hy'_out.2.2.2.2, hy'_out.2.2.2.1⟩
      have hb'_out : b' ≠ u ∧ b' ≠ v ∧ b' ≠ w ∧ b' ≠ a ∧ b' ≠ b := by
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact hy'_out
        · exact ⟨hx'_out.1, hx'_out.2.1, hx'_out.2.2.1, hx'_out.2.2.2.2, hx'_out.2.2.2.1⟩
      have hau_ne : a ≠ u := hau.ne; have hav_ne : a ≠ v := hav.ne; have haw_ne : a ≠ w := haw.ne
      have hbu_ne : b ≠ u := hbu.ne; have hbv_ne : b ≠ v := hbv.ne; have hbw_ne : b ≠ w := hbw.ne
      let T1 : G.Walk a' v := Walk.cons haa'.symm (Walk.cons hab (Walk.cons hbu (Walk.cons huv Walk.nil)))
      let T2 : G.Walk a' v := Walk.cons ha'b' (Walk.cons hbb'.symm (Walk.cons hbw (Walk.cons haw.symm (Walk.cons hav Walk.nil))))
      let T2' : G.Walk b' v := Walk.cons hbb'.symm (Walk.cons hbw (Walk.cons haw.symm (Walk.cons hav Walk.nil)))
      let T3 : G.Walk a b := Walk.cons hau (Walk.cons hwu.symm (Walk.cons hvw.symm (Walk.cons hbv.symm Walk.nil)))
      have hT1_p : T1.IsPath := Walk.IsPath.mk' (by
        simp [T1, ha'_out.1, ha'_out.2.1, ha'_out.2.2.2.1, ha'_out.2.2.2.2, hab_ne, hau_ne, hav_ne, hbu_ne, hbv_ne, huv_ne])
      have hT2_p : T2.IsPath := Walk.IsPath.mk' (by
        simp [T2, ha'b'_ne, ha'_out.2.1, ha'_out.2.2.1, ha'_out.2.2.2.1, ha'_out.2.2.2.2,
          hb'_out.2.1, hb'_out.2.2.1, hb'_out.2.2.2.1, hb'_out.2.2.2.2, hbw_ne, hab_ne.symm, hbv_ne, haw_ne.symm, hvw_ne.symm, hav_ne])
      have hT2'_p : T2'.IsPath := hT2_p.of_cons
      have hT3_p : T3.IsPath := Walk.IsPath.mk' (by
        simp [T3, hau_ne, haw_ne, hav_ne, hab_ne, hwu_ne.symm, huv_ne, hbu_ne.symm, hvw_ne.symm, hbw_ne.symm, hbv_ne.symm])
      have hT1_e : T1.toSubgraph.edgeSet = {s(a', a), s(a, b), s(b, u), s(u, v)} := by
        ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2_e : T2.toSubgraph.edgeSet = {s(a', b'), s(b', b), s(b, w), s(w, a), s(a, v)} := by
        ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2'_e : T2'.toSubgraph.edgeSet = {s(b', b), s(b, w), s(w, a), s(a, v)} := by
        ext e; simp only [T2', Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT3_e : T3.toSubgraph.edgeSet = {s(a, u), s(u, w), s(w, v), s(v, b)} := by
        ext e; simp only [T3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
        rw [hT1_e, hT2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
            | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            | exact ha'_out.1 h1 | exact ha'_out.2.1 h1 | exact ha'_out.2.2.1 h1 | exact ha'_out.2.2.2.1 h1 | exact ha'_out.2.2.2.2 h1
            | exact ha'_out.1 h1.symm | exact ha'_out.2.1 h1.symm | exact ha'_out.2.2.1 h1.symm | exact ha'_out.2.2.2.1 h1.symm | exact ha'_out.2.2.2.2 h1.symm
            | exact ha'_out.1 h2 | exact ha'_out.2.1 h2 | exact ha'_out.2.2.1 h2 | exact ha'_out.2.2.2.1 h2 | exact ha'_out.2.2.2.2 h2
            | exact ha'_out.1 h2.symm | exact ha'_out.2.1 h2.symm | exact ha'_out.2.2.1 h2.symm | exact ha'_out.2.2.2.1 h2.symm | exact ha'_out.2.2.2.2 h2.symm
            | exact hb'_out.1 h1 | exact hb'_out.2.1 h1 | exact hb'_out.2.2.1 h1 | exact hb'_out.2.2.2.1 h1 | exact hb'_out.2.2.2.2 h1
            | exact hb'_out.1 h1.symm | exact hb'_out.2.1 h1.symm | exact hb'_out.2.2.1 h1.symm | exact hb'_out.2.2.2.1 h1.symm | exact hb'_out.2.2.2.2 h1.symm
            | exact hb'_out.1 h2 | exact hb'_out.2.1 h2 | exact hb'_out.2.2.1 h2 | exact hb'_out.2.2.2.1 h2 | exact hb'_out.2.2.2.2 h2
            | exact hb'_out.1 h2.symm | exact hb'_out.2.1 h2.symm | exact hb'_out.2.2.1 h2.symm | exact hb'_out.2.2.2.1 h2.symm | exact hb'_out.2.2.2.2 h2.symm
      have hT13_d : Disjoint T1.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
        rw [hT1_e, hT3_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
            | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            | exact ha'_out.1 h1 | exact ha'_out.2.1 h1 | exact ha'_out.2.2.1 h1 | exact ha'_out.2.2.2.1 h1 | exact ha'_out.2.2.2.2 h1
      have hT23_d : Disjoint T2.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
        rw [hT2_e, hT3_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
            | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            | exact ha'_out.1 h1 | exact ha'_out.2.1 h1 | exact ha'_out.2.2.1 h1 | exact ha'_out.2.2.2.1 h1 | exact ha'_out.2.2.2.2 h1
            | exact hb'_out.1 h1 | exact hb'_out.2.1 h1 | exact hb'_out.2.2.1 h1 | exact hb'_out.2.2.2.1 h1 | exact hb'_out.2.2.2.2 h1
      have hT123_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet ∪ T3.toSubgraph.edgeSet = K13 := by
        rw [hT1_e, hT2_e, hT3_e, hK13_def]
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        · ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
      have hT1_sub : T1.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_left.trans Set.subset_union_left
      have hT2_sub : T2.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_right.trans Set.subset_union_left
      have hT3_sub : T3.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_right
      -- Shared 2-tail surgery helper when we have `w1 : p1 ⇝ a'`, `w2 : p2 ⇝ a'` with `b' ∉ w2.support`!
      have h2tail : ∀ (LR : List (PathPiece G)) (p1 p2 : V) (w1 : G.Walk p1 a') (w2 : G.Walk p2 a'),
          PairwiseEdgeDisj LR → w1.IsPath → w2.IsPath →
          (∀ t ∈ w1.support, p t) → (∀ t ∈ w2.support, p t) → b' ∉ w2.support →
          Disjoint w1.toSubgraph.edgeSet w2.toSubgraph.edgeSet →
          Disjoint (edgeUnion LR) w1.toSubgraph.edgeSet →
          Disjoint (edgeUnion LR) w2.toSubgraph.edgeSet →
          w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet ∪ edgeUnion LR = Sym2.map Subtype.val '' G'.edgeSet →
          (∀ t : V, endCount LR t + (if t = p1 then 1 else 0) + (if t = p2 then 1 else 0) =
            if ht : p t ∧ t ≠ a' then endCount L' ⟨t, ht.1⟩ else 0) →
          HalfCleanAt G B₀ := by
        intro LR p1 p2 w1 w2 hpdLR hw1_p hw2_p hw1_sub hw2_sub hb'_nw2 h12_d hR1_d hR2_d hcov_G' hec_G'
        have hw1_esub : w1.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_left.trans Set.subset_union_left
        have hw2_esub : w2.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_right.trans Set.subset_union_left
        have hLR_esub : edgeUnion LR ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_right
        obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail w1 hw1_p T1 hT1_p ha'_out.2.1 (fun t h1 h2 => by
          have hpt := (hp_def t).mp (hw1_sub t h1)
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h | h | h | h | h <;> subst t
          · rfl
          · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.1; exact absurd rfl hpt.2.2.2.2
          · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.2; exact absurd rfl hpt.2.2.2.1
          · exact absurd rfl hpt.1
          · exact absurd rfl hpt.2.1)
        obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail w2 hw2_p T2 hT2_p ha'_out.2.1 (fun t h1 h2 => by
          have hpt := (hp_def t).mp (hw2_sub t h1)
          simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h | h | h | h | h | h <;> subst t
          · rfl
          · exact absurd h1 hb'_nw2
          · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.2; exact absurd rfl hpt.2.2.2.1
          · exact absurd rfl hpt.2.2.1
          · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.1; exact absurd rfl hpt.2.2.2.2
          · exact absurd rfl hpt.2.1)
        let M3 : PathPiece G := ⟨a, b, T3, hT3_p, hab_ne⟩
        have hec_L : ∀ t : V, endCount (M1 :: M2 :: M3 :: LR) t =
            (if ht : p t ∧ t ≠ a' then endCount L' ⟨t, ht.1⟩ else 0) +
              (if t = x then 1 else 0) + (if t = y then 1 else 0) + (if t = v then 2 else 0) := by
          intro t
          rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hM2f, hM2s, ← hec_G' t]
          simp only [M3]
          have hp1v : p1 ≠ v := ((hp_def p1).mp (hw1_sub p1 (Walk.start_mem_support _))).2.1
          have hp2v : p2 ≠ v := ((hp_def p2).mp (hw2_sub p2 (Walk.start_mem_support _))).2.1
          have h1 := if_or_eq_add t p1 v hp1v
          have h2 := if_or_eq_add t p2 v hp2v
          have h3 := if_or_eq_add t a b hab_ne
          have hab_xy : (if t = a then (1 : ℕ) else 0) + (if t = b then 1 else 0) =
              (if t = x then 1 else 0) + (if t = y then 1 else 0) := by
            rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; rfl; exact add_comm _ _
          rw [h1, h2, h3, hab_xy, if_two_eq_add_one (t = v)]; omega
        refine hfinish (M1 :: M2 :: M3 :: LR) a' ha' ⟨?_, ?_⟩
          (fun t hpt hta' => by
            have ht5 := (hp_def t).mp hpt
            rw [hec_L t, dif_pos ⟨hpt, hta'⟩, if_neg ht5.2.2.2.1, if_neg ht5.2.2.2.2, if_neg ht5.2.1, add_zero, add_zero, add_zero])
          (by rw [hec_L u, dif_neg (fun h => ((hp_def u).mp h.1).1 rfl)]; simp [hxu.symm, hyu.symm, huv_ne])
          (by rw [hec_L v, dif_neg (fun h => ((hp_def v).mp h.1).2.1 rfl)]; simp [hxv.symm, hyv.symm])
          (by rw [hec_L w, dif_neg (fun h => ((hp_def w).mp h.1).2.2.1 rfl)]; simp [hxw.symm, hyw.symm, hvw_ne.symm])
          (by rw [hec_L x, dif_neg (fun h => ((hp_def x).mp h.1).2.2.2.1 rfl)]; simp [hxy_ne, hxv])
          (by rw [hec_L y, dif_neg (fun h => ((hp_def y).mp h.1).2.2.2.2 rfl)]; simp [hxy_ne.symm, hyv])
          (Or.inr ⟨by
            have ha'5 := (hp_def a').mp ha'
            rw [hec_L a', dif_neg (fun h => h.2 rfl), if_neg ha'5.2.2.2.1, if_neg ha'5.2.2.2.2, if_neg ha'5.2.1],
            (hG'_par a'').mp hpar_a⟩)
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun X hX => ?_, ?_⟩
          · rcases List.mem_cons.mp hX with rfl | hX
            · rw [hM1e, hM2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
              exact ⟨⟨h12_d, hG'_disj_K13.mono hw1_esub hT2_sub⟩, ⟨(hG'_disj_K13.mono hw2_esub hT1_sub).symm, hT12_d⟩⟩
            rcases List.mem_cons.mp hX with rfl | hXR
            · rw [hM1e, Set.disjoint_union_left]; exact ⟨hG'_disj_K13.mono hw1_esub hT3_sub, hT13_d⟩
            · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
              rw [hM1e, Set.disjoint_union_left]
              exact ⟨hR1_d.symm.mono Set.Subset.rfl hXsub, (hG'_disj_K13.mono (hXsub.trans hLR_esub) hT1_sub).symm⟩
          · rw [List.pairwise_cons]
            refine ⟨fun X hX => ?_, ?_⟩
            · rcases List.mem_cons.mp hX with rfl | hXR
              · rw [hM2e, Set.disjoint_union_left]; exact ⟨hG'_disj_K13.mono hw2_esub hT3_sub, hT23_d⟩
              · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
                rw [hM2e, Set.disjoint_union_left]
                exact ⟨hR2_d.symm.mono Set.Subset.rfl hXsub, (hG'_disj_K13.mono (hXsub.trans hLR_esub) hT2_sub).symm⟩
            · rw [List.pairwise_cons]
              refine ⟨fun X hXR => ?_, hpdLR⟩
              have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
              exact (hG'_disj_K13.mono (hXsub.trans hLR_esub) hT3_sub).symm
        · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, ← hG_part]
          have hM3e : M3.walk.toSubgraph.edgeSet = T3.toSubgraph.edgeSet := rfl
          rw [hM3e, ← hcov_G', ← hT123_u]; exact union_rearr_3t _ _ _ _ _ _
      -- Split on `ec'(a'') = 0` vs `ec'(a'') = 2`!
      rcases hcl'.2.2 a'' hpar_a with h0 | h2
      · -- **`ec'(a'') = 0`**: split internal piece `P` at `a''`; WLOG `b' ∉ w2.support`!
        obtain ⟨P, R, hperm, haP, haPf, haPs⟩ := exists_internal_piece_at hcl'.1 hda_pos h0
        have hpd' : PairwiseEdgeDisj (P :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
        obtain ⟨A, B, hAf, hAs, hBf, hBs, hABd, hABu, hABint, _, _⟩ := split_piece_at_vertex P haP haPf haPs
        have hLR_p := liftSub_list_props hsubG' R hpd'.2
        let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
        have hAG_p := liftSub_piece_props hsubG' A
        have hBG_p := liftSub_piece_props hsubG' B
        let AG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective A
        let BG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective B
        let wA : G.Walk A.fst.1 a' := AG.walk.copy rfl (congrArg Subtype.val hAs)
        let wB : G.Walk B.snd.1 a' := BG.walk.reverse.copy rfl (congrArg Subtype.val hBf)
        have hwA_pr := walk_copy_props AG.walk rfl (congrArg Subtype.val hAs)
        have hwB_pr := walk_copy_props BG.walk.reverse rfl (congrArg Subtype.val hBf)
        have hwA_e : wA.toSubgraph.edgeSet = Sym2.map Subtype.val '' A.walk.toSubgraph.edgeSet :=
          hwA_pr.2.1.trans hAG_p.2.2.1
        have hwB_e : wB.toSubgraph.edgeSet = Sym2.map Subtype.val '' B.walk.toSubgraph.edgeSet := by
          have hrev : BG.walk.reverse.toSubgraph.edgeSet = BG.walk.toSubgraph.edgeSet := by
            ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
          exact hwB_pr.2.1.trans (hrev.trans hBG_p.2.2.1)
        have hwA_sub : ∀ t ∈ wA.support, p t := fun t ht => by
          obtain ⟨z0, _, rfl⟩ := (hAG_p.2.2.2 t).mp ((hwA_pr.2.2 t).mp ht); exact z0.2
        have hwB_sub : ∀ t ∈ wB.support, p t := fun t ht => by
          have ht' : t ∈ BG.walk.support := by simpa [Walk.support_reverse] using (hwB_pr.2.2 t).mp ht
          obtain ⟨z0, _, rfl⟩ := (hBG_p.2.2.2 t).mp ht'; exact z0.2
        have hRA_d : Disjoint (edgeUnion LR) wA.toSubgraph.edgeSet := by
          rw [hLR_p.2.1, hwA_e]; apply himg_disj
          rw [Set.disjoint_left]; intro e hR hA; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
          exact Set.disjoint_left.mp (hpd'.1 X hXR) (hABu ▸ Or.inl hA) heX
        have hRB_d : Disjoint (edgeUnion LR) wB.toSubgraph.edgeSet := by
          rw [hLR_p.2.1, hwB_e]; apply himg_disj
          rw [Set.disjoint_left]; intro e hR hB; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
          exact Set.disjoint_left.mp (hpd'.1 X hXR) (hABu ▸ Or.inr hB) heX
        have hAB_d : Disjoint wA.toSubgraph.edgeSet wB.toSubgraph.edgeSet := by
          rw [hwA_e, hwB_e]; exact himg_disj _ _ hABd
        have hcov_AB : wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet ∪ edgeUnion LR = Sym2.map Subtype.val '' G'.edgeSet := by
          rw [hwA_e, hwB_e, hLR_p.2.1, ← Set.image_union, ← Set.image_union, hABu]
          have hU := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2
          rw [edgeUnion_cons] at hU; rw [hU]
        have hec_AB : ∀ t : V, endCount LR t + (if t = A.fst.1 then 1 else 0) + (if t = B.snd.1 then 1 else 0) =
            if ht : p t ∧ t ≠ a' then endCount L' ⟨t, ht.1⟩ else 0 := by
          intro t; rw [hLR_p.2.2 t]
          have hAB_ne : A.fst.1 ≠ B.snd.1 := fun h => P.ne_ends (Subtype.ext (hAf ▸ hBs ▸ h))
          have hsum_AB := (if_or_eq_add t A.fst.1 B.snd.1 hAB_ne).symm
          by_cases hpt : p t
          · by_cases hta : t = a'
            · subst t; rw [dif_pos hpt, dif_neg (fun h => h.2 rfl)]
              have hR0 : endCount R ⟨a', hpt⟩ = 0 := by
                have := endCount_of_perm hperm a''; rw [endCount_cons_eq, h0] at this
                have heq' : (⟨a', hpt⟩ : {t : V // p t}) = a'' := rfl
                rw [heq']; omega
              have h1 : a' ≠ A.fst.1 := fun h => haPf (Subtype.ext (hAf ▸ h))
              have h2 : a' ≠ B.snd.1 := fun h => haPs (Subtype.ext (hBs ▸ h))
              rw [hR0, if_neg h1, if_neg h2]
            · rw [dif_pos hpt, dif_pos ⟨hpt, hta⟩, endCount_of_perm hperm, endCount_cons_eq, add_assoc, hsum_AB]
              have hiff : (t = A.fst.1 ∨ t = B.snd.1) ↔ (⟨t, hpt⟩ = P.fst ∨ ⟨t, hpt⟩ = P.snd) := by
                rw [hAf, hBs]; constructor <;> rintro (h | h)
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (Subtype.ext h)
                · exact Or.inl (congrArg Subtype.val h)
                · exact Or.inr (congrArg Subtype.val h)
              rw [if_congr hiff rfl rfl, add_comm]
          · rw [dif_neg hpt, dif_neg (fun h => hpt h.1),
              if_neg (fun h => hpt (by rw [h]; exact A.fst.2)),
              if_neg (fun h => hpt (by rw [h]; exact B.snd.2))]
        by_cases hbB : b' ∈ wB.support
        · have hbA : b' ∉ wA.support := fun hbA => by
            obtain ⟨z1, hz1, hz1_eq⟩ := (hAG_p.2.2.2 b').mp ((hwA_pr.2.2 b').mp hbA)
            have hbB' : b' ∈ BG.walk.support := by simpa [Walk.support_reverse] using (hwB_pr.2.2 b').mp hbB
            obtain ⟨z2, hz2, hz2_eq⟩ := (hBG_p.2.2.2 b').mp hbB'
            have hz12 : z1 = z2 := Subtype.ext (hz1_eq.trans hz2_eq.symm)
            have hz1_a : z1 = a'' := hABint z1 hz1 (hz12 ▸ hz2)
            exact ha'b'_ne ((congrArg Subtype.val hz1_a).symm.trans hz1_eq)
          exact h2tail LR B.snd.1 A.fst.1 wB wA hLR_p.1 (hwB_pr.1.mpr BG.isPath.reverse) (hwA_pr.1.mpr AG.isPath)
            hwB_sub hwA_sub hbA hAB_d.symm hRB_d hRA_d
            (by rw [Set.union_comm wB.toSubgraph.edgeSet wA.toSubgraph.edgeSet]; exact hcov_AB)
            (fun t => by rw [← hec_AB t]; omega)
        · exact h2tail LR A.fst.1 B.snd.1 wA wB hLR_p.1 (hwA_pr.1.mpr AG.isPath) (hwB_pr.1.mpr BG.isPath.reverse)
            hwA_sub hwB_sub hbB hAB_d hRA_d hRB_d hcov_AB hec_AB
      · -- **`ec'(a'') = 2`**: extract `P₁, P₂` ending at `a''`!
        obtain ⟨P₁, R₁, hperm1, hP1a⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount L' a'')
        have hecR1 : endCount R₁ a'' = 1 := by
          have := endCount_of_perm hperm1 a''; rw [endCount_cons_eq, if_pos hP1a] at this; omega
        obtain ⟨P₂, R, hperm2, hP2a⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount R₁ a'')
        have hperm : L'.Perm (P₁ :: P₂ :: R) := hperm1.trans (hperm2.cons P₁)
        have hpd' : PairwiseEdgeDisj (P₁ :: P₂ :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
        have hpd2 := hpd'.2; rw [List.pairwise_cons] at hpd2
        obtain ⟨Q1, hQ1s, hQ1e, hQ1sup⟩ := orient_snd P₁ a'' hP1a
        obtain ⟨Q2, hQ2s, hQ2e, hQ2sup⟩ := orient_snd P₂ a'' hP2a
        have hLR_p := liftSub_list_props hsubG' R hpd2.2
        let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
        have hQ1G_p := liftSub_piece_props hsubG' Q1
        have hQ2G_p := liftSub_piece_props hsubG' Q2
        let Q1G := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q1
        let Q2G := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q2
        let w1 : G.Walk Q1.fst.1 a' := Q1G.walk.copy rfl (congrArg Subtype.val hQ1s)
        let w2 : G.Walk Q2.fst.1 a' := Q2G.walk.copy rfl (congrArg Subtype.val hQ2s)
        have hw1_pr := walk_copy_props Q1G.walk rfl (congrArg Subtype.val hQ1s)
        have hw2_pr := walk_copy_props Q2G.walk rfl (congrArg Subtype.val hQ2s)
        have hw1_e : w1.toSubgraph.edgeSet = Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet :=
          hw1_pr.2.1.trans (hQ1G_p.2.2.1.trans (congrArg _ hQ1e))
        have hw2_e : w2.toSubgraph.edgeSet = Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet :=
          hw2_pr.2.1.trans (hQ2G_p.2.2.1.trans (congrArg _ hQ2e))
        have hw1_sub : ∀ t ∈ w1.support, p t := fun t ht => by
          obtain ⟨z0, _, rfl⟩ := (hQ1G_p.2.2.2 t).mp ((hw1_pr.2.2 t).mp ht); exact z0.2
        have hw2_sub : ∀ t ∈ w2.support, p t := fun t ht => by
          obtain ⟨z0, _, rfl⟩ := (hQ2G_p.2.2.2 t).mp ((hw2_pr.2.2 t).mp ht); exact z0.2
        have h12_d : Disjoint w1.toSubgraph.edgeSet w2.toSubgraph.edgeSet := by
          rw [hw1_e, hw2_e]; exact himg_disj _ _ (hpd'.1 P₂ List.mem_cons_self)
        have hR1_d : Disjoint (edgeUnion LR) w1.toSubgraph.edgeSet := by
          rw [hLR_p.2.1, hw1_e]; apply himg_disj
          rw [Set.disjoint_left]; intro e hR h1; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
          exact Set.disjoint_left.mp (hpd'.1 X (List.mem_cons_of_mem _ hXR)) h1 heX
        have hR2_d : Disjoint (edgeUnion LR) w2.toSubgraph.edgeSet := by
          rw [hLR_p.2.1, hw2_e]; apply himg_disj
          rw [Set.disjoint_left]; intro e hR h2; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
          exact Set.disjoint_left.mp (hpd2.1 X hXR) h2 heX
        have hcov_12 : w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet ∪ edgeUnion LR = Sym2.map Subtype.val '' G'.edgeSet := by
          rw [hw1_e, hw2_e, hLR_p.2.1, ← Set.image_union, ← Set.image_union]
          have hU := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2
          rw [edgeUnion_cons, edgeUnion_cons] at hU
          rw [← hU, Set.union_assoc]
        have hec_12 : ∀ t : V, endCount LR t + (if t = Q1.fst.1 then 1 else 0) + (if t = Q2.fst.1 then 1 else 0) =
            if ht : p t ∧ t ≠ a' then endCount L' ⟨t, ht.1⟩ else 0 := by
          intro t; rw [hLR_p.2.2 t]
          by_cases hpt : p t
          · by_cases hta : t = a'
            · subst t; rw [dif_pos hpt, dif_neg (fun h => h.2 rfl)]
              have hR0 : endCount R ⟨a', hpt⟩ = 0 := by
                have := endCount_of_perm hperm2 a''; rw [endCount_cons_eq, if_pos hP2a] at this
                have heq' : (⟨a', hpt⟩ : {t : V // p t}) = a'' := rfl
                rw [heq']; omega
              have h1 : a' ≠ Q1.fst.1 := fun h => (hQ1s ▸ Q1.ne_ends) (Subtype.ext h.symm)
              have h2 : a' ≠ Q2.fst.1 := fun h => (hQ2s ▸ Q2.ne_ends) (Subtype.ext h.symm)
              rw [hR0, if_neg h1, if_neg h2]
            · rw [dif_pos hpt, dif_pos ⟨hpt, hta⟩, endCount_of_perm hperm, endCount_cons_eq, endCount_cons_eq]
              have hiff1 : (t = Q1.fst.1) ↔ (⟨t, hpt⟩ = P₁.fst ∨ ⟨t, hpt⟩ = P₁.snd) := by
                rw [← hQ1sup.2 ⟨t, hpt⟩, hQ1s]
                exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) hta)⟩
              have hiff2 : (t = Q2.fst.1) ↔ (⟨t, hpt⟩ = P₂.fst ∨ ⟨t, hpt⟩ = P₂.snd) := by
                rw [← hQ2sup.2 ⟨t, hpt⟩, hQ2s]
                exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) hta)⟩
              rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]; omega
          · rw [dif_neg hpt, dif_neg (fun h => hpt h.1),
              if_neg (fun h => hpt (by rw [h]; exact Q1.fst.2)),
              if_neg (fun h => hpt (by rw [h]; exact Q2.fst.2))]
        by_cases hb2 : b' ∈ w2.support
        · by_cases hb1 : b' ∈ w1.support
          · -- BOTH `w1, w2` hit `b'`! Check `Q1.fst = b'' ∧ Q2.fst = b''` vs `d'(b'') = 3`!
            by_cases hboth_end : Q1.fst = b'' ∧ Q2.fst = b''
            · -- **4-PIECE BOOK SURGERY!** `w1 : b' ⇝ a'`, `w2 : b' ⇝ a'`!
              obtain ⟨hQ1f, hQ2f⟩ := hboth_end
              let w1' : G.Walk b' a' := w1.copy (congrArg Subtype.val hQ1f) rfl
              let w2' : G.Walk a' b' := w2.reverse.copy rfl (congrArg Subtype.val hQ2f)
              have hw1'_pr := walk_copy_props w1 (congrArg Subtype.val hQ1f) rfl
              have hw2'_pr := walk_copy_props w2.reverse rfl (congrArg Subtype.val hQ2f)
              have hw2_rev_e : w2.reverse.toSubgraph.edgeSet = w2.toSubgraph.edgeSet := by
                ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
              have hw1'_e : w1'.toSubgraph.edgeSet = w1.toSubgraph.edgeSet := hw1'_pr.2.1
              have hw2'_e : w2'.toSubgraph.edgeSet = w2.toSubgraph.edgeSet := hw2'_pr.2.1.trans hw2_rev_e
              have hw1'_sub : ∀ t ∈ w1'.support, p t := fun t ht => hw1_sub t ((hw1'_pr.2.2 t).mp ht)
              have hw2'_sub : ∀ t ∈ w2'.support, p t := fun t ht =>
                hw2_sub t (by simpa [Walk.support_reverse] using (hw2'_pr.2.2 t).mp ht)
              obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail w1' (hw1'_pr.1.mpr (hw1_pr.1.mpr Q1G.isPath))
                T1 hT1_p ha'_out.2.1 (fun t h1 h2 => by
                  have hpt := (hp_def t).mp (hw1'_sub t h1)
                  simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with h | h | h | h | h <;> subst t
                  · rfl
                  · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.1; exact absurd rfl hpt.2.2.2.2
                  · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.2; exact absurd rfl hpt.2.2.2.1
                  · exact absurd rfl hpt.1
                  · exact absurd rfl hpt.2.1)
              obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail w2' (hw2'_pr.1.mpr (hw2_pr.1.mpr Q2G.isPath).reverse)
                T2' hT2'_p hb'_out.2.1 (fun t h1 h2 => by
                  have hpt := (hp_def t).mp (hw2'_sub t h1)
                  simp only [T2', Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with h | h | h | h | h <;> subst t
                  · rfl
                  · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.2; exact absurd rfl hpt.2.2.2.1
                  · exact absurd rfl hpt.2.2.1
                  · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact absurd rfl hpt.2.2.2.1; exact absurd rfl hpt.2.2.2.2
                  · exact absurd rfl hpt.2.1)
              let M3 : PathPiece G := mkP1 ha'b'
              let M4 : PathPiece G := ⟨a, b, T3, hT3_p, hab_ne⟩
              have hM3_e : M3.walk.toSubgraph.edgeSet = {s(a', b')} := by
                ext e; simp [M3, mkP1]
              have hT2_split : M3.walk.toSubgraph.edgeSet ∪ T2'.toSubgraph.edgeSet = T2.toSubgraph.edgeSet := by
                rw [hM3_e, hT2'_e, hT2_e, Set.singleton_union]
              have hM3_T2'_d : Disjoint M3.walk.toSubgraph.edgeSet T2'.toSubgraph.edgeSet := by
                rw [hM3_e, hT2'_e, Set.disjoint_left]
                rintro e rfl (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  first
                    | exact ha'_out.2.1 h1 | exact ha'_out.2.2.1 h1 | exact ha'_out.2.2.2.1 h1 | exact ha'_out.2.2.2.2 h1
                    | exact ha'_out.2.1 h2 | exact ha'_out.2.2.1 h2 | exact ha'_out.2.2.2.1 h2 | exact ha'_out.2.2.2.2 h2
                    | exact hb'_out.2.1 h1 | exact hb'_out.2.2.1 h1 | exact hb'_out.2.2.2.1 h1 | exact hb'_out.2.2.2.2 h1
                    | exact hb'_out.2.1 h2 | exact hb'_out.2.2.1 h2 | exact hb'_out.2.2.2.1 h2 | exact hb'_out.2.2.2.2 h2
              have hT2'_sub : T2'.toSubgraph.edgeSet ⊆ T2.toSubgraph.edgeSet := hT2_split ▸ Set.subset_union_right
              have hM3_sub : M3.walk.toSubgraph.edgeSet ⊆ T2.toSubgraph.edgeSet := hT2_split ▸ Set.subset_union_left
              have hw1_esub : w1.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_12 ▸ Set.subset_union_left.trans Set.subset_union_left
              have hw2_esub : w2.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_12 ▸ Set.subset_union_right.trans Set.subset_union_left
              have hLR_esub : edgeUnion LR ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_12 ▸ Set.subset_union_right
              have hec_L : ∀ t : V, endCount (M1 :: M2 :: M3 :: M4 :: LR) t =
                  (if ht : p t ∧ t ≠ a' then endCount L' ⟨t, ht.1⟩ else 0) +
                    (if t = a' then 2 else 0) + (if t = x then 1 else 0) + (if t = y then 1 else 0) + (if t = v then 2 else 0) := by
                intro t
                rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq,
                  hM1f, hM1s, hM2f, hM2s, ← hec_12 t]
                have hq1_eq : Q1.fst.1 = b' := congrArg Subtype.val hQ1f
                have hq2_eq : Q2.fst.1 = b' := congrArg Subtype.val hQ2f
                rw [hq1_eq, hq2_eq]
                simp only [M3, M4, mkP1]
                have h1 := if_or_eq_add t b' v hb'_out.2.1
                have h2 := if_or_eq_add t a' v ha'_out.2.1
                have h3 := if_or_eq_add t a' b' ha'b'_ne
                have h4 := if_or_eq_add t a b hab_ne
                have hab_xy : (if t = a then (1 : ℕ) else 0) + (if t = b then 1 else 0) =
                    (if t = x then 1 else 0) + (if t = y then 1 else 0) := by
                  rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; rfl; exact add_comm _ _
                rw [h1, h2, h3, h4, hab_xy, if_two_eq_add_one (t = a'), if_two_eq_add_one (t = v)]; omega
              refine hfinish (M1 :: M2 :: M3 :: M4 :: LR) a' ha' ⟨?_, ?_⟩
                (fun t hpt hta' => by
                  have ht5 := (hp_def t).mp hpt
                  rw [hec_L t, dif_pos ⟨hpt, hta'⟩, if_neg hta', if_neg ht5.2.2.2.1, if_neg ht5.2.2.2.2, if_neg ht5.2.1]; omega)
                (by rw [hec_L u, dif_neg (fun h => ((hp_def u).mp h.1).1 rfl)]; simp [ha'_out.1.symm, hxu.symm, hyu.symm, huv_ne])
                (by rw [hec_L v, dif_neg (fun h => ((hp_def v).mp h.1).2.1 rfl)]; simp [ha'_out.2.1.symm, hxv.symm, hyv.symm])
                (by rw [hec_L w, dif_neg (fun h => ((hp_def w).mp h.1).2.2.1 rfl)]; simp [ha'_out.2.2.1.symm, hxw.symm, hyw.symm, hvw_ne.symm])
                (by rw [hec_L x, dif_neg (fun h => ((hp_def x).mp h.1).2.2.2.1 rfl)]; simp [hx'_out.2.2.2.1.symm, hy'_out.2.2.2.1.symm, hxy_ne, hxv]
                    rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [hx'_out.2.2.2.1.symm, hy'_out.2.2.2.1.symm])
                (by rw [hec_L y, dif_neg (fun h => ((hp_def y).mp h.1).2.2.2.2 rfl)]
                    rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [hx'_out.2.2.2.2.symm, hy'_out.2.2.2.2.symm, hxy_ne.symm, hyv])
                (Or.inl (by
                  have ha'5 := (hp_def a').mp ha'
                  rw [hec_L a', dif_neg (fun h => h.2 rfl), if_pos rfl, if_neg ha'5.2.2.2.1, if_neg ha'5.2.2.2.2, if_neg ha'5.2.1]
                  exact h2.symm))
              · rw [PairwiseEdgeDisj, List.pairwise_cons]
                refine ⟨fun X hX => ?_, ?_⟩
                · rcases List.mem_cons.mp hX with rfl | hX
                  · rw [hM1e, hM2e, hw1'_e, hw2'_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
                    exact ⟨⟨h12_d, hG'_disj_K13.mono hw1_esub (hT2'_sub.trans hT2_sub)⟩,
                      ⟨(hG'_disj_K13.mono hw2_esub hT1_sub).symm, hT12_d.mono Set.Subset.rfl hT2'_sub⟩⟩
                  rcases List.mem_cons.mp hX with rfl | hX
                  · rw [hM1e, hw1'_e, Set.disjoint_union_left]
                    exact ⟨hG'_disj_K13.mono hw1_esub (hM3_sub.trans hT2_sub), hT12_d.mono Set.Subset.rfl hM3_sub⟩
                  rcases List.mem_cons.mp hX with rfl | hXR
                  · rw [hM1e, hw1'_e, Set.disjoint_union_left]
                    exact ⟨hG'_disj_K13.mono hw1_esub hT3_sub, hT13_d⟩
                  · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
                    rw [hM1e, hw1'_e, Set.disjoint_union_left]
                    exact ⟨hR1_d.symm.mono Set.Subset.rfl hXsub, (hG'_disj_K13.mono (hXsub.trans hLR_esub) hT1_sub).symm⟩
                · rw [List.pairwise_cons]
                  refine ⟨fun X hX => ?_, ?_⟩
                  · rcases List.mem_cons.mp hX with rfl | hX
                    · rw [hM2e, hw2'_e, Set.disjoint_union_left]
                      exact ⟨hG'_disj_K13.mono hw2_esub (hM3_sub.trans hT2_sub), hM3_T2'_d.symm⟩
                    rcases List.mem_cons.mp hX with rfl | hXR
                    · rw [hM2e, hw2'_e, Set.disjoint_union_left]
                      exact ⟨hG'_disj_K13.mono hw2_esub hT3_sub, hT23_d.mono hT2'_sub Set.Subset.rfl⟩
                    · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
                      rw [hM2e, hw2'_e, Set.disjoint_union_left]
                      exact ⟨hR2_d.symm.mono Set.Subset.rfl hXsub, (hG'_disj_K13.mono (hXsub.trans hLR_esub) (hT2'_sub.trans hT2_sub)).symm⟩
                  · rw [List.pairwise_cons]
                    refine ⟨fun X hX => ?_, ?_⟩
                    · rcases List.mem_cons.mp hX with rfl | hXR
                      · exact hT23_d.mono hM3_sub Set.Subset.rfl
                      · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
                        exact (hG'_disj_K13.mono (hXsub.trans hLR_esub) (hM3_sub.trans hT2_sub)).symm
                    · rw [List.pairwise_cons]
                      refine ⟨fun X hXR => ?_, hLR_p.1⟩
                      have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
                      exact (hG'_disj_K13.mono (hXsub.trans hLR_esub) hT3_sub).symm
              · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, hw1'_e, hw2'_e, ← hG_part]
                have hM4e : M4.walk.toSubgraph.edgeSet = T3.toSubgraph.edgeSet := rfl
                rw [hM4e, ← hcov_12, ← hT123_u, ← hT2_split]
                exact union_rearr_4p _ _ _ _ _ _ _
            · -- NOT both end at `b''` → at least one is internal at `b''` → `G'.degree b'' = 3` (ODD!) → `ec'(b'') = 1`!
              have hbP1 : b'' ∈ P₁.walk.support := by
                obtain ⟨z0, hz0, hzeq⟩ := (hQ1G_p.2.2.2 b').mp ((hw1_pr.2.2 b').mp hb1)
                have hz_b : z0 = b'' := Subtype.ext hzeq
                exact (hQ1sup.1 b'').mp (hz_b ▸ hz0)
              have hbP2 : b'' ∈ P₂.walk.support := by
                obtain ⟨z0, hz0, hzeq⟩ := (hQ2G_p.2.2.2 b').mp ((hw2_pr.2.2 b').mp hb2)
                have hz_b : z0 = b'' := Subtype.ext hzeq
                exact (hQ2sup.1 b'').mp (hz_b ▸ hz0)
              have hnot_both_ep : ¬((b'' = P₁.fst ∨ b'' = P₁.snd) ∧ (b'' = P₂.fst ∨ b'' = P₂.snd)) := by
                rintro ⟨h1, h2⟩
                rw [← hQ1sup.2 b'', hQ1s] at h1
                rw [← hQ2sup.2 b'', hQ2s] at h2
                have hba_ne : b'' ≠ a'' := fun h => ha'b'_ne.symm (congrArg Subtype.val h)
                exact hboth_end ⟨(h1.resolve_right hba_ne).symm, (h2.resolve_right hba_ne).symm⟩
              have hdeg_b3 : 3 ≤ G'.degree b'' := by
                have hsum := sum_incident_edges_eq_degree hcl'.1 b''
                rw [(hperm.map _).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
                  if_pos hbP1, if_pos hbP2] at hsum
                by_cases h1 : b'' = P₁.fst ∨ b'' = P₁.snd
                · have h2 : ¬(b'' = P₂.fst ∨ b'' = P₂.snd) := fun h2 => hnot_both_ep ⟨h1, h2⟩
                  rw [if_pos h1, if_neg h2] at hsum; omega
                · rw [if_neg h1] at hsum; split_ifs at hsum <;> omega
              have hdeg_ble3 : G'.degree b'' ≤ 3 := by
                have hdb := hG'_deg b''
                have hb_or : b''.1 = x' ∨ b''.1 = y' := by
                  rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact Or.inr rfl; exact Or.inl rfl
                rw [if_pos hb_or] at hdb; change G'.degree b'' = G.degree b' - 2 at hdb; have := hΔ b'; omega
              have hdb3 : G'.degree b'' = 3 := by omega
              have hecb1 : endCount L' b'' = 1 := hcl'.2.1 b'' (by rw [hdb3]; exact ⟨1, rfl⟩)
              have hsym' : (b = x ∧ b' = x' ∧ a = y ∧ a' = y') ∨ (b = y ∧ b' = y' ∧ a = x ∧ a' = x') := by
                rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
              exact hsolve_ec1 b b' a a' hsym' hb' hecb1
          · -- `b' ∉ w1.support`: swap `w1 ↔ w2` and call `h2tail`!
            exact h2tail LR Q2.fst.1 Q1.fst.1 w2 w1 hLR_p.1 (hw2_pr.1.mpr Q2G.isPath) (hw1_pr.1.mpr Q1G.isPath)
              hw2_sub hw1_sub hb1 h12_d.symm hR2_d hR1_d
              (by rw [Set.union_comm w2.toSubgraph.edgeSet w1.toSubgraph.edgeSet]; exact hcov_12)
              (fun t => by rw [← hec_12 t]; omega)
        · -- `b' ∉ w2.support`: call `h2tail` directly!
          exact h2tail LR Q1.fst.1 Q2.fst.1 w1 w2 hLR_p.1 (hw1_pr.1.mpr Q1G.isPath) (hw2_pr.1.mpr Q2G.isPath)
            hw1_sub hw2_sub hb2 h12_d hR1_d hR2_d hcov_12 hec_12
    · -- `Odd (G'.degree a'')`: `ec'(a'') = 1`!
      exact hsolve_ec1 a a' b b' hsym ha' (hcl'.2.1 a'' (Nat.not_even_iff_odd.mp hpar_a))
  -- Dispatch on `0 < G'.degree x''` vs `0 < G'.degree y''`!
  rcases hpos with hxpos | hypos
  · exact hsolve_pos x x' y y' (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((hp_def x').mpr hx'_out) ((hp_def y').mpr hy'_out) hxpos
  · exact hsolve_pos y y' x x' (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((hp_def y').mpr hy'_out) ((hp_def x').mpr hx'_out) hypos


end Erdos583.C1HCC5
