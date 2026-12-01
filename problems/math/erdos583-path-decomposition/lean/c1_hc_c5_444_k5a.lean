import C1HCC5444K5me

/-!
# HalfClean `C5_444` Part 2A: `K₅` Block Lifts (`1-out`, `2-out add`, `2-out same`)

Exports in `Erdos583.C1HCC5`:
1. `halfClean_C5_444_K5_1out`: `G.Adj x y`, `d(x) = 5, d(y) = 4`.
2. `halfClean_C5_444_K5_2out_add`: `G.Adj x y`, `d(x) = d(y) = 5`, `x' ≠ y' ∧ ¬G.Adj x' y'`.
3. `halfClean_C5_444_K5_2out_same`: `G.Adj x y`, `d(x) = d(y) = 5`, `x' = y'`.
-/

open SimpleGraph Finset
open Erdos583.C5BlockReduction Erdos583.C5CleanPair
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C1HCBase
open Erdos583.C1HCC3

namespace Erdos583.C1HCC5

set_option maxHeartbeats 400000 in
/-- **`C5_444` Case 2A (`K₅` 1-out):** `G.Adj x y`, `d(x) = 5, d(y) = 4`.
Removes `{u, v, w, y}` leaving connected `G'` with `d'(x') = 1` (ZERO `exc_full`!). -/
theorem halfClean_C5_444_K5_1out {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v)) (hNR2 : NoRule2 G B₀)
    {u v w x y : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4)
    (hxy_ne : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w)
    (hNu : G.neighborFinset u = {v, w, x, y})
    (hNv : G.neighborFinset v = {u, w, x, y})
    (hNw : G.neighborFinset w = {u, v, x, y})
    (hxy : G.Adj x y) (hdx : G.degree x = 5) (hdy : G.degree y = 4)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ z, H.degree z ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have huv_ne : u ≠ v := huv.ne; have hvw_ne : v ≠ w := hvw.ne; have hwu_ne : w ≠ u := hwu.ne
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (hNu ▸ by simp)
  have huy : G.Adj u y := (mem_neighborFinset G u y).mp (hNu ▸ by simp)
  have hvx : G.Adj v x := (mem_neighborFinset G v x).mp (hNv ▸ by simp)
  have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (hNv ▸ by simp)
  have hwx : G.Adj w x := (mem_neighborFinset G w x).mp (hNw ▸ by simp)
  have hwy : G.Adj w y := (mem_neighborFinset G w y).mp (hNw ▸ by simp)
  have hNy : G.neighborFinset y = {u, v, w, x} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h]
      · exact (mem_neighborFinset G y u).mpr huy.symm
      · exact (mem_neighborFinset G y v).mpr hvy.symm
      · exact (mem_neighborFinset G y w).mpr hwy.symm
      · exact (mem_neighborFinset G y x).mpr hxy.symm
    · rw [G.card_neighborFinset_eq_degree, hdy,
        Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm, hxu.symm]),
        Finset.card_insert_of_notMem (by simp [hvw_ne, hxv.symm]),
        Finset.card_pair hxw.symm]
  have huB : u ∈ B₀ := mem_B0_of_noRule2 hNR2 hdu huv hwu.symm hvw_ne (by rw [hdv]; decide) (by rw [hdw]; decide)
  have hvB : v ∈ B₀ := mem_B0_of_noRule2 hNR2 hdv huv.symm hvw hwu_ne.symm (by rw [hdu]; decide) (by rw [hdw]; decide)
  have hwB : w ∈ B₀ := mem_B0_of_noRule2 hNR2 hdw hwu hvw.symm huv_ne (by rw [hdu]; decide) (by rw [hdv]; decide)
  have hyB : y ∈ B₀ := mem_B0_of_noRule2 hNR2 hdy huy.symm hvy.symm huv_ne (by rw [hdu]; decide) (by rw [hdv]; decide)
  have hx_nB : x ∉ B₀ := fun h => by have := hB₀ x h; rw [hdx] at this; exact absurd this (by decide)
  -- `p z := z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ y`, `G' := G.induce p`, `x' := ⟨x, ...⟩`!
  let p : V → Prop := fun z => z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ y
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
  let : DecidableRel G'.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  let x' : {z : V // p z} := ⟨x, hxu, hxv, hxw, hxy_ne⟩
  have hbdry_x : ∀ (z t : V), p z → ¬p t → G.Adj z t → z = x := by
    intro z t hz hnt hzt
    have ht4 : t = u ∨ t = v ∨ t = w ∨ t = y := by
      dsimp [p] at hnt; push Not at hnt
      by_cases h1 : t = u; · exact Or.inl h1
      by_cases h2 : t = v; · exact Or.inr (Or.inl h2)
      by_cases h3 : t = w; · exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr (hnt h1 h2 h3)))
    rcases ht4 with ht | ht | ht | ht <;> subst t
    · have hm := hNu ▸ (mem_neighborFinset G u z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.2.1; exact absurd h hz.2.2.1; exact h; exact absurd h hz.2.2.2
    · have hm := hNv ▸ (mem_neighborFinset G v z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.1; exact absurd h hz.2.2.1; exact h; exact absurd h hz.2.2.2
    · have hm := hNw ▸ (mem_neighborFinset G w z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.1; exact absurd h hz.2.1; exact h; exact absurd h hz.2.2.2
    · have hm := hNy ▸ (mem_neighborFinset G y z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.1; exact absurd h hz.2.1; exact absurd h hz.2.2.1; exact h
  have hconn' : G'.Connected := connected_of_connected_portal hconn x'
    (fun a b hab => SimpleGraph.Adj.reachable hab)
    (fun a b hnb hab => by rw [show a = x' from Subtype.ext (hbdry_x a.1 b a.2 hnb hab)])
  have hdeg' : ∀ z : {z : V // p z}, G'.degree z = if z = x' then 1 else G.degree z.1 := by
    intro z
    by_cases hzx : z = x'
    · subst hzx; rw [if_pos rfl]
      have hbij : (G'.neighborFinset x').image Subtype.val = ((((G.neighborFinset x).erase u).erase v).erase w).erase y := by
        ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨a.2.2.2.2, a.2.2.2.1, a.2.2.1, a.2.1, ha⟩
        · rintro ⟨hty, htw, htv, htu, hxt⟩; exact ⟨⟨t, htu, htv, htw, hty⟩, hxt, rfl⟩
      have hu_m : u ∈ G.neighborFinset x := (mem_neighborFinset G x u).mpr hux.symm
      have hv_m : v ∈ (G.neighborFinset x).erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, (mem_neighborFinset G x v).mpr hvx.symm⟩
      have hw_m : w ∈ ((G.neighborFinset x).erase u).erase v :=
        Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_erase.mpr ⟨hwu_ne, (mem_neighborFinset G x w).mpr hwx.symm⟩⟩
      have hy_m : y ∈ (((G.neighborFinset x).erase u).erase v).erase w :=
        Finset.mem_erase.mpr ⟨hyw, Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, (mem_neighborFinset G x y).mpr hxy⟩⟩⟩
      rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        Finset.card_erase_of_mem hy_m, Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hv_m,
        Finset.card_erase_of_mem hu_m, G.card_neighborFinset_eq_degree, hdx]
    · rw [if_neg hzx]
      have hbij : (G'.neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext t; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hzt
          have hpt : p t := by by_contra hnt; exact hzx (Subtype.ext (hbdry_x z.1 t z.2 hnt hzt))
          exact ⟨⟨t, hpt⟩, hzt, rfl⟩
      rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        G.card_neighborFinset_eq_degree]
  have hΔ' : ∀ z, G'.degree z ≤ 5 := fun z => by
    rw [hdeg' z]; split_ifs
    · omega
    · exact hΔ z.1
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨u, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => by
    simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hne : z ≠ x' := fun h => hx_nB (by subst h; exact hz)
    rw [hdeg' z, if_neg hne]; exact hB₀ z.1 hz
  have hnot_exc : ¬(IsExcGraph G' ∧ ∀ z, Even (G'.degree z) → z ∈ B₀') := by
    rintro ⟨hexc, _⟩
    have hd1 : G'.degree x' = 1 := by rw [hdeg' x', if_pos rfl]
    rcases hexc with hK3 | hK5 | hK5me
    · have := isK3_degree hK3 x'; omega
    · have := isK5_degree hK5 x'; omega
    · obtain ⟨hc5, o₁, o₂, ho, hno, hfull⟩ := hK5me
      have := isK5MinusE_degree hc5 ho hno hfull x'; split_ifs at this <;> omega
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).1 hnot_exc
  have hB0_card : B₀.card = B₀'.card + 4 := by
    let S' : Finset V := B₀'.image Subtype.val
    have hB0_eq : B₀ = S' ∪ {u, v, w, y} := by
      ext z; simp only [S', B₀', Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases h1 : z = u; · exact Or.inr (Or.inl h1)
        by_cases h2 : z = v; · exact Or.inr (Or.inr (Or.inl h2))
        by_cases h3 : z = w; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        by_cases h4 : z = y; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
        exact Or.inl ⟨⟨z, h1, h2, h3, h4⟩, hz, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | (rfl | rfl | rfl | rfl)); exact ha; exact huB; exact hvB; exact hwB; exact hyB
    have hd : Disjoint S' ({u, v, w, y} : Finset V) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [S', Finset.mem_image] at h1; obtain ⟨a, _, rfl⟩ := h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h | h; exact a.2.1 h; exact a.2.2.1 h; exact a.2.2.2.1 h; exact a.2.2.2.2 h
    rw [hB0_eq, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm, hyu.symm]),
      Finset.card_insert_of_notMem (by simp [hvw_ne, hyv.symm]),
      Finset.card_pair hyw.symm]
  -- Partition `G.edgeSet` into `G'` and `K10`!
  let K10 : Set (Sym2 V) := {s(x, v), s(v, u), s(u, y), s(y, w), s(v, y), s(y, x), s(x, u), s(u, w), s(x, w), s(w, v)}
  have hG_part : (Sym2.map Subtype.val '' G'.edgeSet) ∪ K10 = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, Set.mem_image, SimpleGraph.mem_edgeSet, K10, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨e', he', hmap⟩ | hK)
      · induction e' using Sym2.ind with | _ a' b' =>
        simp only [SimpleGraph.mem_edgeSet] at he'
        have hm : s(a'.1, b'.1) = s(a, b) := hmap
        rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he'; exact he'.symm
      · rcases hK with h | h | h | h | h | h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]) <;>
          first
            | exact hvx | exact hvx.symm | exact huv | exact huv.symm | exact huy | exact huy.symm
            | exact hwy | exact hwy.symm | exact hvy | exact hvy.symm | exact hxy | exact hxy.symm
            | exact hux | exact hux.symm | exact hwu | exact hwu.symm | exact hwx | exact hwx.symm
            | exact hvw | exact hvw.symm
    · intro hab
      by_cases hpa : p a
      · by_cases hpb : p b
        · exact Or.inl ⟨s(⟨a, hpa⟩, ⟨b, hpb⟩), hab, rfl⟩
        · have hax : a = x := hbdry_x a b hpa hpb hab; subst a
          have hb4 : b = u ∨ b = v ∨ b = w ∨ b = y := by
            dsimp [p] at hpb; push Not at hpb
            by_cases h1 : b = u; exact Or.inl h1; by_cases h2 : b = v; exact Or.inr (Or.inl h2)
            by_cases h3 : b = w; exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr (hpb h1 h2 h3)))
          rcases hb4 with hb | hb | hb | hb <;> rw [hb] <;> simp [Sym2.eq_swap]
      · by_cases hpb : p b
        · have hbx : b = x := hbdry_x b a hpb hpa hab.symm; subst b
          have ha4 : a = u ∨ a = v ∨ a = w ∨ a = y := by
            dsimp [p] at hpa; push Not at hpa
            by_cases h1 : a = u; exact Or.inl h1; by_cases h2 : a = v; exact Or.inr (Or.inl h2)
            by_cases h3 : a = w; exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr (hpa h1 h2 h3)))
          rcases ha4 with ha | ha | ha | ha <;> rw [ha] <;> simp [Sym2.eq_swap]
        · have ha4 : a = u ∨ a = v ∨ a = w ∨ a = y := by
            dsimp [p] at hpa; push Not at hpa
            by_cases h1 : a = u; exact Or.inl h1; by_cases h2 : a = v; exact Or.inr (Or.inl h2)
            by_cases h3 : a = w; exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr (hpa h1 h2 h3)))
          have hb4 : b = u ∨ b = v ∨ b = w ∨ b = y := by
            dsimp [p] at hpb; push Not at hpb
            by_cases h1 : b = u; exact Or.inl h1; by_cases h2 : b = v; exact Or.inr (Or.inl h2)
            by_cases h3 : b = w; exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr (hpb h1 h2 h3)))
          rcases ha4 with ha | ha | ha | ha <;> rcases hb4 with hb | hb | hb | hb <;>
            (rw [ha, hb] at hab ⊢; first | exact absurd rfl (G.ne_of_adj hab) | simp [Sym2.eq_swap])
  have hG'_disj_K10 : Disjoint (Sym2.map Subtype.val '' G'.edgeSet) K10 := by
    rw [Set.disjoint_left]; rintro e ⟨e', _, rfl⟩ hK
    induction e' using Sym2.ind with | _ a' b' =>
    simp only [K10, Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    have ha' := a'.2; have hb' := b'.2
    rcases hK with h | h | h | h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact ha'.1 h1 | exact ha'.2.1 h1 | exact ha'.2.2.1 h1 | exact ha'.2.2.2 h1
        | exact hb'.1 h2 | exact hb'.2.1 h2 | exact hb'.2.2.1 h2 | exact hb'.2.2.2 h2
        | exact ha'.1 h2 | exact ha'.2.1 h2 | exact ha'.2.2.1 h2 | exact ha'.2.2.2 h2
        | exact hb'.1 h1 | exact hb'.2.1 h1 | exact hb'.2.2.1 h1 | exact hb'.2.2.2 h1
  -- The 3 explicit walks covering `K10`:
  let T1 : G.Walk x w := Walk.cons hvx.symm (Walk.cons huv.symm (Walk.cons huy (Walk.cons hwy.symm Walk.nil)))
  let T2 : G.Walk v w := Walk.cons hvy (Walk.cons hxy.symm (Walk.cons hux.symm (Walk.cons hwu.symm Walk.nil)))
  let T3 : G.Walk x v := Walk.cons hwx.symm (Walk.cons hvw.symm Walk.nil)
  have hT1_p : T1.IsPath := Walk.IsPath.mk' (by simp [T1, hxv, hxu, hxy_ne, hxw, huv_ne.symm, hyv.symm, hvw_ne, hyu.symm, hwu_ne.symm, hyw])
  have hT2_p : T2.IsPath := Walk.IsPath.mk' (by simp [T2, hyv.symm, hxv.symm, huv_ne.symm, hvw_ne, hxy_ne.symm, hyu, hyw, hxu, hxw, hwu_ne.symm])
  have hT3_p : T3.IsPath := Walk.IsPath.mk' (by simp [T3, hxw, hxv, hvw_ne.symm])
  have hT1_e : T1.toSubgraph.edgeSet = {s(x, v), s(v, u), s(u, y), s(y, w)} := by
    ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT2_e : T2.toSubgraph.edgeSet = {s(v, y), s(y, x), s(x, u), s(u, w)} := by
    ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT3_e : T3.toSubgraph.edgeSet = {s(x, w), s(w, v)} := by
    ext e; simp only [T3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
    rw [hT1_e, hT2_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
  have hT13_d : Disjoint T1.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
    rw [hT1_e, hT3_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
  have hT23_d : Disjoint T2.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
    rw [hT2_e, hT3_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
  have hT123_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet ∪ T3.toSubgraph.edgeSet = K10 := by
    rw [hT1_e, hT2_e, hT3_e]; ext e; simp only [K10, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  -- Extract unique piece `P` ending at `x'` in `L'`!
  have hecx' : endCount L' x' = 1 := hcl'.2.1 x' (by rw [hdeg' x', if_pos rfl]; exact odd_one)
  obtain ⟨P, R, hperm, hPx'⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount L' x')
  obtain ⟨Q, hQs, hQe, hQsup⟩ := orient_snd P x' hPx'
  have hpd' : PairwiseEdgeDisj (P :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
  rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
  have hsubG' : ∀ a b : {z : V // p z}, G'.Adj a b → G.Adj a.1 b.1 := fun _ _ h => h
  have hLR_p := liftSub_list_props hsubG' R hpd'.2
  let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
  have hQG_p := liftSub_piece_props hsubG' Q
  let QG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q
  let wQ : G.Walk Q.fst.1 x := QG.walk.copy rfl (congrArg Subtype.val hQs)
  have hwQ_pr := walk_copy_props QG.walk rfl (congrArg Subtype.val hQs)
  have hwQ_e : wQ.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet :=
    hwQ_pr.2.1.trans (hQG_p.2.2.1.trans (congrArg _ hQe))
  have hwQ_sub : ∀ z ∈ wQ.support, p z := fun z hz => by
    obtain ⟨a, _, rfl⟩ := (hQG_p.2.2.2 z).mp ((hwQ_pr.2.2 z).mp hz); exact a.2
  obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail wQ (hwQ_pr.1.mpr QG.isPath) T1 hT1_p hxw (fun z h1 h2 => by
      have hpz := hwQ_sub z h1
      simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h | h <;> subst z
      · rfl
      · exact absurd rfl hpz.2.1
      · exact absurd rfl hpz.1
      · exact absurd rfl hpz.2.2.2
      · exact absurd rfl hpz.2.2.1)
  let M2 : PathPiece G := ⟨v, w, T2, hT2_p, hvw_ne⟩
  let M3 : PathPiece G := ⟨x, v, T3, hT3_p, hxv⟩
  have hP_sub : P.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet P.walk ((Walk.mem_edges_toSubgraph _).mp he)
  have hR_sub : edgeUnion R ⊆ G'.edgeSet := fun e he => by
    obtain ⟨X, _, heX⟩ := Set.mem_iUnion₂.mp he; exact Walk.edges_subset_edgeSet X.walk ((Walk.mem_edges_toSubgraph _).mp heX)
  have hU_PR : P.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
    have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2; rw [edgeUnion_cons] at this; exact this
  have hPR_d : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion R) := by
    rw [Set.disjoint_left]; intro e h1 h2; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp h2
    exact Set.disjoint_left.mp (hpd'.1 X hXR) h1 heX
  have himg_disj : ∀ S1 S2 : Set (Sym2 {z : V // p z}), Disjoint S1 S2 →
      Disjoint (Sym2.map Subtype.val '' S1) (Sym2.map Subtype.val '' S2) := fun S1 S2 hd =>
    Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hd
  have hS_T : ∀ (S : Set (Sym2 {z : V // p z})) (T : Set (Sym2 V)), S ⊆ G'.edgeSet → T ⊆ K10 →
      Disjoint (Sym2.map Subtype.val '' S) T := fun S T hS hT => hG'_disj_K10.mono (Set.image_mono hS) hT
  have hT1_sub : T1.toSubgraph.edgeSet ⊆ K10 := hT123_u ▸ Set.subset_union_left.trans Set.subset_union_left
  have hT2_sub : T2.toSubgraph.edgeSet ⊆ K10 := hT123_u ▸ Set.subset_union_right.trans Set.subset_union_left
  have hT3_sub : T3.toSubgraph.edgeSet ⊆ K10 := hT123_u ▸ Set.subset_union_right
  have hec_L : ∀ z : V, endCount (M1 :: M2 :: M3 :: LR) z =
      (if hz : p z ∧ z ≠ x then endCount L' ⟨z, hz.1⟩ else 0) +
        (if z = x then 1 else 0) + (if z = v then 2 else 0) + (if z = w then 2 else 0) := by
    intro z
    rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hLR_p.2.2 z]
    simp only [M2, M3]
    have h1 := if_or_eq_add z Q.fst.1 w Q.fst.2.2.2.1
    have h2 := if_or_eq_add z v w hvw_ne
    have h3 := if_or_eq_add z x v hxv
    rw [if_two_eq_add_one (z = v), if_two_eq_add_one (z = w)]
    by_cases hpz : p z
    · by_cases hzx : z = x
      · subst z; rw [dif_pos hpz, dif_neg (fun h => h.2 rfl)]
        have hR0 : endCount R ⟨x, hpz⟩ = 0 := by
          have := endCount_of_perm hperm x'; rw [endCount_cons_eq, if_pos hPx'] at this
          have heq' : (⟨x, hpz⟩ : {z : V // p z}) = x' := rfl
          rw [heq']; omega
        have hQf_nx : x ≠ Q.fst.1 := fun h => (hQs ▸ Q.ne_ends) (Subtype.ext h.symm)
        rw [h1, h2, h3, hR0, if_neg hQf_nx]; omega
      · rw [dif_pos hpz, dif_pos ⟨hpz, hzx⟩, endCount_of_perm hperm, endCount_cons_eq]
        have hiff : (z = Q.fst.1) ↔ (⟨z, hpz⟩ = P.fst ∨ ⟨z, hpz⟩ = P.snd) := by
          rw [← hQsup.2 ⟨z, hpz⟩, hQs]
          exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) hzx)⟩
        rw [h1, h2, h3, if_congr hiff rfl rfl]; omega
    · have hQf_nz : z ≠ Q.fst.1 := fun h => hpz (by rw [h]; exact Q.fst.2)
      rw [dif_neg hpz, dif_neg (fun h => hpz h.1), h1, h2, h3, if_neg hQf_nz]; omega
  refine ⟨M1 :: M2 :: M3 :: LR, ⟨⟨?_, ?_⟩, fun z hodd => ?_, fun z hev => ?_⟩, ?_⟩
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
    change (Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet ∪ T1.toSubgraph.edgeSet) ∪
      (T2.toSubgraph.edgeSet ∪ (T3.toSubgraph.edgeSet ∪ Sym2.map Subtype.val '' edgeUnion R)) = G.edgeSet
    rw [← hG_part, ← hU_PR, ← hT123_u, Set.image_union]; exact union_rearr_a _ _ _ _ _
  · rw [hec_L z]
    by_cases hzu : z = u; · subst hzu; rw [hdu] at hodd; exact absurd hodd (by decide)
    by_cases hzv : z = v; · subst hzv; rw [hdv] at hodd; exact absurd hodd (by decide)
    by_cases hzw : z = w; · subst hzw; rw [hdw] at hodd; exact absurd hodd (by decide)
    by_cases hzy : z = y; · subst hzy; rw [hdy] at hodd; exact absurd hodd (by decide)
    have hpz : p z := ⟨hzu, hzv, hzw, hzy⟩
    by_cases hzx : z = x; · subst hzx; simp [hpz, hxv, hxw]
    rw [dif_pos ⟨hpz, hzx⟩, if_neg hzx, if_neg hzv, if_neg hzw, add_zero, add_zero, add_zero]
    have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzx (congrArg Subtype.val h))]
    exact hcl'.2.1 ⟨z, hpz⟩ (hd_eq ▸ hodd)
  · rw [hec_L z]
    by_cases hzu : z = u; · subst hzu; simp [p, hxu.symm, huv_ne, hwu_ne.symm]
    by_cases hzv : z = v; · subst hzv; simp [p, hxv.symm, hvw_ne]
    by_cases hzw : z = w; · subst hzw; simp [p, hxw.symm, hvw_ne.symm]
    by_cases hzy : z = y; · subst hzy; simp [p, hxy_ne.symm, hyv, hyw]
    have hpz : p z := ⟨hzu, hzv, hzw, hzy⟩
    by_cases hzx : z = x; · subst hzx; rw [hdx] at hev; exact absurd hev (by decide)
    rw [dif_pos ⟨hpz, hzx⟩, if_neg hzx, if_neg hzv, if_neg hzw, add_zero, add_zero, add_zero]
    have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzx (congrArg Subtype.val h))]
    exact hcl'.2.2 ⟨z, hpz⟩ (hd_eq ▸ hev)
  · have hsub : B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: LR) ⊆
        (B₀' ∩ evenSupport G' L').image Subtype.val ∪ {v, w} := by
      intro z hz
      simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨hzB, _, hec_pos⟩
      rw [hec_L z] at hec_pos
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, evenSupport, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases hzu : z = u; · subst hzu; simp [p, hxu.symm, huv_ne, hwu_ne.symm] at hec_pos
      by_cases hzv : z = v; · exact Or.inr (Or.inl hzv)
      by_cases hzw : z = w; · exact Or.inr (Or.inr hzw)
      by_cases hzy : z = y; · subst hzy; simp [p, hxy_ne.symm, hyv, hyw] at hec_pos
      by_cases hzx : z = x; · exact absurd (hzx ▸ hzB) hx_nB
      have hpz : p z := ⟨hzu, hzv, hzw, hzy⟩
      rw [dif_pos ⟨hpz, hzx⟩, if_neg hzx, if_neg hzv, if_neg hzw, add_zero, add_zero, add_zero] at hec_pos
      have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzx (congrArg Subtype.val h))]
      exact Or.inl ⟨⟨z, hpz⟩, ⟨by simpa [B₀'] using hzB, ⟨hd_eq ▸ hB₀ z hzB, hec_pos⟩⟩, rfl⟩
    have hc1 : (B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: LR)).card ≤ (B₀' ∩ evenSupport G' L').card + 2 := by
      calc (B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: LR)).card
          ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val ∪ {v, w}).card := Finset.card_le_card hsub
        _ ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val).card + ({v, w} : Finset V).card := Finset.card_union_le _ _
        _ = (B₀' ∩ evenSupport G' L').card + 2 := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_pair hvw_ne]
    omega

set_option maxHeartbeats 400000 in
/-- **`C5_444` Case 2B.1 (`K₅` 2-out, `x' ≠ y' ∧ ¬G.Adj x' y'`):**
Replaces `{u, v, w, x, y}` by edge `s(x'', y'')`, calls `lift_sub_plus_edge`, and wins even with `sl = 1`! -/
theorem halfClean_C5_444_K5_2out_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v)) (hNR2 : NoRule2 G B₀)
    {u v w x y x' y' : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4)
    (hxy_ne : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w)
    (hNu : G.neighborFinset u = {v, w, x, y})
    (hNv : G.neighborFinset v = {u, w, x, y})
    (hNw : G.neighborFinset w = {u, v, x, y})
    (hxy : G.Adj x y) (hNx : G.neighborFinset x = {u, v, w, y, x'})
    (hNy : G.neighborFinset y = {u, v, w, x, y'})
    (hx'_out : x' ≠ u ∧ x' ≠ v ∧ x' ≠ w ∧ x' ≠ x ∧ x' ≠ y)
    (hy'_out : y' ≠ u ∧ y' ≠ v ∧ y' ≠ w ∧ y' ≠ x ∧ y' ≠ y)
    (hx'y'_ne : x' ≠ y') (hnx'y' : ¬G.Adj x' y')
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ z, H.degree z ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have huv_ne : u ≠ v := huv.ne; have hvw_ne : v ≠ w := hvw.ne; have hwu_ne : w ≠ u := hwu.ne
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (hNu ▸ by simp)
  have huy : G.Adj u y := (mem_neighborFinset G u y).mp (hNu ▸ by simp)
  have hvx : G.Adj v x := (mem_neighborFinset G v x).mp (hNv ▸ by simp)
  have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (hNv ▸ by simp)
  have hwx : G.Adj w x := (mem_neighborFinset G w x).mp (hNw ▸ by simp)
  have hwy : G.Adj w y := (mem_neighborFinset G w y).mp (hNw ▸ by simp)
  have hxx' : G.Adj x x' := (mem_neighborFinset G x x').mp (hNx ▸ by simp)
  have hyy' : G.Adj y y' := (mem_neighborFinset G y y').mp (hNy ▸ by simp)
  have hdx : G.degree x = 5 := by
    rw [← G.card_neighborFinset_eq_degree, hNx,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm, hyu.symm, hx'_out.1.symm]),
      Finset.card_insert_of_notMem (by simp [hvw_ne, hyv.symm, hx'_out.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [hyw.symm, hx'_out.2.2.1.symm]),
      Finset.card_pair hx'_out.2.2.2.2.symm]
  have hdy : G.degree y = 5 := by
    rw [← G.card_neighborFinset_eq_degree, hNy,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm, hxu.symm, hy'_out.1.symm]),
      Finset.card_insert_of_notMem (by simp [hvw_ne, hxv.symm, hy'_out.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [hxw.symm, hy'_out.2.2.1.symm]),
      Finset.card_pair hy'_out.2.2.2.1.symm]
  have huB : u ∈ B₀ := mem_B0_of_noRule2 hNR2 hdu huv hwu.symm hvw_ne (by rw [hdv]; decide) (by rw [hdw]; decide)
  have hvB : v ∈ B₀ := mem_B0_of_noRule2 hNR2 hdv huv.symm hvw hwu_ne.symm (by rw [hdu]; decide) (by rw [hdw]; decide)
  have hwB : w ∈ B₀ := mem_B0_of_noRule2 hNR2 hdw hwu hvw.symm huv_ne (by rw [hdu]; decide) (by rw [hdv]; decide)
  have hx_nB : x ∉ B₀ := fun h => by have := hB₀ x h; rw [hdx] at this; exact absurd this (by decide)
  have hy_nB : y ∉ B₀ := fun h => by have := hB₀ y h; rw [hdy] at this; exact absurd this (by decide)
  -- `p z := z ∉ {u, v, w, x, y}` and `G' := (G - K₅) + s(x'', y'')`!
  let p : V → Prop := fun z => z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ x ∧ z ≠ y
  let x'' : {z : V // p z} := ⟨x', hx'_out⟩
  let y'' : {z : V // p z} := ⟨y', hy'_out⟩
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun a b => G.Adj a.1 b.1 ∨ s(a, b) = s(x'', y'')
      symm := ⟨fun a b h => h.elim (fun hG => Or.inl hG.symm) (fun he => Or.inr (by rw [Sym2.eq_swap]; exact he))⟩
      loopless := ⟨fun a h => h.elim (fun hG => G.ne_of_adj hG rfl) (fun he => by
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hx'y'_ne (congrArg Subtype.val (h1.symm.trans h2))
        · exact hx'y'_ne.symm (congrArg Subtype.val (h1.symm.trans h2)))⟩ }
  let : DecidableRel G'.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1 ∨ s(a, b) = s(x'', y'')))
  have hbdry : ∀ (z t : V), p z → ¬p t → G.Adj z t → (z = x' ∧ t = x) ∨ (z = y' ∧ t = y) := by
    intro z t hz hnt hzt
    have ht5 : t = u ∨ t = v ∨ t = w ∨ t = x ∨ t = y := by
      dsimp [p] at hnt; push Not at hnt
      by_cases h1 : t = u; exact Or.inl h1; by_cases h2 : t = v; exact Or.inr (Or.inl h2)
      by_cases h3 : t = w; exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : t = x; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      exact Or.inr (Or.inr (Or.inr (Or.inr (hnt h1 h2 h3 h4))))
    rcases ht5 with ht | ht | ht | ht | ht <;> subst t
    · have hm := hNu ▸ (mem_neighborFinset G u z).mpr hzt.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.2.1; exact absurd h hz.2.2.1; exact absurd h hz.2.2.2.1; exact absurd h hz.2.2.2.2
    · have hm := hNv ▸ (mem_neighborFinset G v z).mpr hzt.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.1; exact absurd h hz.2.2.1; exact absurd h hz.2.2.2.1; exact absurd h hz.2.2.2.2
    · have hm := hNw ▸ (mem_neighborFinset G w z).mpr hzt.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.1; exact absurd h hz.2.1; exact absurd h hz.2.2.2.1; exact absurd h hz.2.2.2.2
    · have hm := hNx ▸ (mem_neighborFinset G x z).mpr hzt.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h
      · exact absurd h hz.1
      · exact absurd h hz.2.1
      · exact absurd h hz.2.2.1
      · exact absurd h hz.2.2.2.2
      · exact Or.inl ⟨h, rfl⟩
    · have hm := hNy ▸ (mem_neighborFinset G y z).mpr hzt.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h
      · exact absurd h hz.1
      · exact absurd h hz.2.1
      · exact absurd h hz.2.2.1
      · exact absurd h hz.2.2.2.1
      · exact Or.inr ⟨h, rfl⟩
  have hx'y'_adj : G'.Adj x'' y'' := Or.inr rfl
  have hconn' : G'.Connected := connected_of_connected_portal hconn x''
    (fun a b hab => SimpleGraph.Adj.reachable (Or.inl hab))
    (fun a b hnb hab => by
      rcases hbdry a.1 b a.2 hnb hab with ⟨hx, _⟩ | ⟨hy, _⟩
      · rw [show a = x'' from Subtype.ext hx]
      · rw [show a = y'' from Subtype.ext hy]; exact SimpleGraph.Adj.reachable hx'y'_adj.symm)
  have hdeg' : ∀ z : {z : V // p z}, G'.degree z = G.degree z.1 := by
    intro z
    by_cases hzx : z = x''
    · subst hzx
      have hbij : ((G'.neighborFinset x'').erase y'').image Subtype.val = (G.neighborFinset x').erase x := by
        ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨a, ⟨hay, ha⟩, rfl⟩
          refine ⟨a.2.2.2.2.1, ?_⟩
          rcases ha with hG | he
          · exact hG
          · exfalso; rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hay h2
            · exact hx'y'_ne (congrArg Subtype.val h1)
        · rintro ⟨htx, hx't⟩
          have hpt : p t := by
            by_contra hnt; rcases hbdry x' t hx'_out hnt hx't with ⟨_, hx⟩ | ⟨hy, _⟩
            · exact htx hx
            · exact hx'y'_ne hy
          have hty : t ≠ y' := fun h => hnx'y' (h ▸ hx't)
          exact ⟨⟨t, hpt⟩, ⟨fun h => hty (congrArg Subtype.val h), Or.inl hx't⟩, rfl⟩
      have hy_in : y'' ∈ G'.neighborFinset x'' := (mem_neighborFinset G' x'' y'').mpr hx'y'_adj
      have hx_in : x ∈ G.neighborFinset x' := (mem_neighborFinset G x' x).mpr hxx'.symm
      have hcard := congrArg Finset.card hbij
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hy_in,
        G'.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx_in, G.card_neighborFinset_eq_degree] at hcard
      have h1 : 1 ≤ G'.degree x'' := by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y'', hy_in⟩
      have h2 : 1 ≤ G.degree x' := by rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x, hx_in⟩
      change G'.degree x'' = G.degree x'; omega
    · by_cases hzy : z = y''
      · subst hzy
        have hbij : ((G'.neighborFinset y'').erase x'').image Subtype.val = (G.neighborFinset y').erase y := by
          ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
          constructor
          · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
            refine ⟨a.2.2.2.2.2, ?_⟩
            rcases ha with hG | he
            · exact hG
            · exfalso; rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hx'y'_ne.symm (congrArg Subtype.val h1)
              · exact hax h2
          · rintro ⟨hty, hy't⟩
            have hpt : p t := by
              by_contra hnt; rcases hbdry y' t hy'_out hnt hy't with ⟨hx, _⟩ | ⟨_, hy⟩
              · exact hx'y'_ne.symm hx
              · exact hty hy
            have htx : t ≠ x' := fun h => hnx'y' (h ▸ hy't).symm
            exact ⟨⟨t, hpt⟩, ⟨fun h => htx (congrArg Subtype.val h), Or.inl hy't⟩, rfl⟩
        have hx_in : x'' ∈ G'.neighborFinset y'' := (mem_neighborFinset G' y'' x'').mpr hx'y'_adj.symm
        have hy_in : y ∈ G.neighborFinset y' := (mem_neighborFinset G y' y).mpr hyy'.symm
        have hcard := congrArg Finset.card hbij
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hx_in,
          G'.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hy_in, G.card_neighborFinset_eq_degree] at hcard
        have h1 : 1 ≤ G'.degree y'' := by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x'', hx_in⟩
        have h2 : 1 ≤ G.degree y' := by rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, hy_in⟩
        change G'.degree y'' = G.degree y'; omega
      · have hbij : (G'.neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
          ext t; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨a, ha, rfl⟩
            rcases ha with hG | he
            · exact hG
            · exfalso; rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩; exact hzx h1; exact hzy h1
          · intro hzt
            have hpt : p t := by
              by_contra hnt; rcases hbdry z.1 t z.2 hnt hzt with ⟨hx, _⟩ | ⟨hy, _⟩
              · exact hzx (Subtype.ext hx)
              · exact hzy (Subtype.ext hy)
            exact ⟨⟨t, hpt⟩, Or.inl hzt, rfl⟩
        rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
          G.card_neighborFinset_eq_degree]
  have hΔ' : ∀ z, G'.degree z ≤ 5 := fun z => by rw [hdeg' z]; exact hΔ z.1
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨u, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => by
    rw [hdeg' z]; exact hB₀ z.1 (by simpa [B₀'] using hz)
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).2
  have hB0_card : B₀.card = B₀'.card + 3 := by
    let S' : Finset V := B₀'.image Subtype.val
    have hB0_eq : B₀ = S' ∪ {u, v, w} := by
      ext z; simp only [S', B₀', Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases h1 : z = u; · exact Or.inr (Or.inl h1)
        by_cases h2 : z = v; · exact Or.inr (Or.inr (Or.inl h2))
        by_cases h3 : z = w; · exact Or.inr (Or.inr (Or.inr h3))
        by_cases h4 : z = x; · exact absurd (h4 ▸ hz) hx_nB
        by_cases h5 : z = y; · exact absurd (h5 ▸ hz) hy_nB
        exact Or.inl ⟨⟨z, h1, h2, h3, h4, h5⟩, hz, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | (rfl | rfl | rfl)); exact ha; exact huB; exact hvB; exact hwB
    have hd : Disjoint S' ({u, v, w} : Finset V) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [S', Finset.mem_image] at h1; obtain ⟨a, _, rfl⟩ := h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h; exact a.2.1 h; exact a.2.2.1 h; exact a.2.2.2.1 h
    rw [hB0_eq, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]), Finset.card_pair hvw_ne]
  -- Partition `G.edgeSet` into `Gsub` and `K12`!
  let K12 : Set (Sym2 V) := {s(x', x), s(x, u), s(u, v), s(v, y), s(y, y'),
    s(v, x), s(x, w), s(w, u), s(u, y), s(x, y), s(y, w), s(w, v)}
  let Gsub : Set (Sym2 V) := {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ z ∈ e, p z}
  have hG_part : Gsub ∪ K12 = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, Gsub, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, K12, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.mem_iff]
    constructor
    · rintro (⟨hab, _⟩ | hK)
      · exact hab
      · rcases hK with h | h | h | h | h | h | h | h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]) <;>
          first
            | exact hxx' | exact hxx'.symm | exact hux | exact hux.symm | exact huv | exact huv.symm
            | exact hvy | exact hvy.symm | exact hyy' | exact hyy'.symm | exact hvx | exact hvx.symm
            | exact hwx | exact hwx.symm | exact hwu | exact hwu.symm | exact huy | exact huy.symm
            | exact hxy | exact hxy.symm | exact hwy | exact hwy.symm | exact hvw | exact hvw.symm
    · intro hab
      by_cases hpa : p a
      · by_cases hpb : p b
        · exact Or.inl ⟨hab, fun z hz => hz.elim (fun h => h ▸ hpa) (fun h => h ▸ hpb)⟩
        · rcases hbdry a b hpa hpb hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb]; simp)
      · by_cases hpb : p b
        · rcases hbdry b a hpb hpa hab.symm with ⟨hb, ha⟩ | ⟨hb, ha⟩ <;> (rw [ha, hb]; simp [Sym2.eq_swap])
        · have ha5 : a = u ∨ a = v ∨ a = w ∨ a = x ∨ a = y := by
            dsimp [p] at hpa; push Not at hpa
            by_cases h1 : a = u; exact Or.inl h1; by_cases h2 : a = v; exact Or.inr (Or.inl h2)
            by_cases h3 : a = w; exact Or.inr (Or.inr (Or.inl h3))
            by_cases h4 : a = x; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            exact Or.inr (Or.inr (Or.inr (Or.inr (hpa h1 h2 h3 h4))))
          have hb5 : b = u ∨ b = v ∨ b = w ∨ b = x ∨ b = y := by
            dsimp [p] at hpb; push Not at hpb
            by_cases h1 : b = u; exact Or.inl h1; by_cases h2 : b = v; exact Or.inr (Or.inl h2)
            by_cases h3 : b = w; exact Or.inr (Or.inr (Or.inl h3))
            by_cases h4 : b = x; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            exact Or.inr (Or.inr (Or.inr (Or.inr (hpb h1 h2 h3 h4))))
          rcases ha5 with ha | ha | ha | ha | ha <;> rcases hb5 with hb | hb | hb | hb | hb <;>
            (rw [ha, hb] at hab ⊢; first | exact absurd rfl (G.ne_of_adj hab) | simp [Sym2.eq_swap])
  have hGsub_disj_K12 : Disjoint Gsub K12 := by
    rw [Set.disjoint_left]; rintro e ⟨_, hp⟩ hK
    simp only [K12, Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hp x (by simp)).2.2.2.1 rfl
    · exact (hp x (by simp)).2.2.2.1 rfl
    · exact (hp u (by simp)).1 rfl
    · exact (hp v (by simp)).2.1 rfl
    · exact (hp y (by simp)).2.2.2.2 rfl
    · exact (hp v (by simp)).2.1 rfl
    · exact (hp x (by simp)).2.2.2.1 rfl
    · exact (hp w (by simp)).2.2.1 rfl
    · exact (hp u (by simp)).1 rfl
    · exact (hp x (by simp)).2.2.2.1 rfl
    · exact (hp y (by simp)).2.2.2.2 rfl
    · exact (hp w (by simp)).2.2.1 rfl
  -- Lift `L'` via `lift_sub_plus_edge` and apply the 1-shot 3-path surgery!
  obtain ⟨LR, pA, pB, wA, wB, hpdLR, hwA_p, hwB_p, hwA_sub, hwB_sub, hwAB_v, hwAB_e, hLR_A, hLR_B, hcov, hec_eq⟩ :=
    lift_sub_plus_edge hnx'y' (fun _ _ => Iff.rfl) hcl'.1
  have hpAB_ne : pA ≠ pB := fun h => hwAB_v pA (Walk.start_mem_support wA) (h ▸ Walk.end_mem_support wB)
  have hLR_sub : edgeUnion LR ⊆ Gsub := by dsimp only [Gsub]; rw [← hcov]; exact Set.subset_union_left.trans Set.subset_union_left
  have hwA_esub : wA.toSubgraph.edgeSet ⊆ Gsub := by dsimp only [Gsub]; rw [← hcov]; exact Set.subset_union_right.trans Set.subset_union_left
  have hwB_esub : wB.toSubgraph.edgeSet ⊆ Gsub := by dsimp only [Gsub]; rw [← hcov]; exact Set.subset_union_right
  let mid1 : G.Walk x' y' := Walk.cons hxx'.symm (Walk.cons hux.symm (Walk.cons huv (Walk.cons hvy (Walk.cons hyy' Walk.nil))))
  let p2 : G.Walk v y := Walk.cons hvx (Walk.cons hwx.symm (Walk.cons hwu (Walk.cons huy Walk.nil)))
  let p3 : G.Walk x v := Walk.cons hxy (Walk.cons hwy.symm (Walk.cons hvw.symm Walk.nil))
  have hmid1_p : mid1.IsPath := Walk.IsPath.mk' (by
    simp [mid1, hx'_out.1, hx'_out.2.1, hx'_out.2.2.2.1, hx'_out.2.2.2.2, hx'y'_ne,
      hy'_out.1.symm, hy'_out.2.1.symm, hy'_out.2.2.2.1.symm, hy'_out.2.2.2.2.symm,
      hxu, hxv, hxy_ne, huv_ne, hyu.symm, hyv.symm])
  have hp2_p : p2.IsPath := Walk.IsPath.mk' (by simp [p2, hxv.symm, hvw_ne, huv_ne.symm, hyv.symm, hxw, hxu, hxy_ne, hwu_ne, hyw.symm, hyu.symm])
  have hp3_p : p3.IsPath := Walk.IsPath.mk' (by simp [p3, hxy_ne, hxw, hxv, hyw, hyv, hvw_ne.symm])
  have hmid1_e : mid1.toSubgraph.edgeSet = {s(x', x), s(x, u), s(u, v), s(v, y), s(y, y')} := by
    ext e; simp only [mid1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hp2_e : p2.toSubgraph.edgeSet = {s(v, x), s(x, w), s(w, u), s(u, y)} := by
    ext e; simp only [p2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hp3_e : p3.toSubgraph.edgeSet = {s(x, y), s(y, w), s(w, v)} := by
    ext e; simp only [p3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hd12 : Disjoint mid1.toSubgraph.edgeSet p2.toSubgraph.edgeSet := by
    rw [hmid1_e, hp2_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact hx'_out.1 h1 | exact hx'_out.2.1 h1 | exact hx'_out.2.2.1 h1 | exact hx'_out.2.2.2.2 h1
        | exact hy'_out.1 h2 | exact hy'_out.2.1 h2 | exact hy'_out.2.2.1 h2 | exact hy'_out.2.2.2.1 h2
        | exact hy'_out.1 h1 | exact hy'_out.2.1 h1 | exact hy'_out.2.2.1 h1 | exact hy'_out.2.2.2.1 h1
  have hd13 : Disjoint mid1.toSubgraph.edgeSet p3.toSubgraph.edgeSet := by
    rw [hmid1_e, hp3_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact hx'_out.2.1 h1 | exact hx'_out.2.2.1 h1 | exact hx'_out.2.2.2.2 h1
        | exact hy'_out.2.1 h2 | exact hy'_out.2.2.1 h2 | exact hy'_out.2.2.2.1 h2
        | exact hy'_out.2.1 h1 | exact hy'_out.2.2.1 h1 | exact hy'_out.2.2.2.1 h1
  have hd23 : Disjoint p2.toSubgraph.edgeSet p3.toSubgraph.edgeSet := by
    rw [hp2_e, hp3_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
  have hK12_u : mid1.toSubgraph.edgeSet ∪ p2.toSubgraph.edgeSet ∪ p3.toSubgraph.edgeSet = K12 := by
    rw [hmid1_e, hp2_e, hp3_e]; ext e; simp only [K12, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  obtain ⟨M1, hM1f, hM1s, hM1e⟩ := join_walks_via_mid wA hwA_p mid1 hmid1_p wB.reverse hwB_p.reverse hpAB_ne
    (fun z h1 h2 => by
      have hpz := hwA_sub z h1
      simp only [mid1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h | h | h <;> subst z
      · rfl
      · exact absurd rfl hpz.2.2.2.1
      · exact absurd rfl hpz.1
      · exact absurd rfl hpz.2.1
      · exact absurd rfl hpz.2.2.2.2
      · exact absurd (Walk.start_mem_support wB) (hwAB_v y' h1))
    (fun z h1 h2 => by
      have h1' : z ∈ wB.support := by simpa [Walk.support_reverse] using h1
      have hpz := hwB_sub z h1'
      simp only [mid1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h | h | h <;> subst z
      · exact absurd h1' (hwAB_v x' (Walk.end_mem_support wA))
      · exact absurd rfl hpz.2.2.2.1
      · exact absurd rfl hpz.1
      · exact absurd rfl hpz.2.1
      · exact absurd rfl hpz.2.2.2.2
      · rfl)
    (fun z h1 h2 => hwAB_v z h1 (by simpa [Walk.support_reverse] using h2))
  have hwB_rev_e : wB.reverse.toSubgraph.edgeSet = wB.toSubgraph.edgeSet := by
    ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
  rw [hwB_rev_e] at hM1e
  let M2 : PathPiece G := ⟨v, y, p2, hp2_p, hyv.symm⟩
  let M3 : PathPiece G := ⟨x, v, p3, hp3_p, hxv⟩
  have hS_K : ∀ S T : Set (Sym2 V), S ⊆ Gsub → T ⊆ K12 → Disjoint S T := fun S T hS hT => hGsub_disj_K12.mono hS hT
  have h1_sub : mid1.toSubgraph.edgeSet ⊆ K12 := hK12_u ▸ Set.subset_union_left.trans Set.subset_union_left
  have h2_sub : p2.toSubgraph.edgeSet ⊆ K12 := hK12_u ▸ Set.subset_union_right.trans Set.subset_union_left
  have h3_sub : p3.toSubgraph.edgeSet ⊆ K12 := hK12_u ▸ Set.subset_union_right
  have hec_L : ∀ z : V, endCount (M1 :: M2 :: M3 :: LR) z =
      (if hz : p z then endCount L' ⟨z, hz⟩ else 0) +
        (if z = x then 1 else 0) + (if z = y then 1 else 0) + (if z = v then 2 else 0) := by
    intro z
    rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, ← hec_eq z]
    simp only [M2, M3]
    have h1 := if_or_eq_add z pA pB hpAB_ne
    have h2 := if_or_eq_add z v y hyv.symm
    have h3 := if_or_eq_add z x v hxv
    rw [h1, h2, h3, if_two_eq_add_one (z = v)]; omega
  refine ⟨M1 :: M2 :: M3 :: LR, ⟨⟨?_, ?_⟩, fun z hodd => ?_, fun z hev => ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun X hX => ?_, ?_⟩
    · rcases List.mem_cons.mp hX with rfl | hX
      · rw [hM1e, Set.disjoint_union_left, Set.disjoint_union_left]
        exact ⟨⟨hS_K _ _ hwA_esub h2_sub, hd12⟩, hS_K _ _ hwB_esub h2_sub⟩
      rcases List.mem_cons.mp hX with rfl | hXR
      · rw [hM1e, Set.disjoint_union_left, Set.disjoint_union_left]
        exact ⟨⟨hS_K _ _ hwA_esub h3_sub, hd13⟩, hS_K _ _ hwB_esub h3_sub⟩
      · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
        rw [hM1e, Set.disjoint_union_left, Set.disjoint_union_left]
        exact ⟨⟨hLR_A.symm.mono Set.Subset.rfl hXsub, (hS_K _ _ hLR_sub h1_sub).symm.mono Set.Subset.rfl hXsub⟩,
          hLR_B.symm.mono Set.Subset.rfl hXsub⟩
    · rw [List.pairwise_cons]
      refine ⟨fun X hX => ?_, ?_⟩
      · rcases List.mem_cons.mp hX with rfl | hXR
        · exact hd23
        · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          exact (hS_K _ _ hLR_sub h2_sub).symm.mono Set.Subset.rfl hXsub
      · rw [List.pairwise_cons]
        refine ⟨fun X hXR => ?_, hpdLR⟩
        have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
        exact (hS_K _ _ hLR_sub h3_sub).symm.mono Set.Subset.rfl hXsub
  · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, ← hG_part]
    have hM2_e : M2.walk.toSubgraph.edgeSet = p2.toSubgraph.edgeSet := rfl
    have hM3_e : M3.walk.toSubgraph.edgeSet = p3.toSubgraph.edgeSet := rfl
    rw [hM2_e, hM3_e]; dsimp only [Gsub]; rw [← hcov, ← hK12_u]; exact union_rearr_b _ _ _ _ _ _
  · rw [hec_L z]
    by_cases hzu : z = u; · subst hzu; rw [hdu] at hodd; exact absurd hodd (by decide)
    by_cases hzv : z = v; · subst hzv; rw [hdv] at hodd; exact absurd hodd (by decide)
    by_cases hzw : z = w; · subst hzw; rw [hdw] at hodd; exact absurd hodd (by decide)
    by_cases hzx : z = x; · subst hzx; simp [p, hxy_ne, hxv]
    by_cases hzy : z = y; · subst hzy; simp [p, hxy_ne.symm, hyv]
    have hpz : p z := ⟨hzu, hzv, hzw, hzx, hzy⟩
    rw [dif_pos hpz, if_neg hzx, if_neg hzy, if_neg hzv, add_zero, add_zero, add_zero]
    exact hcl'.2.1 ⟨z, hpz⟩ (by rw [hdeg' ⟨z, hpz⟩]; exact hodd)
  · rw [hec_L z]
    by_cases hzu : z = u; · subst hzu; simp [p, hxu.symm, hyu.symm, huv_ne]
    by_cases hzv : z = v; · subst hzv; simp [p, hxv.symm, hyv.symm]
    by_cases hzw : z = w; · subst hzw; simp [p, hxw.symm, hyw.symm, hvw_ne.symm]
    by_cases hzx : z = x; · subst hzx; rw [hdx] at hev; exact absurd hev (by decide)
    by_cases hzy : z = y; · subst hzy; rw [hdy] at hev; exact absurd hev (by decide)
    have hpz : p z := ⟨hzu, hzv, hzw, hzx, hzy⟩
    rw [dif_pos hpz, if_neg hzx, if_neg hzy, if_neg hzv, add_zero, add_zero, add_zero]
    exact hcl'.2.2 ⟨z, hpz⟩ (by rw [hdeg' ⟨z, hpz⟩]; exact hev)
  · have hsub : B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: LR) ⊆ (B₀' ∩ evenSupport G' L').image Subtype.val ∪ {v} := by
      intro z hz
      simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨hzB, _, hec_pos⟩
      rw [hec_L z] at hec_pos
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, evenSupport, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hzu : z = u; · subst hzu; simp [p, hxu.symm, hyu.symm, huv_ne] at hec_pos
      by_cases hzv : z = v; · exact Or.inr hzv
      by_cases hzw : z = w; · subst hzw; simp [p, hxw.symm, hyw.symm, hvw_ne.symm] at hec_pos
      by_cases hzx : z = x; · exact absurd (hzx ▸ hzB) hx_nB
      by_cases hzy : z = y; · exact absurd (hzy ▸ hzB) hy_nB
      have hpz : p z := ⟨hzu, hzv, hzw, hzx, hzy⟩
      rw [dif_pos hpz, if_neg hzx, if_neg hzy, if_neg hzv, add_zero, add_zero, add_zero] at hec_pos
      exact Or.inl ⟨⟨z, hpz⟩, ⟨by simpa [B₀'] using hzB, ⟨by rw [hdeg' ⟨z, hpz⟩]; exact hB₀ z hzB, hec_pos⟩⟩, rfl⟩
    have hc1 : (B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: LR)).card ≤ (B₀' ∩ evenSupport G' L').card + 1 := by
      calc (B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: LR)).card
          ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val ∪ {v}).card := Finset.card_le_card hsub
        _ ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val).card + ({v} : Finset V).card := Finset.card_union_le _ _
        _ = (B₀' ∩ evenSupport G' L').card + 1 := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton]
    omega

set_option maxHeartbeats 600000 in
/-- **`C5_444` Case 2B.2 (`K₅` 2-out, `x' = y' =: z`):**
Removes `{u, v, w, x, y}` leaving connected `G'` with `d'(z') = d(z) - 2`!
Handles both `d'(z') = 0` (`|V| = 6`) and `0 < d'(z')` (`ec'(z') ∈ {0, 1, 2}`), winning even with `sl = 1`! -/
theorem halfClean_C5_444_K5_2out_same {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v)) (hNR2 : NoRule2 G B₀)
    {u v w x y z : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4)
    (hxy_ne : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w)
    (hNu : G.neighborFinset u = {v, w, x, y})
    (hNv : G.neighborFinset v = {u, w, x, y})
    (hNw : G.neighborFinset w = {u, v, x, y})
    (hxy : G.Adj x y) (hNx : G.neighborFinset x = {u, v, w, y, z})
    (hNy : G.neighborFinset y = {u, v, w, x, z})
    (hz_out : z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ x ∧ z ≠ y)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ t, H.degree t ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have huv_ne : u ≠ v := huv.ne; have hvw_ne : v ≠ w := hvw.ne; have hwu_ne : w ≠ u := hwu.ne
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (hNu ▸ by simp)
  have huy : G.Adj u y := (mem_neighborFinset G u y).mp (hNu ▸ by simp)
  have hvx : G.Adj v x := (mem_neighborFinset G v x).mp (hNv ▸ by simp)
  have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (hNv ▸ by simp)
  have hwx : G.Adj w x := (mem_neighborFinset G w x).mp (hNw ▸ by simp)
  have hwy : G.Adj w y := (mem_neighborFinset G w y).mp (hNw ▸ by simp)
  have hxz : G.Adj x z := (mem_neighborFinset G x z).mp (hNx ▸ by simp)
  have hyz : G.Adj y z := (mem_neighborFinset G y z).mp (hNy ▸ by simp)
  have hdx : G.degree x = 5 := by
    rw [← G.card_neighborFinset_eq_degree, hNx,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm, hyu.symm, hz_out.1.symm]),
      Finset.card_insert_of_notMem (by simp [hvw_ne, hyv.symm, hz_out.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [hyw.symm, hz_out.2.2.1.symm]),
      Finset.card_pair hz_out.2.2.2.2.symm]
  have hdy : G.degree y = 5 := by
    rw [← G.card_neighborFinset_eq_degree, hNy,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm, hxu.symm, hz_out.1.symm]),
      Finset.card_insert_of_notMem (by simp [hvw_ne, hxv.symm, hz_out.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [hxw.symm, hz_out.2.2.1.symm]),
      Finset.card_pair hz_out.2.2.2.1.symm]
  have huB : u ∈ B₀ := mem_B0_of_noRule2 hNR2 hdu huv hwu.symm hvw_ne (by rw [hdv]; decide) (by rw [hdw]; decide)
  have hvB : v ∈ B₀ := mem_B0_of_noRule2 hNR2 hdv huv.symm hvw hwu_ne.symm (by rw [hdu]; decide) (by rw [hdw]; decide)
  have hwB : w ∈ B₀ := mem_B0_of_noRule2 hNR2 hdw hwu hvw.symm huv_ne (by rw [hdu]; decide) (by rw [hdv]; decide)
  have hx_nB : x ∉ B₀ := fun h => by have := hB₀ x h; rw [hdx] at this; exact absurd this (by decide)
  have hy_nB : y ∉ B₀ := fun h => by have := hB₀ y h; rw [hdy] at this; exact absurd this (by decide)
  let p : V → Prop := fun t => t ≠ u ∧ t ≠ v ∧ t ≠ w ∧ t ≠ x ∧ t ≠ y
  let z' : {t : V // p t} := ⟨z, hz_out⟩
  let G' : SimpleGraph {t : V // p t} :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
  let : DecidableRel G'.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  have hbdry : ∀ (a t : V), p a → ¬p t → G.Adj a t → a = z ∧ (t = x ∨ t = y) := by
    intro a t ha hnt hat
    have ht5 : t = u ∨ t = v ∨ t = w ∨ t = x ∨ t = y := by
      dsimp [p] at hnt; push Not at hnt
      by_cases h1 : t = u; exact Or.inl h1; by_cases h2 : t = v; exact Or.inr (Or.inl h2)
      by_cases h3 : t = w; exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : t = x; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      exact Or.inr (Or.inr (Or.inr (Or.inr (hnt h1 h2 h3 h4))))
    rcases ht5 with ht | ht | ht | ht | ht <;> subst t
    · have hm := hNu ▸ (mem_neighborFinset G u a).mpr hat.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h ha.2.1; exact absurd h ha.2.2.1; exact absurd h ha.2.2.2.1; exact absurd h ha.2.2.2.2
    · have hm := hNv ▸ (mem_neighborFinset G v a).mpr hat.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h ha.1; exact absurd h ha.2.2.1; exact absurd h ha.2.2.2.1; exact absurd h ha.2.2.2.2
    · have hm := hNw ▸ (mem_neighborFinset G w a).mpr hat.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h ha.1; exact absurd h ha.2.1; exact absurd h ha.2.2.2.1; exact absurd h ha.2.2.2.2
    · have hm := hNx ▸ (mem_neighborFinset G x a).mpr hat.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h
      · exact absurd h ha.1
      · exact absurd h ha.2.1
      · exact absurd h ha.2.2.1
      · exact absurd h ha.2.2.2.2
      · exact ⟨h, Or.inl rfl⟩
    · have hm := hNy ▸ (mem_neighborFinset G y a).mpr hat.symm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h
      · exact absurd h ha.1
      · exact absurd h ha.2.1
      · exact absurd h ha.2.2.1
      · exact absurd h ha.2.2.2.1
      · exact ⟨h, Or.inr rfl⟩
  have hconn' : G'.Connected := connected_of_connected_portal hconn z'
    (fun a b hab => SimpleGraph.Adj.reachable hab)
    (fun a b hnb hab => by rw [show a = z' from Subtype.ext (hbdry a.1 b a.2 hnb hab).1])
  have hdz_ge2 : 2 ≤ G.degree z := by
    have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset z := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h <;> rw [h]
      · exact (mem_neighborFinset G z x).mpr hxz.symm
      · exact (mem_neighborFinset G z y).mpr hyz.symm
    have := Finset.card_le_card hsub; rw [Finset.card_pair hxy_ne, G.card_neighborFinset_eq_degree] at this; exact this
  have hdeg' : ∀ a : {t : V // p t}, G'.degree a = if a = z' then G.degree z - 2 else G.degree a.1 := by
    intro a
    by_cases haz : a = z'
    · subst haz; rw [if_pos rfl]
      have hbij : (G'.neighborFinset z').image Subtype.val = ((G.neighborFinset z).erase x).erase y := by
        ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact ⟨b.2.2.2.2.2, b.2.2.2.2.1, hb⟩
        · rintro ⟨hty, htx, hzt⟩
          have hpt : p t := by
            by_contra hnt; rcases (hbdry z t hz_out hnt hzt).2 with h | h; exact htx h; exact hty h
          exact ⟨⟨t, hpt⟩, hzt, rfl⟩
      have hx_m : x ∈ G.neighborFinset z := (mem_neighborFinset G z x).mpr hxz.symm
      have hy_m : y ∈ (G.neighborFinset z).erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, (mem_neighborFinset G z y).mpr hyz.symm⟩
      rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        Finset.card_erase_of_mem hy_m, Finset.card_erase_of_mem hx_m, G.card_neighborFinset_eq_degree]; omega
    · rw [if_neg haz]
      have hbij : (G'.neighborFinset a).image Subtype.val = G.neighborFinset a.1 := by
        ext t; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hat
          have hpt : p t := by by_contra hnt; exact haz (Subtype.ext (hbdry a.1 t a.2 hnt hat).1)
          exact ⟨⟨t, hpt⟩, hat, rfl⟩
      rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        G.card_neighborFinset_eq_degree]
  have hdeg'_par : ∀ a : {t : V // p t}, Even (G'.degree a) ↔ Even (G.degree a.1) := fun a => by
    rw [hdeg' a]; by_cases haz : a = z'
    · subst haz; rw [if_pos rfl, Nat.even_sub hdz_ge2]; change _ ↔ Even (G.degree z); simp
    · rw [if_neg haz]
  have hΔ' : ∀ a, G'.degree a ≤ 5 := fun a => by
    rw [hdeg' a]; split_ifs
    · have := hΔ z; omega
    · exact hΔ a.1
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨u, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {t : V // p t} := Finset.univ.filter (fun t => t.1 ∈ B₀)
  have hB0'_ev : ∀ a ∈ B₀', Even (G'.degree a) := fun a ha => (hdeg'_par a).mpr (hB₀ a.1 (by simpa [B₀'] using ha))
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).2
  have hB0_card : B₀.card = B₀'.card + 3 := by
    let S' : Finset V := B₀'.image Subtype.val
    have hB0_eq : B₀ = S' ∪ {u, v, w} := by
      ext t; simp only [S', B₀', Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ht
        by_cases h1 : t = u; · exact Or.inr (Or.inl h1)
        by_cases h2 : t = v; · exact Or.inr (Or.inr (Or.inl h2))
        by_cases h3 : t = w; · exact Or.inr (Or.inr (Or.inr h3))
        by_cases h4 : t = x; · exact absurd (h4 ▸ ht) hx_nB
        by_cases h5 : t = y; · exact absurd (h5 ▸ ht) hy_nB
        exact Or.inl ⟨⟨t, h1, h2, h3, h4, h5⟩, ht, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | (rfl | rfl | rfl)); exact ha; exact huB; exact hvB; exact hwB
    have hd : Disjoint S' ({u, v, w} : Finset V) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [S', Finset.mem_image] at h1; obtain ⟨a, _, rfl⟩ := h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h; exact a.2.1 h; exact a.2.2.1 h; exact a.2.2.2.1 h
    rw [hB0_eq, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]), Finset.card_pair hvw_ne]
  -- Partition `G.edgeSet` into `G'` and `K12`!
  let K12 : Set (Sym2 V) := {s(z, x), s(x, w), s(w, y), s(y, v),
    s(z, y), s(y, x), s(x, u), s(u, v), s(x, v), s(v, w), s(w, u), s(u, y)}
  have hG_part : (Sym2.map Subtype.val '' G'.edgeSet) ∪ K12 = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, Set.mem_image, SimpleGraph.mem_edgeSet, K12, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨e', he', hmap⟩ | hK)
      · induction e' using Sym2.ind with | _ a' b' =>
        simp only [SimpleGraph.mem_edgeSet] at he'
        have hm : s(a'.1, b'.1) = s(a, b) := hmap
        rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he'; exact he'.symm
      · rcases hK with h | h | h | h | h | h | h | h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]) <;>
          first
            | exact hxz | exact hxz.symm | exact hwx | exact hwx.symm | exact hwy | exact hwy.symm
            | exact hvy | exact hvy.symm | exact hyz | exact hyz.symm | exact hxy | exact hxy.symm
            | exact hux | exact hux.symm | exact huv | exact huv.symm | exact hvx | exact hvx.symm
            | exact hvw | exact hvw.symm | exact hwu | exact hwu.symm | exact huy | exact huy.symm
    · intro hab
      by_cases hpa : p a
      · by_cases hpb : p b
        · exact Or.inl ⟨s(⟨a, hpa⟩, ⟨b, hpb⟩), hab, rfl⟩
        · obtain ⟨ha, hb | hb⟩ := hbdry a b hpa hpb hab <;> (rw [ha, hb]; simp)
      · by_cases hpb : p b
        · obtain ⟨hb, ha | ha⟩ := hbdry b a hpb hpa hab.symm <;> (rw [ha, hb]; simp [Sym2.eq_swap])
        · have ha5 : a = u ∨ a = v ∨ a = w ∨ a = x ∨ a = y := by
            dsimp [p] at hpa; push Not at hpa
            by_cases h1 : a = u; exact Or.inl h1; by_cases h2 : a = v; exact Or.inr (Or.inl h2)
            by_cases h3 : a = w; exact Or.inr (Or.inr (Or.inl h3))
            by_cases h4 : a = x; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            exact Or.inr (Or.inr (Or.inr (Or.inr (hpa h1 h2 h3 h4))))
          have hb5 : b = u ∨ b = v ∨ b = w ∨ b = x ∨ b = y := by
            dsimp [p] at hpb; push Not at hpb
            by_cases h1 : b = u; exact Or.inl h1; by_cases h2 : b = v; exact Or.inr (Or.inl h2)
            by_cases h3 : b = w; exact Or.inr (Or.inr (Or.inl h3))
            by_cases h4 : b = x; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            exact Or.inr (Or.inr (Or.inr (Or.inr (hpb h1 h2 h3 h4))))
          rcases ha5 with ha | ha | ha | ha | ha <;> rcases hb5 with hb | hb | hb | hb | hb <;>
            (rw [ha, hb] at hab ⊢; first | exact absurd rfl (G.ne_of_adj hab) | simp [Sym2.eq_swap])
  have hG'_disj_K12 : Disjoint (Sym2.map Subtype.val '' G'.edgeSet) K12 := by
    rw [Set.disjoint_left]; rintro e ⟨e', _, rfl⟩ hK
    induction e' using Sym2.ind with | _ a' b' =>
    simp only [K12, Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    have ha' := a'.2; have hb' := b'.2
    rcases hK with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact ha'.1 h1 | exact ha'.2.1 h1 | exact ha'.2.2.1 h1 | exact ha'.2.2.2.1 h1 | exact ha'.2.2.2.2 h1
        | exact hb'.1 h2 | exact hb'.2.1 h2 | exact hb'.2.2.1 h2 | exact hb'.2.2.2.1 h2 | exact hb'.2.2.2.2 h2
        | exact ha'.1 h2 | exact ha'.2.1 h2 | exact ha'.2.2.1 h2 | exact ha'.2.2.2.1 h2 | exact ha'.2.2.2.2 h2
        | exact hb'.1 h1 | exact hb'.2.1 h1 | exact hb'.2.2.1 h1 | exact hb'.2.2.2.1 h1 | exact hb'.2.2.2.2 h1
  -- The universal 3 paths `T1, T2, T3` covering `K12`:
  let T1 : G.Walk z v := Walk.cons hxz.symm (Walk.cons hwx.symm (Walk.cons hwy (Walk.cons hvy.symm Walk.nil)))
  let T2 : G.Walk z v := Walk.cons hyz.symm (Walk.cons hxy.symm (Walk.cons hux.symm (Walk.cons huv Walk.nil)))
  let T3 : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvw (Walk.cons hwu (Walk.cons huy Walk.nil)))
  have hT1_p : T1.IsPath := Walk.IsPath.mk' (by simp [T1, hz_out.2.1, hz_out.2.2.1, hz_out.2.2.2.1, hz_out.2.2.2.2, hxw, hxy_ne, hxv, hyw.symm, hvw_ne.symm, hyv])
  have hT2_p : T2.IsPath := Walk.IsPath.mk' (by simp [T2, hz_out.1, hz_out.2.1, hz_out.2.2.2.1, hz_out.2.2.2.2, hxy_ne.symm, hyu, hyv, hxu, hxv, huv_ne])
  have hT3_p : T3.IsPath := Walk.IsPath.mk' (by simp [T3, hxv, hxw, hxu, hxy_ne, hvw_ne, huv_ne.symm, hyv.symm, hwu_ne, hyw.symm, hyu.symm])
  have hT1_e : T1.toSubgraph.edgeSet = {s(z, x), s(x, w), s(w, y), s(y, v)} := by
    ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT2_e : T2.toSubgraph.edgeSet = {s(z, y), s(y, x), s(x, u), s(u, v)} := by
    ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT3_e : T3.toSubgraph.edgeSet = {s(x, v), s(v, w), s(w, u), s(u, y)} := by
    ext e; simp only [T3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
    rw [hT1_e, hT2_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact hz_out.1 h1 | exact hz_out.2.1 h1 | exact hz_out.2.2.1 h1 | exact hz_out.2.2.2.1 h1 | exact hz_out.2.2.2.2 h1
        | exact hz_out.1 h2 | exact hz_out.2.1 h2 | exact hz_out.2.2.1 h2 | exact hz_out.2.2.2.1 h2 | exact hz_out.2.2.2.2 h2
        | exact hz_out.1 h1.symm | exact hz_out.2.1 h1.symm | exact hz_out.2.2.1 h1.symm | exact hz_out.2.2.2.1 h1.symm | exact hz_out.2.2.2.2 h1.symm
        | exact hz_out.1 h2.symm | exact hz_out.2.1 h2.symm | exact hz_out.2.2.1 h2.symm | exact hz_out.2.2.2.1 h2.symm | exact hz_out.2.2.2.2 h2.symm
  have hT13_d : Disjoint T1.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
    rw [hT1_e, hT3_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact hz_out.1 h1 | exact hz_out.2.1 h1 | exact hz_out.2.2.1 h1 | exact hz_out.2.2.2.1 h1 | exact hz_out.2.2.2.2 h1
        | exact hz_out.1 h2 | exact hz_out.2.1 h2 | exact hz_out.2.2.1 h2 | exact hz_out.2.2.2.1 h2 | exact hz_out.2.2.2.2 h2
  have hT23_d : Disjoint T2.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
    rw [hT2_e, hT3_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact hz_out.1 h1 | exact hz_out.2.1 h1 | exact hz_out.2.2.1 h1 | exact hz_out.2.2.2.1 h1 | exact hz_out.2.2.2.2 h1
        | exact hz_out.1 h2 | exact hz_out.2.1 h2 | exact hz_out.2.2.1 h2 | exact hz_out.2.2.2.1 h2 | exact hz_out.2.2.2.2 h2
  have hT123_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet ∪ T3.toSubgraph.edgeSet = K12 := by
    rw [hT1_e, hT2_e, hT3_e]; ext e; simp only [K12, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  have hsubG' : ∀ a b : {t : V // p t}, G'.Adj a b → G.Adj a.1 b.1 := fun _ _ h => h
  have hT1_sub : T1.toSubgraph.edgeSet ⊆ K12 := hT123_u ▸ Set.subset_union_left.trans Set.subset_union_left
  have hT2_sub : T2.toSubgraph.edgeSet ⊆ K12 := hT123_u ▸ Set.subset_union_right.trans Set.subset_union_left
  have hT3_sub : T3.toSubgraph.edgeSet ⊆ K12 := hT123_u ▸ Set.subset_union_right
  -- Split on `G'.degree z' = 0` (`|V| = 6`) vs `0 < G'.degree z'`!
  by_cases hdz0 : G'.degree z' = 0
  · -- **`|V| = 6` (`G'` is just `{z'}`, `G'.edgeSet = ∅`)!**
    have hG'_emp : G'.edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
      intro hab
      have ha_z : a = z' := by
        obtain ⟨w0⟩ := hconn' z' a
        cases w0 with
        | nil => rfl
        | @cons _ c _ hzc _ =>
          have : c ∈ G'.neighborFinset z' := (mem_neighborFinset G' z' c).mpr hzc
          have hpos : 0 < G'.degree z' := by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨c, this⟩
          omega
      subst ha_z
      have : b ∈ G'.neighborFinset z' := (mem_neighborFinset G' z' b).mpr hab
      have hpos : 0 < G'.degree z' := by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, this⟩
      omega
    have hall6 : ∀ t : V, t = u ∨ t = v ∨ t = w ∨ t = x ∨ t = y ∨ t = z := by
      intro t
      by_cases h1 : t = u; exact Or.inl h1; by_cases h2 : t = v; exact Or.inr (Or.inl h2)
      by_cases h3 : t = w; exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : t = x; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      by_cases h5 : t = y; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      have hpt : p t := ⟨h1, h2, h3, h4, h5⟩
      have haux : ∀ a : {t : V // p t}, a = z' := fun a => by
        obtain ⟨w0⟩ := hconn' z' a
        cases w0 with
        | nil => rfl
        | @cons _ c _ hzc _ =>
          have : s(z', c) ∈ G'.edgeSet := hzc; rw [hG'_emp] at this; exact absurd this (Set.notMem_empty _)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val (haux ⟨t, hpt⟩))))))
    have hdz2 : G.degree z = 2 := by have := hdeg' z'; rw [if_pos rfl, hdz0] at this; omega
    have hK12_G : K12 = G.edgeSet := by rw [← hG_part, hG'_emp, Set.image_empty, Set.empty_union]
    by_cases hzB : z ∈ B₀
    · -- `z ∈ B₀`: `|B₀| = 4`, use `[v-x-z-y-w]`, `[x-u-y-v-w]`, `[y-x-w-u-v]` (`ec(v)=ec(w)=2, ec(u)=ec(z)=0`)!
      let Q1 : G.Walk v w := Walk.cons hvx (Walk.cons hxz (Walk.cons hyz.symm (Walk.cons hwy.symm Walk.nil)))
      let Q2 : G.Walk x w := Walk.cons hux.symm (Walk.cons huy (Walk.cons hvy.symm (Walk.cons hvw Walk.nil)))
      let Q3 : G.Walk y v := Walk.cons hxy.symm (Walk.cons hwx.symm (Walk.cons hwu (Walk.cons huv Walk.nil)))
      have hQ1_p : Q1.IsPath := Walk.IsPath.mk' (by simp [Q1, hxv.symm, hz_out.2.1.symm, hyv.symm, hvw_ne, hz_out.2.2.2.1.symm, hxy_ne, hxw, hz_out.2.2.2.2, hz_out.2.2.1, hyw])
      have hQ2_p : Q2.IsPath := Walk.IsPath.mk' (by simp [Q2, hxu, hxy_ne, hxv, hxw, hyu.symm, huv_ne, hwu_ne.symm, hyv, hyw, hvw_ne])
      have hQ3_p : Q3.IsPath := Walk.IsPath.mk' (by simp [Q3, hxy_ne.symm, hyw, hyu, hyv, hxw, hxu, hxv, hwu_ne, hvw_ne.symm, huv_ne])
      have hQ1_e : Q1.toSubgraph.edgeSet = {s(v, x), s(x, z), s(z, y), s(y, w)} := by
        ext e; simp only [Q1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hQ2_e : Q2.toSubgraph.edgeSet = {s(x, u), s(u, y), s(y, v), s(v, w)} := by
        ext e; simp only [Q2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hQ3_e : Q3.toSubgraph.edgeSet = {s(y, x), s(x, w), s(w, u), s(u, v)} := by
        ext e; simp only [Q3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hQ12_d : Disjoint Q1.toSubgraph.edgeSet Q2.toSubgraph.edgeSet := by
        rw [hQ1_e, hQ2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
            | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            | exact hz_out.1 h1 | exact hz_out.2.1 h1 | exact hz_out.2.2.1 h1 | exact hz_out.2.2.2.1 h1 | exact hz_out.2.2.2.2 h1
            | exact hz_out.1 h2 | exact hz_out.2.1 h2 | exact hz_out.2.2.1 h2 | exact hz_out.2.2.2.1 h2 | exact hz_out.2.2.2.2 h2
            | exact hz_out.1 h1.symm | exact hz_out.2.1 h1.symm | exact hz_out.2.2.1 h1.symm | exact hz_out.2.2.2.1 h1.symm | exact hz_out.2.2.2.2 h1.symm
            | exact hz_out.1 h2.symm | exact hz_out.2.1 h2.symm | exact hz_out.2.2.1 h2.symm | exact hz_out.2.2.2.1 h2.symm | exact hz_out.2.2.2.2 h2.symm
      have hQ13_d : Disjoint Q1.toSubgraph.edgeSet Q3.toSubgraph.edgeSet := by
        rw [hQ1_e, hQ3_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
            | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            | exact hz_out.1 h1 | exact hz_out.2.1 h1 | exact hz_out.2.2.1 h1 | exact hz_out.2.2.2.1 h1 | exact hz_out.2.2.2.2 h1
            | exact hz_out.1 h2 | exact hz_out.2.1 h2 | exact hz_out.2.2.1 h2 | exact hz_out.2.2.2.1 h2 | exact hz_out.2.2.2.2 h2
            | exact hz_out.1 h1.symm | exact hz_out.2.1 h1.symm | exact hz_out.2.2.1 h1.symm | exact hz_out.2.2.2.1 h1.symm | exact hz_out.2.2.2.2 h1.symm
            | exact hz_out.1 h2.symm | exact hz_out.2.1 h2.symm | exact hz_out.2.2.1 h2.symm | exact hz_out.2.2.2.1 h2.symm | exact hz_out.2.2.2.2 h2.symm
      have hQ23_d : Disjoint Q2.toSubgraph.edgeSet Q3.toSubgraph.edgeSet := by
        rw [hQ2_e, hQ3_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      let M1 : PathPiece G := ⟨v, w, Q1, hQ1_p, hvw_ne⟩
      let M2 : PathPiece G := ⟨x, w, Q2, hQ2_p, hxw⟩
      let M3 : PathPiece G := ⟨y, v, Q3, hQ3_p, hyv⟩
      have hec6 : ∀ t : V, endCount [M1, M2, M3] t =
          (if t = v then 2 else 0) + (if t = w then 2 else 0) + (if t = x then 1 else 0) + (if t = y then 1 else 0) := by
        intro t; simp only [endCount_cons_eq, endCount_nil, M1, M2, M3]
        have h1 := if_or_eq_add t v w hvw_ne
        have h2 := if_or_eq_add t x w hxw
        have h3 := if_or_eq_add t y v hyv
        rw [h1, h2, h3, if_two_eq_add_one (t = v), if_two_eq_add_one (t = w)]; omega
      refine ⟨[M1, M2, M3], ⟨⟨?_, ?_⟩, fun t hodd => ?_, fun t hev => ?_⟩, ?_⟩
      · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]; exact ⟨⟨hQ12_d, hQ13_d⟩, hQ23_d, fun _ h => h.elim, List.Pairwise.nil⟩
      · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, ← hK12_G]
        change Q1.toSubgraph.edgeSet ∪ (Q2.toSubgraph.edgeSet ∪ Q3.toSubgraph.edgeSet) = K12
        rw [hQ1_e, hQ2_e, hQ3_e]; ext e; simp only [K12, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))) <;> simp [Sym2.eq_swap]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
      · rcases hall6 t with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hdu] at hodd; exact absurd hodd (by decide)
        · rw [hdv] at hodd; exact absurd hodd (by decide)
        · rw [hdw] at hodd; exact absurd hodd (by decide)
        · rw [hec6]; simp [hxv, hxw, hxy_ne]
        · rw [hec6]; simp [hyv, hyw, hxy_ne.symm]
        · rw [hdz2] at hodd; exact absurd hodd (by decide)
      · rcases hall6 t with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hec6]; simp [huv_ne, hwu_ne.symm, hxu.symm, hyu.symm]
        · rw [hec6]; simp [hvw_ne, hxv.symm, hyv.symm]
        · rw [hec6]; simp [hvw_ne.symm, hxw.symm, hyw.symm]
        · rw [hdx] at hev; exact absurd hev (by decide)
        · rw [hdy] at hev; exact absurd hev (by decide)
        · rw [hec6]; simp [hz_out.2.1, hz_out.2.2.1, hz_out.2.2.2.1, hz_out.2.2.2.2]
      · have hsub : B₀ ∩ evenSupport G [M1, M2, M3] ⊆ {v, w} := by
          intro t ht; simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [hec6 t] at ht
          rcases hall6 t with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [huv_ne, hwu_ne.symm, hxu.symm, hyu.symm] at ht
          · simp
          · simp
          · exact absurd ht.1 hx_nB
          · exact absurd ht.1 hy_nB
          · simp [hz_out.2.1, hz_out.2.2.1, hz_out.2.2.2.1, hz_out.2.2.2.2] at ht
        have h4 : 4 ≤ B₀.card := by
          have hz_in : z' ∈ B₀' := by simpa [B₀'] using hzB
          have := Finset.card_pos.mpr ⟨z', hz_in⟩; omega
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hvw_ne] at hc; omega
    · -- `z ∉ B₀`: `|B₀| = 3`, use `[T1, T2, T3]` (`ec(z)=ec(v)=2`, `B₀ ∩ S = {v}`)!
      let M1 : PathPiece G := ⟨z, v, T1, hT1_p, hz_out.2.1⟩
      let M2 : PathPiece G := ⟨z, v, T2, hT2_p, hz_out.2.1⟩
      let M3 : PathPiece G := ⟨x, y, T3, hT3_p, hxy_ne⟩
      have hec6 : ∀ t : V, endCount [M1, M2, M3] t =
          (if t = z then 2 else 0) + (if t = v then 2 else 0) + (if t = x then 1 else 0) + (if t = y then 1 else 0) := by
        intro t; simp only [endCount_cons_eq, endCount_nil, M1, M2, M3]
        have h1 := if_or_eq_add t z v hz_out.2.1
        have h2 := if_or_eq_add t x y hxy_ne
        rw [h1, h2, if_two_eq_add_one (t = z), if_two_eq_add_one (t = v)]; omega
      refine ⟨[M1, M2, M3], ⟨⟨?_, ?_⟩, fun t hodd => ?_, fun t hev => ?_⟩, ?_⟩
      · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]; exact ⟨⟨hT12_d, hT13_d⟩, hT23_d, fun _ h => h.elim, List.Pairwise.nil⟩
      · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, ← hK12_G, ← hT123_u]
        change T1.toSubgraph.edgeSet ∪ (T2.toSubgraph.edgeSet ∪ T3.toSubgraph.edgeSet) = _; ac_rfl
      · rcases hall6 t with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hdu] at hodd; exact absurd hodd (by decide)
        · rw [hdv] at hodd; exact absurd hodd (by decide)
        · rw [hdw] at hodd; exact absurd hodd (by decide)
        · rw [hec6]; simp [hz_out.2.2.2.1.symm, hxv, hxy_ne]
        · rw [hec6]; simp [hz_out.2.2.2.2.symm, hyv, hxy_ne.symm]
        · rw [hdz2] at hodd; exact absurd hodd (by decide)
      · rcases hall6 t with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hec6]; simp [hz_out.1.symm, huv_ne, hxu.symm, hyu.symm]
        · rw [hec6]; simp [hz_out.2.1.symm, hxv.symm, hyv.symm]
        · rw [hec6]; simp [hz_out.2.2.1.symm, hvw_ne.symm, hxw.symm, hyw.symm]
        · rw [hdx] at hev; exact absurd hev (by decide)
        · rw [hdy] at hev; exact absurd hev (by decide)
        · rw [hec6]; simp [hz_out.2.1, hz_out.2.2.2.1, hz_out.2.2.2.2]
      · have hsub : B₀ ∩ evenSupport G [M1, M2, M3] ⊆ {v} := by
          intro t ht; simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [hec6 t] at ht
          rcases hall6 t with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [hz_out.1.symm, huv_ne, hxu.symm, hyu.symm] at ht
          · simp
          · simp [hz_out.2.2.1.symm, hvw_ne.symm, hxw.symm, hyw.symm] at ht
          · exact absurd ht.1 hx_nB
          · exact absurd ht.1 hy_nB
          · exact absurd ht.1 hzB
        have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
  · -- **`0 < G'.degree z'` (`ec'(z') ∈ {0, 1, 2}`):**
    have hdz_pos : 0 < G'.degree z' := by omega
    have hfinish : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
        (∀ t : V, (ht : p t) → t ≠ z → endCount L t = endCount L' ⟨t, ht⟩) →
        endCount L u = 0 → endCount L v = 2 → endCount L w = 0 →
        endCount L x = 1 → endCount L y = 1 →
        (endCount L z = endCount L' z' ∨ (endCount L z = 0 ∧ Even (G.degree z))) →
        HalfCleanAt G B₀ := by
      intro L hL hec_out hecu hecv hecw hecx hecy hecz
      refine ⟨L, ⟨hL, fun t hodd => ?_, fun t hev => ?_⟩, ?_⟩
      · by_cases h1 : t = u; · subst t; rw [hdu] at hodd; exact absurd hodd (by decide)
        by_cases h2 : t = v; · subst t; rw [hdv] at hodd; exact absurd hodd (by decide)
        by_cases h3 : t = w; · subst t; rw [hdw] at hodd; exact absurd hodd (by decide)
        by_cases h4 : t = x; · subst t; exact hecx
        by_cases h5 : t = y; · subst t; exact hecy
        have hpt : p t := ⟨h1, h2, h3, h4, h5⟩
        by_cases h6 : t = z
        · subst t
          rcases hecz with h | ⟨_, hev⟩
          · rw [h]; exact hcl'.2.1 z' (by rw [← Nat.not_even_iff_odd]; intro hev; exact (Nat.not_even_iff_odd.mpr hodd) ((hdeg'_par z').mp hev))
          · exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
        · rw [hec_out t hpt h6]
          exact hcl'.2.1 ⟨t, hpt⟩ (by rw [hdeg' ⟨t, hpt⟩, if_neg (fun h => h6 (congrArg Subtype.val h))]; exact hodd)
      · by_cases h1 : t = u; · subst t; exact Or.inl hecu
        by_cases h2 : t = v; · subst t; exact Or.inr hecv
        by_cases h3 : t = w; · subst t; exact Or.inl hecw
        by_cases h4 : t = x; · subst t; rw [hdx] at hev; exact absurd hev (by decide)
        by_cases h5 : t = y; · subst t; rw [hdy] at hev; exact absurd hev (by decide)
        have hpt : p t := ⟨h1, h2, h3, h4, h5⟩
        by_cases h6 : t = z
        · subst t
          rcases hecz with h | ⟨h0, _⟩
          · rw [h]; exact hcl'.2.2 z' ((hdeg'_par z').mpr hev)
          · exact Or.inl h0
        · rw [hec_out t hpt h6]
          exact hcl'.2.2 ⟨t, hpt⟩ (by rw [hdeg' ⟨t, hpt⟩, if_neg (fun h => h6 (congrArg Subtype.val h))]; exact hev)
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
          have hpt : p t := ⟨h1, h2, h3, h4, h5⟩
          by_cases h6 : t = z
          · subst t
            rcases hecz with h | ⟨h0, _⟩
            · rw [h] at hec_pos
              exact Or.inl ⟨z', ⟨by simpa [B₀'] using htB, ⟨(hdeg'_par z').mpr (hB₀ z htB), hec_pos⟩⟩, rfl⟩
            · omega
          · rw [hec_out t hpt h6] at hec_pos
            exact Or.inl ⟨⟨t, hpt⟩, ⟨by simpa [B₀'] using htB, ⟨(hdeg'_par ⟨t, hpt⟩).mpr (hB₀ t htB), hec_pos⟩⟩, rfl⟩
        have hc1 : (B₀ ∩ evenSupport G L).card ≤ (B₀' ∩ evenSupport G' L').card + 1 := by
          calc (B₀ ∩ evenSupport G L).card
              ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val ∪ {v}).card := Finset.card_le_card hsub
            _ ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val).card + ({v} : Finset V).card := Finset.card_union_le _ _
            _ = (B₀' ∩ evenSupport G' L').card + 1 := by
                rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton]
        omega
    -- Dispatch on `Even (G'.degree z')` (`ec'(z') ∈ {0, 2}`) vs `Odd (G'.degree z')` (`ec'(z') = 1`)!
    have himg_disj : ∀ S1 S2 : Set (Sym2 {t : V // p t}), Disjoint S1 S2 →
        Disjoint (Sym2.map Subtype.val '' S1) (Sym2.map Subtype.val '' S2) := fun S1 S2 hd =>
      Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hd
    by_cases hpar_z : Even (G'.degree z')
    · -- `ec'(z') ∈ {0, 2}`: extract `LR, wA : pA ⇝ z, wB : z ⇝ pB` and apply `two_tail_surgery` with `T1, T2` + `T3`!
      have hec02 : endCount L' z' = 0 ∨ endCount L' z' = 2 := hcl'.2.2 z' hpar_z
      have hex_AB : ∃ (LR : List (PathPiece G)) (pA pB : V) (wA : G.Walk pA z) (wB : G.Walk z pB),
          PairwiseEdgeDisj LR ∧ wA.IsPath ∧ wB.IsPath ∧
          (∀ t ∈ wA.support, p t) ∧ (∀ t ∈ wB.support, p t) ∧
          Disjoint wA.toSubgraph.edgeSet wB.toSubgraph.edgeSet ∧
          Disjoint (edgeUnion LR) wA.toSubgraph.edgeSet ∧
          Disjoint (edgeUnion LR) wB.toSubgraph.edgeSet ∧
          edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet = Sym2.map Subtype.val '' G'.edgeSet ∧
          (∀ t : V, endCount LR t + (if t = pA then 1 else 0) + (if t = pB then 1 else 0) =
            if ht : p t ∧ t ≠ z then endCount L' ⟨t, ht.1⟩ else 0) := by
        rcases hec02 with h0 | h2
        · obtain ⟨P, R, hperm, hzP, hzPf, hzPs⟩ := exists_internal_piece_at hcl'.1 hdz_pos h0
          have hpd' : PairwiseEdgeDisj (P :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
          rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
          obtain ⟨A, B, hAf, hAs, hBf, hBs, hABd, hABu, _, _, _⟩ := split_piece_at_vertex P hzP hzPf hzPs
          have hLR_p := liftSub_list_props hsubG' R hpd'.2
          let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
          have hAG_p := liftSub_piece_props hsubG' A
          have hBG_p := liftSub_piece_props hsubG' B
          let AG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective A
          let BG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective B
          let wA : G.Walk A.fst.1 z := AG.walk.copy rfl (congrArg Subtype.val hAs)
          let wB : G.Walk z B.snd.1 := BG.walk.copy (congrArg Subtype.val hBf) rfl
          have hwA_pr := walk_copy_props AG.walk rfl (congrArg Subtype.val hAs)
          have hwB_pr := walk_copy_props BG.walk (congrArg Subtype.val hBf) rfl
          have hwA_e : wA.toSubgraph.edgeSet = Sym2.map Subtype.val '' A.walk.toSubgraph.edgeSet :=
            hwA_pr.2.1.trans hAG_p.2.2.1
          have hwB_e : wB.toSubgraph.edgeSet = Sym2.map Subtype.val '' B.walk.toSubgraph.edgeSet :=
            hwB_pr.2.1.trans hBG_p.2.2.1
          refine ⟨LR, A.fst.1, B.snd.1, wA, wB, hLR_p.1, hwA_pr.1.mpr AG.isPath, hwB_pr.1.mpr BG.isPath,
            fun t ht => by obtain ⟨a, _, rfl⟩ := (hAG_p.2.2.2 t).mp ((hwA_pr.2.2 t).mp ht); exact a.2,
            fun t ht => by obtain ⟨a, _, rfl⟩ := (hBG_p.2.2.2 t).mp ((hwB_pr.2.2 t).mp ht); exact a.2,
            by rw [hwA_e, hwB_e]; exact himg_disj _ _ hABd,
            by rw [hLR_p.2.1, hwA_e]; apply himg_disj
               rw [Set.disjoint_left]; intro e hR hA; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
               exact Set.disjoint_left.mp (hpd'.1 X hXR) (hABu ▸ Or.inl hA) heX,
            by rw [hLR_p.2.1, hwB_e]; apply himg_disj
               rw [Set.disjoint_left]; intro e hR hB; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
               exact Set.disjoint_left.mp (hpd'.1 X hXR) (hABu ▸ Or.inr hB) heX,
            by rw [hLR_p.2.1, hwA_e, hwB_e]
               have hU := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2
               rw [edgeUnion_cons, ← hABu] at hU
               rw [← hU, Set.image_union, Set.image_union]; ac_rfl,
            fun t => by
              rw [hLR_p.2.2 t]
              have hAB_ne : A.fst.1 ≠ B.snd.1 := fun h => P.ne_ends (Subtype.ext (hAf ▸ hBs ▸ h))
              have hsum_AB := (if_or_eq_add t A.fst.1 B.snd.1 hAB_ne).symm
              by_cases hpt : p t
              · by_cases htz : t = z
                · subst t; rw [dif_pos hpt, dif_neg (fun h => h.2 rfl)]
                  have hR0 : endCount R ⟨z, hpt⟩ = 0 := by
                    have := endCount_of_perm hperm z'; rw [endCount_cons_eq, h0] at this
                    have heq' : (⟨z, hpt⟩ : {t : V // p t}) = z' := rfl
                    rw [heq']; omega
                  have h1 : z ≠ A.fst.1 := fun h => hzPf (Subtype.ext (hAf ▸ h))
                  have h2 : z ≠ B.snd.1 := fun h => hzPs (Subtype.ext (hBs ▸ h))
                  rw [hR0, if_neg h1, if_neg h2]
                · rw [dif_pos hpt, dif_pos ⟨hpt, htz⟩, endCount_of_perm hperm, endCount_cons_eq, add_assoc, hsum_AB]
                  have hiff : (t = A.fst.1 ∨ t = B.snd.1) ↔ (⟨t, hpt⟩ = P.fst ∨ ⟨t, hpt⟩ = P.snd) := by
                    rw [hAf, hBs]; constructor <;> rintro (h | h)
                    · exact Or.inl (Subtype.ext h)
                    · exact Or.inr (Subtype.ext h)
                    · exact Or.inl (congrArg Subtype.val h)
                    · exact Or.inr (congrArg Subtype.val h)
                  rw [if_congr hiff rfl rfl, add_comm]
              · rw [dif_neg hpt, dif_neg (fun h => hpt h.1),
                  if_neg (fun h => hpt (by rw [h]; exact A.fst.2)),
                  if_neg (fun h => hpt (by rw [h]; exact B.snd.2))]⟩
        · obtain ⟨P₁, R₁, hperm1, hP1z⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount L' z')
          have hecR1 : endCount R₁ z' = 1 := by
            have := endCount_of_perm hperm1 z'; rw [endCount_cons_eq, if_pos hP1z] at this; omega
          obtain ⟨P₂, R, hperm2, hP2z⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount R₁ z')
          have hperm : L'.Perm (P₁ :: P₂ :: R) := hperm1.trans (hperm2.cons P₁)
          have hpd' : PairwiseEdgeDisj (P₁ :: P₂ :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
          rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
          have hpd2 := hpd'.2; rw [List.pairwise_cons] at hpd2
          obtain ⟨Q1, hQ1s, hQ1e, hQ1sup⟩ := orient_snd P₁ z' hP1z
          obtain ⟨Q2, hQ2s, hQ2e, hQ2sup⟩ := orient_snd P₂ z' hP2z
          have hLR_p := liftSub_list_props hsubG' R hpd2.2
          let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
          have hQ1G_p := liftSub_piece_props hsubG' Q1
          have hQ2G_p := liftSub_piece_props hsubG' Q2
          let Q1G := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q1
          let Q2G := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q2
          let wA : G.Walk Q1.fst.1 z := Q1G.walk.copy rfl (congrArg Subtype.val hQ1s)
          let wB : G.Walk z Q2.fst.1 := Q2G.walk.reverse.copy (congrArg Subtype.val hQ2s) rfl
          have hwA_pr := walk_copy_props Q1G.walk rfl (congrArg Subtype.val hQ1s)
          have hwB_pr := walk_copy_props Q2G.walk.reverse (congrArg Subtype.val hQ2s) rfl
          have hwA_e : wA.toSubgraph.edgeSet = Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet :=
            hwA_pr.2.1.trans (hQ1G_p.2.2.1.trans (congrArg _ hQ1e))
          have hwB_e : wB.toSubgraph.edgeSet = Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet := by
            have hrev : Q2G.walk.reverse.toSubgraph.edgeSet = Q2G.walk.toSubgraph.edgeSet := by
              ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
            exact hwB_pr.2.1.trans (hrev.trans (hQ2G_p.2.2.1.trans (congrArg _ hQ2e)))
          refine ⟨LR, Q1.fst.1, Q2.fst.1, wA, wB, hLR_p.1, hwA_pr.1.mpr Q1G.isPath, hwB_pr.1.mpr Q2G.isPath.reverse,
            fun t ht => by obtain ⟨a, _, rfl⟩ := (hQ1G_p.2.2.2 t).mp ((hwA_pr.2.2 t).mp ht); exact a.2,
            fun t ht => by
              have ht' : t ∈ Q2G.walk.support := by simpa [Walk.support_reverse] using (hwB_pr.2.2 t).mp ht
              obtain ⟨a, _, rfl⟩ := (hQ2G_p.2.2.2 t).mp ht'; exact a.2,
            by rw [hwA_e, hwB_e]; exact himg_disj _ _ (hpd'.1 P₂ List.mem_cons_self),
            by rw [hLR_p.2.1, hwA_e]; apply himg_disj
               rw [Set.disjoint_left]; intro e hR h1; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
               exact Set.disjoint_left.mp (hpd'.1 X (List.mem_cons_of_mem _ hXR)) h1 heX,
            by rw [hLR_p.2.1, hwB_e]; apply himg_disj
               rw [Set.disjoint_left]; intro e hR h2; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
               exact Set.disjoint_left.mp (hpd2.1 X hXR) h2 heX,
            by rw [hLR_p.2.1, hwA_e, hwB_e]
               have hU := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2
               rw [edgeUnion_cons, edgeUnion_cons] at hU
               rw [← hU, Set.image_union, Set.image_union]; ac_rfl,
            fun t => by
              rw [hLR_p.2.2 t]
              by_cases hpt : p t
              · by_cases htz : t = z
                · subst t; rw [dif_pos hpt, dif_neg (fun h => h.2 rfl)]
                  have hR0 : endCount R ⟨z, hpt⟩ = 0 := by
                    have := endCount_of_perm hperm2 z'; rw [endCount_cons_eq, if_pos hP2z] at this
                    have heq' : (⟨z, hpt⟩ : {t : V // p t}) = z' := rfl
                    rw [heq']; omega
                  have h1 : z ≠ Q1.fst.1 := fun h => (hQ1s ▸ Q1.ne_ends) (Subtype.ext h.symm)
                  have h2 : z ≠ Q2.fst.1 := fun h => (hQ2s ▸ Q2.ne_ends) (Subtype.ext h.symm)
                  rw [hR0, if_neg h1, if_neg h2]
                · rw [dif_pos hpt, dif_pos ⟨hpt, htz⟩, endCount_of_perm hperm, endCount_cons_eq, endCount_cons_eq]
                  have hiff1 : (t = Q1.fst.1) ↔ (⟨t, hpt⟩ = P₁.fst ∨ ⟨t, hpt⟩ = P₁.snd) := by
                    rw [← hQ1sup.2 ⟨t, hpt⟩, hQ1s]
                    exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) htz)⟩
                  have hiff2 : (t = Q2.fst.1) ↔ (⟨t, hpt⟩ = P₂.fst ∨ ⟨t, hpt⟩ = P₂.snd) := by
                    rw [← hQ2sup.2 ⟨t, hpt⟩, hQ2s]
                    exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) htz)⟩
                  rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]; omega
              · rw [dif_neg hpt, dif_neg (fun h => hpt h.1),
                  if_neg (fun h => hpt (by rw [h]; exact Q1.fst.2)),
                  if_neg (fun h => hpt (by rw [h]; exact Q2.fst.2))]⟩
      obtain ⟨LR, pA, pB, wA, wB, hpdLR, hwA_p, hwB_p, hwA_sub, hwB_sub, hAB_d, hRA_d, hRB_d, hcov_G', hec_G'⟩ := hex_AB
      have hLR_sub : edgeUnion LR ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_left.trans Set.subset_union_left
      have hwA_esub : wA.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_right.trans Set.subset_union_left
      have hwB_esub : wB.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_right
      obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail wA hwA_p T1 hT1_p hz_out.2.1 (fun t h1 h2 => by
        have hpt := hwA_sub t h1
        simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h | h | h | h <;> subst t
        · rfl
        · exact absurd rfl hpt.2.2.2.1
        · exact absurd rfl hpt.2.2.1
        · exact absurd rfl hpt.2.2.2.2
        · exact absurd rfl hpt.2.1)
      obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail wB.reverse hwB_p.reverse T2 hT2_p hz_out.2.1 (fun t h1 h2 => by
        have hpt := hwB_sub t (by simpa [Walk.support_reverse] using h1)
        simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h | h | h | h <;> subst t
        · rfl
        · exact absurd rfl hpt.2.2.2.2
        · exact absurd rfl hpt.2.2.2.1
        · exact absurd rfl hpt.1
        · exact absurd rfl hpt.2.1)
      have hwB_rev_e : wB.reverse.toSubgraph.edgeSet = wB.toSubgraph.edgeSet := by
        ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
      rw [hwB_rev_e] at hM2e
      let M3 : PathPiece G := ⟨x, y, T3, hT3_p, hxy_ne⟩
      let L2 := M1 :: M2 :: LR
      have hec_L : ∀ t : V, endCount (M3 :: L2) t =
          (if ht : p t ∧ t ≠ z then endCount L' ⟨t, ht.1⟩ else 0) +
            (if t = x then 1 else 0) + (if t = y then 1 else 0) + (if t = v then 2 else 0) := by
        intro t
        rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hM2f, hM2s, ← hec_G' t]
        simp only [M3]
        have hpAv : pA ≠ v := (hwA_sub pA (Walk.start_mem_support _)).2.1
        have hpBv : pB ≠ v := (hwB_sub pB (Walk.end_mem_support _)).2.1
        have h1 := if_or_eq_add t x y hxy_ne
        have h2 := if_or_eq_add t pA v hpAv
        have h3 := if_or_eq_add t pB v hpBv
        rw [h1, h2, h3, if_two_eq_add_one (t = v)]; omega
      refine hfinish (M3 :: L2) ⟨?_, ?_⟩
        (fun t hpt htz => by
          rw [hec_L t, dif_pos ⟨hpt, htz⟩, if_neg hpt.2.2.2.1, if_neg hpt.2.2.2.2, if_neg hpt.2.1, add_zero, add_zero, add_zero])
        (by rw [hec_L u]; simp [p, hxu.symm, hyu.symm, huv_ne])
        (by rw [hec_L v]; simp [p, hxv.symm, hyv.symm])
        (by rw [hec_L w]; simp [p, hxw.symm, hyw.symm, hvw_ne.symm])
        (by rw [hec_L x]; simp [p, hxy_ne, hxv])
        (by rw [hec_L y]; simp [p, hxy_ne.symm, hyv])
        (Or.inr ⟨by rw [hec_L z]; simp [hz_out.2.2.2.1, hz_out.2.2.2.2, hz_out.2.1], (hdeg'_par z').mp hpar_z⟩)
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun X hX => ?_, ?_⟩
        · rcases List.mem_cons.mp hX with rfl | hX
          · rw [hM1e, Set.disjoint_union_right]; exact ⟨(hG'_disj_K12.mono hwA_esub hT3_sub).symm, hT13_d.symm⟩
          rcases List.mem_cons.mp hX with rfl | hXR
          · rw [hM2e, Set.disjoint_union_right]; exact ⟨(hG'_disj_K12.mono hwB_esub hT3_sub).symm, hT23_d.symm⟩
          · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            exact (hG'_disj_K12.mono (hXsub.trans hLR_sub) hT3_sub).symm
        · rw [List.pairwise_cons]
          refine ⟨fun X hX => ?_, ?_⟩
          · rcases List.mem_cons.mp hX with rfl | hXR
            · rw [hM1e, hM2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
              exact ⟨⟨hAB_d, hG'_disj_K12.mono hwA_esub hT2_sub⟩, ⟨(hG'_disj_K12.mono hwB_esub hT1_sub).symm, hT12_d⟩⟩
            · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
              rw [hM1e, Set.disjoint_union_left]
              exact ⟨hRA_d.symm.mono Set.Subset.rfl hXsub, (hG'_disj_K12.mono (hXsub.trans hLR_sub) hT1_sub).symm⟩
          · rw [List.pairwise_cons]
            refine ⟨fun X hXR => ?_, hpdLR⟩
            have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            rw [hM2e, Set.disjoint_union_left]
            exact ⟨hRB_d.symm.mono Set.Subset.rfl hXsub, (hG'_disj_K12.mono (hXsub.trans hLR_sub) hT2_sub).symm⟩
      · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, ← hG_part]
        have hM3_e : M3.walk.toSubgraph.edgeSet = T3.toSubgraph.edgeSet := rfl
        rw [hM3_e, ← hcov_G', ← hT123_u]; exact union_rearr_f _ _ _ _ _ _
    · -- `Odd (G'.degree z')`, so `endCount L' z' = 1`: extend unique `P` by `T1`, add `T2, T3`!
      have hecz' : endCount L' z' = 1 := hcl'.2.1 z' (Nat.not_even_iff_odd.mp hpar_z)
      obtain ⟨P, R, hperm, hPz⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount L' z')
      obtain ⟨Q, hQs, hQe, hQsup⟩ := orient_snd P z' hPz
      have hpd' : PairwiseEdgeDisj (P :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
      have hLR_p := liftSub_list_props hsubG' R hpd'.2
      let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
      have hQG_p := liftSub_piece_props hsubG' Q
      let QG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q
      let wQ : G.Walk Q.fst.1 z := QG.walk.copy rfl (congrArg Subtype.val hQs)
      have hwQ_pr := walk_copy_props QG.walk rfl (congrArg Subtype.val hQs)
      have hwQ_e : wQ.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet :=
        hwQ_pr.2.1.trans (hQG_p.2.2.1.trans (congrArg _ hQe))
      have hwQ_sub : ∀ t ∈ wQ.support, p t := fun t ht => by
        obtain ⟨a, _, rfl⟩ := (hQG_p.2.2.2 t).mp ((hwQ_pr.2.2 t).mp ht); exact a.2
      obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail wQ (hwQ_pr.1.mpr QG.isPath) T1 hT1_p hz_out.2.1 (fun t h1 h2 => by
          have hpt := hwQ_sub t h1
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h | h | h | h | h <;> subst t
          · rfl
          · exact absurd rfl hpt.2.2.2.1
          · exact absurd rfl hpt.2.2.1
          · exact absurd rfl hpt.2.2.2.2
          · exact absurd rfl hpt.2.1)
      let M2 : PathPiece G := ⟨z, v, T2, hT2_p, hz_out.2.1⟩
      let M3 : PathPiece G := ⟨x, y, T3, hT3_p, hxy_ne⟩
      have hP_sub : P.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet P.walk ((Walk.mem_edges_toSubgraph _).mp he)
      have hR_sub : edgeUnion R ⊆ G'.edgeSet := fun e he => by
        obtain ⟨X, _, heX⟩ := Set.mem_iUnion₂.mp he; exact Walk.edges_subset_edgeSet X.walk ((Walk.mem_edges_toSubgraph _).mp heX)
      have hU_PR : P.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
        have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2; rw [edgeUnion_cons] at this; exact this
      have hPR_d : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion R) := by
        rw [Set.disjoint_left]; intro e h1 h2; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp h2
        exact Set.disjoint_left.mp (hpd'.1 X hXR) h1 heX
      have hS_T : ∀ (S : Set (Sym2 {t : V // p t})) (T : Set (Sym2 V)), S ⊆ G'.edgeSet → T ⊆ K12 →
          Disjoint (Sym2.map Subtype.val '' S) T := fun S T hS hT => hG'_disj_K12.mono (Set.image_mono hS) hT
      have hec_L : ∀ t : V, endCount (M1 :: M2 :: M3 :: LR) t =
          (if ht : p t then endCount L' ⟨t, ht⟩ else 0) +
            (if t = x then 1 else 0) + (if t = y then 1 else 0) + (if t = v then 2 else 0) := by
        intro t
        rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hLR_p.2.2 t]
        simp only [M2, M3]
        have h1 := if_or_eq_add t Q.fst.1 v Q.fst.2.2.1
        have h2 := if_or_eq_add t z v hz_out.2.1
        have h3 := if_or_eq_add t x y hxy_ne
        rw [if_two_eq_add_one (t = v)]
        by_cases hpt : p t
        · rw [dif_pos hpt, dif_pos hpt, endCount_of_perm hperm, endCount_cons_eq, h1, h2, h3]
          have hP_if : (if (⟨t, hpt⟩ : {t : V // p t}) = P.fst ∨ ⟨t, hpt⟩ = P.snd then (1 : ℕ) else 0) =
              (if t = Q.fst.1 then 1 else 0) + (if t = z then 1 else 0) := by
            have hQf_z : Q.fst.1 ≠ z := fun h => (hQs ▸ Q.ne_ends) (Subtype.ext h)
            have hiff : ((⟨t, hpt⟩ : {t : V // p t}) = P.fst ∨ ⟨t, hpt⟩ = P.snd) ↔ (t = Q.fst.1 ∨ t = z) := by
              rw [← hQsup.2 ⟨t, hpt⟩, hQs]
              constructor <;> rintro (h | h)
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (congrArg Subtype.val h)
              · exact Or.inl (Subtype.ext h)
              · exact Or.inr (Subtype.ext h)
            rw [if_congr hiff rfl rfl]
            exact if_or_eq_add t Q.fst.1 z hQf_z
          rw [hP_if]; omega
        · have hQ_nt : t ≠ Q.fst.1 := fun h => hpt (by rw [h]; exact Q.fst.2)
          have hz_nt : t ≠ z := fun h => hpt (by rw [h]; exact hz_out)
          rw [dif_neg hpt, dif_neg hpt, h1, h2, h3, if_neg hQ_nt, if_neg hz_nt]; omega
      refine hfinish (M1 :: M2 :: M3 :: LR) ⟨?_, ?_⟩
        (fun t hpt _ => by rw [hec_L t, dif_pos hpt, if_neg hpt.2.2.2.1, if_neg hpt.2.2.2.2, if_neg hpt.2.1, add_zero, add_zero, add_zero])
        (by rw [hec_L u, dif_neg (fun h => h.1 rfl)]; simp [hxu.symm, hyu.symm, huv_ne])
        (by rw [hec_L v, dif_neg (fun h => h.2.1 rfl)]; simp [hxv.symm, hyv.symm])
        (by rw [hec_L w, dif_neg (fun h => h.2.2.1 rfl)]; simp [hxw.symm, hyw.symm, hvw_ne.symm])
        (by rw [hec_L x, dif_neg (fun h => h.2.2.2.1 rfl)]; simp [hxy_ne, hxv])
        (by rw [hec_L y, dif_neg (fun h => h.2.2.2.2 rfl)]; simp [hxy_ne.symm, hyv])
        (Or.inl (by rw [hec_L z, dif_pos hz_out]; simp [hz_out.2.2.2.1, hz_out.2.2.2.2, hz_out.2.1]; rfl))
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
        change (Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet ∪ T1.toSubgraph.edgeSet) ∪
          (T2.toSubgraph.edgeSet ∪ (T3.toSubgraph.edgeSet ∪ Sym2.map Subtype.val '' edgeUnion R)) = G.edgeSet
        rw [← hG_part, ← hU_PR, ← hT123_u, Set.image_union]; exact union_rearr_a _ _ _ _ _

end Erdos583.C1HCC5
