import C1HCC5444K5b0

/-!
# HalfClean `C5_444` Part 2B: `K₅` 2-out Del + Master `halfClean_C5_444_lift`
-/

open SimpleGraph Finset
open Erdos583.C5BlockReduction Erdos583.C5CleanPair
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C1HCBase
open Erdos583.C1HCC3

namespace Erdos583.C1HCC5

private lemma K13_T_disj {α : Type*} {u v w a b a' b' : α}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hau : a ≠ u) (hav : a ≠ v) (haw : a ≠ w)
    (hbu : b ≠ u) (hbv : b ≠ v) (hbw : b ≠ w) (hab : a ≠ b)
    (ha' : a' ≠ u ∧ a' ≠ v ∧ a' ≠ w ∧ a' ≠ a ∧ a' ≠ b)
    (hb' : b' ≠ u ∧ b' ≠ v ∧ b' ≠ w ∧ b' ≠ a ∧ b' ≠ b) (ha'b' : a' ≠ b') :
    Disjoint ({s(a', a), s(a, b), s(b, u), s(u, v)} : Set (Sym2 α))
             ({s(a', b'), s(b', b), s(b, w), s(w, a), s(a, v)} : Set (Sym2 α)) ∧
    Disjoint ({s(a', a), s(a, b), s(b, u), s(u, v)} : Set (Sym2 α))
             ({s(a, u), s(u, w), s(w, v), s(v, b)} : Set (Sym2 α)) ∧
    Disjoint ({s(a', b'), s(b', b), s(b, w), s(w, a), s(a, v)} : Set (Sym2 α))
             ({s(a, u), s(u, w), s(w, v), s(v, b)} : Set (Sym2 α)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Set.disjoint_left]
  · rintro e (rfl | rfl | rfl | rfl) (h | h | h | h | h) <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact ha'.1 h1 | exact ha'.2.1 h1 | exact ha'.2.2.1 h1 | exact ha'.2.2.2.1 h1 | exact ha'.2.2.2.2 h1
        | exact ha'.1 h1.symm | exact ha'.2.1 h1.symm | exact ha'.2.2.1 h1.symm | exact ha'.2.2.2.1 h1.symm | exact ha'.2.2.2.2 h1.symm
        | exact ha'.1 h2 | exact ha'.2.1 h2 | exact ha'.2.2.1 h2 | exact ha'.2.2.2.1 h2 | exact ha'.2.2.2.2 h2
        | exact ha'.1 h2.symm | exact ha'.2.1 h2.symm | exact ha'.2.2.1 h2.symm | exact ha'.2.2.2.1 h2.symm | exact ha'.2.2.2.2 h2.symm
        | exact hb'.1 h1 | exact hb'.2.1 h1 | exact hb'.2.2.1 h1 | exact hb'.2.2.2.1 h1 | exact hb'.2.2.2.2 h1
        | exact hb'.1 h1.symm | exact hb'.2.1 h1.symm | exact hb'.2.2.1 h1.symm | exact hb'.2.2.2.1 h1.symm | exact hb'.2.2.2.2 h1.symm
        | exact hb'.1 h2 | exact hb'.2.1 h2 | exact hb'.2.2.1 h2 | exact hb'.2.2.2.1 h2 | exact hb'.2.2.2.2 h2
        | exact hb'.1 h2.symm | exact hb'.2.1 h2.symm | exact hb'.2.2.1 h2.symm | exact hb'.2.2.2.1 h2.symm | exact hb'.2.2.2.2 h2.symm
  · rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact ha'.1 h1 | exact ha'.2.1 h1 | exact ha'.2.2.1 h1 | exact ha'.2.2.2.1 h1 | exact ha'.2.2.2.2 h1
        | exact ha'.1 h2 | exact ha'.2.1 h2 | exact ha'.2.2.1 h2 | exact ha'.2.2.2.1 h2 | exact ha'.2.2.2.2 h2
  · rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h | h) <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact ha'.1 h1 | exact ha'.2.1 h1 | exact ha'.2.2.1 h1 | exact ha'.2.2.2.1 h1 | exact ha'.2.2.2.2 h1
        | exact hb'.1 h1 | exact hb'.2.1 h1 | exact hb'.2.2.1 h1 | exact hb'.2.2.2.1 h1 | exact hb'.2.2.2.2 h1
        | exact hb'.1 h2 | exact hb'.2.1 h2 | exact hb'.2.2.1 h2 | exact hb'.2.2.2.1 h2 | exact hb'.2.2.2.2 h2

private lemma K13_Q_disj {α : Type*} {u v w x y x' y' : α}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w) (hxy : x ≠ y)
    (hx' : x' ≠ u ∧ x' ≠ v ∧ x' ≠ w ∧ x' ≠ x ∧ x' ≠ y)
    (hy' : y' ≠ u ∧ y' ≠ v ∧ y' ≠ w ∧ y' ≠ x ∧ y' ≠ y) (hx'y' : x' ≠ y') :
    Disjoint ({s(v, x), s(x, x'), s(x', y'), s(y', y), s(y, w)} : Set (Sym2 α))
             ({s(x, u), s(u, y), s(y, v), s(v, w)} : Set (Sym2 α)) ∧
    Disjoint ({s(v, x), s(x, x'), s(x', y'), s(y', y), s(y, w)} : Set (Sym2 α))
             ({s(y, x), s(x, w), s(w, u), s(u, v)} : Set (Sym2 α)) ∧
    Disjoint ({s(x, u), s(u, y), s(y, v), s(v, w)} : Set (Sym2 α))
             ({s(y, x), s(x, w), s(w, u), s(u, v)} : Set (Sym2 α)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Set.disjoint_left]
  · rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h | h) <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact hx'.1 h1 | exact hx'.2.1 h1 | exact hx'.2.2.1 h1 | exact hx'.2.2.2.1 h1 | exact hx'.2.2.2.2 h1
        | exact hx'.1 h1.symm | exact hx'.2.1 h1.symm | exact hx'.2.2.1 h1.symm | exact hx'.2.2.2.1 h1.symm | exact hx'.2.2.2.2 h1.symm
        | exact hx'.1 h2 | exact hx'.2.1 h2 | exact hx'.2.2.1 h2 | exact hx'.2.2.2.1 h2 | exact hx'.2.2.2.2 h2
        | exact hx'.1 h2.symm | exact hx'.2.1 h2.symm | exact hx'.2.2.1 h2.symm | exact hx'.2.2.2.1 h2.symm | exact hx'.2.2.2.2 h2.symm
        | exact hy'.1 h1 | exact hy'.2.1 h1 | exact hy'.2.2.1 h1 | exact hy'.2.2.2.1 h1 | exact hy'.2.2.2.2 h1
        | exact hy'.1 h1.symm | exact hy'.2.1 h1.symm | exact hy'.2.2.1 h1.symm | exact hy'.2.2.2.1 h1.symm | exact hy'.2.2.2.2 h1.symm
        | exact hy'.1 h2 | exact hy'.2.1 h2 | exact hy'.2.2.1 h2 | exact hy'.2.2.2.1 h2 | exact hy'.2.2.2.2 h2
        | exact hy'.1 h2.symm | exact hy'.2.1 h2.symm | exact hy'.2.2.1 h2.symm | exact hy'.2.2.2.1 h2.symm | exact hy'.2.2.2.2 h2.symm
  · rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h | h) <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        | exact hx'.1 h1 | exact hx'.2.1 h1 | exact hx'.2.2.1 h1 | exact hx'.2.2.2.1 h1 | exact hx'.2.2.2.2 h1
        | exact hx'.1 h1.symm | exact hx'.2.1 h1.symm | exact hx'.2.2.1 h1.symm | exact hx'.2.2.2.1 h1.symm | exact hx'.2.2.2.2 h1.symm
        | exact hx'.1 h2 | exact hx'.2.1 h2 | exact hx'.2.2.1 h2 | exact hx'.2.2.2.1 h2 | exact hx'.2.2.2.2 h2
        | exact hx'.1 h2.symm | exact hx'.2.1 h2.symm | exact hx'.2.2.1 h2.symm | exact hx'.2.2.2.1 h2.symm | exact hx'.2.2.2.2 h2.symm
        | exact hy'.1 h1 | exact hy'.2.1 h1 | exact hy'.2.2.1 h1 | exact hy'.2.2.2.1 h1 | exact hy'.2.2.2.2 h1
        | exact hy'.1 h1.symm | exact hy'.2.1 h1.symm | exact hy'.2.2.1 h1.symm | exact hy'.2.2.2.1 h1.symm | exact hy'.2.2.2.2 h1.symm
        | exact hy'.1 h2 | exact hy'.2.1 h2 | exact hy'.2.2.1 h2 | exact hy'.2.2.2.1 h2 | exact hy'.2.2.2.2 h2
        | exact hy'.1 h2.symm | exact hy'.2.1 h2.symm | exact hy'.2.2.1 h2.symm | exact hy'.2.2.2.1 h2.symm | exact hy'.2.2.2.2 h2.symm
  · rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›

set_option maxHeartbeats 2400000 in
/-- **`C5_444` Case 2B.3 (`K₅` 2-out, `x' ≠ y' ∧ G.Adj x' y'`):**
Removes `{u, v, w, x, y}` and deletes edge `s(x'', y'')`, handling:
- Case A: `|V| = 7` (`d'(x'') = d'(y'') = 0`)
- Case B (Gap #2): `Cx ≠ Cy` and BOTH components `exc_full` via `exc_deg_le3_two_end_decomp`
- Case C: `≤ 1` `exc_full` component via `halfClean_C5_444_K5_2out_del_given_L'`! -/
theorem halfClean_C5_444_K5_2out_del {V : Type*} [Fintype V] [DecidableEq V]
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
    (hx'y'_ne : x' ≠ y') (hx'y' : G.Adj x' y')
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
  let p : V → Prop := fun t => t ≠ u ∧ t ≠ v ∧ t ≠ w ∧ t ≠ x ∧ t ≠ y
  let x'' : {t : V // p t} := ⟨x', hx'_out⟩
  let y'' : {t : V // p t} := ⟨y', hy'_out⟩
  let G' : SimpleGraph {t : V // p t} :=
    { Adj := fun a b => G.Adj a.1 b.1 ∧ s(a, b) ≠ s(x'', y'')
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => G.ne_of_adj h1 rfl⟩ }
  let : DecidableRel G'.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1 ∧ s(a, b) ≠ s(x'', y'')))
  have hsubG' : ∀ a b : {t : V // p t}, G'.Adj a b → G.Adj a.1 b.1 := fun _ _ h => h.1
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
  have hdx'_ge2 : 2 ≤ G.degree x' := by
    have hsub : ({x, y'} : Finset V) ⊆ G.neighborFinset x' := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h <;> rw [h]
      · exact (mem_neighborFinset G x' x).mpr hxx'.symm
      · exact (mem_neighborFinset G x' y').mpr hx'y'
    have := Finset.card_le_card hsub; rw [Finset.card_pair hy'_out.2.2.2.1.symm, G.card_neighborFinset_eq_degree] at this; exact this
  have hdy'_ge2 : 2 ≤ G.degree y' := by
    have hsub : ({y, x'} : Finset V) ⊆ G.neighborFinset y' := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h <;> rw [h]
      · exact (mem_neighborFinset G y' y).mpr hyy'.symm
      · exact (mem_neighborFinset G y' x').mpr hx'y'.symm
    have := Finset.card_le_card hsub; rw [Finset.card_pair hx'_out.2.2.2.2.symm, G.card_neighborFinset_eq_degree] at this; exact this
  have hG'_deg : ∀ z : {t : V // p t}, G'.degree z =
      if z.1 = x' ∨ z.1 = y' then G.degree z.1 - 2 else G.degree z.1 := by
    intro z
    by_cases hzx : z.1 = x'
    · rw [if_pos (Or.inl hzx)]
      have hzx' : z = x'' := Subtype.ext hzx; subst hzx'
      have hbij : (G'.neighborFinset x'').image Subtype.val = ((G.neighborFinset x').erase x).erase y' := by
        ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨a, ⟨hG, hne⟩, rfl⟩
          refine ⟨fun h => hne (by rw [show a = y'' from Subtype.ext h]), a.2.2.2.2.1, hG⟩
        · rintro ⟨hty', htx, hxt⟩
          have hpt : p t := by
            by_contra hnt; rcases hbdry x' t hx'_out hnt hxt with ⟨_, hx⟩ | ⟨hy, _⟩; exact htx hx; exact hx'y'_ne hy
          refine ⟨⟨t, hpt⟩, ⟨hxt, fun h => ?_⟩, rfl⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hty' (congrArg Subtype.val h2)
          · exact hx'y'_ne (congrArg Subtype.val h1)
      have hx_in : x ∈ G.neighborFinset x' := (mem_neighborFinset G x' x).mpr hxx'.symm
      have hy'_in : y' ∈ (G.neighborFinset x').erase x := Finset.mem_erase.mpr ⟨hy'_out.2.2.2.1, (mem_neighborFinset G x' y').mpr hx'y'⟩
      rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        Finset.card_erase_of_mem hy'_in, Finset.card_erase_of_mem hx_in, G.card_neighborFinset_eq_degree]; change G.degree x' - 1 - 1 = G.degree x' - 2; omega
    · by_cases hzy : z.1 = y'
      · rw [if_pos (Or.inr hzy)]
        have hzy' : z = y'' := Subtype.ext hzy; subst hzy'
        have hbij : (G'.neighborFinset y'').image Subtype.val = ((G.neighborFinset y').erase y).erase x' := by
          ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
          constructor
          · rintro ⟨a, ⟨hG, hne⟩, rfl⟩
            refine ⟨fun h => hne (by rw [show a = x'' from Subtype.ext h, Sym2.eq_swap]), a.2.2.2.2.2, hG⟩
          · rintro ⟨htx', hty, hyt⟩
            have hpt : p t := by
              by_contra hnt; rcases hbdry y' t hy'_out hnt hyt with ⟨hx, _⟩ | ⟨_, hy⟩; exact hx'y'_ne.symm hx; exact hty hy
            refine ⟨⟨t, hpt⟩, ⟨hyt, fun h => ?_⟩, rfl⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hx'y'_ne.symm (congrArg Subtype.val h1)
            · exact htx' (congrArg Subtype.val h2)
        have hy_in : y ∈ G.neighborFinset y' := (mem_neighborFinset G y' y).mpr hyy'.symm
        have hx'_in : x' ∈ (G.neighborFinset y').erase y := Finset.mem_erase.mpr ⟨hx'_out.2.2.2.2, (mem_neighborFinset G y' x').mpr hx'y'.symm⟩
        rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
          Finset.card_erase_of_mem hx'_in, Finset.card_erase_of_mem hy_in, G.card_neighborFinset_eq_degree]; change G.degree y' - 1 - 1 = G.degree y' - 2; omega
      · rw [if_neg (fun h => h.elim hzx hzy)]
        have hbij : (G'.neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
          ext t; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨a, ⟨hG, _⟩, rfl⟩; exact hG
          · intro hzt
            have hpt : p t := by
              by_contra hnt; rcases hbdry z.1 t z.2 hnt hzt with ⟨hx, _⟩ | ⟨hy, _⟩; exact hzx hx; exact hzy hy
            refine ⟨⟨t, hpt⟩, ⟨hzt, fun h => ?_⟩, rfl⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hzx (congrArg Subtype.val h1)
            · exact hzy (congrArg Subtype.val h1)
        rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
          G.card_neighborFinset_eq_degree]
  have hG'_par : ∀ z : {t : V // p t}, Even (G'.degree z) ↔ Even (G.degree z.1) := fun z => by
    rw [hG'_deg z]
    by_cases h : z.1 = x' ∨ z.1 = y'
    · rw [if_pos h]
      rcases h with hx | hy
      · rw [hx, Nat.even_sub hdx'_ge2]; simp
      · rw [hy, Nat.even_sub hdy'_ge2]; simp
    · rw [if_neg h]
  have hΔ' : ∀ z, G'.degree z ≤ 5 := fun z => by
    rw [hG'_deg z]; split_ifs <;> have := hΔ z.1 <;> omega
  -- Every vertex of `G'` is in `Cx` or `Cy`!
  let Cx : G'.ConnectedComponent := G'.connectedComponentMk x''
  let Cy : G'.ConnectedComponent := G'.connectedComponentMk y''
  have hreach_xy : ∀ z : {t : V // p t}, G'.Reachable z x'' ∨ G'.Reachable z y'' := by
    intro z
    have haux : ∀ {a b : V} (W : G.Walk a b) (ha : p a), ¬p b →
        G'.Reachable ⟨a, ha⟩ x'' ∨ G'.Reachable ⟨a, ha⟩ y'' := by
      intro a b W
      induction W with
      | nil => intro ha hna; exact absurd ha hna
      | @cons a c b hac rest ih =>
        intro ha hnb
        by_cases hpc : p c
        · by_cases heq : s(⟨a, ha⟩, ⟨c, hpc⟩) = s(x'', y'')
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl (by rw [h1])
            · exact Or.inr (by rw [h1])
          · have hadj : G'.Adj ⟨a, ha⟩ ⟨c, hpc⟩ := ⟨hac, heq⟩
            rcases ih hpc hnb with h1 | h2
            · exact Or.inl (hadj.reachable.trans h1)
            · exact Or.inr (hadj.reachable.trans h2)
        · rcases hbdry a c ha hpc hac with ⟨hax', _⟩ | ⟨hay', _⟩
          · exact Or.inl (by rw [show (⟨a, ha⟩ : {t : V // p t}) = x'' from Subtype.ext hax'])
          · exact Or.inr (by rw [show (⟨a, ha⟩ : {t : V // p t}) = y'' from Subtype.ext hay'])
    obtain ⟨W⟩ := hconn z.1 x
    exact haux W z.2 (fun h => h.2.2.2.1 rfl)
  have hcomp_cov : ∀ z : {t : V // p t}, G'.connectedComponentMk z = Cx ∨ G'.connectedComponentMk z = Cy := fun z =>
    (hreach_xy z).elim (fun h => Or.inl (ConnectedComponent.eq.mpr h)) (fun h => Or.inr (ConnectedComponent.eq.mpr h))
  let B₀' : Finset {t : V // p t} := Finset.univ.filter (fun t => t.1 ∈ B₀)
  have hB0'_def : ∀ z : {t : V // p t}, z ∈ B₀' ↔ z.1 ∈ B₀ := fun z => by simp [B₀']
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => (hG'_par z).mpr (hB₀ z.1 ((hB0'_def z).mp hz))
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
  -- Partition `G.edgeSet` into `G'` and `K13`!
  let K13 : Set (Sym2 V) := {s(x', x), s(x, y), s(y, u), s(u, v), s(x', y'), s(y', y), s(y, w),
    s(w, x), s(x, v), s(x, u), s(u, w), s(w, v), s(v, y)}
  have hG_part : (Sym2.map Subtype.val '' G'.edgeSet) ∪ K13 = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, Set.mem_image, SimpleGraph.mem_edgeSet, K13, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨e', he', hmap⟩ | hK)
      · induction e' using Sym2.ind with | _ a' b' =>
        simp only [SimpleGraph.mem_edgeSet] at he'
        have hm : s(a'.1, b'.1) = s(a, b) := hmap
        rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he'.1; exact he'.1.symm
      · rcases hK with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]) <;>
          first
            | exact hxx' | exact hxx'.symm | exact hxy | exact hxy.symm | exact huy | exact huy.symm
            | exact huv | exact huv.symm | exact hx'y' | exact hx'y'.symm | exact hyy' | exact hyy'.symm
            | exact hwy | exact hwy.symm | exact hwx | exact hwx.symm | exact hvx | exact hvx.symm
            | exact hux | exact hux.symm | exact hwu | exact hwu.symm | exact hvw | exact hvw.symm
            | exact hvy | exact hvy.symm
    · intro hab
      by_cases hpa : p a
      · by_cases hpb : p b
        · by_cases heq : s(⟨a, hpa⟩, ⟨b, hpb⟩) = s(x'', y'')
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : a = x' := congrArg Subtype.val h1
              have h2' : b = y' := congrArg Subtype.val h2
              rw [h1', h2']; exact Or.inr (by simp only [eq_self_iff_true, true_or, or_true])
            · have h1' : a = y' := congrArg Subtype.val h1
              have h2' : b = x' := congrArg Subtype.val h2
              rw [h1', h2']; exact Or.inr (by right; right; right; right; left; exact Sym2.eq_swap)
          · exact Or.inl ⟨s(⟨a, hpa⟩, ⟨b, hpb⟩), ⟨hab, heq⟩, rfl⟩
        · rcases hbdry a b hpa hpb hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb]; exact Or.inr (by first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true])))
      · by_cases hpb : p b
        · rcases hbdry b a hpb hpa hab.symm with ⟨hb, ha⟩ | ⟨hb, ha⟩ <;> (rw [ha, hb]; exact Or.inr (by first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true])))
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
            (rw [ha, hb] at hab ⊢; first | exact absurd rfl (G.ne_of_adj hab) | exact Or.inr (by first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true])))
  have hG'_disj_K13 : Disjoint (Sym2.map Subtype.val '' G'.edgeSet) K13 := by
    rw [Set.disjoint_left]; rintro e ⟨e', he', rfl⟩ hK
    induction e' using Sym2.ind with | _ a' b' =>
    simp only [SimpleGraph.mem_edgeSet] at he'
    simp only [K13, Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    have ha' := a'.2; have hb' := b'.2
    rcases hK with h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hb'.2.2.2.1 h2; exact ha'.2.2.2.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.2.2.2.1 h1; exact ha'.2.2.2.2 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.2.2.2.2 h1; exact ha'.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.1 h1; exact ha'.2.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact he'.2 (by rw [show a' = x'' from Subtype.ext h1, show b' = y'' from Subtype.ext h2])
      · exact he'.2 (by rw [show a' = y'' from Subtype.ext h1, show b' = x'' from Subtype.ext h2, Sym2.eq_swap])
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hb'.2.2.2.2 h2; exact ha'.2.2.2.2 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.2.2.2.2 h1; exact ha'.2.2.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.2.2.1 h1; exact ha'.2.2.2.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.2.2.2.1 h1; exact ha'.2.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.2.2.2.1 h1; exact ha'.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.1 h1; exact ha'.2.2.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.2.2.1 h1; exact ha'.2.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha'.2.1 h1; exact ha'.2.2.2.2 h1
  -- **CASE A:** `G'.degree x'' = 0 ∧ G'.degree y'' = 0` (`|V| = 7`, `G'.edgeSet = ∅`)!
  by_cases hdeg0 : G'.degree x'' = 0 ∧ G'.degree y'' = 0
  · obtain ⟨hdx0, hdy0⟩ := hdeg0
    have hdeg_zero : ∀ z : {t : V // p t}, z = x'' ∨ z = y'' := fun z => by
      rcases hreach_xy z with h | h
      · obtain ⟨W⟩ := h.symm
        cases W with
        | nil => exact Or.inl rfl
        | @cons _ c _ hxc _ =>
          have : 0 < G'.degree x'' := by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨c, (mem_neighborFinset G' x'' c).mpr hxc⟩
          omega
      · obtain ⟨W⟩ := h.symm
        cases W with
        | nil => exact Or.inr rfl
        | @cons _ c _ hyc _ =>
          have : 0 < G'.degree y'' := by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨c, (mem_neighborFinset G' y'' c).mpr hyc⟩
          omega
    have hG'_emp : G'.edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
      intro hab
      rcases hdeg_zero a with rfl | rfl
      · have : 0 < G'.degree x'' := by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset G' x'' b).mpr hab⟩
        omega
      · have : 0 < G'.degree y'' := by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset G' y'' b).mpr hab⟩
        omega
    have hK13_G : K13 = G.edgeSet := by rw [← hG_part, hG'_emp, Set.image_empty, Set.empty_union]
    have hall7 : ∀ t : V, t = u ∨ t = v ∨ t = w ∨ t = x ∨ t = y ∨ t = x' ∨ t = y' := by
      intro t
      by_cases h1 : t = u; exact Or.inl h1; by_cases h2 : t = v; exact Or.inr (Or.inl h2)
      by_cases h3 : t = w; exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : t = x; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      by_cases h5 : t = y; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      rcases hdeg_zero ⟨t, h1, h2, h3, h4, h5⟩ with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))))
    have hdx'2 : G.degree x' = 2 := by have := hG'_deg x''; rw [if_pos (Or.inl rfl), hdx0] at this; change 0 = G.degree x' - 2 at this; omega
    have hdy'2 : G.degree y' = 2 := by have := hG'_deg y''; rw [if_pos (Or.inr rfl), hdy0] at this; change 0 = G.degree y' - 2 at this; omega
    -- Helper for `a' ∉ B₀` (`a' = x'` or `a' = y'`)!
    have hcaseA_notB : ∀ (a a' b b' : V),
        ((a = x ∧ a' = x' ∧ b = y ∧ b' = y') ∨ (a = y ∧ a' = y' ∧ b = x ∧ b' = x')) →
        a' ∉ B₀ → HalfCleanAt G B₀ := by
      intro a a' b b' hsym ha'_nB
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
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hx'_out; exact ⟨hy'_out.1, hy'_out.2.1, hy'_out.2.2.1, hy'_out.2.2.2.2, hy'_out.2.2.2.1⟩
      have hb'_out : b' ≠ u ∧ b' ≠ v ∧ b' ≠ w ∧ b' ≠ a ∧ b' ≠ b := by
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hy'_out; exact ⟨hx'_out.1, hx'_out.2.1, hx'_out.2.2.1, hx'_out.2.2.2.2, hx'_out.2.2.2.1⟩
      have hau_ne : a ≠ u := hau.ne; have hav_ne : a ≠ v := hav.ne; have haw_ne : a ≠ w := haw.ne
      have hbu_ne : b ≠ u := hbu.ne; have hbv_ne : b ≠ v := hbv.ne; have hbw_ne : b ≠ w := hbw.ne
      let T1 : G.Walk a' v := Walk.cons haa'.symm (Walk.cons hab (Walk.cons hbu (Walk.cons huv Walk.nil)))
      let T2 : G.Walk a' v := Walk.cons ha'b' (Walk.cons hbb'.symm (Walk.cons hbw (Walk.cons haw.symm (Walk.cons hav Walk.nil))))
      let T3 : G.Walk a b := Walk.cons hau (Walk.cons hwu.symm (Walk.cons hvw.symm (Walk.cons hbv.symm Walk.nil)))
      have hT1_p : T1.IsPath := Walk.IsPath.mk' (by simp [T1, ha'_out.1, ha'_out.2.1, ha'_out.2.2.2.1, ha'_out.2.2.2.2, hab_ne, hau_ne, hav_ne, hbu_ne, hbv_ne, huv_ne])
      have hT2_p : T2.IsPath := Walk.IsPath.mk' (by simp [T2, ha'b'_ne, ha'_out.2.1, ha'_out.2.2.1, ha'_out.2.2.2.1, ha'_out.2.2.2.2, hb'_out.2.1, hb'_out.2.2.1, hb'_out.2.2.2.1, hb'_out.2.2.2.2, hbw_ne, hab_ne.symm, hbv_ne, haw_ne.symm, hvw_ne.symm, hav_ne])
      have hT3_p : T3.IsPath := Walk.IsPath.mk' (by simp [T3, hau_ne, haw_ne, hav_ne, hab_ne, hwu_ne.symm, huv_ne, hbu_ne.symm, hvw_ne.symm, hbw_ne.symm, hbv_ne.symm])
      have hT1_e : T1.toSubgraph.edgeSet = {s(a', a), s(a, b), s(b, u), s(u, v)} := by
        ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2_e : T2.toSubgraph.edgeSet = {s(a', b'), s(b', b), s(b, w), s(w, a), s(a, v)} := by
        ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT3_e : T3.toSubgraph.edgeSet = {s(a, u), s(u, w), s(w, v), s(v, b)} := by
        ext e; simp only [T3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have ⟨hT12_d, hT13_d, hT23_d⟩ : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet ∧
          Disjoint T1.toSubgraph.edgeSet T3.toSubgraph.edgeSet ∧
          Disjoint T2.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
        rw [hT1_e, hT2_e, hT3_e]
        exact K13_T_disj huv_ne hvw_ne hwu_ne hau_ne hav_ne haw_ne hbu_ne hbv_ne hbw_ne hab_ne ha'_out hb'_out ha'b'_ne
      let M1 : PathPiece G := ⟨a', v, T1, hT1_p, ha'_out.2.1⟩
      let M2 : PathPiece G := ⟨a', v, T2, hT2_p, ha'_out.2.1⟩
      let M3 : PathPiece G := ⟨a, b, T3, hT3_p, hab_ne⟩
      have hec7 : ∀ t : V, endCount [M1, M2, M3] t =
          (if t = a' then 2 else 0) + (if t = v then 2 else 0) + (if t = a then 1 else 0) + (if t = b then 1 else 0) := by
        intro t; simp only [endCount_cons_eq, endCount_nil, M1, M2, M3]
        rw [if_or_eq_add t a' v ha'_out.2.1, if_or_eq_add t a b hab_ne, if_two_eq_add_one (t = a'), if_two_eq_add_one (t = v)]; omega
      refine ⟨[M1, M2, M3], ⟨⟨?_, ?_⟩, fun t hodd => ?_, fun t hev => ?_⟩, ?_⟩
      · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]; exact ⟨⟨hT12_d, hT13_d⟩, hT23_d, fun _ h => h.elim, List.Pairwise.nil⟩
      · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, ← hK13_G]
        change T1.toSubgraph.edgeSet ∪ (T2.toSubgraph.edgeSet ∪ T3.toSubgraph.edgeSet) = K13
        rw [hT1_e, hT2_e, hT3_e]
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        · ext e; simp only [K13, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ((rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
      · rcases hall7 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hdu] at hodd; exact absurd hodd (by decide)
        · rw [hdv] at hodd; exact absurd hodd (by decide)
        · rw [hdw] at hodd; exact absurd hodd (by decide)
        · rw [hec7]; rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [hx'_out.2.2.2.1.symm, hy'_out.2.2.2.1.symm, hxv, hxy_ne]
        · rw [hec7]; rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [hx'_out.2.2.2.2.symm, hy'_out.2.2.2.2.symm, hyv, hxy_ne.symm]
        · rw [hdx'2] at hodd; exact absurd hodd (by decide)
        · rw [hdy'2] at hodd; exact absurd hodd (by decide)
      · rcases hall7 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hec7]; simp [ha'_out.1.symm, huv_ne, hau_ne.symm, hbu_ne.symm]
        · rw [hec7]; simp [ha'_out.2.1.symm, hav_ne.symm, hbv_ne.symm]
        · rw [hec7]; simp [ha'_out.2.2.1.symm, hvw_ne.symm, haw_ne.symm, hbw_ne.symm]
        · rw [hdx] at hev; exact absurd hev (by decide)
        · rw [hdy] at hev; exact absurd hev (by decide)
        · rw [hec7]; rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
            simp [hx'y'_ne, hx'y'_ne.symm, hx'_out.2.1, hx'_out.2.2.2.1, hx'_out.2.2.2.2]
        · rw [hec7]; rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
            simp [hx'y'_ne, hx'y'_ne.symm, hy'_out.2.1, hy'_out.2.2.2.1, hy'_out.2.2.2.2]
      · have hsub : B₀ ∩ evenSupport G [M1, M2, M3] ⊆ {v} := by
          intro t ht; simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [hec7 t] at ht
          rcases hall7 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [ha'_out.1.symm, huv_ne, hau_ne.symm, hbu_ne.symm] at ht
          · simp
          · simp [ha'_out.2.2.1.symm, hvw_ne.symm, haw_ne.symm, hbw_ne.symm] at ht
          · exact absurd ht.1 hx_nB
          · exact absurd ht.1 hy_nB
          · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
            · exact absurd ht.1 ha'_nB
            · simp [hx'y'_ne, hx'_out.2.1, hx'_out.2.2.2.1, hx'_out.2.2.2.2] at ht
          · rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
            · simp [hx'y'_ne.symm, hy'_out.2.1, hy'_out.2.2.2.1, hy'_out.2.2.2.2] at ht
            · exact absurd ht.1 ha'_nB
        have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
    by_cases hx'B : x' ∈ B₀
    · by_cases hy'B : y' ∈ B₀
      · -- `x' ∈ B₀ ∧ y' ∈ B₀` (`|B₀| = 5`): use `Q1=[v-x-x'-y'-y-w], Q2=[x-u-y-v-w], Q3=[y-x-w-u-v]`!
        let Q1 : G.Walk v w := Walk.cons hvx (Walk.cons hxx' (Walk.cons hx'y' (Walk.cons hyy'.symm (Walk.cons hwy.symm Walk.nil))))
        let Q2 : G.Walk x w := Walk.cons hux.symm (Walk.cons huy (Walk.cons hvy.symm (Walk.cons hvw Walk.nil)))
        let Q3 : G.Walk y v := Walk.cons hxy.symm (Walk.cons hwx.symm (Walk.cons hwu (Walk.cons huv Walk.nil)))
        have hQ1_p : Q1.IsPath := Walk.IsPath.mk' (by
          simp [Q1, hxv.symm, hx'_out.2.1.symm, hy'_out.2.1.symm, hyv.symm, hvw_ne, hx'_out.2.2.2.1.symm,
            hy'_out.2.2.2.1.symm, hxy_ne, hxw, hx'y'_ne, hx'_out.2.2.2.2, hx'_out.2.2.1, hy'_out.2.2.2.2, hy'_out.2.2.1, hyw])
        have hQ2_p : Q2.IsPath := Walk.IsPath.mk' (by simp [Q2, hxu, hxy_ne, hxv, hxw, hyu.symm, huv_ne, hwu_ne.symm, hyv, hyw, hvw_ne])
        have hQ3_p : Q3.IsPath := Walk.IsPath.mk' (by simp [Q3, hxy_ne.symm, hyw, hyu, hyv, hxw, hxu, hxv, hwu_ne, hvw_ne.symm, huv_ne])
        have hQ1_e : Q1.toSubgraph.edgeSet = {s(v, x), s(x, x'), s(x', y'), s(y', y), s(y, w)} := by
          ext e; simp only [Q1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hQ2_e : Q2.toSubgraph.edgeSet = {s(x, u), s(u, y), s(y, v), s(v, w)} := by
          ext e; simp only [Q2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hQ3_e : Q3.toSubgraph.edgeSet = {s(y, x), s(x, w), s(w, u), s(u, v)} := by
          ext e; simp only [Q3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        have ⟨hQ12_d, hQ13_d, hQ23_d⟩ : Disjoint Q1.toSubgraph.edgeSet Q2.toSubgraph.edgeSet ∧
            Disjoint Q1.toSubgraph.edgeSet Q3.toSubgraph.edgeSet ∧
            Disjoint Q2.toSubgraph.edgeSet Q3.toSubgraph.edgeSet := by
          rw [hQ1_e, hQ2_e, hQ3_e]
          exact K13_Q_disj huv_ne hvw_ne hwu_ne hxu hxv hxw hyu hyv hyw hxy_ne hx'_out hy'_out hx'y'_ne
        let M1 : PathPiece G := ⟨v, w, Q1, hQ1_p, hvw_ne⟩
        let M2 : PathPiece G := ⟨x, w, Q2, hQ2_p, hxw⟩
        let M3 : PathPiece G := ⟨y, v, Q3, hQ3_p, hyv⟩
        have hec7 : ∀ t : V, endCount [M1, M2, M3] t =
            (if t = v then 2 else 0) + (if t = w then 2 else 0) + (if t = x then 1 else 0) + (if t = y then 1 else 0) := by
          intro t; simp only [endCount_cons_eq, endCount_nil, M1, M2, M3]
          rw [if_or_eq_add t v w hvw_ne, if_or_eq_add t x w hxw, if_or_eq_add t y v hyv,
            if_two_eq_add_one (t = v), if_two_eq_add_one (t = w)]; omega
        refine ⟨[M1, M2, M3], ⟨⟨?_, ?_⟩, fun t hodd => ?_, fun t hev => ?_⟩, ?_⟩
        · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq]; exact ⟨⟨hQ12_d, hQ13_d⟩, hQ23_d, fun _ h => h.elim, List.Pairwise.nil⟩
        · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, ← hK13_G]
          change Q1.toSubgraph.edgeSet ∪ (Q2.toSubgraph.edgeSet ∪ Q3.toSubgraph.edgeSet) = K13
          rw [hQ1_e, hQ2_e, hQ3_e]; ext e; simp only [K13, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ((rfl | rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
        · rcases hall7 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hdu] at hodd; exact absurd hodd (by decide)
          · rw [hdv] at hodd; exact absurd hodd (by decide)
          · rw [hdw] at hodd; exact absurd hodd (by decide)
          · rw [hec7]; simp [hxv, hxw, hxy_ne]
          · rw [hec7]; simp [hyv, hyw, hxy_ne.symm]
          · rw [hdx'2] at hodd; exact absurd hodd (by decide)
          · rw [hdy'2] at hodd; exact absurd hodd (by decide)
        · rcases hall7 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hec7]; simp [huv_ne, hwu_ne.symm, hxu.symm, hyu.symm]
          · rw [hec7]; simp [hvw_ne, hxv.symm, hyv.symm]
          · rw [hec7]; simp [hvw_ne.symm, hxw.symm, hyw.symm]
          · rw [hdx] at hev; exact absurd hev (by decide)
          · rw [hdy] at hev; exact absurd hev (by decide)
          · rw [hec7]; simp [hx'_out.2.1, hx'_out.2.2.1, hx'_out.2.2.2.1, hx'_out.2.2.2.2]
          · rw [hec7]; simp [hy'_out.2.1, hy'_out.2.2.1, hy'_out.2.2.2.1, hy'_out.2.2.2.2]
        · have hsub : B₀ ∩ evenSupport G [M1, M2, M3] ⊆ {v, w} := by
            intro t ht; simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rw [hec7 t] at ht
            rcases hall7 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [huv_ne, hwu_ne.symm, hxu.symm, hyu.symm] at ht
            · simp
            · simp
            · exact absurd ht.1 hx_nB
            · exact absurd ht.1 hy_nB
            · simp [hx'_out.2.1, hx'_out.2.2.1, hx'_out.2.2.2.1, hx'_out.2.2.2.2] at ht
            · simp [hy'_out.2.1, hy'_out.2.2.1, hy'_out.2.2.2.1, hy'_out.2.2.2.2] at ht
          have h5 : 5 ≤ B₀.card := by
            have h2 : ({x'', y''} : Finset {t : V // p t}) ⊆ B₀' := by
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl; exact (hB0'_def x'').mpr hx'B; exact (hB0'_def y'').mpr hy'B
            have hc2 := Finset.card_le_card h2
            rw [Finset.card_pair (fun h => hx'y'_ne (congrArg Subtype.val h))] at hc2; omega
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hvw_ne] at hc; omega
      · exact hcaseA_notB y y' x x' (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hy'B
    · exact hcaseA_notB x x' y y' (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hx'B
  -- **Now `0 < G'.degree x'' ∨ 0 < G'.degree y''`!**
  have hpos : 0 < G'.degree x'' ∨ 0 < G'.degree y'' := by
    by_contra h; push Not at h; exact hdeg0 ⟨by omega, by omega⟩
  -- Split on `Cx = Cy` (connected `G'`) vs `Cx ≠ Cy` (2 disjoint components `Cx, Cy`)!
  by_cases hCxCy : Cx = Cy
  · haveI : Nonempty {t : V // p t} := ⟨x''⟩
    have hconn' : G'.Connected := by
      refine Connected.mk (fun a b => ?_)
      have ha : G'.connectedComponentMk a = Cx := (hcomp_cov a).elim id (fun h => h.trans hCxCy.symm)
      have hb : G'.connectedComponentMk b = Cx := (hcomp_cov b).elim id (fun h => h.trans hCxCy.symm)
      exact ConnectedComponent.eq.mp (ha.trans hb.symm)
    have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨u, fun h => h.1 rfl⟩ hΔ' hconn'
    obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).2
    exact halfClean_C5_444_K5_2out_del_given_L' hΔ hB₀ huv hvw hwu hdu hdv hdw
      hxy_ne hxu hxv hxw hyu hyv hyw hux huy hvx hvy hwx hwy hxy hdx hdy
      hxx' hyy' hx'y' hx'_out hy'_out hx'y'_ne (fun _ => Iff.rfl) hsubG' hG'_deg hG'_par
      rfl hG_part hG'_disj_K13 hB0'_def hB0_card hcl' hbd' hpos
  · -- **`Cx ≠ Cy`:** `G'` is the disjoint union of `Gx = G'.induce Cx.supp` and `Gy = G'.induce Cy.supp`!
    classical
    let Gx := G'.induce Cx.supp
    let Gy := G'.induce Cy.supp
    have hhc_x : HalfCleanExc Gx := halfCleanExc_comp_of_IH_sub hIH ⟨u, fun h => h.1 rfl⟩ hΔ' Cx
    have hhc_y : HalfCleanExc Gy := halfCleanExc_comp_of_IH_sub hIH ⟨u, fun h => h.1 rfl⟩ hΔ' Cy
    have hdeg_Gx : ∀ a : Cx.supp, Gx.degree a = G'.degree a.1 := fun a => by
      have hbij : (Gx.neighborFinset a).image Subtype.val = G'.neighborFinset a.1 := by
        ext b; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact hc
        · intro hab
          have hb_in : b ∈ Cx.supp := by
            change G'.connectedComponentMk b = Cx
            exact (ConnectedComponent.eq.mpr hab.symm.reachable).trans a.2
          exact ⟨⟨b, hb_in⟩, hab, rfl⟩
      rw [← Gx.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        G'.card_neighborFinset_eq_degree]
    have hdeg_Gy : ∀ a : Cy.supp, Gy.degree a = G'.degree a.1 := fun a => by
      have hbij : (Gy.neighborFinset a).image Subtype.val = G'.neighborFinset a.1 := by
        ext b; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact hc
        · intro hab
          have hb_in : b ∈ Cy.supp := by
            change G'.connectedComponentMk b = Cy
            exact (ConnectedComponent.eq.mpr hab.symm.reachable).trans a.2
          exact ⟨⟨b, hb_in⟩, hab, rfl⟩
      rw [← Gy.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        G'.card_neighborFinset_eq_degree]
    let B₀x : Finset Cx.supp := Finset.univ.filter (fun a => a.1 ∈ B₀')
    let B₀y : Finset Cy.supp := Finset.univ.filter (fun a => a.1 ∈ B₀')
    have hB0x_ev : ∀ a ∈ B₀x, Even (Gx.degree a) := fun a ha => by
      rw [hdeg_Gx a]; exact hB0'_ev a.1 (by simpa [B₀x] using ha)
    have hB0y_ev : ∀ a ∈ B₀y, Even (Gy.degree a) := fun a ha => by
      rw [hdeg_Gy a]; exact hB0'_ev a.1 (by simpa [B₀y] using ha)
    have hB0'_split : B₀'.card = B₀x.card + B₀y.card := by
      let Sx : Finset {t : V // p t} := B₀x.image Subtype.val
      let Sy : Finset {t : V // p t} := B₀y.image Subtype.val
      have hu : B₀' = Sx ∪ Sy := by
        ext z; simp only [Sx, Sy, B₀x, B₀y, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hz; rcases hcomp_cov z with h | h
          · exact Or.inl ⟨⟨z, h⟩, hz, rfl⟩
          · exact Or.inr ⟨⟨z, h⟩, hz, rfl⟩
        · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> exact ha
      have hd : Disjoint Sx Sy := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [Sx, Sy, Finset.mem_image] at h1 h2
        obtain ⟨a, _, rfl⟩ := h1; obtain ⟨b, _, hab⟩ := h2
        exact hCxCy (a.2.symm.trans (hab ▸ b.2))
      rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective]
    -- Helper to combine ANY clean `Lx` of `Gx` and `Ly` of `Gy` into a clean `L'` of `G'`!
    have hcombine_L' : ∀ (Lx : List (PathPiece Gx)) (Ly : List (PathPiece Gy)),
        IsCleanDecomp Gx Lx → IsCleanDecomp Gy Ly →
        2 * (B₀x ∩ evenSupport Gx Lx).card + 2 * (B₀y ∩ evenSupport Gy Ly).card ≤ B₀x.card + B₀y.card + 1 →
        HalfCleanAt G B₀ := by
      intro Lx Ly hclx hcly hbd_xy
      have hsubX : ∀ a b : Cx.supp, Gx.Adj a b → G'.Adj a.1 b.1 := fun _ _ h => h
      have hsubY : ∀ a b : Cy.supp, Gy.Adj a b → G'.Adj a.1 b.1 := fun _ _ h => h
      have hLx_p := liftSub_list_props hsubX Lx hclx.1.1
      have hLy_p := liftSub_list_props hsubY Ly hcly.1.1
      let Lx' := Lx.map (PathPiece.map (liftSubHom hsubX) Subtype.val_injective)
      let Ly' := Ly.map (PathPiece.map (liftSubHom hsubY) Subtype.val_injective)
      have hXY_disj : Disjoint (edgeUnion Lx') (edgeUnion Ly') := by
        rw [hLx_p.2.1, hLy_p.2.1, Set.disjoint_left]
        rintro e ⟨ex, _, rfl⟩ ⟨ey, _, heq⟩
        induction ex using Sym2.ind with | _ a1 b1 =>
        induction ey using Sym2.ind with | _ a2 b2 =>
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have ha1 : G'.connectedComponentMk a1.1 = Cx := a1.2
          have ha2 : G'.connectedComponentMk a2.1 = Cy := a2.2
          exact hCxCy (ha1.symm.trans (by rw [← h1]; exact ha2))
        · have ha1 : G'.connectedComponentMk a1.1 = Cx := a1.2
          have hb2 : G'.connectedComponentMk b2.1 = Cy := b2.2
          exact hCxCy (ha1.symm.trans (by rw [← h2]; exact hb2))
      have hpd_app : PairwiseEdgeDisj (Lx' ++ Ly') := by
        rw [PairwiseEdgeDisj, List.pairwise_append]
        refine ⟨hLx_p.1, hLy_p.1, fun X hX Y hY => ?_⟩
        exact hXY_disj.mono (fun e he => Set.mem_iUnion₂.mpr ⟨X, hX, he⟩) (fun e he => Set.mem_iUnion₂.mpr ⟨Y, hY, he⟩)
      have hU_app : edgeUnion (Lx' ++ Ly') = G'.edgeSet := by
        have hU_split : edgeUnion (Lx' ++ Ly') = edgeUnion Lx' ∪ edgeUnion Ly' := by
          ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
          constructor
          · rintro ⟨X, hX | hX, he⟩; exact Or.inl ⟨X, hX, he⟩; exact Or.inr ⟨X, hX, he⟩
          · rintro (⟨X, hX, he⟩ | ⟨X, hX, he⟩); exact ⟨X, Or.inl hX, he⟩; exact ⟨X, Or.inr hX, he⟩
        rw [hU_split, hLx_p.2.1, hLy_p.2.1, hclx.1.2, hcly.1.2]
        ext e; induction e using Sym2.ind with | _ a b =>
        simp only [Set.mem_union, Set.mem_image, SimpleGraph.mem_edgeSet]
        constructor
        · rintro (⟨e', he', hmap⟩ | ⟨e', he', hmap⟩) <;>
          · induction e' using Sym2.ind with | _ a' b' =>
            simp only [SimpleGraph.mem_edgeSet] at he'
            have hm : s(a'.1, b'.1) = s(a, b) := hmap
            rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he'; exact he'.symm
        · intro hab
          have hab_c : G'.connectedComponentMk a = G'.connectedComponentMk b := ConnectedComponent.eq.mpr hab.reachable
          rcases hcomp_cov a with ha | ha
          · exact Or.inl ⟨s(⟨a, ha⟩, ⟨b, hab_c.symm.trans ha⟩), hab, rfl⟩
          · exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hab_c.symm.trans ha⟩), hab, rfl⟩
      have hec_app : ∀ z : {t : V // p t}, endCount (Lx' ++ Ly') z =
          (if hx : z ∈ Cx.supp then endCount Lx ⟨z, hx⟩ else 0) +
          (if hy : z ∈ Cy.supp then endCount Ly ⟨z, hy⟩ else 0) := fun z => by
        rw [endCount_append, hLx_p.2.2 z, hLy_p.2.2 z]
      have hcl' : IsCleanDecomp G' (Lx' ++ Ly') := by
        refine ⟨⟨hpd_app, hU_app⟩, fun z hodd => ?_, fun z hev => ?_⟩
        · rw [hec_app z]
          rcases hcomp_cov z with hz | hz
          · have hz' : z ∈ Cx.supp := hz
            have hny : z ∉ Cy.supp := fun hy => hCxCy (hz.symm.trans hy)
            rw [dif_pos hz', dif_neg hny, add_zero]; exact hclx.2.1 ⟨z, hz'⟩ (by rw [hdeg_Gx]; exact hodd)
          · have hz' : z ∈ Cy.supp := hz
            have hnx : z ∉ Cx.supp := fun hx => hCxCy (hx.symm.trans hz)
            rw [dif_neg hnx, dif_pos hz', zero_add]; exact hcly.2.1 ⟨z, hz'⟩ (by rw [hdeg_Gy]; exact hodd)
        · rw [hec_app z]
          rcases hcomp_cov z with hz | hz
          · have hz' : z ∈ Cx.supp := hz
            have hny : z ∉ Cy.supp := fun hy => hCxCy (hz.symm.trans hy)
            rw [dif_pos hz', dif_neg hny, add_zero]; exact hclx.2.2 ⟨z, hz'⟩ (by rw [hdeg_Gx]; exact hev)
          · have hz' : z ∈ Cy.supp := hz
            have hnx : z ∉ Cx.supp := fun hx => hCxCy (hx.symm.trans hz)
            rw [dif_neg hnx, dif_pos hz', zero_add]; exact hcly.2.2 ⟨z, hz'⟩ (by rw [hdeg_Gy]; exact hev)
      have hbd' : 2 * (B₀' ∩ evenSupport G' (Lx' ++ Ly')).card ≤ B₀'.card + 1 := by
        have hsub : B₀' ∩ evenSupport G' (Lx' ++ Ly') ⊆
            (B₀x ∩ evenSupport Gx Lx).image Subtype.val ∪ (B₀y ∩ evenSupport Gy Ly).image Subtype.val := by
          intro z hz
          simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rcases hz with ⟨hzB, hzev, hpos'⟩
          rw [hec_app z] at hpos'
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hcomp_cov z with hzx | hzy
          · have hzx' : z ∈ Cx.supp := hzx
            have hny : z ∉ Cy.supp := fun hy => hCxCy (hzx.symm.trans hy)
            rw [dif_pos hzx', dif_neg hny, add_zero] at hpos'
            exact Or.inl ⟨⟨z, hzx'⟩, ⟨by simpa [B₀x] using hzB, ⟨by rw [hdeg_Gx]; exact hzev, hpos'⟩⟩, rfl⟩
          · have hzy' : z ∈ Cy.supp := hzy
            have hnx : z ∉ Cx.supp := fun hx => hCxCy (hx.symm.trans hzy)
            rw [dif_neg hnx, dif_pos hzy', zero_add] at hpos'
            exact Or.inr ⟨⟨z, hzy'⟩, ⟨by simpa [B₀y] using hzB, ⟨by rw [hdeg_Gy]; exact hzev, hpos'⟩⟩, rfl⟩
        have hc := Finset.card_le_card hsub
        have hu := Finset.card_union_le ((B₀x ∩ evenSupport Gx Lx).image Subtype.val) ((B₀y ∩ evenSupport Gy Ly).image Subtype.val)
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_image_of_injective _ Subtype.val_injective] at hu
        omega
      exact halfClean_C5_444_K5_2out_del_given_L' hΔ hB₀ huv hvw hwu hdu hdv hdw
        hxy_ne hxu hxv hxw hyu hyv hyw hux huy hvx hvy hwx hwy hxy hdx hdy
        hxx' hyy' hx'y' hx'_out hy'_out hx'y'_ne (fun _ => Iff.rfl) hsubG' hG'_deg hG'_par
        rfl hG_part hG'_disj_K13 hB0'_def hB0_card hcl' hbd' hpos
    by_cases hEx : IsExcGraph Gx ∧ ∀ a : Cx.supp, Even (Gx.degree a) → a ∈ B₀x
    · by_cases hEy : IsExcGraph Gy ∧ ∀ a : Cy.supp, Even (Gy.degree a) → a ∈ B₀y
      · -- **CASE B (Gap #2): BOTH `Cx` and `Cy` are `exc_full`!**
        let x0 : Cx.supp := ⟨x'', rfl⟩
        have hdx0_le3 : Gx.degree x0 ≤ 3 := by
          rw [hdeg_Gx x0, hG'_deg x'', if_pos (Or.inl rfl)]
          change G.degree x' - 2 ≤ 3; have := hΔ x'; omega
        obtain ⟨P1, P2, R1, s0, hpd1, hP1s, hP2s, hodd1, hev1, hR1x, hBx3⟩ :=
          exc_deg_le3_two_end_decomp hEx.1 x0 hdx0_le3
        obtain ⟨Ly, hcly, hbdy⟩ := (hhc_y B₀y hB0y_ev).2
        have hB0x_card : B₀x.card = 3 := by
          have heq : B₀x = Finset.univ.filter (fun a : Cx.supp => Even (Gx.degree a)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hB0x_ev a h, fun h => hEx.2 a h⟩
          rw [heq, hBx3]
        -- Lift `P1, P2, R1` from `Gx` into `G`, and `Ly` from `Gy` into `G`!
        have hsub_xG : ∀ a b : Cx.supp, Gx.Adj a b → G.Adj a.1.1 b.1.1 := fun _ _ h => h.1
        have hsub_yG : ∀ a b : Cy.supp, Gy.Adj a b → G.Adj a.1.1 b.1.1 := fun _ _ h => h.1
        have hval_x_inj : Function.Injective (fun a : Cx.supp => a.1.1) := Subtype.val_injective.comp Subtype.val_injective
        have hval_y_inj : Function.Injective (fun a : Cy.supp => a.1.1) := Subtype.val_injective.comp Subtype.val_injective
        let fX : Gx →g G := { toFun := fun a => a.1.1, map_rel' := fun h => h.1 }
        let fY : Gy →g G := { toFun := fun a => a.1.1, map_rel' := fun h => h.1 }
        have hpd1_c := hpd1.1; rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd1_c
        have hpd1_c2 := hpd1_c.2; rw [List.pairwise_cons] at hpd1_c2
        -- Helper: lift any list of `Gx` or `Gy` into `G`!
        have hlift_list : ∀ {W : Type _} [DecidableEq W] {H : SimpleGraph W}
            (f : H →g G) (hf : Function.Injective f) (L : List (PathPiece H)),
            PairwiseEdgeDisj L →
            let LG := L.map (PathPiece.map f hf)
            PairwiseEdgeDisj LG ∧
            edgeUnion LG = Sym2.map f '' edgeUnion L ∧
            (∀ t : V, endCount LG t = if h : ∃ a : W, f a = t then endCount L h.choose else 0) := by
          intro W _ H f hf L hpd
          refine ⟨?_, ?_, ?_⟩
          · rw [PairwiseEdgeDisj, List.pairwise_map]
            refine hpd.imp (fun {A B} hAB => ?_)
            have hAe : (PathPiece.map f hf A).walk.toSubgraph.edgeSet = Sym2.map f '' A.walk.toSubgraph.edgeSet := by
              ext e; simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]
            have hBe : (PathPiece.map f hf B).walk.toSubgraph.edgeSet = Sym2.map f '' B.walk.toSubgraph.edgeSet := by
              ext e; simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]
            rw [hAe, hBe]; exact Set.disjoint_image_of_injective (Sym2.map.injective hf) hAB
          · ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_image]
            constructor
            · rintro ⟨_, ⟨X, hXL, rfl⟩, he⟩
              simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map] at he
              obtain ⟨e', he', rfl⟩ := he; exact ⟨e', ⟨X, hXL, (Walk.mem_edges_toSubgraph _).mpr he'⟩, rfl⟩
            · rintro ⟨e', ⟨X, hXL, he'⟩, rfl⟩
              exact ⟨PathPiece.map f hf X, ⟨X, hXL, rfl⟩, by
                simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]; exact ⟨e', (Walk.mem_edges_toSubgraph _).mp he', rfl⟩⟩
          · intro t; clear hpd
            by_cases hex : ∃ a : W, f a = t
            · rw [dif_pos hex]
              have hch : f hex.choose = t := hex.choose_spec
              induction L with
              | nil => simp [endCount_nil]
              | cons X Xs ih =>
                rw [List.map_cons, endCount_cons_eq, endCount_cons_eq, ih]
                have hiff : (t = (PathPiece.map f hf X).fst ∨ t = (PathPiece.map f hf X).snd) ↔
                    (hex.choose = X.fst ∨ hex.choose = X.snd) := by
                  dsimp only [PathPiece.map]
                  constructor <;> rintro (h | h)
                  · exact Or.inl (hf (hch.trans h))
                  · exact Or.inr (hf (hch.trans h))
                  · exact Or.inl (hch.symm.trans (congrArg f h))
                  · exact Or.inr (hch.symm.trans (congrArg f h))
                rw [if_congr hiff rfl rfl]
            · rw [dif_neg hex]
              induction L with
              | nil => simp [endCount_nil]
              | cons X Xs ih =>
                rw [List.map_cons, endCount_cons_eq, ih, if_neg, add_zero]
                rintro (h | h); exact hex ⟨X.fst, h.symm⟩; exact hex ⟨X.snd, h.symm⟩
        have hLR1_p := hlift_list fX hval_x_inj R1 hpd1_c2.2
        have hLy_p := hlift_list fY hval_y_inj Ly hcly.1.1
        let LR1 := R1.map (PathPiece.map fX hval_x_inj)
        let LyG := Ly.map (PathPiece.map fY hval_y_inj)
        let P1G := PathPiece.map fX hval_x_inj P1
        let P2G := PathPiece.map fX hval_x_inj P2
        let w1 : G.Walk P1.fst.1.1 x' := P1G.walk.copy rfl (congrArg (fun a : Cx.supp => a.1.1) hP1s)
        let w2 : G.Walk P2.fst.1.1 x' := P2G.walk.copy rfl (congrArg (fun a : Cx.supp => a.1.1) hP2s)
        have hw1_pr := walk_copy_props P1G.walk rfl (congrArg (fun a : Cx.supp => a.1.1) hP1s)
        have hw2_pr := walk_copy_props P2G.walk rfl (congrArg (fun a : Cx.supp => a.1.1) hP2s)
        have hP1G_e : P1G.walk.toSubgraph.edgeSet = Sym2.map fX '' P1.walk.toSubgraph.edgeSet := by
          ext e; simp only [P1G, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]
        have hP2G_e : P2G.walk.toSubgraph.edgeSet = Sym2.map fX '' P2.walk.toSubgraph.edgeSet := by
          ext e; simp only [P2G, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]
        have hw1_e : w1.toSubgraph.edgeSet = Sym2.map fX '' P1.walk.toSubgraph.edgeSet := hw1_pr.2.1.trans hP1G_e
        have hw2_e : w2.toSubgraph.edgeSet = Sym2.map fX '' P2.walk.toSubgraph.edgeSet := hw2_pr.2.1.trans hP2G_e
        have hw1_inX : ∀ t ∈ w1.support, ∃ a : Cx.supp, a.1.1 = t := fun t ht => by
          have ht' : t ∈ P1G.walk.support := (hw1_pr.2.2 t).mp ht
          simp only [P1G, PathPiece.map, Walk.support_map, List.mem_map] at ht'
          obtain ⟨a, _, rfl⟩ := ht'; exact ⟨a, rfl⟩
        have hw2_inX : ∀ t ∈ w2.support, ∃ a : Cx.supp, a.1.1 = t := fun t ht => by
          have ht' : t ∈ P2G.walk.support := (hw2_pr.2.2 t).mp ht
          simp only [P2G, PathPiece.map, Walk.support_map, List.mem_map] at ht'
          obtain ⟨a, _, rfl⟩ := ht'; exact ⟨a, rfl⟩
        have hy'_nw2 : y' ∉ w2.support := fun h => by
          obtain ⟨a, ha⟩ := hw2_inX y' h
          have hay : a.1 = y'' := Subtype.ext ha
          exact hCxCy (a.2.symm.trans (hay ▸ rfl))
        -- Build `T1 = [x'-x-y-u-v]`, `T2 = [x'-y'-y-w-x-v]`, `T3 = [x-u-w-v-y]`!
        let T1 : G.Walk x' v := Walk.cons hxx'.symm (Walk.cons hxy (Walk.cons huy.symm (Walk.cons huv Walk.nil)))
        let T2 : G.Walk x' v := Walk.cons hx'y' (Walk.cons hyy'.symm (Walk.cons hwy.symm (Walk.cons hwx (Walk.cons hvx.symm Walk.nil))))
        let T3 : G.Walk x y := Walk.cons hux.symm (Walk.cons hwu.symm (Walk.cons hvw.symm (Walk.cons hvy Walk.nil)))
        have hT1_p : T1.IsPath := Walk.IsPath.mk' (by simp [T1, hx'_out.1, hx'_out.2.1, hx'_out.2.2.2.1, hx'_out.2.2.2.2, hxy_ne, hxu, hxv, hyu, hyv, huv_ne])
        have hT2_p : T2.IsPath := Walk.IsPath.mk' (by simp [T2, hx'y'_ne, hx'_out.2.1, hx'_out.2.2.1, hx'_out.2.2.2.1, hx'_out.2.2.2.2, hy'_out.2.1, hy'_out.2.2.1, hy'_out.2.2.2.1, hy'_out.2.2.2.2, hyw, hxy_ne.symm, hyv, hxw.symm, hvw_ne.symm, hxv])
        have hT3_p : T3.IsPath := Walk.IsPath.mk' (by simp [T3, hxu, hxw, hxv, hxy_ne, hwu_ne.symm, huv_ne, hyu.symm, hvw_ne.symm, hyw.symm, hyv.symm])
        have hT1_e : T1.toSubgraph.edgeSet = {s(x', x), s(x, y), s(y, u), s(u, v)} := by
          ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hT2_e : T2.toSubgraph.edgeSet = {s(x', y'), s(y', y), s(y, w), s(w, x), s(x, v)} := by
          ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hT3_e : T3.toSubgraph.edgeSet = {s(x, u), s(u, w), s(w, v), s(v, y)} := by
          ext e; simp only [T3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        have ⟨hT12_d, hT13_d, hT23_d⟩ : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet ∧
            Disjoint T1.toSubgraph.edgeSet T3.toSubgraph.edgeSet ∧
            Disjoint T2.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
          rw [hT1_e, hT2_e, hT3_e]
          exact K13_T_disj huv_ne hvw_ne hwu_ne hxu hxv hxw hyu hyv hyw hxy_ne hx'_out hy'_out hx'y'_ne
        have hT123_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet ∪ T3.toSubgraph.edgeSet = K13 := by
          rw [hT1_e, hT2_e, hT3_e]; ext e; simp only [K13, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (first | simp only [eq_self_iff_true, true_or, or_true] | (rw [Sym2.eq_swap]; simp only [eq_self_iff_true, true_or, or_true]))
        obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail w1 (hw1_pr.1.mpr P1G.isPath) T1 hT1_p hx'_out.2.1 (fun t h1 h2 => by
          obtain ⟨a, rfl⟩ := hw1_inX t h1; have hpt := a.1.2
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h | h | h | h | h
          · exact h
          · exact absurd h hpt.2.2.2.1
          · exact absurd h hpt.2.2.2.2
          · exact absurd h hpt.1
          · exact absurd h hpt.2.1)
        obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail w2 (hw2_pr.1.mpr P2G.isPath) T2 hT2_p hx'_out.2.1 (fun t h1 h2 => by
          obtain ⟨a, rfl⟩ := hw2_inX t h1; have hpt := a.1.2
          simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h | h | h | h | h | h
          · exact h
          · exact absurd (h ▸ h1) hy'_nw2
          · exact absurd h hpt.2.2.2.2
          · exact absurd h hpt.2.2.1
          · exact absurd h hpt.2.2.2.1
          · exact absurd h hpt.2.1)
        let M3 : PathPiece G := ⟨x, y, T3, hT3_p, hxy_ne⟩
        have hGx_esub : Sym2.map fX '' Gx.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := by
          rintro e ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b =>
          exact ⟨s(a.1, b.1), he', rfl⟩
        have hGy_esub : Sym2.map fY '' Gy.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := by
          rintro e ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b =>
          exact ⟨s(a.1, b.1), he', rfl⟩
        have hGxy_disj : Disjoint (Sym2.map fX '' Gx.edgeSet) (Sym2.map fY '' Gy.edgeSet) := by
          rw [Set.disjoint_left]; rintro e ⟨e1, _, rfl⟩ ⟨e2, _, heq⟩
          induction e1 using Sym2.ind with | _ a1 b1 =>
          induction e2 using Sym2.ind with | _ a2 b2 =>
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have ha1 : G'.connectedComponentMk a1.1 = Cx := a1.2
            have ha2 : G'.connectedComponentMk a2.1 = Cy := a2.2
            exact hCxCy (ha1.symm.trans (by rw [show a1.1 = a2.1 from Subtype.ext h1.symm]; exact ha2))
          · have ha1 : G'.connectedComponentMk a1.1 = Cx := a1.2
            have hb2 : G'.connectedComponentMk b2.1 = Cy := b2.2
            exact hCxCy (ha1.symm.trans (by rw [show a1.1 = b2.1 from Subtype.ext h2.symm]; exact hb2))
        have hGxy_union : (Sym2.map fX '' Gx.edgeSet) ∪ (Sym2.map fY '' Gy.edgeSet) = Sym2.map Subtype.val '' G'.edgeSet := by
          ext e; induction e using Sym2.ind with | _ a b =>
          simp only [Set.mem_union, Set.mem_image, SimpleGraph.mem_edgeSet]
          constructor
          · rintro (⟨e', he', hmap⟩ | ⟨e', he', hmap⟩) <;>
            · induction e' using Sym2.ind with | _ a' b' =>
              simp only [SimpleGraph.mem_edgeSet] at he'
              exact ⟨s(a'.1, b'.1), he', hmap⟩
          · rintro ⟨e', he', hmap⟩
            induction e' using Sym2.ind with | _ a' b' =>
            simp only [SimpleGraph.mem_edgeSet] at he'
            have hab_c : G'.connectedComponentMk a' = G'.connectedComponentMk b' := ConnectedComponent.eq.mpr he'.reachable
            rcases hcomp_cov a' with ha | ha
            · exact Or.inl ⟨s(⟨a', ha⟩, ⟨b', hab_c.symm.trans ha⟩), he', hmap⟩
            · exact Or.inr ⟨s(⟨a', ha⟩, ⟨b', hab_c.symm.trans ha⟩), he', hmap⟩
        have hP1_sub : P1.walk.toSubgraph.edgeSet ⊆ Gx.edgeSet := fun _ he => Walk.edges_subset_edgeSet P1.walk ((Walk.mem_edges_toSubgraph _).mp he)
        have hP2_sub : P2.walk.toSubgraph.edgeSet ⊆ Gx.edgeSet := fun _ he => Walk.edges_subset_edgeSet P2.walk ((Walk.mem_edges_toSubgraph _).mp he)
        have hR1_sub : edgeUnion R1 ⊆ Gx.edgeSet := fun e he => by
          obtain ⟨X, _, heX⟩ := Set.mem_iUnion₂.mp he; exact Walk.edges_subset_edgeSet X.walk ((Walk.mem_edges_toSubgraph _).mp heX)
        have hT1_sub : T1.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_left.trans Set.subset_union_left
        have hT2_sub : T2.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_right.trans Set.subset_union_left
        have hT3_sub : T3.toSubgraph.edgeSet ⊆ K13 := hT123_u ▸ Set.subset_union_right
        have h12_d : Disjoint w1.toSubgraph.edgeSet w2.toSubgraph.edgeSet := by
          rw [hw1_e, hw2_e]; exact Set.disjoint_image_of_injective (Sym2.map.injective hval_x_inj) (hpd1_c.1 P2 List.mem_cons_self)
        have h1R1_d : Disjoint w1.toSubgraph.edgeSet (edgeUnion LR1) := by
          rw [hw1_e, hLR1_p.2.1]; apply Set.disjoint_image_of_injective (Sym2.map.injective hval_x_inj)
          rw [Set.disjoint_left]; intro e h1 hR; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
          exact Set.disjoint_left.mp (hpd1_c.1 X (List.mem_cons_of_mem _ hXR)) h1 heX
        have h2R1_d : Disjoint w2.toSubgraph.edgeSet (edgeUnion LR1) := by
          rw [hw2_e, hLR1_p.2.1]; apply Set.disjoint_image_of_injective (Sym2.map.injective hval_x_inj)
          rw [Set.disjoint_left]; intro e h2 hR; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp hR
          exact Set.disjoint_left.mp (hpd1_c2.1 X hXR) h2 heX
        have hR1y_d : Disjoint (edgeUnion LR1) (edgeUnion LyG) := by
          rw [hLR1_p.2.1, hLy_p.2.1, hcly.1.2]; exact hGxy_disj.mono (Set.image_mono hR1_sub) Set.Subset.rfl
        have hpd_R1y : PairwiseEdgeDisj (LR1 ++ LyG) := by
          rw [PairwiseEdgeDisj, List.pairwise_append]
          refine ⟨hLR1_p.1, hLy_p.1, fun X hX Y hY => ?_⟩
          exact hR1y_d.mono (fun e he => Set.mem_iUnion₂.mpr ⟨X, hX, he⟩) (fun e he => Set.mem_iUnion₂.mpr ⟨Y, hY, he⟩)
        have hec_B : ∀ t : V, endCount (M1 :: M2 :: M3 :: (LR1 ++ LyG)) t =
            (if h : ∃ a : Cx.supp, a.1.1 = t then
              if t = x' then endCount R1 x0 else endCount (P1 :: P2 :: R1) h.choose else 0) +
            (if h : ∃ b : Cy.supp, b.1.1 = t then endCount Ly h.choose else 0) +
            (if t = v then 2 else 0) + (if t = x then 1 else 0) + (if t = y then 1 else 0) := by
          intro t
          rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, endCount_append, hM1f, hM1s, hM2f, hM2s,
            hLR1_p.2.2 t, hLy_p.2.2 t]
          simp only [M3]
          rw [if_or_eq_add t P1.fst.1.1 v P1.fst.1.2.2.1, if_or_eq_add t P2.fst.1.1 v P2.fst.1.2.2.1,
            if_or_eq_add t x y hxy_ne, if_two_eq_add_one (t = v)]
          have hY_simp : ∀ (d1 : Decidable (∃ a : Cy.supp, fY a = t)) (d2 : Decidable (∃ b : Cy.supp, b.1.1 = t)),
              (@dite _ (∃ a : Cy.supp, fY a = t) d1 (fun h => endCount Ly h.choose) (fun _ => 0)) =
              (@dite _ (∃ b : Cy.supp, b.1.1 = t) d2 (fun h => endCount Ly h.choose) (fun _ => 0)) := by
            intro d1 d2; by_cases hy : ∃ b : Cy.supp, b.1.1 = t
            · have hy' : ∃ a : Cy.supp, fY a = t := hy
              rw [dif_pos hy', dif_pos hy]
            · rw [dif_neg (show ¬∃ a : Cy.supp, fY a = t from hy), dif_neg hy]
          rw [hY_simp _ _]
          by_cases hex : ∃ a : Cx.supp, a.1.1 = t
          · have hex' : ∃ a : Cx.supp, fX a = t := hex
            rw [dif_pos hex', dif_pos hex]
            by_cases htx' : t = x'
            · rw [if_pos htx']
              have hch : hex.choose = x0 := hval_x_inj (hex.choose_spec.trans htx')
              have hch' : hex'.choose = x0 := hval_x_inj (hex'.choose_spec.trans htx')
              have hne1 : t ≠ P1.fst.1.1 := fun h => (hP1s ▸ P1.ne_ends) (hval_x_inj (h.symm.trans htx'))
              have hne2 : t ≠ P2.fst.1.1 := fun h => (hP2s ▸ P2.ne_ends) (hval_x_inj (h.symm.trans htx'))
              rw [hch', if_neg hne1, if_neg hne2]; omega
            · rw [if_neg htx', endCount_cons_eq, endCount_cons_eq]
              have hch_eq : hex'.choose = hex.choose := hval_x_inj (hex'.choose_spec.trans hex.choose_spec.symm)
              have hch_ne : hex.choose ≠ x0 := fun h => htx' (hex.choose_spec.symm.trans (congrArg (fun a : Cx.supp => a.1.1) h))
              have hiff1 : (t = P1.fst.1.1) ↔ (hex.choose = P1.fst ∨ hex.choose = P1.snd) := by
                rw [hP1s]; constructor
                · intro h; exact Or.inl (hval_x_inj (hex.choose_spec.trans h))
                · rintro (h | h); exact hex.choose_spec.symm.trans (congrArg (fun a : Cx.supp => a.1.1) h); exact absurd h hch_ne
              have hiff2 : (t = P2.fst.1.1) ↔ (hex.choose = P2.fst ∨ hex.choose = P2.snd) := by
                rw [hP2s]; constructor
                · intro h; exact Or.inl (hval_x_inj (hex.choose_spec.trans h))
                · rintro (h | h); exact hex.choose_spec.symm.trans (congrArg (fun a : Cx.supp => a.1.1) h); exact absurd h hch_ne
              rw [hch_eq, if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]; omega
          · have hnex' : ¬∃ a : Cx.supp, fX a = t := hex
            have hne1 : t ≠ P1.fst.1.1 := fun h => hex ⟨P1.fst, h.symm⟩
            have hne2 : t ≠ P2.fst.1.1 := fun h => hex ⟨P2.fst, h.symm⟩
            rw [dif_neg hnex', dif_neg hex, if_neg hne1, if_neg hne2]; omega
        refine ⟨M1 :: M2 :: M3 :: (LR1 ++ LyG), ⟨⟨?_, ?_⟩, fun t hodd => ?_, fun t hev => ?_⟩, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun X hX => ?_, ?_⟩
          · rcases List.mem_cons.mp hX with rfl | hX
            · rw [hM1e, hM2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
              exact ⟨⟨h12_d, hG'_disj_K13.mono ((hw1_e ▸ Set.image_mono hP1_sub).trans hGx_esub) hT2_sub⟩,
                ⟨(hG'_disj_K13.mono ((hw2_e ▸ Set.image_mono hP2_sub).trans hGx_esub) hT1_sub).symm, hT12_d⟩⟩
            rcases List.mem_cons.mp hX with rfl | hXR
            · rw [hM1e, Set.disjoint_union_left]
              exact ⟨hG'_disj_K13.mono ((hw1_e ▸ Set.image_mono hP1_sub).trans hGx_esub) hT3_sub, hT13_d⟩
            · rcases List.mem_append.mp hXR with h1 | h2
              · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR1 := fun e he => Set.mem_iUnion₂.mpr ⟨X, h1, he⟩
                rw [hM1e, Set.disjoint_union_left]
                exact ⟨h1R1_d.mono Set.Subset.rfl hXsub,
                  (hG'_disj_K13.mono ((hXsub.trans (hLR1_p.2.1 ▸ Set.image_mono hR1_sub)).trans hGx_esub) hT1_sub).symm⟩
              · have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map fY '' Gy.edgeSet := fun e he =>
                  hcly.1.2 ▸ hLy_p.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, h2, he⟩
                rw [hM1e, Set.disjoint_union_left]
                exact ⟨hGxy_disj.mono (hw1_e ▸ Set.image_mono hP1_sub) hXsub,
                  (hG'_disj_K13.mono (hXsub.trans hGy_esub) hT1_sub).symm⟩
          · rw [List.pairwise_cons]
            refine ⟨fun X hX => ?_, ?_⟩
            · rcases List.mem_cons.mp hX with rfl | hXR
              · rw [hM2e, Set.disjoint_union_left]
                exact ⟨hG'_disj_K13.mono ((hw2_e ▸ Set.image_mono hP2_sub).trans hGx_esub) hT3_sub, hT23_d⟩
              · rcases List.mem_append.mp hXR with h1 | h2
                · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR1 := fun e he => Set.mem_iUnion₂.mpr ⟨X, h1, he⟩
                  rw [hM2e, Set.disjoint_union_left]
                  exact ⟨h2R1_d.mono Set.Subset.rfl hXsub,
                    (hG'_disj_K13.mono ((hXsub.trans (hLR1_p.2.1 ▸ Set.image_mono hR1_sub)).trans hGx_esub) hT2_sub).symm⟩
                · have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map fY '' Gy.edgeSet := fun e he =>
                    hcly.1.2 ▸ hLy_p.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, h2, he⟩
                  rw [hM2e, Set.disjoint_union_left]
                  exact ⟨hGxy_disj.mono (hw2_e ▸ Set.image_mono hP2_sub) hXsub,
                    (hG'_disj_K13.mono (hXsub.trans hGy_esub) hT2_sub).symm⟩
            · rw [List.pairwise_cons]
              refine ⟨fun X hXR => ?_, hpd_R1y⟩
              rcases List.mem_append.mp hXR with h1 | h2
              · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR1 := fun e he => Set.mem_iUnion₂.mpr ⟨X, h1, he⟩
                exact (hG'_disj_K13.mono ((hXsub.trans (hLR1_p.2.1 ▸ Set.image_mono hR1_sub)).trans hGx_esub) hT3_sub).symm
              · have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map fY '' Gy.edgeSet := fun e he =>
                  hcly.1.2 ▸ hLy_p.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, h2, he⟩
                exact (hG'_disj_K13.mono (hXsub.trans hGy_esub) hT3_sub).symm
        · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, hw1_e, hw2_e, ← hG_part, ← hGxy_union]
          have hU_app : edgeUnion (LR1 ++ LyG) = edgeUnion LR1 ∪ edgeUnion LyG := by
            ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
            constructor
            · rintro ⟨X, hX | hX, he⟩; exact Or.inl ⟨X, hX, he⟩; exact Or.inr ⟨X, hX, he⟩
            · rintro (⟨X, hX, he⟩ | ⟨X, hX, he⟩); exact ⟨X, Or.inl hX, he⟩; exact ⟨X, Or.inr hX, he⟩
          have hM3e : M3.walk.toSubgraph.edgeSet = T3.toSubgraph.edgeSet := rfl
          have hU1 : P1.walk.toSubgraph.edgeSet ∪ (P2.walk.toSubgraph.edgeSet ∪ edgeUnion R1) = Gx.edgeSet := by
            have := hpd1.2; rw [edgeUnion_cons, edgeUnion_cons] at this; exact this
          rw [hU_app, hM3e, hLR1_p.2.1, hLy_p.2.1, hcly.1.2, ← hU1, Set.image_union, Set.image_union, ← hT123_u]
          exact union_rearr_2comp _ _ _ _ _ _ _
        · rw [hec_B t]
          by_cases h1 : t = u; · subst t; rw [hdu] at hodd; exact absurd hodd (by decide)
          by_cases h2 : t = v; · subst t; rw [hdv] at hodd; exact absurd hodd (by decide)
          by_cases h3 : t = w; · subst t; rw [hdw] at hodd; exact absurd hodd (by decide)
          by_cases h4 : t = x
          · subst t; rw [dif_neg (fun ⟨a, ha⟩ => a.1.2.2.2.2.1 ha), dif_neg (fun ⟨b, hb⟩ => b.1.2.2.2.2.1 hb)]
            simp [hxv, hxy_ne]
          by_cases h5 : t = y
          · subst t; rw [dif_neg (fun ⟨a, ha⟩ => a.1.2.2.2.2.2 ha), dif_neg (fun ⟨b, hb⟩ => b.1.2.2.2.2.2 hb)]
            simp [hyv, hxy_ne.symm]
          have hpt : p t := ⟨h1, h2, h3, h4, h5⟩
          rcases hcomp_cov ⟨t, hpt⟩ with hcx | hcy
          · have hex : ∃ a : Cx.supp, a.1.1 = t := ⟨⟨⟨t, hpt⟩, hcx⟩, rfl⟩
            have hny : ¬∃ b : Cy.supp, b.1.1 = t := fun ⟨b, hb⟩ => hCxCy (hcx.symm.trans ((Subtype.ext hb : b.1 = ⟨t, hpt⟩) ▸ b.2))
            rw [dif_pos hex, dif_neg hny, if_neg h2, if_neg h4, if_neg h5, add_zero, add_zero, add_zero, add_zero]
            by_cases htx' : t = x'
            · rw [if_pos htx', hR1x]
              have hoddX : ¬Even (Gx.degree x0) := fun hev => by
                rw [hdeg_Gx x0] at hev; exact (Nat.not_even_iff_odd.mpr hodd) (htx' ▸ (hG'_par x'').mp hev)
              rw [if_neg hoddX]
            · rw [if_neg htx']
              have hch_ne : hex.choose ≠ x0 := fun h => htx' (hex.choose_spec.symm.trans (congrArg (fun a : Cx.supp => a.1.1) h))
              refine hodd1 hex.choose hch_ne ?_
              rw [← Nat.not_even_iff_odd, hdeg_Gx]; intro hev
              exact (Nat.not_even_iff_odd.mpr hodd) (hex.choose_spec ▸ (hG'_par hex.choose.1).mp hev)
          · have hey : ∃ b : Cy.supp, b.1.1 = t := ⟨⟨⟨t, hpt⟩, hcy⟩, rfl⟩
            have hnx : ¬∃ a : Cx.supp, a.1.1 = t := fun ⟨a, ha⟩ => hCxCy (a.2.symm.trans ((Subtype.ext ha : a.1 = ⟨t, hpt⟩) ▸ hcy))
            rw [dif_neg hnx, dif_pos hey, if_neg h2, if_neg h4, if_neg h5, zero_add, add_zero, add_zero, add_zero]
            refine hcly.2.1 hey.choose ?_
            rw [← Nat.not_even_iff_odd, hdeg_Gy]; intro hev
            exact (Nat.not_even_iff_odd.mpr hodd) (hey.choose_spec ▸ (hG'_par hey.choose.1).mp hev)
        · rw [hec_B t]
          by_cases h1 : t = u; · subst t; rw [dif_neg (fun ⟨a, ha⟩ => a.1.2.1 ha), dif_neg (fun ⟨b, hb⟩ => b.1.2.1 hb)]; simp [huv_ne, hxu.symm, hyu.symm]
          by_cases h2 : t = v; · subst t; rw [dif_neg (fun ⟨a, ha⟩ => a.1.2.2.1 ha), dif_neg (fun ⟨b, hb⟩ => b.1.2.2.1 hb)]; simp [hxv.symm, hyv.symm]
          by_cases h3 : t = w; · subst t; rw [dif_neg (fun ⟨a, ha⟩ => a.1.2.2.2.1 ha), dif_neg (fun ⟨b, hb⟩ => b.1.2.2.2.1 hb)]; simp [hvw_ne.symm, hxw.symm, hyw.symm]
          by_cases h4 : t = x; · subst t; rw [hdx] at hev; exact absurd hev (by decide)
          by_cases h5 : t = y; · subst t; rw [hdy] at hev; exact absurd hev (by decide)
          have hpt : p t := ⟨h1, h2, h3, h4, h5⟩
          rcases hcomp_cov ⟨t, hpt⟩ with hcx | hcy
          · have hex : ∃ a : Cx.supp, a.1.1 = t := ⟨⟨⟨t, hpt⟩, hcx⟩, rfl⟩
            have hny : ¬∃ b : Cy.supp, b.1.1 = t := fun ⟨b, hb⟩ => hCxCy (hcx.symm.trans ((Subtype.ext hb : b.1 = ⟨t, hpt⟩) ▸ b.2))
            rw [dif_pos hex, dif_neg hny, if_neg h2, if_neg h4, if_neg h5, add_zero, add_zero, add_zero, add_zero]
            by_cases htx' : t = x'
            · rw [if_pos htx', hR1x]
              have hevX : Even (Gx.degree x0) := by rw [hdeg_Gx x0]; exact (hG'_par x'').mpr (by change Even (G.degree x'); rw [← htx']; exact hev)
              rw [if_pos hevX]; exact Or.inl rfl
            · rw [if_neg htx']
              have hch_ne : hex.choose ≠ x0 := fun h => htx' (hex.choose_spec.symm.trans (congrArg (fun a : Cx.supp => a.1.1) h))
              exact (hev1 hex.choose hch_ne (by rw [hdeg_Gx]; exact (hG'_par hex.choose.1).mpr (hex.choose_spec.symm ▸ hev))).1
          · have hey : ∃ b : Cy.supp, b.1.1 = t := ⟨⟨⟨t, hpt⟩, hcy⟩, rfl⟩
            have hnx : ¬∃ a : Cx.supp, a.1.1 = t := fun ⟨a, ha⟩ => hCxCy (a.2.symm.trans ((Subtype.ext ha : a.1 = ⟨t, hpt⟩) ▸ hcy))
            rw [dif_neg hnx, dif_pos hey, if_neg h2, if_neg h4, if_neg h5, zero_add, add_zero, add_zero, add_zero]
            exact hcly.2.2 hey.choose (by rw [hdeg_Gy]; exact (hG'_par hey.choose.1).mpr (hey.choose_spec.symm ▸ hev))
        · have hsub : B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: (LR1 ++ LyG)) ⊆
              (B₀y ∩ evenSupport Gy Ly).image (fun b : Cy.supp => b.1.1) ∪ {s0.1.1, v} := by
            intro t ht
            simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rcases ht with ⟨htB, htev, hpos'⟩
            rw [hec_B t] at hpos'
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, evenSupport, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            by_cases h1 : t = u; · subst t; rw [dif_neg (fun ⟨a, ha⟩ => a.1.2.1 ha), dif_neg (fun ⟨b, hb⟩ => b.1.2.1 hb)] at hpos'; simp [huv_ne, hxu.symm, hyu.symm] at hpos'
            by_cases h2 : t = v; · exact Or.inr (Or.inr h2)
            by_cases h3 : t = w; · subst t; rw [dif_neg (fun ⟨a, ha⟩ => a.1.2.2.2.1 ha), dif_neg (fun ⟨b, hb⟩ => b.1.2.2.2.1 hb)] at hpos'; simp [hvw_ne.symm, hxw.symm, hyw.symm] at hpos'
            by_cases h4 : t = x; · exact absurd (h4 ▸ htB) hx_nB
            by_cases h5 : t = y; · exact absurd (h5 ▸ htB) hy_nB
            have hpt : p t := ⟨h1, h2, h3, h4, h5⟩
            rcases hcomp_cov ⟨t, hpt⟩ with hcx | hcy
            · have hex : ∃ a : Cx.supp, a.1.1 = t := ⟨⟨⟨t, hpt⟩, hcx⟩, rfl⟩
              have hny : ¬∃ b : Cy.supp, b.1.1 = t := fun ⟨b, hb⟩ => hCxCy (hcx.symm.trans ((Subtype.ext hb : b.1 = ⟨t, hpt⟩) ▸ b.2))
              rw [dif_pos hex, dif_neg hny, if_neg h2, if_neg h4, if_neg h5, add_zero, add_zero, add_zero, add_zero] at hpos'
              by_cases htx' : t = x'
              · rw [if_pos htx', hR1x] at hpos'
                have hevX : Even (Gx.degree x0) := by rw [hdeg_Gx x0]; exact (hG'_par x'').mpr (by change Even (G.degree x'); rw [← htx']; exact htev)
                rw [if_pos hevX] at hpos'; omega
              · rw [if_neg htx'] at hpos'
                have hch_ne : hex.choose ≠ x0 := fun h => htx' (hex.choose_spec.symm.trans (congrArg (fun a : Cx.supp => a.1.1) h))
                have hch_s0 := (hev1 hex.choose hch_ne (by rw [hdeg_Gx]; exact (hG'_par hex.choose.1).mpr (hex.choose_spec.symm ▸ htev))).2 (by omega)
                exact Or.inr (Or.inl (hex.choose_spec.symm.trans (congrArg (fun a : Cx.supp => a.1.1) hch_s0)))
            · have hey : ∃ b : Cy.supp, b.1.1 = t := ⟨⟨⟨t, hpt⟩, hcy⟩, rfl⟩
              have hnx : ¬∃ a : Cx.supp, a.1.1 = t := fun ⟨a, ha⟩ => hCxCy (a.2.symm.trans ((Subtype.ext ha : a.1 = ⟨t, hpt⟩) ▸ hcy))
              rw [dif_neg hnx, dif_pos hey, if_neg h2, if_neg h4, if_neg h5, zero_add, add_zero, add_zero, add_zero] at hpos'
              refine Or.inl ⟨hey.choose, ⟨?_, ⟨by rw [hdeg_Gy]; exact (hG'_par hey.choose.1).mpr (hey.choose_spec.symm ▸ htev), hpos'⟩⟩, hey.choose_spec⟩
              simp only [B₀y, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hB0'_def hey.choose.1).mpr (hey.choose_spec.symm ▸ htB)
          have hc1 : (B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: (LR1 ++ LyG))).card ≤ (B₀y ∩ evenSupport Gy Ly).card + 2 := by
            calc (B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: (LR1 ++ LyG))).card
                ≤ ((B₀y ∩ evenSupport Gy Ly).image (fun b : Cy.supp => b.1.1) ∪ {s0.1.1, v}).card := Finset.card_le_card hsub
              _ ≤ ((B₀y ∩ evenSupport Gy Ly).image (fun b : Cy.supp => b.1.1)).card + ({s0.1.1, v} : Finset V).card := Finset.card_union_le _ _
              _ ≤ (B₀y ∩ evenSupport Gy Ly).card + 2 := by
                  rw [Finset.card_image_of_injective _ hval_y_inj]; have := Finset.card_le_two (a := s0.1.1) (b := v); omega
          omega
      · -- `Cx` is `exc_full`, `Cy` is NOT `exc_full`!
        obtain ⟨Lx, hclx, hbdx⟩ := (hhc_x B₀x hB0x_ev).2
        obtain ⟨Ly, hcly, hbdy⟩ := (hhc_y B₀y hB0y_ev).1 hEy
        exact hcombine_L' Lx Ly hclx hcly (by omega)
    · -- `Cx` is NOT `exc_full`!
      obtain ⟨Lx, hclx, hbdx⟩ := (hhc_x B₀x hB0x_ev).1 hEx
      obtain ⟨Ly, hcly, hbdy⟩ := (hhc_y B₀y hB0y_ev).2
      exact hcombine_L' Lx Ly hclx hcly (by omega)

set_option maxHeartbeats 400000 in
/-- **Master `C5_444` Lift Theorem (`halfClean_C5_444_lift`):**
If `G` is connected with `|V| ≥ 6`, `Δ(G) ≤ 5`, `NoRule2 G B₀`, `¬HasC3 G`, `¬HasC4 G`,
and `G` has a 4-4-4 triangle `(u, v, w)`, then `HalfCleanAt G B₀` holds! -/
theorem halfClean_C5_444_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v)) (hNR2 : NoRule2 G B₀)
    (hnC3 : ¬HasC3 G) (hnC4 : ¬HasC4 G)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ z, H.degree z ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have huv_ne : u ≠ v := huv.ne; have hvw_ne : v ≠ w := hvw.ne; have hwu_ne : w ≠ u := hwu.ne
  obtain ⟨x, y, hxy_ne, hxu, hxv, hxw, hyu, hyv, hyw, hNu, hNv, hNw⟩ :=
    c5_444_forces_K5_or_K5me hnC3 hnC4 huv hvw hwu hdu hdv hdw
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (hNu ▸ by simp)
  have huy : G.Adj u y := (mem_neighborFinset G u y).mp (hNu ▸ by simp)
  have hvx : G.Adj v x := (mem_neighborFinset G v x).mp (hNv ▸ by simp)
  have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (hNv ▸ by simp)
  have hwx : G.Adj w x := (mem_neighborFinset G w x).mp (hNw ▸ by simp)
  have hwy : G.Adj w y := (mem_neighborFinset G w y).mp (hNw ▸ by simp)
  -- Helper: if `{u, v, w, x, y}` is closed under `G.Adj`, then `|V| ≤ 5`, contradicting `6 ≤ |V|`!
  have hnot_closed : ∀ (hNx_sub : G.neighborFinset x ⊆ {u, v, w, x, y})
      (hNy_sub : G.neighborFinset y ⊆ {u, v, w, x, y}), False := by
    intro hNx_sub hNy_sub
    have hall5 : ∀ t : V, t ∈ ({u, v, w, x, y} : Finset V) := by
      intro t
      have haux : ∀ {a b : V} (W : G.Walk a b), a ∈ ({u, v, w, x, y} : Finset V) → b ∈ ({u, v, w, x, y} : Finset V) := by
        intro a b W
        induction W with
        | nil => exact id
        | @cons a c b hac _ ih =>
          intro ha; apply ih
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with h | h | h | h | h <;> rw [h] at hac
          · have hm := hNu ▸ (mem_neighborFinset G u c).mpr hac; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' | h' | h' <;> simp [h']
          · have hm := hNv ▸ (mem_neighborFinset G v c).mpr hac; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' | h' | h' <;> simp [h']
          · have hm := hNw ▸ (mem_neighborFinset G w c).mpr hac; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' | h' | h' <;> simp [h']
          · exact hNx_sub ((mem_neighborFinset G x c).mpr hac)
          · exact hNy_sub ((mem_neighborFinset G y c).mpr hac)
      obtain ⟨W⟩ := hconn u t
      exact haux W (by simp)
    have hle : Fintype.card V ≤ ({u, v, w, x, y} : Finset V).card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (fun t _ => hall5 t)
    have h5 : ({u, v, w, x, y} : Finset V).card ≤ 5 := by
      calc ({u, v, w, x, y} : Finset V).card
          ≤ ({v, w, x, y} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({w, x, y} : Finset V).card + 1 + 1 := by have := Finset.card_insert_le v {w, x, y}; omega
        _ ≤ ({x, y} : Finset V).card + 1 + 1 + 1 := by have := Finset.card_insert_le w {x, y}; omega
        _ ≤ 5 := by have := Finset.card_le_two (a := x) (b := y); omega
    omega
  by_cases hxy : G.Adj x y
  · -- **`K₅` case:** `4 ≤ d(x), d(y) ≤ 5`, and NOT both 4!
    have h4_x : ({u, v, w, y} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h]
      · exact (mem_neighborFinset G x u).mpr hux.symm
      · exact (mem_neighborFinset G x v).mpr hvx.symm
      · exact (mem_neighborFinset G x w).mpr hwx.symm
      · exact (mem_neighborFinset G x y).mpr hxy
    have h4_y : ({u, v, w, x} : Finset V) ⊆ G.neighborFinset y := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h]
      · exact (mem_neighborFinset G y u).mpr huy.symm
      · exact (mem_neighborFinset G y v).mpr hvy.symm
      · exact (mem_neighborFinset G y w).mpr hwy.symm
      · exact (mem_neighborFinset G y x).mpr hxy.symm
    have h4x_card : ({u, v, w, y} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm, hyu.symm]),
        Finset.card_insert_of_notMem (by simp [hvw_ne, hyv.symm]), Finset.card_pair hyw.symm]
    have h4y_card : ({u, v, w, x} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm, hxu.symm]),
        Finset.card_insert_of_notMem (by simp [hvw_ne, hxv.symm]), Finset.card_pair hxw.symm]
    have hdx4 : 4 ≤ G.degree x := by rw [← G.card_neighborFinset_eq_degree, ← h4x_card]; exact Finset.card_le_card h4_x
    have hdy4 : 4 ≤ G.degree y := by rw [← G.card_neighborFinset_eq_degree, ← h4y_card]; exact Finset.card_le_card h4_y
    have hdx5 := hΔ x; have hdy5 := hΔ y
    by_cases hdx_eq4 : G.degree x = 4
    · by_cases hdy_eq4 : G.degree y = 4
      · exfalso
        have hNx_eq : G.neighborFinset x = {u, v, w, y} :=
          (Finset.eq_of_subset_of_card_le h4_x (by rw [G.card_neighborFinset_eq_degree, hdx_eq4, h4x_card])).symm
        have hNy_eq : G.neighborFinset y = {u, v, w, x} :=
          (Finset.eq_of_subset_of_card_le h4_y (by rw [G.card_neighborFinset_eq_degree, hdy_eq4, h4y_card])).symm
        exact hnot_closed (by rw [hNx_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
          (by rw [hNy_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      · have hdy_eq5 : G.degree y = 5 := by omega
        have hNu' : G.neighborFinset u = {v, w, y, x} := by rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        have hNv' : G.neighborFinset v = {u, w, y, x} := by rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        have hNw' : G.neighborFinset w = {u, v, y, x} := by rw [hNw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        exact halfClean_C5_444_K5_1out hconn hΔ hB₀ hNR2 huv hvw hwu hdu hdv hdw
          hxy_ne.symm hyu hyv hyw hxu hxv hxw hNu' hNv' hNw' hxy.symm hdy_eq5 hdx_eq4 hIH
    · have hdx_eq5 : G.degree x = 5 := by omega
      by_cases hdy_eq4 : G.degree y = 4
      · exact halfClean_C5_444_K5_1out hconn hΔ hB₀ hNR2 huv hvw hwu hdu hdv hdw
          hxy_ne hxu hxv hxw hyu hyv hyw hNu hNv hNw hxy hdx_eq5 hdy_eq4 hIH
      · have hdy_eq5 : G.degree y = 5 := by omega
        -- Extract unique outside neighbors `x'` of `x` and `y'` of `y`!
        have hsx_card : (G.neighborFinset x \ {u, v, w, y}).card = 1 := by
          have h := Finset.card_sdiff_add_card_eq_card h4_x
          rw [G.card_neighborFinset_eq_degree, hdx_eq5, h4x_card] at h; omega
        have hsy_card : (G.neighborFinset y \ {u, v, w, x}).card = 1 := by
          have h := Finset.card_sdiff_add_card_eq_card h4_y
          rw [G.card_neighborFinset_eq_degree, hdy_eq5, h4y_card] at h; omega
        obtain ⟨x', hx's⟩ := Finset.card_eq_one.mp hsx_card
        obtain ⟨y', hy's⟩ := Finset.card_eq_one.mp hsy_card
        have hx'_in : x' ∈ G.neighborFinset x \ {u, v, w, y} := hx's ▸ Finset.mem_singleton_self x'
        have hy'_in : y' ∈ G.neighborFinset y \ {u, v, w, x} := hy's ▸ Finset.mem_singleton_self y'
        have hx'_adj : G.Adj x x' := (mem_neighborFinset G x x').mp (Finset.mem_sdiff.mp hx'_in).1
        have hy'_adj : G.Adj y y' := (mem_neighborFinset G y y').mp (Finset.mem_sdiff.mp hy'_in).1
        have hx'_not4 := (Finset.mem_sdiff.mp hx'_in).2
        have hy'_not4 := (Finset.mem_sdiff.mp hy'_in).2
        have hx'_out : x' ≠ u ∧ x' ≠ v ∧ x' ≠ w ∧ x' ≠ x ∧ x' ≠ y := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'_not4
          exact ⟨hx'_not4.1, hx'_not4.2.1, hx'_not4.2.2.1, hx'_adj.ne.symm, hx'_not4.2.2.2⟩
        have hy'_out : y' ≠ u ∧ y' ≠ v ∧ y' ≠ w ∧ y' ≠ x ∧ y' ≠ y := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'_not4
          exact ⟨hy'_not4.1, hy'_not4.2.1, hy'_not4.2.2.1, hy'_not4.2.2.2, hy'_adj.ne.symm⟩
        have hNx_eq : G.neighborFinset x = {u, v, w, y, x'} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ht
            by_cases h4 : t ∈ ({u, v, w, y} : Finset V)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h4; rcases h4 with rfl | rfl | rfl | rfl <;> simp
            · have hm : t ∈ G.neighborFinset x \ {u, v, w, y} := Finset.mem_sdiff.mpr ⟨ht, h4⟩
              rw [hx's, Finset.mem_singleton] at hm; exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
          · rintro (h | h | h | h | h) <;> rw [h]
            · exact (mem_neighborFinset G x u).mpr hux.symm
            · exact (mem_neighborFinset G x v).mpr hvx.symm
            · exact (mem_neighborFinset G x w).mpr hwx.symm
            · exact (mem_neighborFinset G x y).mpr hxy
            · exact (mem_neighborFinset G x x').mpr hx'_adj
        have hNy_eq : G.neighborFinset y = {u, v, w, x, y'} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ht
            by_cases h4 : t ∈ ({u, v, w, x} : Finset V)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h4; rcases h4 with rfl | rfl | rfl | rfl <;> simp
            · have hm : t ∈ G.neighborFinset y \ {u, v, w, x} := Finset.mem_sdiff.mpr ⟨ht, h4⟩
              rw [hy's, Finset.mem_singleton] at hm; exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
          · rintro (h | h | h | h | h) <;> rw [h]
            · exact (mem_neighborFinset G y u).mpr huy.symm
            · exact (mem_neighborFinset G y v).mpr hvy.symm
            · exact (mem_neighborFinset G y w).mpr hwy.symm
            · exact (mem_neighborFinset G y x).mpr hxy.symm
            · exact (mem_neighborFinset G y y').mpr hy'_adj
        by_cases hx'y'_eq : x' = y'
        · subst y'
          exact halfClean_C5_444_K5_2out_same hconn hΔ hB₀ hNR2 huv hvw hwu hdu hdv hdw
            hxy_ne hxu hxv hxw hyu hyv hyw hNu hNv hNw hxy hNx_eq hNy_eq hx'_out hIH
        · by_cases hx'y' : G.Adj x' y'
          · exact halfClean_C5_444_K5_2out_del hconn hΔ hB₀ hNR2 huv hvw hwu hdu hdv hdw
              hxy_ne hxu hxv hxw hyu hyv hyw hNu hNv hNw hxy hNx_eq hNy_eq hx'_out hy'_out hx'y'_eq hx'y' hIH
          · exact halfClean_C5_444_K5_2out_add hconn hΔ hB₀ hNR2 huv hvw hwu hdu hdv hdw
              hxy_ne hxu hxv hxw hyu hyv hyw hNu hNv hNw hxy hNx_eq hNy_eq hx'_out hy'_out hx'y'_eq hx'y' hIH
  · -- **`K₅ - e` case:** `3 ≤ d(x), d(y) ≤ 5`, and NOT both 3!
    have h3_x : ({u, v, w} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h]
      · exact (mem_neighborFinset G x u).mpr hux.symm
      · exact (mem_neighborFinset G x v).mpr hvx.symm
      · exact (mem_neighborFinset G x w).mpr hwx.symm
    have h3_y : ({u, v, w} : Finset V) ⊆ G.neighborFinset y := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h]
      · exact (mem_neighborFinset G y u).mpr huy.symm
      · exact (mem_neighborFinset G y v).mpr hvy.symm
      · exact (mem_neighborFinset G y w).mpr hwy.symm
    have h3_card : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]), Finset.card_pair hvw_ne]
    have hdx3 : 3 ≤ G.degree x := by rw [← G.card_neighborFinset_eq_degree, ← h3_card]; exact Finset.card_le_card h3_x
    have hdy3 : 3 ≤ G.degree y := by rw [← G.card_neighborFinset_eq_degree, ← h3_card]; exact Finset.card_le_card h3_y
    by_cases hdx_eq3 : G.degree x = 3
    · by_cases hdy_eq3 : G.degree y = 3
      · exfalso
        have hNx_eq : G.neighborFinset x = {u, v, w} :=
          (Finset.eq_of_subset_of_card_le h3_x (by rw [G.card_neighborFinset_eq_degree, hdx_eq3, h3_card])).symm
        have hNy_eq : G.neighborFinset y = {u, v, w} :=
          (Finset.eq_of_subset_of_card_le h3_y (by rw [G.card_neighborFinset_eq_degree, hdy_eq3, h3_card])).symm
        exact hnot_closed (by rw [hNx_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
          (by rw [hNy_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      · exact halfClean_C5_444_K5me_cut hconn hΔ hB₀ hNR2 huv hvw hwu hdu hdv hdw
          hxy_ne hxu hxv hxw hyu hyv hyw hNu hNv hNw hxy hdx_eq3 (by omega) hIH
    · by_cases hdy_eq3 : G.degree y = 3
      · have hNu' : G.neighborFinset u = {v, w, y, x} := by rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        have hNv' : G.neighborFinset v = {u, w, y, x} := by rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        have hNw' : G.neighborFinset w = {u, v, y, x} := by rw [hNw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        exact halfClean_C5_444_K5me_cut hconn hΔ hB₀ hNR2 huv hvw hwu hdu hdv hdw
          hxy_ne.symm hyu hyv hyw hxu hxv hxw hNu' hNv' hNw' (fun h => hxy h.symm) hdy_eq3 (by omega) hIH
      · exact halfClean_C5_444_K5me_2conn hconn hΔ hB₀ hNR2 huv hvw hwu hdu hdv hdw
          hxy_ne hxu hxv hxw hyu hyv hyw hNu hNv hNw hxy (by omega) (by omega) hIH

end Erdos583.C1HCC5
