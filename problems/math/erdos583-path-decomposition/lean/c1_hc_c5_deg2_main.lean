import C1HCC5Base

/-!
# HalfClean `C5_deg2` Complete Lift (`C1HCC5Deg2.olean`)

Completes `C5_deg2` (`d(a) = 2, d(b) = 4, d(c) ∈ {2, 4}`) under `NoRule2 G B₀`, `Δ(G) ≤ 5`, `|V| ≥ 6`:
- `halfClean_C5_deg2_Htri` (`shared ≠ ∅`, non-edge inside `b_ext` or `c_ext`)
- `halfClean_C5_deg2_K4` (`|shared| = 2`)
- `halfClean_C5_deg2_sh1_add` (`|shared| = 1`, `¬G.Adj b₂ c₂`)
- `halfClean_C5_deg2_sh1_del` (`|shared| = 1`, `G.Adj b₂ c₂`)
- `halfClean_C5_deg2_5B1` (`shared = ∅`, contract `{a, b, c} → t`, all 5 subcases)
- `halfClean_C5_deg2_lift` (master theorem dispatching all `C5_deg2` triangles)
-/

namespace Erdos583.C1HCC5

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C6AllOdd Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions Erdos583.C1HCBase Erdos583.C1HCC3

/-- Shared cleanliness + `+1`-slack-absorbing budget finisher for `K4`, `sh1_add`, `sh1_del`:
when `p z ↔ z ∉ {a, b, c}`, `b, c ∈ B₀`, `G'` preserves parity on `p`, and `L` has
`ec_G(z) = ec'(z) + 2·1_{z=a}`, `2 * |B₀' ∩ S'| ≤ |B₀'| + 1` implies `HalfCleanAt G B₀`! -/
lemma halfCleanAt_of_deg2_3del_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {B₀ : Finset V} {a b c : V}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (hda : G.degree a = 2) (hdb : G.degree b = 4) (hdc : G.degree c = 4)
    (hbB : b ∈ B₀) (hcB : c ∈ B₀)
    {p : V → Prop} [DecidablePred p] (hp_iff : ∀ z, p z ↔ z ≠ a ∧ z ≠ b ∧ z ≠ c)
    {G' : SimpleGraph {z : V // p z}} [DecidableRel G'.Adj]
    (hpar : ∀ w : {z : V // p z}, Even (G'.degree w) ↔ Even (G.degree w.1))
    {L' : List (PathPiece G')} (hcl' : IsCleanDecomp G' L')
    (hbd' : 2 * ((Finset.univ.filter (fun z : {z : V // p z} => z.1 ∈ B₀)) ∩ evenSupport G' L').card ≤
      (Finset.univ.filter (fun z : {z : V // p z} => z.1 ∈ B₀)).card + 1)
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L)
    (hec : ∀ z : V, endCount L z = (if hz : p z then endCount L' ⟨z, hz⟩ else 0) + (if z = a then 2 else 0)) :
    HalfCleanAt G B₀ := by
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hpa : ¬p a := fun h => ((hp_iff a).mp h).1 rfl
  have hpb : ¬p b := fun h => ((hp_iff b).mp h).2.1 rfl
  have hpc : ¬p c := fun h => ((hp_iff c).mp h).2.2 rfl
  refine ⟨L, ⟨hL, ?_, ?_⟩, ?_⟩
  · intro w hodd
    have hwa : w ≠ a := fun h => by rw [h, hda] at hodd; exact absurd hodd (by decide)
    have hwb : w ≠ b := fun h => by rw [h, hdb] at hodd; exact absurd hodd (by decide)
    have hwc : w ≠ c := fun h => by rw [h, hdc] at hodd; exact absurd hodd (by decide)
    have hpw : p w := (hp_iff w).mpr ⟨hwa, hwb, hwc⟩
    rw [hec w, dif_pos hpw, if_neg hwa, add_zero]
    exact hcl'.2.1 ⟨w, hpw⟩ (Nat.not_even_iff_odd.mp (mt (hpar ⟨w, hpw⟩).mp (Nat.not_even_iff_odd.mpr hodd)))
  · intro w hev
    by_cases hwa : w = a
    · rw [hec w, hwa, dif_neg hpa, if_pos rfl]; exact Or.inr rfl
    by_cases hwb : w = b
    · rw [hec w, hwb, dif_neg hpb, if_neg hab_ne.symm]; exact Or.inl rfl
    by_cases hwc : w = c
    · rw [hec w, hwc, dif_neg hpc, if_neg hac_ne.symm]; exact Or.inl rfl
    have hpw : p w := (hp_iff w).mpr ⟨hwa, hwb, hwc⟩
    rw [hec w, dif_pos hpw, if_neg hwa, add_zero]
    exact hcl'.2.2 ⟨w, hpw⟩ ((hpar ⟨w, hpw⟩).mpr hev)
  · have hB0_card : B₀.card = B₀'.card + 2 + (if a ∈ B₀ then 1 else 0) := by
      have hdisj : Disjoint (B₀'.image Subtype.val) (if a ∈ B₀ then ({a, b, c} : Finset V) else ({b, c} : Finset V)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz1
        have hu := (hp_iff u.1).mp u.2
        split_ifs at hz2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        · rcases hz2 with h1 | h2 | h3; exact hu.1 h1; exact hu.2.1 h2; exact hu.2.2 h3
        · rcases hz2 with h2 | h3; exact hu.2.1 h2; exact hu.2.2 h3
      have hun : B₀'.image Subtype.val ∪ (if a ∈ B₀ then ({a, b, c} : Finset V) else ({b, c} : Finset V)) = B₀ := by
        ext z; simp only [B₀', Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases haB : a ∈ B₀
        · rw [if_pos haB]; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨u, huB, rfl⟩ | rfl | rfl | rfl) <;> assumption
          · intro hzB
            by_cases hza : z = a; exact Or.inr (Or.inl hza)
            by_cases hzb : z = b; exact Or.inr (Or.inr (Or.inl hzb))
            by_cases hzc : z = c; exact Or.inr (Or.inr (Or.inr hzc))
            exact Or.inl ⟨⟨z, (hp_iff z).mpr ⟨hza, hzb, hzc⟩⟩, hzB, rfl⟩
        · rw [if_neg haB]; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨u, huB, rfl⟩ | rfl | rfl) <;> assumption
          · intro hzB
            have hza : z ≠ a := fun h => haB (h ▸ hzB)
            by_cases hzb : z = b; exact Or.inr (Or.inl hzb)
            by_cases hzc : z = c; exact Or.inr (Or.inr hzc)
            exact Or.inl ⟨⟨z, (hp_iff z).mpr ⟨hza, hzb, hzc⟩⟩, hzB, rfl⟩
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective] at hc
      by_cases haB : a ∈ B₀
      · rw [if_pos haB] at hc; rw [if_pos haB]
        have h3 : ({a, b, c} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
        omega
      · rw [if_neg haB, Finset.card_pair hbc_ne] at hc; rw [if_neg haB]; omega
    have hbd'' : 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card + 1 := hbd'
    have hS_sub : (B₀ ∩ evenSupport G L).erase a ⊆ (B₀' ∩ evenSupport G' L').image Subtype.val := by
      intro w hw
      obtain ⟨hwa, hwI⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwB, hwS⟩ := Finset.mem_inter.mp hwI
      have hwb : w ≠ b := fun h => by
        have := (mem_evenSupport.mp hwS).2; rw [h, hec b, dif_neg hpb, if_neg hab_ne.symm] at this; omega
      have hwc : w ≠ c := fun h => by
        have := (mem_evenSupport.mp hwS).2; rw [h, hec c, dif_neg hpc, if_neg hac_ne.symm] at this; omega
      have hpw : p w := (hp_iff w).mpr ⟨hwa, hwb, hwc⟩
      have hec_w := hec w; rw [dif_pos hpw, if_neg hwa, add_zero] at hec_w
      refine Finset.mem_image.mpr ⟨⟨w, hpw⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩,
        mem_evenSupport.mpr ⟨(hpar ⟨w, hpw⟩).mpr (mem_evenSupport.mp hwS).1, hec_w.symm.trans (mem_evenSupport.mp hwS).2⟩⟩, rfl⟩
    have h1 := Finset.card_le_card hS_sub
    have h2 := Finset.card_image_le (f := Subtype.val) (s := B₀' ∩ evenSupport G' L')
    by_cases ha_in : a ∈ B₀ ∩ evenSupport G L
    · rw [Finset.card_erase_of_mem ha_in] at h1
      rw [if_pos (Finset.mem_inter.mp ha_in).1] at hB0_card; omega
    · rw [Finset.erase_eq_of_notMem ha_in] at h1; omega

-- Subcase `5B.2` (`H_tri`): `¬G.Adj y₁ y₂` on `b_ext = {y₁, y₂}` with `c` adjacent to `y₁`

theorem halfClean_C5_deg2_Htri {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    {a b c y₁ y₂ : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hda : G.degree a = 2) (hdb : G.degree b = 4) (hdc : G.degree c = 4)
    (hNb : G.neighborFinset b = {a, c, y₁, y₂}) (hcy1 : G.Adj c y₁) (hnadj : ¬G.Adj y₁ y₂)
    (hbB : b ∈ B₀)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have hab_ne : a ≠ b := hab.ne
  have hac_ne : a ≠ c := hac.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hNa : G.neighborFinset a = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h1 | h2; · rw [h1]; exact (mem_neighborFinset G a b).mpr hab
      · rw [h2]; exact (mem_neighborFinset G a c).mpr hac
    · rw [G.card_neighborFinset_eq_degree, hda, Finset.card_pair hbc_ne]
  have hby1 : G.Adj b y₁ := (mem_neighborFinset G b y₁).mp (hNb ▸ by simp)
  have hby2 : G.Adj b y₂ := (mem_neighborFinset G b y₂).mp (hNb ▸ by simp)
  have hby1_ne : b ≠ y₁ := hby1.ne
  have hby2_ne : b ≠ y₂ := hby2.ne
  have hcy1_ne : c ≠ y₁ := hcy1.ne
  have hy12_ne : y₁ ≠ y₂ := by
    intro h; subst h
    have hc4 : ({a, c, y₁, y₁} : Finset V).card ≤ 3 := by
      have : ({a, c, y₁, y₁} : Finset V) = {a, c, y₁} := by ext z; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le c ({y₁} : Finset V); simp at this; omega)
    have h4 : (G.neighborFinset b).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdb]
    rw [hNb] at h4; omega
  have hay1_ne : a ≠ y₁ := by
    intro h; subst h
    have : ({a, c, a, y₂} : Finset V) = {a, c, y₂} := by ext z; simp [or_comm, or_left_comm]
    have h4 : (G.neighborFinset b).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdb]
    rw [hNb, this] at h4
    have hle : ({a, c, y₂} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le c ({y₂} : Finset V); simp at this; omega)
    omega
  have hay2_ne : a ≠ y₂ := by
    intro h; subst h
    have : ({a, c, y₁, a} : Finset V) = {a, c, y₁} := by ext z; simp [or_comm, or_left_comm]
    have h4 : (G.neighborFinset b).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdb]
    rw [hNb, this] at h4
    have hle : ({a, c, y₁} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le c ({y₁} : Finset V); simp at this; omega)
    omega
  have hcy2_ne : c ≠ y₂ := by
    intro h; subst h
    have : ({a, c, y₁, c} : Finset V) = {a, c, y₁} := by ext z; simp [or_comm]
    have h4 : (G.neighborFinset b).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdb]
    rw [hNb, this] at h4
    have hle : ({a, c, y₁} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le c ({y₁} : Finset V); simp at this; omega)
    omega
  let p : V → Prop := fun z => z ≠ a ∧ z ≠ b
  let y1' : {z : V // p z} := ⟨y₁, hay1_ne.symm, hby1_ne.symm⟩
  let y2' : {z : V // p z} := ⟨y₂, hay2_ne.symm, hby2_ne.symm⟩
  let c' : {z : V // p z} := ⟨c, hac_ne.symm, hbc_ne.symm⟩
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun u v => G.Adj u.1 v.1 ∨ s(u, v) = s(y1', y2')
      symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (Sym2.eq_swap.trans h2))⟩
      loopless := ⟨fun u h => h.elim (fun h1 => G.ne_of_adj h1 rfl) (fun h2 => by
        rcases Sym2.eq_iff.mp h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hy12_ne (congrArg Subtype.val (h1.symm.trans h2))
        · exact hy12_ne (congrArg Subtype.val (h2.symm.trans h1)))⟩ }
  let : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1 ∨ s(u, v) = s(y1', y2')))
  have hdeg' : ∀ x : {z : V // p z}, G'.degree x = if x.1 = c then 2 else G.degree x.1 := by
    intro x
    by_cases hxc : x.1 = c
    · rw [if_pos hxc]
      have hdisj : Disjoint ((G'.neighborFinset x).image Subtype.val) ({a, b} : Finset V) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with h1 | h2; exact u.2.1 h1; exact u.2.2 h2
      have hun : (G'.neighborFinset x).image Subtype.val ∪ {a, b} = G.neighborFinset c := by
        ext z; simp only [Finset.mem_union, Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨u, hu, rfl⟩ | h1 | h2)
          · rcases hu with hG | hsy
            · exact hxc ▸ hG
            · rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd (hxc.symm.trans (congrArg Subtype.val h1)) hcy1_ne
              · exact absurd (hxc.symm.trans (congrArg Subtype.val h1)) hcy2_ne
          · rw [h1]; exact hac.symm
          · rw [h2]; exact hbc.symm
        · intro hcz
          by_cases hza : z = a; exact Or.inr (Or.inl hza)
          by_cases hzb : z = b; exact Or.inr (Or.inr hzb)
          exact Or.inl ⟨⟨z, hza, hzb⟩, Or.inl (hxc.symm ▸ hcz), rfl⟩
      have hcard_eq := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_pair hab_ne, G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hdc] at hcard_eq
      omega
    · rw [if_neg hxc]
      have hna_x : ¬G.Adj x.1 a := fun h => by
        have hm := hNa ▸ (mem_neighborFinset G a x.1).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2; exact x.2.2 h1; exact hxc h2
      by_cases hx1 : x.1 = y₁
      · -- `x = y1'`: loses `b`, gains `y2'`!
        have hbij : ((G'.neighborFinset x).image Subtype.val).erase y₂ = (G.neighborFinset x.1).erase b := by
          ext z; simp only [Finset.mem_erase, Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨hz2, ⟨u, hu, rfl⟩⟩
            refine ⟨u.2.2, ?_⟩
            rcases hu with hG | hsy
            · exact hG
            · rcases Sym2.eq_iff.mp hsy with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact absurd (congrArg Subtype.val h2) hz2
              · exact absurd (hx1.symm.trans (congrArg Subtype.val h1)) hy12_ne
          · rintro ⟨hzb, hxz⟩
            have hza : z ≠ a := fun h => hna_x (h ▸ hxz)
            have hz2 : z ≠ y₂ := fun h => hnadj (hx1 ▸ h ▸ hxz)
            exact ⟨hz2, ⟨⟨z, hza, hzb⟩, Or.inl hxz, rfl⟩⟩
        have hy2_in : y₂ ∈ (G'.neighborFinset x).image Subtype.val :=
          Finset.mem_image.mpr ⟨y2', (mem_neighborFinset G' x y2').mpr (Or.inr (by rw [show x = y1' from Subtype.ext hx1])), rfl⟩
        have hb_in : b ∈ G.neighborFinset x.1 := (mem_neighborFinset G x.1 b).mpr (hx1 ▸ hby1.symm)
        have hc := congrArg Finset.card hbij
        rw [Finset.card_erase_of_mem hy2_in, Finset.card_erase_of_mem hb_in,
          Finset.card_image_of_injective _ Subtype.val_injective,
          G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
        have hpos1 : 0 < G'.degree x := by
          rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y2', (mem_neighborFinset G' x y2').mpr (Or.inr (by rw [show x = y1' from Subtype.ext hx1]))⟩
        have hpos2 : 0 < G.degree x.1 := by
          rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, hb_in⟩
        omega
      · by_cases hx2 : x.1 = y₂
        · -- `x = y2'`: loses `b`, gains `y1'`!
          have hbij : ((G'.neighborFinset x).image Subtype.val).erase y₁ = (G.neighborFinset x.1).erase b := by
            ext z; simp only [Finset.mem_erase, Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨hz1, ⟨u, hu, rfl⟩⟩
              refine ⟨u.2.2, ?_⟩
              rcases hu with hG | hsy
              · exact hG
              · rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact absurd (hx2.symm.trans (congrArg Subtype.val h1)) hy12_ne.symm
                · exact absurd (congrArg Subtype.val h2) hz1
            · rintro ⟨hzb, hxz⟩
              have hza : z ≠ a := fun h => hna_x (h ▸ hxz)
              have hz1 : z ≠ y₁ := fun h => hnadj (hx2 ▸ h ▸ hxz.symm)
              exact ⟨hz1, ⟨⟨z, hza, hzb⟩, Or.inl hxz, rfl⟩⟩
          have hy1_in : y₁ ∈ (G'.neighborFinset x).image Subtype.val :=
            Finset.mem_image.mpr ⟨y1', (mem_neighborFinset G' x y1').mpr (Or.inr (by rw [show x = y2' from Subtype.ext hx2, Sym2.eq_swap])), rfl⟩
          have hb_in : b ∈ G.neighborFinset x.1 := (mem_neighborFinset G x.1 b).mpr (hx2 ▸ hby2.symm)
          have hc := congrArg Finset.card hbij
          rw [Finset.card_erase_of_mem hy1_in, Finset.card_erase_of_mem hb_in,
            Finset.card_image_of_injective _ Subtype.val_injective,
            G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
          have hpos1 : 0 < G'.degree x := by
            rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y1', (mem_neighborFinset G' x y1').mpr (Or.inr (by rw [show x = y2' from Subtype.ext hx2, Sym2.eq_swap]))⟩
          have hpos2 : 0 < G.degree x.1 := by
            rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, hb_in⟩
          omega
        · -- `x ∉ {a, b, c, y₁, y₂}`: identical neighbors!
          have hnb_x : ¬G.Adj x.1 b := fun h => by
            have hm := hNb ▸ (mem_neighborFinset G b x.1).mpr h.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact x.2.1 h1
            · exact hxc h2
            · exact hx1 h3
            · exact hx2 h4
          have hbij : (G'.neighborFinset x).image Subtype.val = G.neighborFinset x.1 := by
            ext z; simp only [Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨u, hu, rfl⟩
              rcases hu with hG | hsy
              · exact hG
              · rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd (congrArg Subtype.val h1) hx1
                · exact absurd (congrArg Subtype.val h1) hx2
            · intro hxz
              exact ⟨⟨z, fun h => hna_x (h ▸ hxz), fun h => hnb_x (h ▸ hxz)⟩, Or.inl hxz, rfl⟩
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hbij,
            Finset.card_image_of_injective _ Subtype.val_injective]
  have hconn' : G'.Connected :=
    connected_of_connected_portal hconn c' (fun _ _ h => Adj.reachable (Or.inl h))
      (fun u v hnv huv => by
        have hv : v = a ∨ v = b := by by_contra h; exact hnv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
        rcases hv with hv1 | hv2
        · rw [hv1] at huv
          have hm := hNa ▸ (mem_neighborFinset G a u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact absurd h1 u.2.2
          · rw [show u = c' from Subtype.ext h2]
        · rw [hv2] at huv
          have hm := hNb ▸ (mem_neighborFinset G b u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact absurd h1 u.2.1
          · rw [show u = c' from Subtype.ext h2]
          · rw [show u = y1' from Subtype.ext h3]
            exact Adj.reachable (Or.inl hcy1.symm)
          · rw [show u = y2' from Subtype.ext h4]
            exact (Adj.reachable (show G'.Adj y2' y1' from Or.inr Sym2.eq_swap)).trans (Adj.reachable (Or.inl hcy1.symm)))
  have hΔ' : ∀ w, G'.degree w ≤ 5 := by
    intro w; rw [hdeg' w]
    by_cases h : w.1 = c
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact hΔ w.1
  have hcard' : 4 ≤ Fintype.card {z : V // p z} := by
    have hdisj : Disjoint (Finset.univ.filter p) ({a, b} : Finset V) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz2 with h1 | h2; exact hz1.2.1 h1; exact hz1.2.2 h2
    have hun : Finset.univ.filter p ∪ ({a, b} : Finset V) = Finset.univ := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, iff_true]
      by_cases h1 : z = a; exact Or.inr (Or.inl h1)
      by_cases h2 : z = b; exact Or.inr (Or.inr h2)
      exact Or.inl ⟨h1, h2⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab_ne, Finset.card_univ] at hc
    have hcs : Fintype.card {z : V // p z} = (Finset.univ.filter p).card := Fintype.card_subtype p
    omega
  have hnot_exc : ¬IsExcGraph G' := by
    have hdc' : G'.degree c' = 2 := by have h := hdeg' c'; dsimp only [c'] at h; rw [if_pos rfl] at h; exact h
    rintro (hK3 | hK5 | hK5m)
    · have := hK3.1; omega
    · have hd := isK5_degree hK5 c'; omega
    · obtain ⟨hc5, oa, ob, hoab, hn, hfull⟩ := hK5m
      have hd := isK5MinusE_degree hc5 hoab hn hfull c'; split_ifs at hd <;> omega
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨a, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => by
    rw [hdeg' z]; split_ifs; decide; exact hB₀ z.1 (Finset.mem_filter.mp hz).2
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).1 (fun h => hnot_exc h.1)
  obtain ⟨LR, pA, pB, wA, wB, hpdR, hwA_p, hwB_p, hwA_sub, hwB_sub, hdisj_AB_v, hdisj_AB_e,
    hdisj_RA, hdisj_RB, hU_old, hec_old⟩ := lift_sub_plus_edge hnadj (fun _ _ => Iff.rfl) hcl'.1
  have hpA_a : pA ≠ a := (hwA_sub pA (Walk.start_mem_support wA)).1
  have hpB_a : pB ≠ a := (hwB_sub pB (Walk.end_mem_support wB)).1
  -- All 5 edges of `G` touching `{a, b}`: `{s(y₁, b), s(y₂, b), s(b, c), s(c, a), s(b, a)}`!
  have hE5_cover : {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ z ∈ e, p z} ∪ {s(y₁, b), s(y₂, b), s(b, c), s(c, a), s(b, a)} = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, _⟩ | h1 | h2 | h3 | h4 | h5)
      · exact h
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby1.symm; exact hby1
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby2.symm; exact hby2
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbc; exact hbc.symm
      · rcases Sym2.eq_iff.mp h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hac.symm; exact hac
      · rcases Sym2.eq_iff.mp h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab.symm; exact hab
    · intro huv
      by_cases hpu : p u
      · by_cases hpv : p v
        · exact Or.inl ⟨huv, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact hpu; exact hpv⟩
        · have hv : v = a ∨ v = b := by by_contra h; exact hpv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
          rcases hv with hv1 | hv2
          · rw [hv1] at huv ⊢; have hm := hNa ▸ (mem_neighborFinset G a u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact absurd h1 hpu.2; rw [h2]; simp
          · rw [hv2] at huv ⊢; have hm := hNb ▸ (mem_neighborFinset G b u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact absurd h1 hpu.1
            · rw [h2]; simp [Sym2.eq_swap]
            · rw [h3]; simp
            · rw [h4]; simp
      · have hu : u = a ∨ u = b := by by_contra h; exact hpu ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
        rcases hu with hu1 | hu2
        · rw [hu1] at huv ⊢; have hm := hNa ▸ (mem_neighborFinset G a v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 <;> [rw [h1]; rw [h2]] <;> simp [Sym2.eq_swap]
        · rw [hu2] at huv ⊢; have hm := hNb ▸ (mem_neighborFinset G b v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> simp [Sym2.eq_swap]
  have hE5_disj : Disjoint ({s(y₁, b), s(y₂, b), s(b, c), s(c, a), s(b, a)} : Set (Sym2 V))
      {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ z ∈ e, p z} := by
    rw [Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl | rfl) ⟨_, hp⟩
    · exact (hp b (by simp)).2 rfl
    · exact (hp b (by simp)).2 rfl
    · exact (hp b (by simp)).2 rfl
    · exact (hp a (by simp)).1 rfl
    · exact (hp a (by simp)).1 rfl
  -- Choose which tail goes through `c` (`c ∉ wA` vs `c ∉ wB`)!
  have hex_L : ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      ∀ z : V, endCount L z = (if hz : p z then endCount L' ⟨z, hz⟩ else 0) + (if z = a then 2 else 0) := by
    by_cases hcA : c ∉ wA.support
    · let T1 : G.Walk y₁ a := Walk.cons hby1.symm (Walk.cons hbc (Walk.cons hac.symm Walk.nil))
      let T2 : G.Walk y₂ a := Walk.cons hby2.symm (Walk.cons hab.symm Walk.nil)
      have hT1_p : T1.IsPath := Walk.IsPath.mk' (by simp [T1, hby1_ne.symm, hcy1_ne.symm, hay1_ne.symm, hbc_ne, hab_ne.symm, hac_ne.symm])
      have hT2_p : T2.IsPath := Walk.IsPath.mk' (by simp [T2, hby2_ne.symm, hay2_ne.symm, hab_ne.symm])
      have hT1_e : T1.toSubgraph.edgeSet = {s(y₁, b), s(b, c), s(c, a)} := by
        ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2_e : T2.toSubgraph.edgeSet = {s(y₂, b), s(b, a)} := by
        ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
        rw [hT1_e, hT2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl) (h | h) <;>
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hT12_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet = {s(y₁, b), s(y₂, b), s(b, c), s(c, a), s(b, a)} := by
        rw [hT1_e, hT2_e]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl) | (rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      obtain ⟨L, hL, hec⟩ := two_tail_surgery hpdR hwA_p hwB_p hdisj_AB_e hdisj_RA hdisj_RB
        hT1_p hay1_ne.symm hT2_p hay2_ne.symm
        (fun z hzA hzT => by
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h
          · exact h
          · exact absurd (hwA_sub b (h ▸ hzA)).2 (by simp)
          · exact absurd (h ▸ hzA) hcA
          · exact absurd (hwA_sub a (h ▸ hzA)).1 (by simp))
        (fun z hzB hzT => by
          simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h
          · exact h
          · exact absurd (hwB_sub b (h ▸ hzB)).2 (by simp)
          · exact absurd (hwB_sub a (h ▸ hzB)).1 (by simp))
        hT12_d
        (by rw [hU_old]; exact hE5_disj.mono (by rw [← hT12_u]; exact Set.subset_union_left) Set.Subset.rfl)
        (by rw [hU_old]; exact hE5_disj.mono (by rw [← hT12_u]; exact Set.subset_union_right) Set.Subset.rfl)
        (by rw [hU_old, Set.union_assoc _ T1.toSubgraph.edgeSet, hT12_u, hE5_cover])
        hpA_a hpB_a
      exact ⟨L, hL, fun z => by rw [hec z, hec_old z]⟩
    · have hcB : c ∉ wB.support := hdisj_AB_v c (not_not.mp hcA)
      let T1 : G.Walk y₁ a := Walk.cons hby1.symm (Walk.cons hab.symm Walk.nil)
      let T2 : G.Walk y₂ a := Walk.cons hby2.symm (Walk.cons hbc (Walk.cons hac.symm Walk.nil))
      have hT1_p : T1.IsPath := Walk.IsPath.mk' (by simp [T1, hby1_ne.symm, hay1_ne.symm, hab_ne.symm])
      have hT2_p : T2.IsPath := Walk.IsPath.mk' (by simp [T2, hby2_ne.symm, hcy2_ne.symm, hay2_ne.symm, hbc_ne, hab_ne.symm, hac_ne.symm])
      have hT1_e : T1.toSubgraph.edgeSet = {s(y₁, b), s(b, a)} := by
        ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2_e : T2.toSubgraph.edgeSet = {s(y₂, b), s(b, c), s(c, a)} := by
        ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
        rw [hT1_e, hT2_e, Set.disjoint_left]
        rintro e (rfl | rfl) (h | h | h) <;>
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hT12_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet = {s(y₁, b), s(y₂, b), s(b, c), s(c, a), s(b, a)} := by
        rw [hT1_e, hT2_e]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl) | (rfl | rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      obtain ⟨L, hL, hec⟩ := two_tail_surgery hpdR hwA_p hwB_p hdisj_AB_e hdisj_RA hdisj_RB
        hT1_p hay1_ne.symm hT2_p hay2_ne.symm
        (fun z hzA hzT => by
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h
          · exact h
          · exact absurd (hwA_sub b (h ▸ hzA)).2 (by simp)
          · exact absurd (hwA_sub a (h ▸ hzA)).1 (by simp))
        (fun z hzB hzT => by
          simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h
          · exact h
          · exact absurd (hwB_sub b (h ▸ hzB)).2 (by simp)
          · exact absurd (h ▸ hzB) hcB
          · exact absurd (hwB_sub a (h ▸ hzB)).1 (by simp))
        hT12_d
        (by rw [hU_old]; exact hE5_disj.mono (by rw [← hT12_u]; exact Set.subset_union_left) Set.Subset.rfl)
        (by rw [hU_old]; exact hE5_disj.mono (by rw [← hT12_u]; exact Set.subset_union_right) Set.Subset.rfl)
        (by rw [hU_old, Set.union_assoc _ T1.toSubgraph.edgeSet, hT12_u, hE5_cover])
        hpA_a hpB_a
      exact ⟨L, hL, fun z => by rw [hec z, hec_old z]⟩
  obtain ⟨L, hL, hec⟩ := hex_L
  have hpa : ¬p a := fun h => h.1 rfl
  have hpb : ¬p b := fun h => h.2 rfl
  refine ⟨L, ⟨hL, ?_, ?_⟩, ?_⟩
  · intro w hodd
    have hwa : w ≠ a := fun h => by rw [h, hda] at hodd; exact absurd hodd (by decide)
    have hwb : w ≠ b := fun h => by rw [h, hdb] at hodd; exact absurd hodd (by decide)
    rw [hec w, dif_pos ⟨hwa, hwb⟩, if_neg hwa, add_zero]
    have hd' := hdeg' ⟨w, hwa, hwb⟩
    have hwc : w ≠ c := fun h => by rw [h, hdc] at hodd; exact absurd hodd (by decide)
    rw [if_neg hwc] at hd'; exact hcl'.2.1 ⟨w, hwa, hwb⟩ (hd' ▸ hodd)
  · intro w hev
    by_cases hwa : w = a; · rw [hec w, hwa, dif_neg hpa, if_pos rfl]; exact Or.inr rfl
    by_cases hwb : w = b; · rw [hec w, hwb, dif_neg hpb, if_neg hab_ne.symm]; exact Or.inl rfl
    rw [hec w, dif_pos ⟨hwa, hwb⟩, if_neg hwa, add_zero]
    have hd' := hdeg' ⟨w, hwa, hwb⟩
    by_cases hwc : w = c
    · rw [if_pos hwc] at hd'; exact hcl'.2.2 ⟨w, hwa, hwb⟩ (by rw [hd']; decide)
    · rw [if_neg hwc] at hd'; exact hcl'.2.2 ⟨w, hwa, hwb⟩ (hd' ▸ hev)
  · -- Budget: `|B₀| = |B₀'| + 1 + 1_{a ∈ B₀}` (since `b ∈ B₀`!), `|B₀ ∩ S_G| ≤ |B₀' ∩ S'| + 1_{a ∈ B₀}`!
    have hB0_card : B₀.card = B₀'.card + 1 + (if a ∈ B₀ then 1 else 0) := by
      have himg : B₀'.image Subtype.val = (B₀.erase a).erase b := by
        ext w; simp only [B₀', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨⟨x, hxa, hxb⟩, hxB, rfl⟩; exact ⟨hxb, hxa, hxB⟩
        · rintro ⟨hwb, hwa, hwB⟩; exact ⟨⟨w, hwa, hwb⟩, hwB, rfl⟩
      have hc : B₀'.card = ((B₀.erase a).erase b).card := by
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      rw [hc]
      by_cases haB : a ∈ B₀
      · have hb_in : b ∈ B₀.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbB⟩
        rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem haB, if_pos haB]
        have hge2 : 2 ≤ B₀.card := by
          have : ({a, b} : Finset V) ⊆ B₀ := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          have h := Finset.card_le_card this; rw [Finset.card_pair hab_ne] at h; exact h
        omega
      · rw [Finset.erase_eq_of_notMem haB, Finset.card_erase_of_mem hbB, if_neg haB]
        have := Finset.card_pos.mpr ⟨b, hbB⟩; omega
    have hS_sub : (B₀ ∩ evenSupport G L).erase a ⊆ (B₀' ∩ evenSupport G' L').image Subtype.val := by
      intro w hw
      obtain ⟨hwa, hwI⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwB, hwS⟩ := Finset.mem_inter.mp hwI
      have hwb : w ≠ b := fun h => by
        have := (mem_evenSupport.mp hwS).2; rw [h, hec b, dif_neg hpb, if_neg hab_ne.symm] at this; omega
      have hec_w := hec w; rw [dif_pos ⟨hwa, hwb⟩, if_neg hwa, add_zero] at hec_w
      have hev' : Even (G'.degree ⟨w, hwa, hwb⟩) := by
        rw [hdeg' ⟨w, hwa, hwb⟩]; split_ifs; decide; exact (mem_evenSupport.mp hwS).1
      refine Finset.mem_image.mpr ⟨⟨w, hwa, hwb⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩,
        mem_evenSupport.mpr ⟨hev', hec_w.symm.trans (mem_evenSupport.mp hwS).2⟩⟩, rfl⟩
    have h1 := Finset.card_le_card hS_sub
    have h2 := Finset.card_image_le (f := Subtype.val) (s := B₀' ∩ evenSupport G' L')
    by_cases ha_in : a ∈ B₀ ∩ evenSupport G L
    · rw [Finset.card_erase_of_mem ha_in] at h1
      rw [if_pos (Finset.mem_inter.mp ha_in).1] at hB0_card; omega
    · rw [Finset.erase_eq_of_notMem ha_in] at h1; omega

-- Subcase `5B.2` (`K4`): `b_ext = c_ext = {x, y}` and `G.Adj x y`

theorem halfClean_C5_deg2_K4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    {a b c x y : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hxy : G.Adj x y)
    (hda : G.degree a = 2) (hdb : G.degree b = 4) (hdc : G.degree c = 4)
    (hNb : G.neighborFinset b = {a, c, x, y}) (hNc : G.neighborFinset c = {a, b, x, y})
    (hbB : b ∈ B₀) (hcB : c ∈ B₀)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have hab_ne : a ≠ b := hab.ne
  have hac_ne : a ≠ c := hac.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hxy_ne : x ≠ y := hxy.ne
  have hbx : G.Adj b x := (mem_neighborFinset G b x).mp (hNb ▸ by simp)
  have hby : G.Adj b y := (mem_neighborFinset G b y).mp (hNb ▸ by simp)
  have hcx : G.Adj c x := (mem_neighborFinset G c x).mp (hNc ▸ by simp)
  have hcy : G.Adj c y := (mem_neighborFinset G c y).mp (hNc ▸ by simp)
  have hbx_ne : b ≠ x := hbx.ne; have hby_ne : b ≠ y := hby.ne
  have hcx_ne : c ≠ x := hcx.ne; have hcy_ne : c ≠ y := hcy.ne
  have hNa : G.neighborFinset a = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2; · rw [h1]; exact (mem_neighborFinset G a b).mpr hab
      · rw [h2]; exact (mem_neighborFinset G a c).mpr hac
    · rw [G.card_neighborFinset_eq_degree, hda, Finset.card_pair hbc_ne]
  have hax_ne : a ≠ x := by
    intro h; subst h
    have h4 : (G.neighborFinset b).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdb]
    rw [hNb] at h4
    have : ({a, c, a, y} : Finset V) = {a, c, y} := by ext z; simp [or_comm, or_left_comm]
    rw [this] at h4
    have hle : ({a, c, y} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le c ({y} : Finset V); simp at this; omega)
    omega
  have hay_ne : a ≠ y := by
    intro h; subst h
    have h4 : (G.neighborFinset b).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdb]
    rw [hNb] at h4
    have : ({a, c, x, a} : Finset V) = {a, c, x} := by ext z; simp [or_comm, or_left_comm]
    rw [this] at h4
    have hle : ({a, c, x} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le c ({x} : Finset V); simp at this; omega)
    omega
  let p : V → Prop := fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c
  let x' : {z : V // p z} := ⟨x, hax_ne.symm, hbx_ne.symm, hcx_ne.symm⟩
  let y' : {z : V // p z} := ⟨y, hay_ne.symm, hby_ne.symm, hcy_ne.symm⟩
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun u v => G.Adj u.1 v.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
  let : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))
  have hdeg' : ∀ w : {z : V // p z}, G'.degree w = if w.1 = x ∨ w.1 = y then G.degree w.1 - 2 else G.degree w.1 := by
    intro w
    have hna : ¬G.Adj w.1 a := fun h => by
      have hm := hNa ▸ (mem_neighborFinset G a w.1).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2; exact w.2.2.1 h1; exact w.2.2.2 h2
    by_cases hwxy : w.1 = x ∨ w.1 = y
    · rw [if_pos hwxy]
      have hdisj : Disjoint ((G'.neighborFinset w).image Subtype.val) ({b, c} : Finset V) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with h1 | h2; exact u.2.2.1 h1; exact u.2.2.2 h2
      have hun : (G'.neighborFinset w).image Subtype.val ∪ {b, c} = G.neighborFinset w.1 := by
        ext z; simp only [Finset.mem_union, Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨u, hu, rfl⟩ | h1 | h2)
          · exact hu
          · rw [h1]; rcases hwxy with h | h <;> rw [h]; exact hbx.symm; exact hby.symm
          · rw [h2]; rcases hwxy with h | h <;> rw [h]; exact hcx.symm; exact hcy.symm
        · intro hwz
          have hza : z ≠ a := fun h => hna (h ▸ hwz)
          by_cases hzb : z = b; exact Or.inr (Or.inl hzb)
          by_cases hzc : z = c; exact Or.inr (Or.inr hzc)
          exact Or.inl ⟨⟨z, hza, hzb, hzc⟩, hwz, rfl⟩
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_pair hbc_ne, G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
      omega
    · rw [if_neg hwxy]
      have hnb : ¬G.Adj w.1 b := fun h => by
        have hm := hNb ▸ (mem_neighborFinset G b w.1).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3 | h4
        · exact w.2.1 h1
        · exact w.2.2.2 h2
        · exact hwxy (Or.inl h3)
        · exact hwxy (Or.inr h4)
      have hnc : ¬G.Adj w.1 c := fun h => by
        have hm := hNc ▸ (mem_neighborFinset G c w.1).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3 | h4
        · exact w.2.1 h1
        · exact w.2.2.1 h2
        · exact hwxy (Or.inl h3)
        · exact hwxy (Or.inr h4)
      have hbij : (G'.neighborFinset w).image Subtype.val = G.neighborFinset w.1 := by
        ext z; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hwz; exact ⟨⟨z, fun h => hna (h ▸ hwz), fun h => hnb (h ▸ hwz), fun h => hnc (h ▸ hwz)⟩, hwz, rfl⟩
      rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hbij,
        Finset.card_image_of_injective _ Subtype.val_injective]
  have hge2_xy : ∀ w : {z : V // p z}, (w.1 = x ∨ w.1 = y) → 2 ≤ G.degree w.1 := fun w h => by
    have hsub2 : ({b, c} : Finset V) ⊆ G.neighborFinset w.1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl <;> rcases h with hw | hw <;> rw [hw]
      exact hbx.symm; exact hby.symm; exact hcx.symm; exact hcy.symm
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hbc_ne, G.card_neighborFinset_eq_degree] at hc; exact hc
  have hpar : ∀ w : {z : V // p z}, Even (G'.degree w) ↔ Even (G.degree w.1) := fun w => by
    rw [hdeg' w]; by_cases h : w.1 = x ∨ w.1 = y
    · rw [if_pos h, Nat.even_iff, Nat.even_iff]; have := hge2_xy w h; omega
    · rw [if_neg h]
  have hΔ' : ∀ w, G'.degree w ≤ 5 := fun w => by
    rw [hdeg' w]; have := hΔ w.1; split_ifs <;> omega
  have hconn' : G'.Connected :=
    connected_of_connected_portal hconn x' (fun _ _ h => Adj.reachable h)
      (fun u v hnv huv => by
        have hv : v = a ∨ v = b ∨ v = c := by
          by_contra h; exact hnv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
        rcases hv with hv1 | hv2 | hv3
        · rw [hv1] at huv; have hm := hNa ▸ (mem_neighborFinset G a u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2; exact absurd h1 u.2.2.1; exact absurd h2 u.2.2.2
        · rw [hv2] at huv; have hm := hNb ▸ (mem_neighborFinset G b u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact absurd h1 u.2.1
          · exact absurd h2 u.2.2.2
          · rw [show u = x' from Subtype.ext h3]
          · rw [show u = y' from Subtype.ext h4]; exact Adj.reachable hxy.symm
        · rw [hv3] at huv; have hm := hNc ▸ (mem_neighborFinset G c u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact absurd h1 u.2.1
          · exact absurd h2 u.2.2.1
          · rw [show u = x' from Subtype.ext h3]
          · rw [show u = y' from Subtype.ext h4]; exact Adj.reachable hxy.symm)
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨a, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => (hpar z).mpr (hB₀ z.1 (Finset.mem_filter.mp hz).2)
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).2
  -- Split `Pe ∈ L'` covering `s(x', y')`!
  obtain ⟨Pe, R, hperm, hePe⟩ := exists_piece_covering_edge hcl'.1 (show G'.Adj x' y' from hxy)
  have hpd' : PairwiseEdgeDisj (Pe :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
  rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
  have hsub : ∀ u v : {z : V // p z}, G'.Adj u v → G.Adj u.1 v.1 := fun _ _ h => h
  obtain ⟨hpdR, huR, hecR⟩ := liftSub_list_props hsub R hpd'.2
  let LR := R.map (PathPiece.map (liftSubHom hsub) Subtype.val_injective)
  let PeG := PathPiece.map (liftSubHom hsub) Subtype.val_injective Pe
  obtain ⟨hPef, hPes, hPee, hPesup⟩ := liftSub_piece_props hsub Pe
  have hxy_PeG : s(x, y) ∈ PeG.walk.edges := by
    have h1 : s(x, y) ∈ PeG.walk.toSubgraph.edgeSet := by
      rw [hPee]; exact ⟨s(x', y'), (Walk.mem_edges_toSubgraph _).mpr hePe, rfl⟩
    exact (Walk.mem_edges_toSubgraph _).mp h1
  obtain ⟨pA, pB, wA, wB, hpAB, hwA_p, hwB_p, hdisj_AB_v, hsupp_PeG, hdisj_AB_e, hnotA, hnotB, hedge_PeG⟩ :=
    split_piece_at_edge PeG hxy_PeG
  have hwA_sub : ∀ z ∈ wA.support, p z := fun z hz => by
    obtain ⟨u, _, rfl⟩ := (hPesup z).mp ((hsupp_PeG z).mpr (Or.inl hz)); exact u.2
  have hwB_sub : ∀ z ∈ wB.support, p z := fun z hz => by
    obtain ⟨u, _, rfl⟩ := (hPesup z).mp ((hsupp_PeG z).mpr (Or.inr hz)); exact u.2
  have hLR_disj_PeG : Disjoint (edgeUnion LR) PeG.walk.toSubgraph.edgeSet := by
    rw [huR, hPee, Set.disjoint_left]; rintro e ⟨e1, h1, rfl⟩ ⟨e2, h2, heq⟩
    obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp h1
    exact Set.disjoint_left.mp (hpd'.1 Q hQR) ((Sym2.map.injective Subtype.val_injective heq) ▸ h2) heQ
  have hdisj_RA : Disjoint (edgeUnion LR) wA.toSubgraph.edgeSet :=
    hLR_disj_PeG.mono Set.Subset.rfl (by rw [hedge_PeG]; exact Set.subset_union_left.trans (Set.subset_insert _ _))
  have hdisj_RB : Disjoint (edgeUnion LR) wB.toSubgraph.edgeSet :=
    hLR_disj_PeG.mono Set.Subset.rfl (by rw [hedge_PeG]; exact Set.subset_union_right.trans (Set.subset_insert _ _))
  have hnot_xy_R : s(x, y) ∉ edgeUnion LR := fun h =>
    Set.disjoint_left.mp hLR_disj_PeG h (hedge_PeG ▸ Set.mem_insert _ _)
  have hU_old : edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet =
      {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ z ∈ e, p z) ∧ e ≠ s(x, y)} := by
    have hU' : PeG.walk.toSubgraph.edgeSet ∪ edgeUnion LR = Sym2.map Subtype.val '' G'.edgeSet := by
      have h1 : Pe.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
        have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2; rw [edgeUnion_cons] at this; exact this
      rw [← h1, Set.image_union, hPee, huR]
    ext e; simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((hR | hA) | hB)
      · have hG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := hU' ▸ Or.inr hR
        rcases hG' with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        exact ⟨he', fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact u.2; exact v.2,
          fun heq => hnot_xy_R (heq ▸ hR)⟩
      · have hG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := hU' ▸ Or.inl (hedge_PeG ▸ Or.inr (Or.inl hA))
        rcases hG' with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        exact ⟨he', fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact u.2; exact v.2,
          fun heq => hnotA (heq ▸ hA)⟩
      · have hG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := hU' ▸ Or.inl (hedge_PeG ▸ Or.inr (Or.inr hB))
        rcases hG' with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        exact ⟨he', fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact u.2; exact v.2,
          fun heq => hnotB (heq ▸ hB)⟩
    · rintro ⟨heG, hpe, hne⟩
      induction e using Sym2.ind with | _ u v =>
      have hG' : s(u, v) ∈ Sym2.map Subtype.val '' G'.edgeSet :=
        ⟨s(⟨u, hpe u (by simp)⟩, ⟨v, hpe v (by simp)⟩), heG, rfl⟩
      rcases hU' ▸ hG' with hPe | hR
      · rw [hedge_PeG, Set.mem_insert_iff, Set.mem_union] at hPe
        rcases hPe with heq | hA | hB
        · exact absurd heq hne
        · exact Or.inl (Or.inr hA)
        · exact Or.inr hB
      · exact Or.inl (Or.inl hR)
  -- Two tails: `T1 = [x - y - c - b - a]`, `T2 = [y - b - x - c - a]`!
  let T1 : G.Walk x a := Walk.cons hxy (Walk.cons hcy.symm (Walk.cons hbc.symm (Walk.cons hab.symm Walk.nil)))
  let T2 : G.Walk y a := Walk.cons hby.symm (Walk.cons hbx (Walk.cons hcx.symm (Walk.cons hac.symm Walk.nil)))
  have hT1_p : T1.IsPath := Walk.IsPath.mk' (by
    simp [T1, hxy_ne, hcx_ne.symm, hbx_ne.symm, hax_ne.symm, hcy_ne.symm, hby_ne.symm, hay_ne.symm, hbc_ne.symm, hac_ne.symm, hab_ne.symm])
  have hT2_p : T2.IsPath := Walk.IsPath.mk' (by
    simp [T2, hby_ne.symm, hxy_ne.symm, hcy_ne.symm, hay_ne.symm, hbx_ne, hbc_ne, hab_ne.symm, hcx_ne.symm, hax_ne.symm, hac_ne.symm])
  have hT1_e : T1.toSubgraph.edgeSet = {s(x, y), s(y, c), s(c, b), s(b, a)} := by
    ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT2_e : T2.toSubgraph.edgeSet = {s(y, b), s(b, x), s(x, c), s(c, a)} := by
    ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
    rw [hT1_e, hT2_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
  have hE8_disj : Disjoint (T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet)
      {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ z ∈ e, p z) ∧ e ≠ s(x, y)} := by
    rw [hT1_e, hT2_e, Set.disjoint_left]
    rintro e ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) ⟨_, hp, hne⟩
    · exact hne rfl
    · exact (hp c (by simp)).2.2 rfl
    · exact (hp c (by simp)).2.2 rfl
    · exact (hp a (by simp)).1 rfl
    · exact (hp b (by simp)).2.1 rfl
    · exact (hp b (by simp)).2.1 rfl
    · exact (hp c (by simp)).2.2 rfl
    · exact (hp a (by simp)).1 rfl
  have hcover : edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet ∪
      T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet = G.edgeSet := by
    rw [hU_old, hT1_e, hT2_e]
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((⟨h, _⟩ | h1 | h2 | h3 | h4) | h5 | h6 | h7 | h8))
      · exact h
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcy.symm; exact hcy
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbc.symm; exact hbc
      · rcases Sym2.eq_iff.mp h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab.symm; exact hab
      · rcases Sym2.eq_iff.mp h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby.symm; exact hby
      · rcases Sym2.eq_iff.mp h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbx; exact hbx.symm
      · rcases Sym2.eq_iff.mp h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcx.symm; exact hcx
      · rcases Sym2.eq_iff.mp h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hac.symm; exact hac
    · intro huv
      by_cases hpu : p u
      · by_cases hpv : p v
        · by_cases hxye : s(u, v) = s(x, y)
          · exact Or.inl (Or.inr (Or.inl hxye))
          · exact Or.inl (Or.inl ⟨huv, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact hpu; exact hpv, hxye⟩)
        · have hv : v = a ∨ v = b ∨ v = c := by
            by_contra h; exact hpv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
          rcases hv with hv1 | hv2 | hv3
          · rw [hv1] at huv ⊢; have hm := hNa ▸ (mem_neighborFinset G a u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact absurd h1 hpu.2.1; exact absurd h2 hpu.2.2
          · rw [hv2] at huv ⊢; have hm := hNb ▸ (mem_neighborFinset G b u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact absurd h1 hpu.1
            · exact absurd h2 hpu.2.2
            · rw [h3]; simp [Sym2.eq_swap]
            · rw [h4]; simp
          · rw [hv3] at huv ⊢; have hm := hNc ▸ (mem_neighborFinset G c u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact absurd h1 hpu.1
            · exact absurd h2 hpu.2.1
            · rw [h3]; simp
            · rw [h4]; simp
      · have hu : u = a ∨ u = b ∨ u = c := by
          by_contra h; exact hpu ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
        rcases hu with hu1 | hu2 | hu3
        · rw [hu1] at huv ⊢; have hm := hNa ▸ (mem_neighborFinset G a v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 <;> [rw [h1]; rw [h2]] <;> simp [Sym2.eq_swap]
        · rw [hu2] at huv ⊢; have hm := hNb ▸ (mem_neighborFinset G b v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> simp [Sym2.eq_swap]
        · rw [hu3] at huv ⊢; have hm := hNc ▸ (mem_neighborFinset G c v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> simp [Sym2.eq_swap]
  obtain ⟨L, hL, hec_L⟩ := two_tail_surgery hpdR hwA_p hwB_p hdisj_AB_e hdisj_RA hdisj_RB
    hT1_p hax_ne.symm hT2_p hay_ne.symm
    (fun z hzA hzT => by
      simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
      rcases hzT with h | h | h | h | h
      · exact h
      · exact absurd (Walk.start_mem_support wB) (hdisj_AB_v y (h ▸ hzA))
      · exact absurd (hwA_sub c (h ▸ hzA)).2.2 (by simp)
      · exact absurd (hwA_sub b (h ▸ hzA)).2.1 (by simp)
      · exact absurd (hwA_sub a (h ▸ hzA)).1 (by simp))
    (fun z hzB hzT => by
      simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
      rcases hzT with h | h | h | h | h
      · exact h
      · exact absurd (hwB_sub b (h ▸ hzB)).2.1 (by simp)
      · exact absurd (h ▸ hzB) (hdisj_AB_v x (Walk.end_mem_support wA))
      · exact absurd (hwB_sub c (h ▸ hzB)).2.2 (by simp)
      · exact absurd (hwB_sub a (h ▸ hzB)).1 (by simp))
    hT12_d
    (by rw [hU_old]; exact hE8_disj.mono Set.subset_union_left Set.Subset.rfl)
    (by rw [hU_old]; exact hE8_disj.mono Set.subset_union_right Set.Subset.rfl)
    hcover (hwA_sub pA (Walk.start_mem_support wA)).1 (hwB_sub pB (Walk.end_mem_support wB)).1
  refine halfCleanAt_of_deg2_3del_lift hab_ne hac_ne hbc_ne hda hdb hdc hbB hcB (fun _ => Iff.rfl) hpar hcl' hbd' hL fun z => ?_
  rw [hec_L z, hecR z]
  have hpAB_ne : pA ≠ pB := by
    rcases hpAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact PeG.ne_ends; exact PeG.ne_ends.symm
  by_cases hpz : p z
  · rw [dif_pos hpz, dif_pos hpz, endCount_of_perm hperm, endCount_cons_eq]
    have hiff : (⟨z, hpz⟩ = Pe.fst ∨ ⟨z, hpz⟩ = Pe.snd) ↔ (z = pA ∨ z = pB) := by
      rcases hpAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hPef, hPes]
        exact ⟨fun h => h.elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e)),
               fun h => h.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e))⟩
      · rw [h1, h2, hPef, hPes]
        exact ⟨fun h => h.elim (fun e => Or.inr (congrArg Subtype.val e)) (fun e => Or.inl (congrArg Subtype.val e)),
               fun h => h.elim (fun e => Or.inr (Subtype.ext e)) (fun e => Or.inl (Subtype.ext e))⟩
    rw [if_congr hiff rfl rfl]
    by_cases h1 : z = pA
    · subst h1; simp [hpAB_ne]
    · by_cases h2 : z = pB <;> simp [h1, h2, hpAB_ne.symm]
  · rw [dif_neg hpz, dif_neg hpz]
    have h1 : z ≠ pA := fun h => hpz (h ▸ hwA_sub pA (Walk.start_mem_support wA))
    have h2 : z ≠ pB := fun h => hpz (h ▸ hwB_sub pB (Walk.end_mem_support wB))
    simp [h1, h2]

-- Subcase `5B.2` (`sh1_add`): `b_ext = {x, b₂}`, `c_ext = {x, c₂}`, `G.Adj x b₂`, `G.Adj x c₂`, `¬G.Adj b₂ c₂`

theorem halfClean_C5_deg2_sh1_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    {a b c x b₂ c₂ : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hxb2 : G.Adj x b₂) (hxc2 : G.Adj x c₂) (hnb2c2 : ¬G.Adj b₂ c₂) (hb2c2_ne : b₂ ≠ c₂)
    (hda : G.degree a = 2) (hdb : G.degree b = 4) (hdc : G.degree c = 4)
    (hNb : G.neighborFinset b = {a, c, x, b₂}) (hNc : G.neighborFinset c = {a, b, x, c₂})
    (hbB : b ∈ B₀) (hcB : c ∈ B₀)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have hab_ne : a ≠ b := hab.ne; have hac_ne : a ≠ c := hac.ne; have hbc_ne : b ≠ c := hbc.ne
  have hxb2_ne : x ≠ b₂ := hxb2.ne; have hxc2_ne : x ≠ c₂ := hxc2.ne
  have hbx : G.Adj b x := (mem_neighborFinset G b x).mp (hNb ▸ by simp)
  have hbb2 : G.Adj b b₂ := (mem_neighborFinset G b b₂).mp (hNb ▸ by simp)
  have hcx : G.Adj c x := (mem_neighborFinset G c x).mp (hNc ▸ by simp)
  have hcc2 : G.Adj c c₂ := (mem_neighborFinset G c c₂).mp (hNc ▸ by simp)
  have hbx_ne : b ≠ x := hbx.ne; have hbb2_ne : b ≠ b₂ := hbb2.ne
  have hcx_ne : c ≠ x := hcx.ne; have hcc2_ne : c ≠ c₂ := hcc2.ne
  have hNa : G.neighborFinset a = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2; · rw [h1]; exact (mem_neighborFinset G a b).mpr hab
      · rw [h2]; exact (mem_neighborFinset G a c).mpr hac
    · rw [G.card_neighborFinset_eq_degree, hda, Finset.card_pair hbc_ne]
  have hcard4_ne : ∀ (u1 u2 u3 u4 : V), ({u1, u2, u3, u4} : Finset V).card = 4 →
      u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 ∧ u3 ≠ u4 := by
    intro u1 u2 u3 u4 hc4
    have hle3 : ∀ (s1 s2 s3 : V), ({s1, s2, s3} : Finset V).card ≤ 3 := fun s1 s2 s3 =>
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le s2 ({s3} : Finset V); simp at this; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h)
    · have : ({u1, u1, u3, u4} : Finset V) = {u1, u3, u4} := by ext z; simp
      rw [this] at hc4; have := hle3 u1 u3 u4; omega
    · have : ({u1, u2, u1, u4} : Finset V) = {u1, u2, u4} := by ext z; simp [or_comm, or_left_comm]
      rw [this] at hc4; have := hle3 u1 u2 u4; omega
    · have : ({u1, u2, u3, u1} : Finset V) = {u1, u2, u3} := by ext z; simp [or_comm, or_left_comm]
      rw [this] at hc4; have := hle3 u1 u2 u3; omega
    · have : ({u1, u2, u2, u4} : Finset V) = {u1, u2, u4} := by ext z; simp
      rw [this] at hc4; have := hle3 u1 u2 u4; omega
    · have : ({u1, u2, u3, u2} : Finset V) = {u1, u2, u3} := by ext z; simp [or_comm]
      rw [this] at hc4; have := hle3 u1 u2 u3; omega
    · have : ({u1, u2, u3, u3} : Finset V) = {u1, u2, u3} := by ext z; simp
      rw [this] at hc4; have := hle3 u1 u2 u3; omega
  have hNb4 := hcard4_ne a c x b₂ (by rw [← hNb, G.card_neighborFinset_eq_degree, hdb])
  have hNc4 := hcard4_ne a b x c₂ (by rw [← hNc, G.card_neighborFinset_eq_degree, hdc])
  have hax_ne : a ≠ x := hNb4.2.1; have hab2_ne : a ≠ b₂ := hNb4.2.2.1
  have hcb2_ne : c ≠ b₂ := hNb4.2.2.2.2.1; have hac2_ne : a ≠ c₂ := hNc4.2.2.1
  have hbc2_ne : b ≠ c₂ := hNc4.2.2.2.2.1
  have hnb_c2 : ¬G.Adj b c₂ := fun h => by
    have hm := hNb ▸ (mem_neighborFinset G b c₂).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact hac2_ne h1.symm
    · exact hcc2_ne h2.symm
    · exact hxc2_ne h3.symm
    · exact hb2c2_ne h4.symm
  have hnc_b2 : ¬G.Adj c b₂ := fun h => by
    have hm := hNc ▸ (mem_neighborFinset G c b₂).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact hab2_ne h1.symm
    · exact hbb2_ne h2.symm
    · exact hxb2_ne h3.symm
    · exact hb2c2_ne h4
  let p : V → Prop := fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c
  let x' : {z : V // p z} := ⟨x, hax_ne.symm, hbx_ne.symm, hcx_ne.symm⟩
  let b2' : {z : V // p z} := ⟨b₂, hab2_ne.symm, hbb2_ne.symm, hcb2_ne.symm⟩
  let c2' : {z : V // p z} := ⟨c₂, hac2_ne.symm, hbc2_ne.symm, hcc2_ne.symm⟩
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun u v => G.Adj u.1 v.1 ∨ s(u, v) = s(b2', c2')
      symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (Sym2.eq_swap.trans h2))⟩
      loopless := ⟨fun u h => h.elim (fun h1 => G.ne_of_adj h1 rfl) (fun h2 => by
        rcases Sym2.eq_iff.mp h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hb2c2_ne (congrArg Subtype.val (h1.symm.trans h2))
        · exact hb2c2_ne (congrArg Subtype.val (h2.symm.trans h1)))⟩ }
  let : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1 ∨ s(u, v) = s(b2', c2')))
  have hdeg' : ∀ w : {z : V // p z}, G'.degree w = if w.1 = x then G.degree x - 2 else G.degree w.1 := by
    intro w
    have hna : ¬G.Adj w.1 a := fun h => by
      have hm := hNa ▸ (mem_neighborFinset G a w.1).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2; exact w.2.2.1 h1; exact w.2.2.2 h2
    by_cases hwx : w.1 = x
    · rw [if_pos hwx]
      have hdisj : Disjoint ((G'.neighborFinset w).image Subtype.val) ({b, c} : Finset V) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with h1 | h2; exact u.2.2.1 h1; exact u.2.2.2 h2
      have hun : (G'.neighborFinset w).image Subtype.val ∪ {b, c} = G.neighborFinset x := by
        ext z; simp only [Finset.mem_union, Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨u, hu, rfl⟩ | h1 | h2)
          · rcases hu with hG | hsy
            · exact hwx ▸ hG
            · rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd (hwx.symm.trans (congrArg Subtype.val h1)) hxb2_ne
              · exact absurd (hwx.symm.trans (congrArg Subtype.val h1)) hxc2_ne
          · rw [h1]; exact hbx.symm
          · rw [h2]; exact hcx.symm
        · intro hxz
          have hza : z ≠ a := fun h => hna (hwx.symm ▸ h ▸ hxz)
          by_cases hzb : z = b; exact Or.inr (Or.inl hzb)
          by_cases hzc : z = c; exact Or.inr (Or.inr hzc)
          exact Or.inl ⟨⟨z, hza, hzb, hzc⟩, Or.inl (hwx.symm ▸ hxz), rfl⟩
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_pair hbc_ne, G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
      omega
    · rw [if_neg hwx]
      by_cases hwb2 : w.1 = b₂
      · -- `w = b2'`: loses `b`, gains `c2'`!
        have hbij : ((G'.neighborFinset w).image Subtype.val).erase c₂ = (G.neighborFinset w.1).erase b := by
          ext z; simp only [Finset.mem_erase, Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨hzc2, ⟨u, hu, rfl⟩⟩
            refine ⟨u.2.2.1, ?_⟩
            rcases hu with hG | hsy
            · exact hG
            · rcases Sym2.eq_iff.mp hsy with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact absurd (congrArg Subtype.val h2) hzc2
              · exact absurd (hwb2.symm.trans (congrArg Subtype.val h1)) hb2c2_ne
          · rintro ⟨hzb, hwz⟩
            have hza : z ≠ a := fun h => hna (h ▸ hwz)
            have hzc : z ≠ c := fun h => hnc_b2 (hwb2 ▸ h ▸ hwz.symm)
            have hzc2 : z ≠ c₂ := fun h => hnb2c2 (hwb2 ▸ h ▸ hwz)
            exact ⟨hzc2, ⟨⟨z, hza, hzb, hzc⟩, Or.inl hwz, rfl⟩⟩
        have hc2_in : c₂ ∈ (G'.neighborFinset w).image Subtype.val :=
          Finset.mem_image.mpr ⟨c2', (mem_neighborFinset G' w c2').mpr (Or.inr (by rw [show w = b2' from Subtype.ext hwb2])), rfl⟩
        have hb_in : b ∈ G.neighborFinset w.1 := (mem_neighborFinset G w.1 b).mpr (hwb2 ▸ hbb2.symm)
        have hc := congrArg Finset.card hbij
        rw [Finset.card_erase_of_mem hc2_in, Finset.card_erase_of_mem hb_in,
          Finset.card_image_of_injective _ Subtype.val_injective,
          G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
        have hpos1 : 0 < G'.degree w := by
          rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨c2', (mem_neighborFinset G' w c2').mpr (Or.inr (by rw [show w = b2' from Subtype.ext hwb2]))⟩
        have hpos2 : 0 < G.degree w.1 := by
          rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, hb_in⟩
        omega
      · by_cases hwc2 : w.1 = c₂
        · -- `w = c2'`: loses `c`, gains `b2'`!
          have hbij : ((G'.neighborFinset w).image Subtype.val).erase b₂ = (G.neighborFinset w.1).erase c := by
            ext z; simp only [Finset.mem_erase, Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨hzb2, ⟨u, hu, rfl⟩⟩
              refine ⟨u.2.2.2, ?_⟩
              rcases hu with hG | hsy
              · exact hG
              · rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact absurd (hwc2.symm.trans (congrArg Subtype.val h1)) hb2c2_ne.symm
                · exact absurd (congrArg Subtype.val h2) hzb2
            · rintro ⟨hzc, hwz⟩
              have hza : z ≠ a := fun h => hna (h ▸ hwz)
              have hzb : z ≠ b := fun h => hnb_c2 (hwc2 ▸ h ▸ hwz.symm)
              have hzb2 : z ≠ b₂ := fun h => hnb2c2 (hwc2 ▸ h ▸ hwz.symm)
              exact ⟨hzb2, ⟨⟨z, hza, hzb, hzc⟩, Or.inl hwz, rfl⟩⟩
          have hb2_in : b₂ ∈ (G'.neighborFinset w).image Subtype.val :=
            Finset.mem_image.mpr ⟨b2', (mem_neighborFinset G' w b2').mpr (Or.inr (by rw [show w = c2' from Subtype.ext hwc2, Sym2.eq_swap])), rfl⟩
          have hc_in : c ∈ G.neighborFinset w.1 := (mem_neighborFinset G w.1 c).mpr (hwc2 ▸ hcc2.symm)
          have hc := congrArg Finset.card hbij
          rw [Finset.card_erase_of_mem hb2_in, Finset.card_erase_of_mem hc_in,
            Finset.card_image_of_injective _ Subtype.val_injective,
            G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
          have hpos1 : 0 < G'.degree w := by
            rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b2', (mem_neighborFinset G' w b2').mpr (Or.inr (by rw [show w = c2' from Subtype.ext hwc2, Sym2.eq_swap]))⟩
          have hpos2 : 0 < G.degree w.1 := by
            rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨c, hc_in⟩
          omega
        · have hnb : ¬G.Adj w.1 b := fun h => by
            have hm := hNb ▸ (mem_neighborFinset G b w.1).mpr h.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact w.2.1 h1
            · exact w.2.2.2 h2
            · exact hwx h3
            · exact hwb2 h4
          have hnc : ¬G.Adj w.1 c := fun h => by
            have hm := hNc ▸ (mem_neighborFinset G c w.1).mpr h.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact w.2.1 h1
            · exact w.2.2.1 h2
            · exact hwx h3
            · exact hwc2 h4
          have hbij : (G'.neighborFinset w).image Subtype.val = G.neighborFinset w.1 := by
            ext z; simp only [Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨u, hu, rfl⟩
              rcases hu with hG | hsy
              · exact hG
              · rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd (congrArg Subtype.val h1) hwb2
                · exact absurd (congrArg Subtype.val h1) hwc2
            · intro hwz
              exact ⟨⟨z, fun h => hna (h ▸ hwz), fun h => hnb (h ▸ hwz), fun h => hnc (h ▸ hwz)⟩, Or.inl hwz, rfl⟩
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hbij,
            Finset.card_image_of_injective _ Subtype.val_injective]
  have hge2_x : 2 ≤ G.degree x := by
    have hsub2 : ({b, c} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
      rcases hz with rfl | rfl; exact hbx.symm; exact hcx.symm
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hbc_ne, G.card_neighborFinset_eq_degree] at hc; exact hc
  have hpar : ∀ w : {z : V // p z}, Even (G'.degree w) ↔ Even (G.degree w.1) := fun w => by
    rw [hdeg' w]; by_cases h : w.1 = x
    · rw [if_pos h, h, Nat.even_iff, Nat.even_iff]; omega
    · rw [if_neg h]
  have hΔ' : ∀ w, G'.degree w ≤ 5 := fun w => by
    rw [hdeg' w]; by_cases h : w.1 = x
    · rw [if_pos h]; have := hΔ x; omega
    · rw [if_neg h]; exact hΔ w.1
  have hconn' : G'.Connected :=
    connected_of_connected_portal hconn x' (fun _ _ h => Adj.reachable (Or.inl h))
      (fun u v hnv huv => by
        have hv : v = a ∨ v = b ∨ v = c := by
          by_contra h; exact hnv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
        rcases hv with hv1 | hv2 | hv3
        · rw [hv1] at huv; have hm := hNa ▸ (mem_neighborFinset G a u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2; exact absurd h1 u.2.2.1; exact absurd h2 u.2.2.2
        · rw [hv2] at huv; have hm := hNb ▸ (mem_neighborFinset G b u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact absurd h1 u.2.1
          · exact absurd h2 u.2.2.2
          · rw [show u = x' from Subtype.ext h3]
          · rw [show u = b2' from Subtype.ext h4]; exact Adj.reachable (Or.inl hxb2.symm)
        · rw [hv3] at huv; have hm := hNc ▸ (mem_neighborFinset G c u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact absurd h1 u.2.1
          · exact absurd h2 u.2.2.1
          · rw [show u = x' from Subtype.ext h3]
          · rw [show u = c2' from Subtype.ext h4]; exact Adj.reachable (Or.inl hxc2.symm))
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨a, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => (hpar z).mpr (hB₀ z.1 (Finset.mem_filter.mp hz).2)
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).2
  obtain ⟨LR, pA, pB, wA, wB, hpdR, hwA_p, hwB_p, hwA_sub, hwB_sub, hdisj_AB_v, hdisj_AB_e,
    hdisj_RA, hdisj_RB, hU_old, hec_old⟩ := lift_sub_plus_edge hnb2c2 (fun _ _ => Iff.rfl) hcl'.1
  have hpA_a : pA ≠ a := (hwA_sub pA (Walk.start_mem_support wA)).1
  have hpB_a : pB ≠ a := (hwB_sub pB (Walk.end_mem_support wB)).1
  -- All 7 edges touching `{a, b, c}`: `{s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)}`!
  have hE7_cover : {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ z ∈ e, p z} ∪
      {s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)} = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, _⟩ | h1 | h2 | h3 | h4 | h5 | h6 | h7)
      · exact h
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbb2.symm; exact hbb2
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcc2.symm; exact hcc2
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbx.symm; exact hbx
      · rcases Sym2.eq_iff.mp h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcx.symm; exact hcx
      · rcases Sym2.eq_iff.mp h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbc; exact hbc.symm
      · rcases Sym2.eq_iff.mp h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab.symm; exact hab
      · rcases Sym2.eq_iff.mp h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hac.symm; exact hac
    · intro huv
      by_cases hpu : p u
      · by_cases hpv : p v
        · exact Or.inl ⟨huv, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact hpu; exact hpv⟩
        · have hv : v = a ∨ v = b ∨ v = c := by
            by_contra h; exact hpv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
          rcases hv with hv1 | hv2 | hv3
          · rw [hv1] at huv ⊢; have hm := hNa ▸ (mem_neighborFinset G a u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact absurd h1 hpu.2.1; exact absurd h2 hpu.2.2
          · rw [hv2] at huv ⊢; have hm := hNb ▸ (mem_neighborFinset G b u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact absurd h1 hpu.1
            · exact absurd h2 hpu.2.2
            · rw [h3]; simp
            · rw [h4]; simp
          · rw [hv3] at huv ⊢; have hm := hNc ▸ (mem_neighborFinset G c u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact absurd h1 hpu.1
            · exact absurd h2 hpu.2.1
            · rw [h3]; simp
            · rw [h4]; simp
      · have hu : u = a ∨ u = b ∨ u = c := by
          by_contra h; exact hpu ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
        rcases hu with hu1 | hu2 | hu3
        · rw [hu1] at huv ⊢; have hm := hNa ▸ (mem_neighborFinset G a v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 <;> [rw [h1]; rw [h2]] <;> simp [Sym2.eq_swap]
        · rw [hu2] at huv ⊢; have hm := hNb ▸ (mem_neighborFinset G b v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> simp [Sym2.eq_swap]
        · rw [hu3] at huv ⊢; have hm := hNc ▸ (mem_neighborFinset G c v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> simp [Sym2.eq_swap]
  have hE7_disj : Disjoint ({s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)} : Set (Sym2 V))
      {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ z ∈ e, p z} := by
    rw [Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl) ⟨_, hp⟩
    · exact (hp b (by simp)).2.1 rfl
    · exact (hp c (by simp)).2.2 rfl
    · exact (hp b (by simp)).2.1 rfl
    · exact (hp c (by simp)).2.2 rfl
    · exact (hp b (by simp)).2.1 rfl
    · exact (hp a (by simp)).1 rfl
    · exact (hp a (by simp)).1 rfl
  have hex_L : ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      ∀ z : V, endCount L z = (if hz : p z then endCount L' ⟨z, hz⟩ else 0) + (if z = a then 2 else 0) := by
    by_cases hxB : x ∉ wB.support
    · let T1 : G.Walk b₂ a := Walk.cons hbb2.symm (Walk.cons hbc (Walk.cons hac.symm Walk.nil))
      let T2 : G.Walk c₂ a := Walk.cons hcc2.symm (Walk.cons hcx (Walk.cons hbx.symm (Walk.cons hab.symm Walk.nil)))
      have hT1_p : T1.IsPath := Walk.IsPath.mk' (by simp [T1, hbb2_ne.symm, hcb2_ne.symm, hab2_ne.symm, hbc_ne, hab_ne.symm, hac_ne.symm])
      have hT2_p : T2.IsPath := Walk.IsPath.mk' (by
        simp [T2, hcc2_ne.symm, hxc2_ne.symm, hbc2_ne.symm, hac2_ne.symm, hcx_ne, hbc_ne.symm, hac_ne.symm, hbx_ne.symm, hax_ne.symm, hab_ne.symm])
      have hT1_e : T1.toSubgraph.edgeSet = {s(b₂, b), s(b, c), s(c, a)} := by
        ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2_e : T2.toSubgraph.edgeSet = {s(c₂, c), s(c, x), s(x, b), s(b, a)} := by
        ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
        rw [hT1_e, hT2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl) (h | h | h | h) <;>
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hT12_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet =
          {s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)} := by
        rw [hT1_e, hT2_e]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;> simp [Sym2.eq_swap]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
      obtain ⟨L, hL, hec⟩ := two_tail_surgery hpdR hwA_p hwB_p hdisj_AB_e hdisj_RA hdisj_RB
        hT1_p hab2_ne.symm hT2_p hac2_ne.symm
        (fun z hzA hzT => by
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h
          · exact h
          · exact absurd (hwA_sub b (h ▸ hzA)).2.1 (by simp)
          · exact absurd (hwA_sub c (h ▸ hzA)).2.2 (by simp)
          · exact absurd (hwA_sub a (h ▸ hzA)).1 (by simp))
        (fun z hzB hzT => by
          simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h | h
          · exact h
          · exact absurd (hwB_sub c (h ▸ hzB)).2.2 (by simp)
          · exact absurd (h ▸ hzB) hxB
          · exact absurd (hwB_sub b (h ▸ hzB)).2.1 (by simp)
          · exact absurd (hwB_sub a (h ▸ hzB)).1 (by simp))
        hT12_d
        (by rw [hU_old]; exact hE7_disj.mono (by rw [← hT12_u]; exact Set.subset_union_left) Set.Subset.rfl)
        (by rw [hU_old]; exact hE7_disj.mono (by rw [← hT12_u]; exact Set.subset_union_right) Set.Subset.rfl)
        (by rw [hU_old, Set.union_assoc _ T1.toSubgraph.edgeSet, hT12_u, hE7_cover])
        hpA_a hpB_a
      exact ⟨L, hL, fun z => by rw [hec z, hec_old z]⟩
    · have hxA : x ∉ wA.support := fun h => hdisj_AB_v x h (not_not.mp hxB)
      let T1 : G.Walk b₂ a := Walk.cons hbb2.symm (Walk.cons hbx (Walk.cons hcx.symm (Walk.cons hac.symm Walk.nil)))
      let T2 : G.Walk c₂ a := Walk.cons hcc2.symm (Walk.cons hbc.symm (Walk.cons hab.symm Walk.nil))
      have hT1_p : T1.IsPath := Walk.IsPath.mk' (by
        simp [T1, hbb2_ne.symm, hxb2_ne.symm, hcb2_ne.symm, hab2_ne.symm, hbx_ne, hbc_ne, hab_ne.symm, hcx_ne.symm, hax_ne.symm, hac_ne.symm])
      have hT2_p : T2.IsPath := Walk.IsPath.mk' (by simp [T2, hcc2_ne.symm, hbc2_ne.symm, hac2_ne.symm, hbc_ne.symm, hac_ne.symm, hab_ne.symm])
      have hT1_e : T1.toSubgraph.edgeSet = {s(b₂, b), s(b, x), s(x, c), s(c, a)} := by
        ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2_e : T2.toSubgraph.edgeSet = {s(c₂, c), s(c, b), s(b, a)} := by
        ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
        rw [hT1_e, hT2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h | h) <;>
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hT12_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet =
          {s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)} := by
        rw [hT1_e, hT2_e]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp [Sym2.eq_swap]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
      obtain ⟨L, hL, hec⟩ := two_tail_surgery hpdR hwA_p hwB_p hdisj_AB_e hdisj_RA hdisj_RB
        hT1_p hab2_ne.symm hT2_p hac2_ne.symm
        (fun z hzA hzT => by
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h | h
          · exact h
          · exact absurd (hwA_sub b (h ▸ hzA)).2.1 (by simp)
          · exact absurd (h ▸ hzA) hxA
          · exact absurd (hwA_sub c (h ▸ hzA)).2.2 (by simp)
          · exact absurd (hwA_sub a (h ▸ hzA)).1 (by simp))
        (fun z hzB hzT => by
          simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h
          · exact h
          · exact absurd (hwB_sub c (h ▸ hzB)).2.2 (by simp)
          · exact absurd (hwB_sub b (h ▸ hzB)).2.1 (by simp)
          · exact absurd (hwB_sub a (h ▸ hzB)).1 (by simp))
        hT12_d
        (by rw [hU_old]; exact hE7_disj.mono (by rw [← hT12_u]; exact Set.subset_union_left) Set.Subset.rfl)
        (by rw [hU_old]; exact hE7_disj.mono (by rw [← hT12_u]; exact Set.subset_union_right) Set.Subset.rfl)
        (by rw [hU_old, Set.union_assoc _ T1.toSubgraph.edgeSet, hT12_u, hE7_cover])
        hpA_a hpB_a
      exact ⟨L, hL, fun z => by rw [hec z, hec_old z]⟩
  obtain ⟨L, hL, hec⟩ := hex_L
  exact halfCleanAt_of_deg2_3del_lift hab_ne hac_ne hbc_ne hda hdb hdc hbB hcB (fun _ => Iff.rfl) hpar hcl' hbd' hL hec

-- Subcase `5B.2` (`sh1_del`): `b_ext = {x, b₂}`, `c_ext = {x, c₂}`, `G.Adj x b₂`, `G.Adj x c₂`, `G.Adj b₂ c₂`

theorem halfClean_C5_deg2_sh1_del {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    {a b c x b₂ c₂ : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hxb2 : G.Adj x b₂) (hxc2 : G.Adj x c₂) (hb2c2 : G.Adj b₂ c₂)
    (hda : G.degree a = 2) (hdb : G.degree b = 4) (hdc : G.degree c = 4)
    (hNb : G.neighborFinset b = {a, c, x, b₂}) (hNc : G.neighborFinset c = {a, b, x, c₂})
    (hbB : b ∈ B₀) (hcB : c ∈ B₀)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have hab_ne : a ≠ b := hab.ne; have hac_ne : a ≠ c := hac.ne; have hbc_ne : b ≠ c := hbc.ne
  have hxb2_ne : x ≠ b₂ := hxb2.ne; have hxc2_ne : x ≠ c₂ := hxc2.ne; have hb2c2_ne : b₂ ≠ c₂ := hb2c2.ne
  have hbx : G.Adj b x := (mem_neighborFinset G b x).mp (hNb ▸ by simp)
  have hbb2 : G.Adj b b₂ := (mem_neighborFinset G b b₂).mp (hNb ▸ by simp)
  have hcx : G.Adj c x := (mem_neighborFinset G c x).mp (hNc ▸ by simp)
  have hcc2 : G.Adj c c₂ := (mem_neighborFinset G c c₂).mp (hNc ▸ by simp)
  have hbx_ne : b ≠ x := hbx.ne; have hbb2_ne : b ≠ b₂ := hbb2.ne
  have hcx_ne : c ≠ x := hcx.ne; have hcc2_ne : c ≠ c₂ := hcc2.ne
  have hNa : G.neighborFinset a = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2; · rw [h1]; exact (mem_neighborFinset G a b).mpr hab
      · rw [h2]; exact (mem_neighborFinset G a c).mpr hac
    · rw [G.card_neighborFinset_eq_degree, hda, Finset.card_pair hbc_ne]
  have hcard4_ne : ∀ (u1 u2 u3 u4 : V), ({u1, u2, u3, u4} : Finset V).card = 4 →
      u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 ∧ u3 ≠ u4 := by
    intro u1 u2 u3 u4 hc4
    have hle3 : ∀ (s1 s2 s3 : V), ({s1, s2, s3} : Finset V).card ≤ 3 := fun s1 s2 s3 =>
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le s2 ({s3} : Finset V); simp at this; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h)
    · have : ({u1, u1, u3, u4} : Finset V) = {u1, u3, u4} := by ext z; simp
      rw [this] at hc4; have := hle3 u1 u3 u4; omega
    · have : ({u1, u2, u1, u4} : Finset V) = {u1, u2, u4} := by ext z; simp [or_comm, or_left_comm]
      rw [this] at hc4; have := hle3 u1 u2 u4; omega
    · have : ({u1, u2, u3, u1} : Finset V) = {u1, u2, u3} := by ext z; simp [or_comm, or_left_comm]
      rw [this] at hc4; have := hle3 u1 u2 u3; omega
    · have : ({u1, u2, u2, u4} : Finset V) = {u1, u2, u4} := by ext z; simp
      rw [this] at hc4; have := hle3 u1 u2 u4; omega
    · have : ({u1, u2, u3, u2} : Finset V) = {u1, u2, u3} := by ext z; simp [or_comm]
      rw [this] at hc4; have := hle3 u1 u2 u3; omega
    · have : ({u1, u2, u3, u3} : Finset V) = {u1, u2, u3} := by ext z; simp
      rw [this] at hc4; have := hle3 u1 u2 u3; omega
  have hNb4 := hcard4_ne a c x b₂ (by rw [← hNb, G.card_neighborFinset_eq_degree, hdb])
  have hNc4 := hcard4_ne a b x c₂ (by rw [← hNc, G.card_neighborFinset_eq_degree, hdc])
  have hax_ne : a ≠ x := hNb4.2.1; have hab2_ne : a ≠ b₂ := hNb4.2.2.1
  have hcb2_ne : c ≠ b₂ := hNb4.2.2.2.2.1; have hac2_ne : a ≠ c₂ := hNc4.2.2.1
  have hbc2_ne : b ≠ c₂ := hNc4.2.2.2.2.1
  have hnb_c2 : ¬G.Adj b c₂ := fun h => by
    have hm := hNb ▸ (mem_neighborFinset G b c₂).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact hac2_ne h1.symm
    · exact hcc2_ne h2.symm
    · exact hxc2_ne h3.symm
    · exact hb2c2_ne h4.symm
  have hnc_b2 : ¬G.Adj c b₂ := fun h => by
    have hm := hNc ▸ (mem_neighborFinset G c b₂).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact hab2_ne h1.symm
    · exact hbb2_ne h2.symm
    · exact hxb2_ne h3.symm
    · exact hb2c2_ne h4
  let p : V → Prop := fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c
  let x' : {z : V // p z} := ⟨x, hax_ne.symm, hbx_ne.symm, hcx_ne.symm⟩
  let b2' : {z : V // p z} := ⟨b₂, hab2_ne.symm, hbb2_ne.symm, hcb2_ne.symm⟩
  let c2' : {z : V // p z} := ⟨c₂, hac2_ne.symm, hbc2_ne.symm, hcc2_ne.symm⟩
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun u v => G.Adj u.1 v.1 ∧ s(u, v) ≠ s(b2', c2')
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun heq => h.2 (Sym2.eq_swap.trans heq)⟩⟩
      loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩ }
  let : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1 ∧ s(u, v) ≠ s(b2', c2')))
  have hdeg' : ∀ w : {z : V // p z}, G'.degree w =
      if w.1 = x ∨ w.1 = b₂ ∨ w.1 = c₂ then G.degree w.1 - 2 else G.degree w.1 := by
    intro w
    have hna : ¬G.Adj w.1 a := fun h => by
      have hm := hNa ▸ (mem_neighborFinset G a w.1).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2; exact w.2.2.1 h1; exact w.2.2.2 h2
    by_cases hwx : w.1 = x
    · rw [if_pos (Or.inl hwx)]
      have hdisj : Disjoint ((G'.neighborFinset w).image Subtype.val) ({b, c} : Finset V) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with h1 | h2; exact u.2.2.1 h1; exact u.2.2.2 h2
      have hun : (G'.neighborFinset w).image Subtype.val ∪ {b, c} = G.neighborFinset w.1 := by
        ext z; simp only [Finset.mem_union, Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨u, hu, rfl⟩ | h1 | h2)
          · exact hu.1
          · rw [h1, hwx]; exact hbx.symm
          · rw [h2, hwx]; exact hcx.symm
        · intro hwz
          have hza : z ≠ a := fun h => hna (h ▸ hwz)
          by_cases hzb : z = b; exact Or.inr (Or.inl hzb)
          by_cases hzc : z = c; exact Or.inr (Or.inr hzc)
          refine Or.inl ⟨⟨z, hza, hzb, hzc⟩, ⟨hwz, fun hsy => ?_⟩, rfl⟩
          rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxb2_ne (hwx.symm.trans (congrArg Subtype.val h1))
          · exact hxc2_ne (hwx.symm.trans (congrArg Subtype.val h1))
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_pair hbc_ne, G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
      omega
    · by_cases hwb2 : w.1 = b₂
      · rw [if_pos (Or.inr (Or.inl hwb2))]
        have hdisj : Disjoint ((G'.neighborFinset w).image Subtype.val) ({b, c₂} : Finset V) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz1
          rw [mem_neighborFinset] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with h1 | h2
          · exact u.2.2.1 h1
          · exact hu.2 (by rw [show w = b2' from Subtype.ext hwb2, show u = c2' from Subtype.ext h2])
        have hun : (G'.neighborFinset w).image Subtype.val ∪ {b, c₂} = G.neighborFinset w.1 := by
          ext z; simp only [Finset.mem_union, Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨u, hu, rfl⟩ | h1 | h2)
            · exact hu.1
            · rw [h1, hwb2]; exact hbb2.symm
            · rw [h2, hwb2]; exact hb2c2
          · intro hwz
            have hza : z ≠ a := fun h => hna (h ▸ hwz)
            have hzc : z ≠ c := fun h => hnc_b2 (hwb2 ▸ h ▸ hwz.symm)
            by_cases hzb : z = b; exact Or.inr (Or.inl hzb)
            by_cases hzc2 : z = c₂; exact Or.inr (Or.inr hzc2)
            refine Or.inl ⟨⟨z, hza, hzb, hzc⟩, ⟨hwz, fun hsy => ?_⟩, rfl⟩
            rcases Sym2.eq_iff.mp hsy with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hzc2 (congrArg Subtype.val h2)
            · exact hb2c2_ne (hwb2.symm.trans (congrArg Subtype.val h1))
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_pair hbc2_ne, G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
        omega
      · by_cases hwc2 : w.1 = c₂
        · rw [if_pos (Or.inr (Or.inr hwc2))]
          have hdisj : Disjoint ((G'.neighborFinset w).image Subtype.val) ({c, b₂} : Finset V) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz1
            rw [mem_neighborFinset] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with h1 | h2
            · exact u.2.2.2 h1
            · exact hu.2 (by rw [show w = c2' from Subtype.ext hwc2, show u = b2' from Subtype.ext h2, Sym2.eq_swap])
          have hun : (G'.neighborFinset w).image Subtype.val ∪ {c, b₂} = G.neighborFinset w.1 := by
            ext z; simp only [Finset.mem_union, Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (⟨u, hu, rfl⟩ | h1 | h2)
              · exact hu.1
              · rw [h1, hwc2]; exact hcc2.symm
              · rw [h2, hwc2]; exact hb2c2.symm
            · intro hwz
              have hza : z ≠ a := fun h => hna (h ▸ hwz)
              have hzb : z ≠ b := fun h => hnb_c2 (hwc2 ▸ h ▸ hwz.symm)
              by_cases hzc : z = c; exact Or.inr (Or.inl hzc)
              by_cases hzb2 : z = b₂; exact Or.inr (Or.inr hzb2)
              refine Or.inl ⟨⟨z, hza, hzb, hzc⟩, ⟨hwz, fun hsy => ?_⟩, rfl⟩
              rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hb2c2_ne.symm (hwc2.symm.trans (congrArg Subtype.val h1))
              · exact hzb2 (congrArg Subtype.val h2)
          have hc := congrArg Finset.card hun
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_pair hcb2_ne, G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
          omega
        · rw [if_neg (by push Not; exact ⟨hwx, hwb2, hwc2⟩)]
          have hnb : ¬G.Adj w.1 b := fun h => by
            have hm := hNb ▸ (mem_neighborFinset G b w.1).mpr h.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact w.2.1 h1
            · exact w.2.2.2 h2
            · exact hwx h3
            · exact hwb2 h4
          have hnc : ¬G.Adj w.1 c := fun h => by
            have hm := hNc ▸ (mem_neighborFinset G c w.1).mpr h.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact w.2.1 h1
            · exact w.2.2.1 h2
            · exact hwx h3
            · exact hwc2 h4
          have hbij : (G'.neighborFinset w).image Subtype.val = G.neighborFinset w.1 := by
            ext z; simp only [Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu.1
            · intro hwz
              refine ⟨⟨z, fun h => hna (h ▸ hwz), fun h => hnb (h ▸ hwz), fun h => hnc (h ▸ hwz)⟩, ⟨hwz, fun hsy => ?_⟩, rfl⟩
              rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hwb2 (congrArg Subtype.val h1)
              · exact hwc2 (congrArg Subtype.val h1)
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hbij,
            Finset.card_image_of_injective _ Subtype.val_injective]
  have hge2_3 : ∀ w : {z : V // p z}, (w.1 = x ∨ w.1 = b₂ ∨ w.1 = c₂) → 2 ≤ G.degree w.1 := by
    intro w h
    rcases h with h | h | h
    · have hsub2 : ({b, c} : Finset V) ⊆ G.neighborFinset w.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset, h]
        rcases hz with rfl | rfl; exact hbx.symm; exact hcx.symm
      have hc := Finset.card_le_card hsub2; rw [Finset.card_pair hbc_ne, G.card_neighborFinset_eq_degree] at hc; exact hc
    · have hsub2 : ({b, c₂} : Finset V) ⊆ G.neighborFinset w.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset, h]
        rcases hz with rfl | rfl; exact hbb2.symm; exact hb2c2
      have hc := Finset.card_le_card hsub2; rw [Finset.card_pair hbc2_ne, G.card_neighborFinset_eq_degree] at hc; exact hc
    · have hsub2 : ({c, b₂} : Finset V) ⊆ G.neighborFinset w.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset, h]
        rcases hz with rfl | rfl; exact hcc2.symm; exact hb2c2.symm
      have hc := Finset.card_le_card hsub2; rw [Finset.card_pair hcb2_ne, G.card_neighborFinset_eq_degree] at hc; exact hc
  have hpar : ∀ w : {z : V // p z}, Even (G'.degree w) ↔ Even (G.degree w.1) := fun w => by
    rw [hdeg' w]; by_cases h : w.1 = x ∨ w.1 = b₂ ∨ w.1 = c₂
    · rw [if_pos h, Nat.even_iff, Nat.even_iff]; have := hge2_3 w h; omega
    · rw [if_neg h]
  have hΔ' : ∀ w, G'.degree w ≤ 5 := fun w => by
    rw [hdeg' w]; have := hΔ w.1; split_ifs <;> omega
  have hxb2' : G'.Adj x' b2' := ⟨hxb2, fun hsy => by
    rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxb2_ne (congrArg Subtype.val h1)
    · exact hxc2_ne (congrArg Subtype.val h1)⟩
  have hxc2' : G'.Adj x' c2' := ⟨hxc2, fun hsy => by
    rcases Sym2.eq_iff.mp hsy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxb2_ne (congrArg Subtype.val h1)
    · exact hxc2_ne (congrArg Subtype.val h1)⟩
  have hconn' : G'.Connected :=
    connected_of_connected_portal hconn x'
      (fun u v huv => by
        by_cases hsy : s(u, v) = s(b2', c2')
        · rcases Sym2.eq_iff.mp hsy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (Adj.reachable hxb2'.symm).trans (Adj.reachable hxc2')
          · exact (Adj.reachable hxc2'.symm).trans (Adj.reachable hxb2')
        · exact Adj.reachable ⟨huv, hsy⟩)
      (fun u v hnv huv => by
        have hv : v = a ∨ v = b ∨ v = c := by
          by_contra h; exact hnv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
        rcases hv with hv1 | hv2 | hv3
        · rw [hv1] at huv; have hm := hNa ▸ (mem_neighborFinset G a u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2; exact absurd h1 u.2.2.1; exact absurd h2 u.2.2.2
        · rw [hv2] at huv; have hm := hNb ▸ (mem_neighborFinset G b u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact absurd h1 u.2.1
          · exact absurd h2 u.2.2.2
          · rw [show u = x' from Subtype.ext h3]
          · rw [show u = b2' from Subtype.ext h4]; exact Adj.reachable hxb2'.symm
        · rw [hv3] at huv; have hm := hNc ▸ (mem_neighborFinset G c u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact absurd h1 u.2.1
          · exact absurd h2 u.2.2.1
          · rw [show u = x' from Subtype.ext h3]
          · rw [show u = c2' from Subtype.ext h4]; exact Adj.reachable hxc2'.symm)
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨a, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => (hpar z).mpr (hB₀ z.1 (Finset.mem_filter.mp hz).2)
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).2
  -- Split `Pe ∈ L'` covering `s(x', b2')`!
  obtain ⟨Pe, R, hperm, hePe⟩ := exists_piece_covering_edge hcl'.1 hxb2'
  have hpd' : PairwiseEdgeDisj (Pe :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
  rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
  have hsub : ∀ u v : {z : V // p z}, G'.Adj u v → G.Adj u.1 v.1 := fun _ _ h => h.1
  obtain ⟨hpdR, huR, hecR⟩ := liftSub_list_props hsub R hpd'.2
  let LR := R.map (PathPiece.map (liftSubHom hsub) Subtype.val_injective)
  let PeG := PathPiece.map (liftSubHom hsub) Subtype.val_injective Pe
  obtain ⟨hPef, hPes, hPee, hPesup⟩ := liftSub_piece_props hsub Pe
  have hxb2_PeG : s(x, b₂) ∈ PeG.walk.edges := by
    have h1 : s(x, b₂) ∈ PeG.walk.toSubgraph.edgeSet := by
      rw [hPee]; exact ⟨s(x', b2'), (Walk.mem_edges_toSubgraph _).mpr hePe, rfl⟩
    exact (Walk.mem_edges_toSubgraph _).mp h1
  obtain ⟨pA, pB, wA, wB, hpAB, hwA_p, hwB_p, hdisj_AB_v, hsupp_PeG, hdisj_AB_e, hnotA, hnotB, hedge_PeG⟩ :=
    split_piece_at_edge PeG hxb2_PeG
  have hwA_sub : ∀ z ∈ wA.support, p z := fun z hz => by
    obtain ⟨u, _, rfl⟩ := (hPesup z).mp ((hsupp_PeG z).mpr (Or.inl hz)); exact u.2
  have hwB_sub : ∀ z ∈ wB.support, p z := fun z hz => by
    obtain ⟨u, _, rfl⟩ := (hPesup z).mp ((hsupp_PeG z).mpr (Or.inr hz)); exact u.2
  have hLR_disj_PeG : Disjoint (edgeUnion LR) PeG.walk.toSubgraph.edgeSet := by
    rw [huR, hPee, Set.disjoint_left]; rintro e ⟨e1, h1, rfl⟩ ⟨e2, h2, heq⟩
    obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp h1
    exact Set.disjoint_left.mp (hpd'.1 Q hQR) ((Sym2.map.injective Subtype.val_injective heq) ▸ h2) heQ
  have hdisj_RA : Disjoint (edgeUnion LR) wA.toSubgraph.edgeSet :=
    hLR_disj_PeG.mono Set.Subset.rfl (by rw [hedge_PeG]; exact Set.subset_union_left.trans (Set.subset_insert _ _))
  have hdisj_RB : Disjoint (edgeUnion LR) wB.toSubgraph.edgeSet :=
    hLR_disj_PeG.mono Set.Subset.rfl (by rw [hedge_PeG]; exact Set.subset_union_right.trans (Set.subset_insert _ _))
  have hnot_xb2_R : s(x, b₂) ∉ edgeUnion LR := fun h =>
    Set.disjoint_left.mp hLR_disj_PeG h (hedge_PeG ▸ Set.mem_insert _ _)
  have hU_old : edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet =
      {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ z ∈ e, p z) ∧ e ≠ s(x, b₂) ∧ e ≠ s(b₂, c₂)} := by
    have hU' : PeG.walk.toSubgraph.edgeSet ∪ edgeUnion LR = Sym2.map Subtype.val '' G'.edgeSet := by
      have h1 : Pe.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
        have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2; rw [edgeUnion_cons] at this; exact this
      rw [← h1, Set.image_union, hPee, huR]
    ext e; simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((hR | hA) | hB)
      · have hG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := hU' ▸ Or.inr hR
        rcases hG' with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        refine ⟨he'.1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact u.2; exact v.2,
          fun heq => hnot_xb2_R (heq ▸ hR), fun heq => he'.2 ?_⟩
        exact Sym2.map.injective Subtype.val_injective heq
      · have hG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := hU' ▸ Or.inl (hedge_PeG ▸ Or.inr (Or.inl hA))
        rcases hG' with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        refine ⟨he'.1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact u.2; exact v.2,
          fun heq => hnotA (heq ▸ hA), fun heq => he'.2 (Sym2.map.injective Subtype.val_injective heq)⟩
      · have hG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := hU' ▸ Or.inl (hedge_PeG ▸ Or.inr (Or.inr hB))
        rcases hG' with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        refine ⟨he'.1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact u.2; exact v.2,
          fun heq => hnotB (heq ▸ hB), fun heq => he'.2 (Sym2.map.injective Subtype.val_injective heq)⟩
    · rintro ⟨heG, hpe, hne1, hne2⟩
      induction e using Sym2.ind with | _ u v =>
      have hG' : s(u, v) ∈ Sym2.map Subtype.val '' G'.edgeSet :=
        ⟨s(⟨u, hpe u (by simp)⟩, ⟨v, hpe v (by simp)⟩), ⟨heG, fun hsy => hne2 (congrArg (Sym2.map Subtype.val) hsy)⟩, rfl⟩
      rcases hU' ▸ hG' with hPe | hR
      · rw [hedge_PeG, Set.mem_insert_iff, Set.mem_union] at hPe
        rcases hPe with heq | hA | hB
        · exact absurd heq hne1
        · exact Or.inl (Or.inr hA)
        · exact Or.inr hB
      · exact Or.inl (Or.inl hR)
  -- The 9 new edges: `{s(x, b₂), s(b₂, c₂), s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)}`!
  have hE9_cover : {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ z ∈ e, p z) ∧ e ≠ s(x, b₂) ∧ e ≠ s(b₂, c₂)} ∪
      {s(x, b₂), s(b₂, c₂), s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)} = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, _⟩ | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9)
      · exact h
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxb2; exact hxb2.symm
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb2c2; exact hb2c2.symm
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbb2.symm; exact hbb2
      · rcases Sym2.eq_iff.mp h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcc2.symm; exact hcc2
      · rcases Sym2.eq_iff.mp h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbx.symm; exact hbx
      · rcases Sym2.eq_iff.mp h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcx.symm; exact hcx
      · rcases Sym2.eq_iff.mp h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbc; exact hbc.symm
      · rcases Sym2.eq_iff.mp h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab.symm; exact hab
      · rcases Sym2.eq_iff.mp h9 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hac.symm; exact hac
    · intro huv
      by_cases hpu : p u
      · by_cases hpv : p v
        · by_cases h1 : s(u, v) = s(x, b₂); exact Or.inr (Or.inl h1)
          by_cases h2 : s(u, v) = s(b₂, c₂); exact Or.inr (Or.inr (Or.inl h2))
          exact Or.inl ⟨huv, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl; exact hpu; exact hpv, h1, h2⟩
        · have hv : v = a ∨ v = b ∨ v = c := by
            by_contra h; exact hpv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
          rcases hv with hv1 | hv2 | hv3
          · rw [hv1] at huv ⊢; have hm := hNa ▸ (mem_neighborFinset G a u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact absurd h1 hpu.2.1; exact absurd h2 hpu.2.2
          · rw [hv2] at huv ⊢; have hm := hNb ▸ (mem_neighborFinset G b u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact absurd h1 hpu.1
            · exact absurd h2 hpu.2.2
            · rw [h3]; simp
            · rw [h4]; simp
          · rw [hv3] at huv ⊢; have hm := hNc ▸ (mem_neighborFinset G c u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact absurd h1 hpu.1
            · exact absurd h2 hpu.2.1
            · rw [h3]; simp
            · rw [h4]; simp
      · have hu : u = a ∨ u = b ∨ u = c := by
          by_contra h; exact hpu ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)), fun h3 => h (Or.inr (Or.inr h3))⟩
        rcases hu with hu1 | hu2 | hu3
        · rw [hu1] at huv ⊢; have hm := hNa ▸ (mem_neighborFinset G a v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 <;> [rw [h1]; rw [h2]] <;> simp [Sym2.eq_swap]
        · rw [hu2] at huv ⊢; have hm := hNb ▸ (mem_neighborFinset G b v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> simp [Sym2.eq_swap]
        · rw [hu3] at huv ⊢; have hm := hNc ▸ (mem_neighborFinset G c v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> simp [Sym2.eq_swap]
  have hE9_disj : Disjoint ({s(x, b₂), s(b₂, c₂), s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)} : Set (Sym2 V))
      {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ z ∈ e, p z) ∧ e ≠ s(x, b₂) ∧ e ≠ s(b₂, c₂)} := by
    rw [Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) ⟨_, hp, h1, h2⟩
    · exact h1 rfl
    · exact h2 rfl
    · exact (hp b (by simp)).2.1 rfl
    · exact (hp c (by simp)).2.2 rfl
    · exact (hp b (by simp)).2.1 rfl
    · exact (hp c (by simp)).2.2 rfl
    · exact (hp b (by simp)).2.1 rfl
    · exact (hp a (by simp)).1 rfl
    · exact (hp a (by simp)).1 rfl
  have hpA_a : pA ≠ a := (hwA_sub pA (Walk.start_mem_support wA)).1
  have hpB_a : pB ≠ a := (hwB_sub pB (Walk.end_mem_support wB)).1
  have hex_L : ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      ∀ z : V, endCount L z = endCount LR z + (if z = pA then 1 else 0) + (if z = pB then 1 else 0) + (if z = a then 2 else 0) := by
    by_cases hc2B : c₂ ∉ wB.support
    · let T1 : G.Walk x a := Walk.cons hxb2 (Walk.cons hbb2.symm (Walk.cons hbc (Walk.cons hac.symm Walk.nil)))
      let T2 : G.Walk b₂ a := Walk.cons hb2c2 (Walk.cons hcc2.symm (Walk.cons hcx (Walk.cons hbx.symm (Walk.cons hab.symm Walk.nil))))
      have hT1_p : T1.IsPath := Walk.IsPath.mk' (by
        simp [T1, hxb2_ne, hbx_ne.symm, hcx_ne.symm, hax_ne.symm, hbb2_ne.symm, hcb2_ne.symm, hab2_ne.symm, hbc_ne, hab_ne.symm, hac_ne.symm])
      have hT2_p : T2.IsPath := Walk.IsPath.mk' (by
        simp [T2, hb2c2_ne, hcb2_ne.symm, hxb2_ne.symm, hbb2_ne.symm, hab2_ne.symm, hcc2_ne.symm, hxc2_ne.symm, hbc2_ne.symm, hac2_ne.symm,
          hcx_ne, hbc_ne.symm, hac_ne.symm, hbx_ne.symm, hax_ne.symm, hab_ne.symm])
      have hT1_e : T1.toSubgraph.edgeSet = {s(x, b₂), s(b₂, b), s(b, c), s(c, a)} := by
        ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2_e : T2.toSubgraph.edgeSet = {s(b₂, c₂), s(c₂, c), s(c, x), s(x, b), s(b, a)} := by
        ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
        rw [hT1_e, hT2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h | h | h | h) <;>
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hT12_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet =
          {s(x, b₂), s(b₂, c₂), s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)} := by
        rw [hT1_e, hT2_e]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) <;> simp [Sym2.eq_swap]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
      exact two_tail_surgery hpdR hwA_p hwB_p hdisj_AB_e hdisj_RA hdisj_RB
        hT1_p hax_ne.symm hT2_p hab2_ne.symm
        (fun z hzA hzT => by
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h | h
          · exact h
          · exact absurd (Walk.start_mem_support wB) (hdisj_AB_v b₂ (h ▸ hzA))
          · exact absurd (hwA_sub b (h ▸ hzA)).2.1 (by simp)
          · exact absurd (hwA_sub c (h ▸ hzA)).2.2 (by simp)
          · exact absurd (hwA_sub a (h ▸ hzA)).1 (by simp))
        (fun z hzB hzT => by
          simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h | h | h
          · exact h
          · exact absurd (h ▸ hzB) hc2B
          · exact absurd (hwB_sub c (h ▸ hzB)).2.2 (by simp)
          · exact absurd (h ▸ hzB) (hdisj_AB_v x (Walk.end_mem_support wA))
          · exact absurd (hwB_sub b (h ▸ hzB)).2.1 (by simp)
          · exact absurd (hwB_sub a (h ▸ hzB)).1 (by simp))
        hT12_d
        (by rw [hU_old]; exact hE9_disj.mono (by rw [← hT12_u]; exact Set.subset_union_left) Set.Subset.rfl)
        (by rw [hU_old]; exact hE9_disj.mono (by rw [← hT12_u]; exact Set.subset_union_right) Set.Subset.rfl)
        (by rw [hU_old, Set.union_assoc _ T1.toSubgraph.edgeSet, hT12_u, hE9_cover])
        hpA_a hpB_a
    · have hc2A : c₂ ∉ wA.support := fun h => hdisj_AB_v c₂ h (not_not.mp hc2B)
      let T1 : G.Walk x a := Walk.cons hcx.symm (Walk.cons hcc2 (Walk.cons hb2c2.symm (Walk.cons hbb2.symm (Walk.cons hab.symm Walk.nil))))
      let T2 : G.Walk b₂ a := Walk.cons hxb2.symm (Walk.cons hbx.symm (Walk.cons hbc (Walk.cons hac.symm Walk.nil)))
      have hT1_p : T1.IsPath := Walk.IsPath.mk' (by
        simp [T1, hcx_ne.symm, hxc2_ne, hxb2_ne, hbx_ne.symm, hax_ne.symm, hcc2_ne, hcb2_ne, hbc_ne.symm, hac_ne.symm,
          hb2c2_ne.symm, hbc2_ne.symm, hac2_ne.symm, hbb2_ne.symm, hab2_ne.symm, hab_ne.symm])
      have hT2_p : T2.IsPath := Walk.IsPath.mk' (by
        simp [T2, hxb2_ne.symm, hbb2_ne.symm, hcb2_ne.symm, hab2_ne.symm, hbx_ne.symm, hcx_ne.symm, hax_ne.symm, hbc_ne, hab_ne.symm, hac_ne.symm])
      have hT1_e : T1.toSubgraph.edgeSet = {s(x, c), s(c, c₂), s(c₂, b₂), s(b₂, b), s(b, a)} := by
        ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT2_e : T2.toSubgraph.edgeSet = {s(b₂, x), s(x, b), s(b, c), s(c, a)} := by
        ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
        rw [hT1_e, hT2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h | h) <;>
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hT12_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet =
          {s(x, b₂), s(b₂, c₂), s(b₂, b), s(c₂, c), s(x, b), s(x, c), s(b, c), s(b, a), s(c, a)} := by
        rw [hT1_e, hT2_e]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;> simp [Sym2.eq_swap]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
      exact two_tail_surgery hpdR hwA_p hwB_p hdisj_AB_e hdisj_RA hdisj_RB
        hT1_p hax_ne.symm hT2_p hab2_ne.symm
        (fun z hzA hzT => by
          simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h | h | h
          · exact h
          · exact absurd (hwA_sub c (h ▸ hzA)).2.2 (by simp)
          · exact absurd (h ▸ hzA) hc2A
          · exact absurd (Walk.start_mem_support wB) (hdisj_AB_v b₂ (h ▸ hzA))
          · exact absurd (hwA_sub b (h ▸ hzA)).2.1 (by simp)
          · exact absurd (hwA_sub a (h ▸ hzA)).1 (by simp))
        (fun z hzB hzT => by
          simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzT
          rcases hzT with h | h | h | h | h
          · exact h
          · exact absurd (h ▸ hzB) (hdisj_AB_v x (Walk.end_mem_support wA))
          · exact absurd (hwB_sub b (h ▸ hzB)).2.1 (by simp)
          · exact absurd (hwB_sub c (h ▸ hzB)).2.2 (by simp)
          · exact absurd (hwB_sub a (h ▸ hzB)).1 (by simp))
        hT12_d
        (by rw [hU_old]; exact hE9_disj.mono (by rw [← hT12_u]; exact Set.subset_union_left) Set.Subset.rfl)
        (by rw [hU_old]; exact hE9_disj.mono (by rw [← hT12_u]; exact Set.subset_union_right) Set.Subset.rfl)
        (by rw [hU_old, Set.union_assoc _ T1.toSubgraph.edgeSet, hT12_u, hE9_cover])
        hpA_a hpB_a
  obtain ⟨L, hL, hec_L⟩ := hex_L
  refine halfCleanAt_of_deg2_3del_lift hab_ne hac_ne hbc_ne hda hdb hdc hbB hcB (fun _ => Iff.rfl) hpar hcl' hbd' hL fun z => ?_
  rw [hec_L z, hecR z]
  have hpAB_ne : pA ≠ pB := by
    rcases hpAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact PeG.ne_ends; exact PeG.ne_ends.symm
  by_cases hpz : p z
  · rw [dif_pos hpz, dif_pos hpz, endCount_of_perm hperm, endCount_cons_eq]
    have hiff : (⟨z, hpz⟩ = Pe.fst ∨ ⟨z, hpz⟩ = Pe.snd) ↔ (z = pA ∨ z = pB) := by
      rcases hpAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hPef, hPes]
        exact ⟨fun h => h.elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e)),
               fun h => h.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e))⟩
      · rw [h1, h2, hPef, hPes]
        exact ⟨fun h => h.elim (fun e => Or.inr (congrArg Subtype.val e)) (fun e => Or.inl (congrArg Subtype.val e)),
               fun h => h.elim (fun e => Or.inr (Subtype.ext e)) (fun e => Or.inl (Subtype.ext e))⟩
    rw [if_congr hiff rfl rfl]
    by_cases h1 : z = pA
    · subst h1; simp [hpAB_ne]
    · by_cases h2 : z = pB <;> simp [h1, h2, hpAB_ne.symm]
  · rw [dif_neg hpz, dif_neg hpz]
    have h1 : z ≠ pA := fun h => hpz (h ▸ hwA_sub pA (Walk.start_mem_support wA))
    have h2 : z ≠ pB := fun h => hpz (h ▸ hwB_sub pB (Walk.end_mem_support wB))
    simp [h1, h2]

end Erdos583.C1HCC5
