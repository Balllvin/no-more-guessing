import C1HCC5Deg2B2

/-!
# HalfClean `C5_deg2` Case `5B.1` & Master `halfClean_C5_deg2_lift` (`C1HCC5Deg2.olean`)

Completes `C5_deg2` (`d(a) = 2, d(b) = 4, d(c) ∈ {2, 4}`):
- `halfClean_C5_deg2_5B1`: `d(c) = 4`, `b_ext ∩ c_ext = ∅`, contract `{a, b, c} → t` with `t ∉ B₀'`,
  using the bijective `remapEdge` morphism onto `G.edgeSet \ {s(a, b), s(a, c), s(b, c)}` across
  all 5 `(internals, end_ps)` subcases (ZERO `exc_full`!).
- `halfClean_C5_deg2_lift`: master theorem dispatching ALL `C5_deg2` triangles under `NoRule2 G B₀`,
  `Δ(G) ≤ 5`, `|V| ≥ 6`.
-/

namespace Erdos583.C1HCC5

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C6AllOdd Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions Erdos583.C1HCBase Erdos583.C1HCC3

/-- Helper: extract 4 distinct elements from a `Finset V` of cardinality 4 containing two known
distinct elements `u, v`. -/
lemma finset_card4_other2 {V : Type*} [DecidableEq V] {S : Finset V} {u v : V}
    (hcard : S.card = 4) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ∃ x y : V, x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ S = {u, v, x, y} := by
  let T := (S.erase u).erase v
  have hv_in : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hTcard : T.card = 2 := by
    dsimp [T]; rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu]; omega
  obtain ⟨x, y, hxy, hTeq⟩ := Finset.card_eq_two.mp hTcard
  have hxT : x ∈ T := hTeq ▸ by simp
  have hyT : y ∈ T := hTeq ▸ by simp
  have hx_mem := Finset.mem_erase.mp hxT
  have hx_mem2 := Finset.mem_erase.mp hx_mem.2
  have hxv : x ≠ v := hx_mem.1; have hxu : x ≠ u := hx_mem2.1; have hxS : x ∈ S := hx_mem2.2
  have hy_mem := Finset.mem_erase.mp hyT
  have hy_mem2 := Finset.mem_erase.mp hy_mem.2
  have hyv : y ≠ v := hy_mem.1; have hyu : y ≠ u := hy_mem2.1; have hyS : y ∈ S := hy_mem2.2
  refine ⟨x, y, hxy, hxu, hxv, hyu, hyv, ?_⟩
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hzS
    by_cases h1 : z = u; exact Or.inl h1
    by_cases h2 : z = v; exact Or.inr (Or.inl h2)
    have hzT : z ∈ T := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hzS⟩⟩
    rw [hTeq, Finset.mem_insert, Finset.mem_singleton] at hzT
    rcases hzT with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

/-- Helper: concatenate two walks `w1 : p ⇝ x` and `w2 : q ⇝ x` (meeting only at `x`, `p ≠ q`)
into a single `PathPiece G` from `p` to `q`. -/
lemma join_walks_at_end {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q x : V} (w1 : G.Walk p x) (hw1 : w1.IsPath)
    (w2 : G.Walk q x) (hw2 : w2.IsPath) (hpq : p ≠ q)
    (hinter : ∀ z, z ∈ w1.support → z ∈ w2.support → z = x) :
    ∃ M : PathPiece G,
      M.fst = p ∧ M.snd = q ∧
      M.walk.toSubgraph.edgeSet = w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet ∧
      (∀ z, z ∈ M.walk.support ↔ z ∈ w1.support ∨ z ∈ w2.support) := by
  obtain ⟨hpath, _, hunion, hsupp⟩ := append_path_disj hw1 hw2.reverse
    (fun z hz1 hz2 => hinter z hz1 (by simpa [Walk.support_reverse] using hz2))
  have hrev_e : w2.reverse.toSubgraph.edgeSet = w2.toSubgraph.edgeSet := by ext e; simp
  rw [hrev_e] at hunion
  exact ⟨⟨p, q, w1.append w2.reverse, hpath, hpq⟩, rfl, rfl, hunion, fun z => by
    simp [hsupp z]⟩

/-- Helper: join `w1 : p ⇝ x`, `mid : x ⇝ y`, `w2 : q ⇝ y` (`w1 ∩ mid = {x}`, `w2 ∩ mid = {y}`,
`w1 ∩ w2 = ∅`) into a single `PathPiece G` from `p` to `q`. -/
lemma join_walks_via_mid {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q x y : V} (w1 : G.Walk p x) (hw1 : w1.IsPath)
    (mid : G.Walk x y) (hmid : mid.IsPath)
    (w2 : G.Walk q y) (hw2 : w2.IsPath) (hpq : p ≠ q)
    (hint1 : ∀ z, z ∈ w1.support → z ∈ mid.support → z = x)
    (hint2 : ∀ z, z ∈ w2.support → z ∈ mid.support → z = y)
    (hdisj12 : ∀ z, z ∈ w1.support → z ∉ w2.support) :
    ∃ M : PathPiece G,
      M.fst = p ∧ M.snd = q ∧
      M.walk.toSubgraph.edgeSet = w1.toSubgraph.edgeSet ∪ mid.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet := by
  obtain ⟨hp1, _, hu1, hs1⟩ := append_path_disj hw1 hmid hint1
  obtain ⟨hp2, _, hu2, _⟩ := append_path_disj hp1 hw2.reverse (fun z hz1 hz2 => by
    have hz2' : z ∈ w2.support := by simpa [Walk.support_reverse] using hz2
    rcases (hs1 z).mp hz1 with h1 | hm
    · exact absurd hz2' (hdisj12 z h1)
    · exact hint2 z hz2' hm)
  have hrev_e : w2.reverse.toSubgraph.edgeSet = w2.toSubgraph.edgeSet := by ext e; simp
  rw [hu1, hrev_e] at hu2
  exact ⟨⟨p, q, (w1.append mid).append w2.reverse, hp2, hpq⟩, rfl, rfl, hu2⟩

set_option maxHeartbeats 800000 in
/-- **`C5_deg2` Case `5B.1`:** `d(a) = 2, d(b) = 4, d(c) = 4` with `b_ext = {b₁, b₂}` and
`c_ext = {c₁, c₂}` disjoint. Contracts `{a, b, c} → t` (`t ∉ B₀'`, ZERO `exc_full`!). -/
theorem halfClean_C5_deg2_5B1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    {a b c b₁ b₂ c₁ c₂ : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hda : G.degree a = 2) (hdb : G.degree b = 4) (hdc : G.degree c = 4)
    (hNb : G.neighborFinset b = {a, c, b₁, b₂}) (hNc : G.neighborFinset c = {a, b, c₁, c₂})
    (hdisj_bc : Disjoint ({b₁, b₂} : Finset V) ({c₁, c₂} : Finset V))
    (hb12_ne : b₁ ≠ b₂) (hc12_ne : c₁ ≠ c₂)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have hab_ne : a ≠ b := hab.ne; have hac_ne : a ≠ c := hac.ne; have hbc_ne : b ≠ c := hbc.ne
  have hbb1 : G.Adj b b₁ := (mem_neighborFinset G b b₁).mp (hNb ▸ by simp)
  have hbb2 : G.Adj b b₂ := (mem_neighborFinset G b b₂).mp (hNb ▸ by simp)
  have hcc1 : G.Adj c c₁ := (mem_neighborFinset G c c₁).mp (hNc ▸ by simp)
  have hcc2 : G.Adj c c₂ := (mem_neighborFinset G c c₂).mp (hNc ▸ by simp)
  have hbb1_ne : b ≠ b₁ := hbb1.ne; have hbb2_ne : b ≠ b₂ := hbb2.ne
  have hcc1_ne : c ≠ c₁ := hcc1.ne; have hcc2_ne : c ≠ c₂ := hcc2.ne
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
  have hNb4 := hcard4_ne a c b₁ b₂ (by rw [← hNb, G.card_neighborFinset_eq_degree, hdb])
  have hNc4 := hcard4_ne a b c₁ c₂ (by rw [← hNc, G.card_neighborFinset_eq_degree, hdc])
  have hab1_ne : a ≠ b₁ := hNb4.2.1; have hab2_ne : a ≠ b₂ := hNb4.2.2.1
  have hcb1_ne : c ≠ b₁ := hNb4.2.2.2.1; have hcb2_ne : c ≠ b₂ := hNb4.2.2.2.2.1
  have hac1_ne : a ≠ c₁ := hNc4.2.1; have hac2_ne : a ≠ c₂ := hNc4.2.2.1
  have hbc1_ne : b ≠ c₁ := hNc4.2.2.2.1; have hbc2_ne : b ≠ c₂ := hNc4.2.2.2.2.1
  have hb1c1_ne : b₁ ≠ c₁ := fun h => Finset.disjoint_left.mp hdisj_bc (by simp : b₁ ∈ ({b₁, b₂} : Finset V)) (by rw [h]; simp)
  have hb1c2_ne : b₁ ≠ c₂ := fun h => Finset.disjoint_left.mp hdisj_bc (by simp : b₁ ∈ ({b₁, b₂} : Finset V)) (by rw [h]; simp)
  have hb2c1_ne : b₂ ≠ c₁ := fun h => Finset.disjoint_left.mp hdisj_bc (by simp : b₂ ∈ ({b₁, b₂} : Finset V)) (by rw [h]; simp)
  have hb2c2_ne : b₂ ≠ c₂ := fun h => Finset.disjoint_left.mp hdisj_bc (by simp : b₂ ∈ ({b₁, b₂} : Finset V)) (by rw [h]; simp)
  have hna_out : ∀ z : V, z ≠ b → z ≠ c → ¬G.Adj a z := fun z hzb hzc h => by
    have hm := hNa ▸ (mem_neighborFinset G a z).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact hzb rfl; exact hzc rfl
  have hnb_c : ∀ z ∈ ({c₁, c₂} : Finset V), ¬G.Adj b z := fun z hz h => by
    have hm := hNb ▸ (mem_neighborFinset G b z).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hz
    rcases hz with rfl | rfl <;> rcases hm with h1 | h2 | h3 | h4
    · exact hac1_ne h1.symm
    · exact hcc1_ne h2.symm
    · exact hb1c1_ne h3.symm
    · exact hb2c1_ne h4.symm
    · exact hac2_ne h1.symm
    · exact hcc2_ne h2.symm
    · exact hb1c2_ne h3.symm
    · exact hb2c2_ne h4.symm
  have hnc_b : ∀ z ∈ ({b₁, b₂} : Finset V), ¬G.Adj c z := fun z hz h => by
    have hm := hNc ▸ (mem_neighborFinset G c z).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hz
    rcases hz with rfl | rfl <;> rcases hm with h1 | h2 | h3 | h4
    · exact hab1_ne h1.symm
    · exact hbb1_ne h2.symm
    · exact hb1c1_ne h3
    · exact hb1c2_ne h4
    · exact hab2_ne h1.symm
    · exact hbb2_ne h2.symm
    · exact hb2c1_ne h3
    · exact hb2c2_ne h4
  -- Contract `{a, b, c} → t'` on `p z := z ≠ b ∧ z ≠ c`, with `t' := ⟨a, ...⟩`!
  let p : V → Prop := fun z => z ≠ b ∧ z ≠ c
  let t' : {z : V // p z} := ⟨a, hab_ne, hac_ne⟩
  let b1' : {z : V // p z} := ⟨b₁, hbb1_ne.symm, hcb1_ne.symm⟩
  let b2' : {z : V // p z} := ⟨b₂, hbb2_ne.symm, hcb2_ne.symm⟩
  let c1' : {z : V // p z} := ⟨c₁, hbc1_ne.symm, hcc1_ne.symm⟩
  let c2' : {z : V // p z} := ⟨c₂, hbc2_ne.symm, hcc2_ne.symm⟩
  let isExt : V → Prop := fun z => z = b₁ ∨ z = b₂ ∨ z = c₁ ∨ z = c₂
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun u v =>
        (u.1 ≠ a ∧ v.1 ≠ a ∧ G.Adj u.1 v.1) ∨ (u.1 = a ∧ isExt v.1) ∨ (v.1 = a ∧ isExt u.1)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨h1, h2, hG⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1, hG.symm⟩
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨_, _, hG⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact G.ne_of_adj hG rfl
        · rcases h2 with h | h | h | h
          · exact hab1_ne (h1.symm.trans h)
          · exact hab2_ne (h1.symm.trans h)
          · exact hac1_ne (h1.symm.trans h)
          · exact hac2_ne (h1.symm.trans h)
        · rcases h2 with h | h | h | h
          · exact hab1_ne (h1.symm.trans h)
          · exact hab2_ne (h1.symm.trans h)
          · exact hac1_ne (h1.symm.trans h)
          · exact hac2_ne (h1.symm.trans h)⟩ }
  let : DecidableRel G'.Adj := fun u v =>
    inferInstanceAs (Decidable ((u.1 ≠ a ∧ v.1 ≠ a ∧ G.Adj u.1 v.1) ∨ (u.1 = a ∧ isExt v.1) ∨ (v.1 = a ∧ isExt u.1)))
  have hNt' : G'.neighborFinset t' = {b1', b2', c1', c2'} := by
    ext v; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩)
      · exact absurd rfl h1
      · rcases h2 with h | h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
      · rcases h2 with h | h | h | h
        · exact absurd h hab1_ne
        · exact absurd h hab2_ne
        · exact absurd h hac1_ne
        · exact absurd h hac2_ne
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
  have hdt' : G'.degree t' = 4 := by
    rw [← G'.card_neighborFinset_eq_degree, hNt']
    have h1 : b1' ∉ ({b2', c1', c2'} : Finset {z : V // p z}) := by
      simp [b1', b2', c1', c2', Subtype.ext_iff, hb12_ne, hb1c1_ne, hb1c2_ne]
    have h2 : b2' ∉ ({c1', c2'} : Finset {z : V // p z}) := by
      simp [b2', c1', c2', Subtype.ext_iff, hb2c1_ne, hb2c2_ne]
    have h3 : c1' ≠ c2' := fun h => hc12_ne (congrArg Subtype.val h)
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]
  have hdeg' : ∀ w : {z : V // p z}, G'.degree w = if w.1 = a then 4 else G.degree w.1 := by
    intro w
    by_cases hwa : w.1 = a
    · rw [if_pos hwa, show w = t' from Subtype.ext hwa]; exact hdt'
    · rw [if_neg hwa]
      by_cases hwb : w.1 = b₁ ∨ w.1 = b₂
      · -- `w ∈ {b₁, b₂}`: loses `b`, gains `t'`!
        have hbij : ((G'.neighborFinset w).image Subtype.val).erase a = (G.neighborFinset w.1).erase b := by
          ext z; simp only [Finset.mem_erase, Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨hza, ⟨u, hu, rfl⟩⟩
            refine ⟨u.2.1, ?_⟩
            rcases hu with ⟨_, _, hG⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hG
            · exact absurd h1 hwa
            · exact absurd h1 hza
          · rintro ⟨hzb, hwz⟩
            have hza : z ≠ a := fun h => hna_out w.1 w.2.1 w.2.2 (h ▸ hwz.symm)
            have hzc : z ≠ c := fun h => hnc_b w.1 (by rcases hwb with h1 | h1 <;> simp [h1]) (h ▸ hwz.symm)
            exact ⟨hza, ⟨⟨z, hzb, hzc⟩, Or.inl ⟨hwa, hza, hwz⟩, rfl⟩⟩
        have ha_in : a ∈ (G'.neighborFinset w).image Subtype.val :=
          Finset.mem_image.mpr ⟨t', (mem_neighborFinset G' w t').mpr (Or.inr (Or.inr ⟨rfl, hwb.elim Or.inl (fun h => Or.inr (Or.inl h))⟩)), rfl⟩
        have hb_in : b ∈ G.neighborFinset w.1 :=
          (mem_neighborFinset G w.1 b).mpr (hwb.elim (fun h => h ▸ hbb1.symm) (fun h => h ▸ hbb2.symm))
        have hc := congrArg Finset.card hbij
        rw [Finset.card_erase_of_mem ha_in, Finset.card_erase_of_mem hb_in,
          Finset.card_image_of_injective _ Subtype.val_injective,
          G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
        have hpos1 : 0 < G'.degree w := by
          rw [← G'.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨t', (mem_neighborFinset G' w t').mpr (Or.inr (Or.inr ⟨rfl, hwb.elim Or.inl (fun h => Or.inr (Or.inl h))⟩))⟩
        have hpos2 : 0 < G.degree w.1 := by
          rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, hb_in⟩
        omega
      · by_cases hwc : w.1 = c₁ ∨ w.1 = c₂
        · -- `w ∈ {c₁, c₂}`: loses `c`, gains `t'`!
          have hbij : ((G'.neighborFinset w).image Subtype.val).erase a = (G.neighborFinset w.1).erase c := by
            ext z; simp only [Finset.mem_erase, Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨hza, ⟨u, hu, rfl⟩⟩
              refine ⟨u.2.2, ?_⟩
              rcases hu with ⟨_, _, hG⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hG
              · exact absurd h1 hwa
              · exact absurd h1 hza
            · rintro ⟨hzc, hwz⟩
              have hza : z ≠ a := fun h => hna_out w.1 w.2.1 w.2.2 (h ▸ hwz.symm)
              have hzb : z ≠ b := fun h => hnb_c w.1 (by rcases hwc with h1 | h1 <;> simp [h1]) (h ▸ hwz.symm)
              exact ⟨hza, ⟨⟨z, hzb, hzc⟩, Or.inl ⟨hwa, hza, hwz⟩, rfl⟩⟩
          have ha_in : a ∈ (G'.neighborFinset w).image Subtype.val :=
            Finset.mem_image.mpr ⟨t', (mem_neighborFinset G' w t').mpr (Or.inr (Or.inr ⟨rfl, hwc.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))⟩)), rfl⟩
          have hc_in : c ∈ G.neighborFinset w.1 :=
            (mem_neighborFinset G w.1 c).mpr (hwc.elim (fun h => h ▸ hcc1.symm) (fun h => h ▸ hcc2.symm))
          have hc := congrArg Finset.card hbij
          rw [Finset.card_erase_of_mem ha_in, Finset.card_erase_of_mem hc_in,
            Finset.card_image_of_injective _ Subtype.val_injective,
            G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
          have hpos1 : 0 < G'.degree w := by
            rw [← G'.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨t', (mem_neighborFinset G' w t').mpr (Or.inr (Or.inr ⟨rfl, hwc.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))⟩))⟩
          have hpos2 : 0 < G.degree w.1 := by
            rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨c, hc_in⟩
          omega
        · -- `w ∉ {a, b, c, b₁, b₂, c₁, c₂}`: identical neighbors!
          have hnot_ext : ¬isExt w.1 := by
            rintro (h | h | h | h)
            · exact hwb (Or.inl h)
            · exact hwb (Or.inr h)
            · exact hwc (Or.inl h)
            · exact hwc (Or.inr h)
          have hnb : ¬G.Adj w.1 b := fun h => by
            have hm := hNb ▸ (mem_neighborFinset G b w.1).mpr h.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact hwa h1
            · exact w.2.2 h2
            · exact hwb (Or.inl h3)
            · exact hwb (Or.inr h4)
          have hnc : ¬G.Adj w.1 c := fun h => by
            have hm := hNc ▸ (mem_neighborFinset G c w.1).mpr h.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact hwa h1
            · exact w.2.1 h2
            · exact hwc (Or.inl h3)
            · exact hwc (Or.inr h4)
          have hbij : (G'.neighborFinset w).image Subtype.val = G.neighborFinset w.1 := by
            ext z; simp only [Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨u, hu, rfl⟩
              rcases hu with ⟨_, _, hG⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hG
              · exact absurd h1 hwa
              · exact absurd h2 hnot_ext
            · intro hwz
              have hza : z ≠ a := fun h => hna_out w.1 w.2.1 w.2.2 (h ▸ hwz.symm)
              exact ⟨⟨z, fun h => hnb (h ▸ hwz), fun h => hnc (h ▸ hwz)⟩, Or.inl ⟨hwa, hza, hwz⟩, rfl⟩
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hbij,
            Finset.card_image_of_injective _ Subtype.val_injective]
  have hΔ' : ∀ w, G'.degree w ≤ 5 := fun w => by
    rw [hdeg' w]; by_cases h : w.1 = a
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact hΔ w.1
  have hconn' : G'.Connected :=
    connected_of_connected_portal hconn t'
      (fun u v huv => by
        by_cases hua : u.1 = a
        · exact absurd (hua ▸ huv) (hna_out v.1 v.2.1 v.2.2)
        by_cases hva : v.1 = a
        · exact absurd (hva ▸ huv.symm) (hna_out u.1 u.2.1 u.2.2)
        exact Adj.reachable (Or.inl ⟨hua, hva, huv⟩))
      (fun u v hnv huv => by
        have hv : v = b ∨ v = c := by by_contra h; exact hnv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
        rcases hv with hv1 | hv2
        · rw [hv1] at huv; have hm := hNb ▸ (mem_neighborFinset G b u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · rw [show u = t' from Subtype.ext h1]
          · exact absurd h2 u.2.2
          · exact Adj.reachable (Or.inr (Or.inr ⟨rfl, Or.inl h3⟩))
          · exact Adj.reachable (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl h4)⟩))
        · rw [hv2] at huv; have hm := hNc ▸ (mem_neighborFinset G c u.1).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · rw [show u = t' from Subtype.ext h1]
          · exact absurd h2 u.2.1
          · exact Adj.reachable (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl h3))⟩))
          · exact Adj.reachable (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr h4))⟩)))
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨b, fun h => h.1 rfl⟩ hΔ' hconn'
  -- `B₀' := B₀ \ {a, b, c}` so `t' ∉ B₀'` (`B₀'` is NEVER all even vertices of `G'` → ZERO `exc_full`!)
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀ ∧ z.1 ≠ a)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => by
    obtain ⟨hzB, hza⟩ := (Finset.mem_filter.mp hz).2
    rw [hdeg' z, if_neg hza]; exact hB₀ z.1 hzB
  have ht'_nB0' : t' ∉ B₀' := fun h => (Finset.mem_filter.mp h).2.2 rfl
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).1 (fun h => ht'_nB0' (h.2 t' (by rw [hdt']; decide)))
  -- Bijective edge remapping `remapEdge : Sym2 {z // p z} → Sym2 V`!
  let remapEdge : Sym2 {z : V // p z} → Sym2 V := Sym2.lift ⟨fun u v =>
    if u.1 = a then (if v.1 = b₁ ∨ v.1 = b₂ then s(b, v.1) else s(c, v.1))
    else if v.1 = a then (if u.1 = b₁ ∨ u.1 = b₂ then s(b, u.1) else s(c, u.1))
    else s(u.1, v.1), by
      intro u v
      by_cases hu : u.1 = a
      · by_cases hv : v.1 = a
        · simp [hu, hv, hab1_ne, hab2_ne]
        · simp [hu, hv]
      · by_cases hv : v.1 = a
        · simp [hu, hv]
        · simp [hu, hv, Sym2.eq_swap]⟩
  have hremap_mk : ∀ u v : {z : V // p z}, remapEdge s(u, v) =
      if u.1 = a then (if v.1 = b₁ ∨ v.1 = b₂ then s(b, v.1) else s(c, v.1))
      else if v.1 = a then (if u.1 = b₁ ∨ u.1 = b₂ then s(b, u.1) else s(c, u.1))
      else s(u.1, v.1) := fun _ _ => rfl
  have hremap_inj : Set.InjOn remapEdge G'.edgeSet := by
    intro e1 he1 e2 he2 heq
    induction e1 using Sym2.ind with | _ u1 v1 =>
    induction e2 using Sym2.ind with | _ u2 v2 =>
    rw [hremap_mk, hremap_mk] at heq
    have hnot_aa : ∀ u v : {z : V // p z}, G'.Adj u v → ¬(u.1 = a ∧ v.1 = a) := fun u v h ⟨h1, h2⟩ =>
      G'.ne_of_adj h (Subtype.ext (h1.trans h2.symm))
    by_cases hu1 : u1.1 = a
    · have hv1 : v1.1 ≠ a := fun h => hnot_aa u1 v1 he1 ⟨hu1, h⟩
      rw [if_pos hu1] at heq
      by_cases hu2 : u2.1 = a
      · rw [if_pos hu2] at heq
        by_cases h1 : v1.1 = b₁ ∨ v1.1 = b₂ <;> by_cases h2 : v2.1 = b₁ ∨ v2.1 = b₂
        · rw [if_pos h1, if_pos h2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · rw [show u1 = u2 from Subtype.ext (hu1.trans hu2.symm), show v1 = v2 from Subtype.ext h]
          · exact absurd h.symm v2.2.1
        · rw [if_pos h1, if_neg h2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hbc_ne
          · exact absurd h.symm v2.2.1
        · rw [if_neg h1, if_pos h2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hbc_ne.symm
          · exact absurd h.symm v2.2.2
        · rw [if_neg h1, if_neg h2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · rw [show u1 = u2 from Subtype.ext (hu1.trans hu2.symm), show v1 = v2 from Subtype.ext h]
          · exact absurd h.symm v2.2.2
      · by_cases hv2 : v2.1 = a
        · rw [if_neg hu2, if_pos hv2] at heq
          by_cases h1 : v1.1 = b₁ ∨ v1.1 = b₂ <;> by_cases h2 : u2.1 = b₁ ∨ u2.1 = b₂
          · rw [if_pos h1, if_pos h2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · rw [show u1 = v2 from Subtype.ext (hu1.trans hv2.symm), show v1 = u2 from Subtype.ext h, Sym2.eq_swap]
            · exact absurd h.symm u2.2.1
          · rw [if_pos h1, if_neg h2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hbc_ne
            · exact absurd h.symm u2.2.1
          · rw [if_neg h1, if_pos h2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hbc_ne.symm
            · exact absurd h.symm u2.2.2
          · rw [if_neg h1, if_neg h2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · rw [show u1 = v2 from Subtype.ext (hu1.trans hv2.symm), show v1 = u2 from Subtype.ext h, Sym2.eq_swap]
            · exact absurd h.symm u2.2.2
        · rw [if_neg hu2, if_neg hv2] at heq
          split_ifs at heq <;> rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h.symm u2.2.1
          · exact absurd h.symm v2.2.1
          · exact absurd h.symm u2.2.2
          · exact absurd h.symm v2.2.2
    · by_cases hv1 : v1.1 = a
      · rw [if_neg hu1, if_pos hv1] at heq
        by_cases hu2 : u2.1 = a
        · rw [if_pos hu2] at heq
          by_cases h1 : u1.1 = b₁ ∨ u1.1 = b₂ <;> by_cases h2 : v2.1 = b₁ ∨ v2.1 = b₂
          · rw [if_pos h1, if_pos h2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · rw [show v1 = u2 from Subtype.ext (hv1.trans hu2.symm), show u1 = v2 from Subtype.ext h, Sym2.eq_swap]
            · exact absurd h.symm v2.2.1
          · rw [if_pos h1, if_neg h2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hbc_ne; exact absurd h.symm v2.2.1
          · rw [if_neg h1, if_pos h2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hbc_ne.symm; exact absurd h.symm v2.2.2
          · rw [if_neg h1, if_neg h2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · rw [show v1 = u2 from Subtype.ext (hv1.trans hu2.symm), show u1 = v2 from Subtype.ext h, Sym2.eq_swap]
            · exact absurd h.symm v2.2.2
        · by_cases hv2 : v2.1 = a
          · rw [if_neg hu2, if_pos hv2] at heq
            by_cases h1 : u1.1 = b₁ ∨ u1.1 = b₂ <;> by_cases h2 : u2.1 = b₁ ∨ u2.1 = b₂
            · rw [if_pos h1, if_pos h2] at heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
              · rw [show u1 = u2 from Subtype.ext h, show v1 = v2 from Subtype.ext (hv1.trans hv2.symm)]
              · exact absurd h.symm u2.2.1
            · rw [if_pos h1, if_neg h2] at heq
              rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hbc_ne; exact absurd h.symm u2.2.1
            · rw [if_neg h1, if_pos h2] at heq
              rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hbc_ne.symm; exact absurd h.symm u2.2.2
            · rw [if_neg h1, if_neg h2] at heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
              · rw [show u1 = u2 from Subtype.ext h, show v1 = v2 from Subtype.ext (hv1.trans hv2.symm)]
              · exact absurd h.symm u2.2.2
          · rw [if_neg hu2, if_neg hv2] at heq
            split_ifs at heq <;> rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h.symm u2.2.1
            · exact absurd h.symm v2.2.1
            · exact absurd h.symm u2.2.2
            · exact absurd h.symm v2.2.2
      · rw [if_neg hu1, if_neg hv1] at heq
        by_cases hu2 : u2.1 = a
        · rw [if_pos hu2] at heq; split_ifs at heq <;> rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h u1.2.1
          · exact absurd h v1.2.1
          · exact absurd h u1.2.2
          · exact absurd h v1.2.2
        · by_cases hv2 : v2.1 = a
          · rw [if_neg hu2, if_pos hv2] at heq; split_ifs at heq <;> rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h u1.2.1
            · exact absurd h v1.2.1
            · exact absurd h u1.2.2
            · exact absurd h v1.2.2
          · rw [if_neg hu2, if_neg hv2] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [show u1 = u2 from Subtype.ext h1, show v1 = v2 from Subtype.ext h2]
            · rw [show u1 = v2 from Subtype.ext h1, show v1 = u2 from Subtype.ext h2, Sym2.eq_swap]
  have hremap_image : remapEdge '' G'.edgeSet = G.edgeSet \ {s(a, b), s(a, c), s(b, c)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_image, Set.mem_sdiff, SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      rw [hremap_mk] at heq
      rcases he' with ⟨hxa, hya, hxy⟩ | ⟨hxa, hy⟩ | ⟨hya, hx⟩
      · rw [if_neg hxa, if_neg hya] at heq
        refine ⟨?_, ?_⟩
        · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ h2 ▸ hxy
          · exact h1 ▸ h2 ▸ hxy.symm
        · rw [← heq]; rintro (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hxa h1
          · exact hya h2
          · exact hxa h1
          · exact hya h2
          · exact x.2.1 h1
          · exact y.2.1 h2
      · rw [if_pos hxa] at heq
        rcases hy with h | h | h | h
        · rw [if_pos (Or.inl h), h] at heq
          refine ⟨?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hbb1; exact h1 ▸ h2 ▸ hbb1.symm
          · rw [← heq]; rintro (h0 | h0 | h0) <;> rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        · rw [if_pos (Or.inr h), h] at heq
          refine ⟨?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hbb2; exact h1 ▸ h2 ▸ hbb2.symm
          · rw [← heq]; rintro (h0 | h0 | h0) <;> rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        · rw [h, if_neg (by push Not; exact ⟨hb1c1_ne.symm, hb2c1_ne.symm⟩)] at heq
          refine ⟨?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hcc1; exact h1 ▸ h2 ▸ hcc1.symm
          · rw [← heq]; rintro (h0 | h0 | h0) <;> rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        · rw [h, if_neg (by push Not; exact ⟨hb1c2_ne.symm, hb2c2_ne.symm⟩)] at heq
          refine ⟨?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hcc2; exact h1 ▸ h2 ▸ hcc2.symm
          · rw [← heq]; rintro (h0 | h0 | h0) <;> rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      · have hxa : x.1 ≠ a := fun h => by
          rcases hx with h0 | h0 | h0 | h0
          · exact hab1_ne (h.symm.trans h0)
          · exact hab2_ne (h.symm.trans h0)
          · exact hac1_ne (h.symm.trans h0)
          · exact hac2_ne (h.symm.trans h0)
        rw [if_neg hxa, if_pos hya] at heq
        rcases hx with h | h | h | h
        · rw [if_pos (Or.inl h), h] at heq
          refine ⟨?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hbb1; exact h1 ▸ h2 ▸ hbb1.symm
          · rw [← heq]; rintro (h0 | h0 | h0) <;> rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        · rw [if_pos (Or.inr h), h] at heq
          refine ⟨?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hbb2; exact h1 ▸ h2 ▸ hbb2.symm
          · rw [← heq]; rintro (h0 | h0 | h0) <;> rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        · rw [h, if_neg (by push Not; exact ⟨hb1c1_ne.symm, hb2c1_ne.symm⟩)] at heq
          refine ⟨?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hcc1; exact h1 ▸ h2 ▸ hcc1.symm
          · rw [← heq]; rintro (h0 | h0 | h0) <;> rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
        · rw [h, if_neg (by push Not; exact ⟨hb1c2_ne.symm, hb2c2_ne.symm⟩)] at heq
          refine ⟨?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hcc2; exact h1 ▸ h2 ▸ hcc2.symm
          · rw [← heq]; rintro (h0 | h0 | h0) <;> rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
    · rintro ⟨huv, hnot3⟩
      have hnt : ¬(s(u, v) = s(a, b) ∨ s(u, v) = s(a, c) ∨ s(u, v) = s(b, c)) := hnot3
      by_cases hub : u = b
      · rw [hub] at huv hnt ⊢
        have hm := hNb ▸ (mem_neighborFinset G b v).mpr huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3 | h4
        · exact absurd (by rw [h1, Sym2.eq_swap]) (fun h => hnt (Or.inl h))
        · exact absurd (by rw [h2]) (fun h => hnt (Or.inr (Or.inr h)))
        · exact ⟨s(t', b1'), Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), by rw [hremap_mk, if_pos rfl, if_pos (Or.inl rfl), h3]⟩
        · exact ⟨s(t', b2'), Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩), by rw [hremap_mk, if_pos rfl, if_pos (Or.inr rfl), h4]⟩
      · by_cases huc : u = c
        · rw [huc] at huv hnt ⊢
          have hm := hNc ▸ (mem_neighborFinset G c v).mpr huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact absurd (by rw [h1, Sym2.eq_swap]) (fun h => hnt (Or.inr (Or.inl h)))
          · exact absurd (by rw [h2, Sym2.eq_swap]) (fun h => hnt (Or.inr (Or.inr h)))
          · exact ⟨s(t', c1'), Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩),
              by rw [hremap_mk, if_pos rfl, if_neg (by push Not; exact ⟨hb1c1_ne.symm, hb2c1_ne.symm⟩), h3]⟩
          · exact ⟨s(t', c2'), Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩),
              by rw [hremap_mk, if_pos rfl, if_neg (by push Not; exact ⟨hb1c2_ne.symm, hb2c2_ne.symm⟩), h4]⟩
        · by_cases hvb : v = b
          · rw [hvb] at huv hnt ⊢
            have hm := hNb ▸ (mem_neighborFinset G b u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact absurd (by rw [h1]) (fun h => hnt (Or.inl h))
            · exact absurd h2 huc
            · exact ⟨s(t', b1'), Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), by rw [hremap_mk, if_pos rfl, if_pos (Or.inl rfl), h3, Sym2.eq_swap]⟩
            · exact ⟨s(t', b2'), Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩), by rw [hremap_mk, if_pos rfl, if_pos (Or.inr rfl), h4, Sym2.eq_swap]⟩
          · by_cases hvc : v = c
            · rw [hvc] at huv hnt ⊢
              have hm := hNc ▸ (mem_neighborFinset G c u).mpr huv.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h2 | h3 | h4
              · exact absurd (by rw [h1]) (fun h => hnt (Or.inr (Or.inl h)))
              · exact absurd h2 hub
              · exact ⟨s(t', c1'), Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩),
                  by rw [hremap_mk, if_pos rfl, if_neg (by push Not; exact ⟨hb1c1_ne.symm, hb2c1_ne.symm⟩), h3, Sym2.eq_swap]⟩
              · exact ⟨s(t', c2'), Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩),
                  by rw [hremap_mk, if_pos rfl, if_neg (by push Not; exact ⟨hb1c2_ne.symm, hb2c2_ne.symm⟩), h4, Sym2.eq_swap]⟩
            · have hua : u ≠ a := fun h => hna_out v hvb hvc (h ▸ huv)
              have hva : v ≠ a := fun h => hna_out u hub huc (h ▸ huv.symm)
              exact ⟨s(⟨u, hub, huc⟩, ⟨v, hvb, hvc⟩), Or.inl ⟨hua, hva, huv⟩, by rw [hremap_mk, if_neg hua, if_neg hva]⟩
  -- Helper 1: lift ANY walk in `G'` avoiding `t'` directly to `G`!
  have hlift_avoid : ∀ {u v : {z : V // p z}} (w : G'.Walk u v), t' ∉ w.support →
      ∃ wG : G.Walk u.1 v.1, (w.IsPath → wG.IsPath) ∧
        wG.toSubgraph.edgeSet = remapEdge '' w.toSubgraph.edgeSet ∧
        (∀ z, z ∈ wG.support ↔ ∃ x ∈ w.support, x.1 = z) := by
    intro u v w hnot
    have htr : ∀ {x y : {z : V // p z}} (w0 : G'.Walk x y), t' ∉ w0.support →
        ∃ wG : G.Walk x.1 y.1, wG.support = w0.support.map Subtype.val ∧
          wG.edges = w0.edges.map remapEdge := by
      intro x y w0
      induction w0 with
      | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
      | @cons x y z hxy rest ih =>
        intro hn
        have hxa : x.1 ≠ a := fun h => hn (by simp [show x = t' from Subtype.ext h])
        have hya : y.1 ≠ a := fun h => hn (List.mem_cons_of_mem _ (by rw [← show y = t' from Subtype.ext h]; exact Walk.start_mem_support rest))
        have hxyG : G.Adj x.1 y.1 := by
          rcases hxy with ⟨_, _, hG⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hG
          · exact absurd h1 hxa
          · exact absurd h1 hya
        obtain ⟨wG, hsup, hedg⟩ := ih (fun h => hn (List.mem_cons_of_mem _ h))
        refine ⟨Walk.cons hxyG wG, by simp [hsup], ?_⟩
        simp only [Walk.edges_cons, List.map_cons, hedg, hremap_mk, if_neg hxa, if_neg hya]
    obtain ⟨wG, hsup, hedg⟩ := htr w hnot
    refine ⟨wG, fun hp => Walk.IsPath.mk' (by rw [hsup]; exact hp.support_nodup.map Subtype.val_injective), ?_, fun z => ?_⟩
    · ext e; simp only [Walk.mem_edges_toSubgraph, hedg, List.mem_map, Set.mem_image]
    · simp only [hsup, List.mem_map]
  -- Helper 2: lift a list `R` of pieces avoiding `t'` to `LR` with `edgeUnion LR = remapEdge '' edgeUnion R`!
  have hlift_R : ∀ (R : List (PathPiece G')), (∀ Q ∈ R, t' ∉ Q.walk.support) → PairwiseEdgeDisj R →
      ∃ LR : List (PathPiece G), PairwiseEdgeDisj LR ∧
        edgeUnion LR = remapEdge '' edgeUnion R ∧
        (∀ z : V, endCount LR z = if hz : p z then endCount R ⟨z, hz⟩ else 0) := by
    intro R
    induction R with
    | nil => intro _ _; exact ⟨[], by simp [PairwiseEdgeDisj], by simp [edgeUnion], fun z => by simp [endCount]⟩
    | cons Q T ih =>
      intro hnot hpdR
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpdR
      obtain ⟨wG, hpG, hedgG, _⟩ := hlift_avoid Q.walk (hnot Q List.mem_cons_self)
      let QG : PathPiece G := ⟨Q.fst.1, Q.snd.1, wG, hpG Q.isPath, fun h => Q.ne_ends (Subtype.ext h)⟩
      obtain ⟨LT, hpdLT, huLT, hecLT⟩ := ih (fun X hX => hnot X (List.mem_cons_of_mem _ hX)) hpdR.2
      refine ⟨QG :: LT, ?_, ?_, fun z => ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun X hX => ?_, hpdLT⟩
        rw [Set.disjoint_left]; intro e he1 he2
        rw [hedgG] at he1
        have h2 : e ∈ remapEdge '' edgeUnion T := huLT ▸ Set.mem_iUnion₂.mpr ⟨X, hX, he2⟩
        rcases he1 with ⟨e1, h1', rfl⟩; rcases h2 with ⟨e2, h2', heq⟩
        obtain ⟨Y, hYT, heY⟩ := Set.mem_iUnion₂.mp h2'
        have he1G' : e1 ∈ G'.edgeSet := Walk.edges_subset_edgeSet Q.walk ((Walk.mem_edges_toSubgraph _).mp h1')
        have he2G' : e2 ∈ G'.edgeSet := Walk.edges_subset_edgeSet Y.walk ((Walk.mem_edges_toSubgraph _).mp heY)
        have h12 := hremap_inj he1G' he2G' heq.symm
        exact Set.disjoint_left.mp (hpdR.1 Y hYT) h1' (h12 ▸ heY)
      · rw [edgeUnion_cons, huLT, edgeUnion_cons, Set.image_union]
        change wG.toSubgraph.edgeSet ∪ _ = _; rw [hedgG]
      · rw [endCount_cons_eq, hecLT z]
        by_cases hpz : p z
        · rw [dif_pos hpz, dif_pos hpz, endCount_cons_eq]
          have hiff : (z = QG.fst ∨ z = QG.snd) ↔ (⟨z, hpz⟩ = Q.fst ∨ ⟨z, hpz⟩ = Q.snd) := by
            constructor <;> rintro (h | h)
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (congrArg Subtype.val h)
          rw [if_congr hiff rfl rfl]
        · rw [dif_neg hpz, dif_neg hpz]
          have hne : ¬(z = QG.fst ∨ z = QG.snd) := fun h =>
            h.elim (fun heq => hpz (heq ▸ Q.fst.2)) (fun heq => hpz (heq ▸ Q.snd.2))
          rw [if_neg hne]
  -- Helper 3: `remap_walk_to_t`: ANY simple path `w : G'.Walk u t'` (`u ≠ t'`) lifts to a path
  -- `wG : G.Walk u.1 (if isB then b else c)` with `wG.edgeSet = remapEdge '' w.edgeSet`!
  have hremap_walk : ∀ {u : {z : V // p z}} (w : G'.Walk u t'), w.IsPath → u ≠ t' →
      ∃ (isB : Bool) (nb : {z : V // p z}) (wG : G.Walk u.1 (if isB then b else c)),
        s(t', nb) ∈ w.edges ∧
        (if isB then nb.1 = b₁ ∨ nb.1 = b₂ else nb.1 = c₁ ∨ nb.1 = c₂) ∧
        wG.IsPath ∧
        wG.toSubgraph.edgeSet = remapEdge '' w.toSubgraph.edgeSet ∧
        (∀ z ∈ wG.support, z = (if isB then b else c) ∨
          (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ ∃ x ∈ w.support, x ≠ t' ∧ x.1 = z)) := by
    intro u w hw hune
    have hrev_p : w.reverse.IsPath := hw.reverse
    cases hr : w.reverse with
    | nil => exact absurd rfl hune.symm
    | @cons _ nb _ hadj rest =>
      rw [hr] at hrev_p
      have ht_nrest : t' ∉ rest.support := (List.nodup_cons.mp hrev_p.support_nodup).1
      obtain ⟨restG, hrestG_p, hrestG_e, hrestG_s⟩ := hlift_avoid rest ht_nrest
      have hnb_ext : isExt nb.1 := by
        rcases hadj with ⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd rfl h1
        · exact h2
        · rcases h2 with h | h | h | h
          · exact absurd h hab1_ne
          · exact absurd h hab2_ne
          · exact absurd h hac1_ne
          · exact absurd h hac2_ne
      let isB : Bool := decide (nb.1 = b₁ ∨ nb.1 = b₂)
      have hside : if isB then nb.1 = b₁ ∨ nb.1 = b₂ else nb.1 = c₁ ∨ nb.1 = c₂ := by
        dsimp [isB]; by_cases h : nb.1 = b₁ ∨ nb.1 = b₂
        · simp [h]
        · simp [h]; rcases hnb_ext with h1 | h2 | h3 | h4
          · exact absurd (Or.inl h1) h
          · exact absurd (Or.inr h2) h
          · exact Or.inl h3
          · exact Or.inr h4
      have htnb_adj : G.Adj (if isB then b else c) nb.1 := by
        cases hB : isB
        · rw [hB] at hside; simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
          rcases hside with h | h <;> rw [h]; exact hcc1; exact hcc2
        · rw [hB] at hside; simp only [↓reduceIte] at hside ⊢
          rcases hside with h | h <;> rw [h]; exact hbb1; exact hbb2
      let wG_rev : G.Walk (if isB then b else c) u.1 := Walk.cons htnb_adj restG
      have hnot_tgt : (if isB then b else c) ∉ restG.support := by
        intro hm; obtain ⟨x, _, hx⟩ := (hrestG_s _).mp hm
        cases hB : isB
        · rw [hB] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx; exact x.2.2 hx
        · rw [hB] at hx; simp only [↓reduceIte] at hx; exact x.2.1 hx
      have hwG_rev_p : wG_rev.IsPath := Walk.IsPath.cons (hrestG_p hrev_p.of_cons) hnot_tgt
      refine ⟨isB, nb, wG_rev.reverse, ?_, hside, hwG_rev_p.reverse, ?_, fun z hz => ?_⟩
      · have h1 : s(t', nb) ∈ w.reverse.edges := by rw [hr]; simp
        simpa [Walk.edges_reverse] using h1
      · have he1 : wG_rev.reverse.toSubgraph.edgeSet = insert s((if isB then b else c), nb.1) restG.toSubgraph.edgeSet := by
          ext e; simp only [wG_rev, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse,
            Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
        have he2 : w.toSubgraph.edgeSet = insert s(t', nb) rest.toSubgraph.edgeSet := by
          have : w.toSubgraph.edgeSet = w.reverse.toSubgraph.edgeSet := by ext e; simp
          rw [this, hr]; ext e; simp
        rw [he1, he2, Set.image_insert_eq, hrestG_e]
        have hrem : remapEdge s(t', nb) = s((if isB then b else c), nb.1) := by
          rw [hremap_mk, if_pos rfl]
          cases hB : isB
          · rw [hB] at hside; simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
            rw [if_neg (by
              rintro (h | h) <;> rcases hside with h' | h'
              · exact hb1c1_ne (h.symm.trans h')
              · exact hb1c2_ne (h.symm.trans h')
              · exact hb2c1_ne (h.symm.trans h')
              · exact hb2c2_ne (h.symm.trans h'))]
          · rw [hB] at hside; simp only [↓reduceIte] at hside ⊢; rw [if_pos hside]
        rw [hrem]
      · simp only [wG_rev, Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz_rest
        · exact Or.inl rfl
        · obtain ⟨x, hx_rest, rfl⟩ := (hrestG_s z).mp hz_rest
          have hx_nt : x ≠ t' := fun h => ht_nrest (h ▸ hx_rest)
          have hx_na : x.1 ≠ a := fun h => hx_nt (Subtype.ext h)
          have hx_w : x ∈ w.support := by
            have : x ∈ w.reverse.support := by rw [hr]; exact List.mem_cons_of_mem _ hx_rest
            simpa [Walk.support_reverse] using this
          exact Or.inr ⟨hx_na, x.2.1, x.2.2, x, hx_w, hx_nt, rfl⟩
  -- Helper 4: exact 3-edge disjointness & `remapEdge` disjointness!
  have hremap_disj : ∀ {S1 S2 : Set (Sym2 {z : V // p z})},
      S1 ⊆ G'.edgeSet → S2 ⊆ G'.edgeSet → Disjoint S1 S2 →
      Disjoint (remapEdge '' S1) (remapEdge '' S2) := fun h1 h2 hd => by
    rw [Set.disjoint_left]; rintro e ⟨e1, he1, rfl⟩ ⟨e2, he2, heq⟩
    exact Set.disjoint_left.mp hd he1 ((hremap_inj (h1 he1) (h2 he2) heq.symm) ▸ he2)
  have hremap_disj_T : ∀ (S : Set (Sym2 {z : V // p z})), S ⊆ G'.edgeSet →
      Disjoint (remapEdge '' S) ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := fun S hS => by
    rw [Set.disjoint_left]; rintro e ⟨e', he', rfl⟩ h3
    have hm : remapEdge e' ∈ G.edgeSet \ {s(a, b), s(a, c), s(b, c)} :=
      hremap_image ▸ ⟨e', hS he', rfl⟩
    exact hm.2 h3
  have hG_cover_T : (remapEdge '' G'.edgeSet) ∪ {s(a, b), s(a, c), s(b, c)} = G.edgeSet := by
    rw [hremap_image, Set.sdiff_union_of_subset]
    rintro e (rfl | rfl | rfl)
    · exact hab
    · exact hac
    · exact hbc
  -- Helper 5: Given `L : List (PathPiece G)` with `ec_G(w) = ec'(w)` outside `{a, b, c}`,
  -- and at most one `z_opt : Option V` with `ec_G(z) = 2` inside `{a, b, c}` where `z ∈ B₀ → 2 ≤ (B₀ ∩ {a, b, c}).card`,
  -- conclude `HalfCleanAt G B₀`!
  have hfinish : ∀ (L : List (PathPiece G)) (z_opt : Option V),
      IsPathListDecomp G L →
      (∀ z, z_opt = some z → (z = a ∨ z = b ∨ z = c) ∧ (z ∈ B₀ → 2 ≤ (B₀ ∩ ({a, b, c} : Finset V)).card)) →
      (∀ w : V, endCount L w =
        (if hw : p w ∧ w ≠ a then endCount L' ⟨w, hw.1⟩ else 0) +
        (if some w = z_opt then 2 else 0)) →
      HalfCleanAt G B₀ := by
    intro L z_opt hL hz_spec hec
    refine ⟨L, ⟨hL, ?_, ?_⟩, ?_⟩
    · intro w hodd
      have hwa : w ≠ a := fun h => by rw [h, hda] at hodd; exact absurd hodd (by decide)
      have hwb : w ≠ b := fun h => by rw [h, hdb] at hodd; exact absurd hodd (by decide)
      have hwc : w ≠ c := fun h => by rw [h, hdc] at hodd; exact absurd hodd (by decide)
      have hnz : some w ≠ z_opt := fun h => by
        rcases (hz_spec w h.symm).1 with rfl | rfl | rfl
        · exact hwa rfl
        · exact hwb rfl
        · exact hwc rfl
      rw [hec w, dif_pos ⟨⟨hwb, hwc⟩, hwa⟩, if_neg hnz, add_zero]
      have hd' := hdeg' ⟨w, hwb, hwc⟩; rw [if_neg hwa] at hd'
      exact hcl'.2.1 ⟨w, hwb, hwc⟩ (hd' ▸ hodd)
    · intro w hev
      by_cases hwa : w = a
      · rw [hec w, dif_neg (fun h => h.2 hwa)]; split_ifs <;> simp
      by_cases hwb : w = b
      · rw [hec w, dif_neg (fun h => h.1.1 hwb)]; split_ifs <;> simp
      by_cases hwc : w = c
      · rw [hec w, dif_neg (fun h => h.1.2 hwc)]; split_ifs <;> simp
      have hnz : some w ≠ z_opt := fun h => by
        rcases (hz_spec w h.symm).1 with rfl | rfl | rfl
        · exact hwa rfl
        · exact hwb rfl
        · exact hwc rfl
      rw [hec w, dif_pos ⟨⟨hwb, hwc⟩, hwa⟩, if_neg hnz, add_zero]
      have hd' := hdeg' ⟨w, hwb, hwc⟩; rw [if_neg hwa] at hd'
      exact hcl'.2.2 ⟨w, hwb, hwc⟩ (hd' ▸ hev)
    · have hB0_card : B₀.card = B₀'.card + (B₀ ∩ ({a, b, c} : Finset V)).card := by
        have hdisj : Disjoint (B₀'.image Subtype.val) (B₀ ∩ ({a, b, c} : Finset V)) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz1
          have hua := (Finset.mem_filter.mp hu).2.2
          have h3 := (Finset.mem_inter.mp hz2).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h3
          rcases h3 with h1 | h2 | h3; exact hua h1; exact u.2.1 h2; exact u.2.2 h3
        have hun : B₀'.image Subtype.val ∪ (B₀ ∩ ({a, b, c} : Finset V)) = B₀ := by
          ext z; simp only [B₀', Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨u, ⟨huB, _⟩, rfl⟩ | ⟨hzB, _⟩) <;> assumption
          · intro hzB
            by_cases hza : z = a; exact Or.inr ⟨hzB, Or.inl hza⟩
            by_cases hzb : z = b; exact Or.inr ⟨hzB, Or.inr (Or.inl hzb)⟩
            by_cases hzc : z = c; exact Or.inr ⟨hzB, Or.inr (Or.inr hzc)⟩
            exact Or.inl ⟨⟨z, hzb, hzc⟩, ⟨hzB, hza⟩, rfl⟩
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective] at hc
        omega
      cases hz_eq : z_opt with
      | none =>
        have hS_sub : B₀ ∩ evenSupport G L ⊆ (B₀' ∩ evenSupport G' L').image Subtype.val := by
          intro w hw
          obtain ⟨hwB, hwS⟩ := Finset.mem_inter.mp hw
          have hec_w := hec w; rw [hz_eq, if_neg (by simp), add_zero] at hec_w
          by_cases hpw : p w ∧ w ≠ a
          · rw [dif_pos hpw] at hec_w
            have hd' := hdeg' ⟨w, hpw.1⟩; rw [if_neg hpw.2] at hd'
            exact Finset.mem_image.mpr ⟨⟨w, hpw.1⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB, hpw.2⟩,
              mem_evenSupport.mpr ⟨hd'.symm ▸ (mem_evenSupport.mp hwS).1, hec_w.symm.trans (mem_evenSupport.mp hwS).2⟩⟩, rfl⟩
          · rw [dif_neg hpw] at hec_w; have := (mem_evenSupport.mp hwS).2; omega
        have h1 := Finset.card_le_card hS_sub
        have h2 := Finset.card_image_le (f := Subtype.val) (s := B₀' ∩ evenSupport G' L')
        omega
      | some z =>
        have hS_sub : (B₀ ∩ evenSupport G L).erase z ⊆ (B₀' ∩ evenSupport G' L').image Subtype.val := by
          intro w hw
          obtain ⟨hwz, hwI⟩ := Finset.mem_erase.mp hw
          obtain ⟨hwB, hwS⟩ := Finset.mem_inter.mp hwI
          have hec_w := hec w; rw [hz_eq, if_neg (by simp [hwz]), add_zero] at hec_w
          by_cases hpw : p w ∧ w ≠ a
          · rw [dif_pos hpw] at hec_w
            have hd' := hdeg' ⟨w, hpw.1⟩; rw [if_neg hpw.2] at hd'
            exact Finset.mem_image.mpr ⟨⟨w, hpw.1⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB, hpw.2⟩,
              mem_evenSupport.mpr ⟨hd'.symm ▸ (mem_evenSupport.mp hwS).1, hec_w.symm.trans (mem_evenSupport.mp hwS).2⟩⟩, rfl⟩
          · rw [dif_neg hpw] at hec_w; have := (mem_evenSupport.mp hwS).2; omega
        have h1 := Finset.card_le_card hS_sub
        have h2 := Finset.card_image_le (f := Subtype.val) (s := B₀' ∩ evenSupport G' L')
        by_cases hz_in : z ∈ B₀ ∩ evenSupport G L
        · have hge2 := (hz_spec z hz_eq).2 (Finset.mem_inter.mp hz_in).1
          rw [Finset.card_erase_of_mem hz_in] at h1; omega
        · rw [Finset.erase_eq_of_notMem hz_in] at h1; omega
  -- Helper 6: Given 4 pairwise edge-disjoint walks in `G'` ending at `t'` with their `remap_walk_to_t`
  -- booleans `(s1, s2, s3, s4)` covering all 4 edges at `t'`, exactly TWO of `(s1, s2, s3, s4)` are `true`!
  have htwo_true : ∀ (s1 s2 s3 s4 : Bool) (n1 n2 n3 n4 : {z : V // p z}),
      n1 ≠ n2 → n1 ≠ n3 → n1 ≠ n4 → n2 ≠ n3 → n2 ≠ n4 → n3 ≠ n4 →
      (if s1 then n1.1 = b₁ ∨ n1.1 = b₂ else n1.1 = c₁ ∨ n1.1 = c₂) →
      (if s2 then n2.1 = b₁ ∨ n2.1 = b₂ else n2.1 = c₁ ∨ n2.1 = c₂) →
      (if s3 then n3.1 = b₁ ∨ n3.1 = b₂ else n3.1 = c₁ ∨ n3.1 = c₂) →
      (if s4 then n4.1 = b₁ ∨ n4.1 = b₂ else n4.1 = c₁ ∨ n4.1 = c₂) →
      (if s1 then (1 : ℕ) else 0) + (if s2 then 1 else 0) + (if s3 then 1 else 0) + (if s4 then 1 else 0) = 2 := by
    intro s1 s2 s3 s4 n1 n2 n3 n4 h12 h13 h14 h23 h24 h34 hs1 hs2 hs3 hs4
    have hnot3 : ∀ (x y z : {z : V // p z}) (u v : V),
        x ≠ y → x ≠ z → y ≠ z → (x.1 = u ∨ x.1 = v) → (y.1 = u ∨ y.1 = v) → (z.1 = u ∨ z.1 = v) → False := by
      intro x y z u v hxy hxz hyz hx hy hz
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
      · exact hxy (Subtype.ext (hx.trans hy.symm))
      · exact hxy (Subtype.ext (hx.trans hy.symm))
      · exact hxz (Subtype.ext (hx.trans hz.symm))
      · exact hyz (Subtype.ext (hy.trans hz.symm))
      · exact hyz (Subtype.ext (hy.trans hz.symm))
      · exact hxz (Subtype.ext (hx.trans hz.symm))
      · exact hxy (Subtype.ext (hx.trans hy.symm))
      · exact hxy (Subtype.ext (hx.trans hy.symm))
    cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hs4 ⊢
    all_goals first | rfl | exact absurd (hnot3 n1 n2 n3 _ _ h12 h13 h23 hs1 hs2 hs3) id |
      exact absurd (hnot3 n1 n2 n4 _ _ h12 h14 h24 hs1 hs2 hs4) id |
      exact absurd (hnot3 n1 n3 n4 _ _ h13 h14 h34 hs1 hs3 hs4) id |
      exact absurd (hnot3 n2 n3 n4 _ _ h23 h24 h34 hs2 hs3 hs4) id
  -- Helper 7: `ge2_of_all_in`: if `a, b, c ∈ B₀`, then `2 ≤ (B₀ ∩ {a, b, c}).card` (actually `= 3`)!
  have hge2_2 : ∀ x y : V, x ≠ y → x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
      x ∈ B₀ → y ∈ B₀ → 2 ≤ (B₀ ∩ ({a, b, c} : Finset V)).card := fun x y hxy hx3 hy3 hxB hyB => by
    have hsub : ({x, y} : Finset V) ⊆ B₀ ∩ {a, b, c} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨‹_›, ‹_›⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at hc; exact hc
  -- Now dispatch the 2 branches of `deg4_pieces_at hcl' hdt'`!
  rcases deg4_pieces_at hcl' hdt' with
    ⟨P₁, P₂, R, hperm, ⟨ht1, ht1f, ht1s⟩, ⟨ht2, ht2f, ht2s⟩, hR_nt⟩ |
    ⟨P₀, P₁, P₂, R, hperm, ⟨ht0, ht0f, ht0s⟩, ht1e, ht2e, hR_nt⟩
  · -- **BRANCH 1 (`ec'(t') = 0`): two internal pieces `P₁, P₂` through `t'`!**
    have hpd' : PairwiseEdgeDisj (P₁ :: P₂ :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
    have hpd2 := hpd'.2; rw [List.pairwise_cons] at hpd2
    obtain ⟨LR, hpdR, huR, hecR⟩ := hlift_R R hR_nt hpd2.2
    obtain ⟨A1, B1, hA1f, hA1s, hB1f, hB1s, h1_disj, h1_u, h1_int, h1_sup, _⟩ := split_piece_at_vertex P₁ ht1 ht1f ht1s
    obtain ⟨A2, B2, hA2f, hA2s, hB2f, hB2s, h2_disj, h2_u, h2_int, h2_sup, _⟩ := split_piece_at_vertex P₂ ht2 ht2f ht2s
    let w1a' : G'.Walk A1.fst t' := A1.walk.copy rfl hA1s
    let w1b' : G'.Walk B1.snd t' := B1.walk.reverse.copy rfl hB1f
    let w2a' : G'.Walk A2.fst t' := A2.walk.copy rfl hA2s
    let w2b' : G'.Walk B2.snd t' := B2.walk.reverse.copy rfl hB2f
    have hw1a'_p : w1a'.IsPath := Walk.IsPath.mk' (by simpa [w1a', Walk.support_copy] using A1.isPath.support_nodup)
    have hw1b'_p : w1b'.IsPath := Walk.IsPath.mk' (by simpa [w1b', Walk.support_copy, Walk.support_reverse] using B1.isPath.reverse.support_nodup)
    have hw2a'_p : w2a'.IsPath := Walk.IsPath.mk' (by simpa [w2a', Walk.support_copy] using A2.isPath.support_nodup)
    have hw2b'_p : w2b'.IsPath := Walk.IsPath.mk' (by simpa [w2b', Walk.support_copy, Walk.support_reverse] using B2.isPath.reverse.support_nodup)
    have hw1a'_e : w1a'.toSubgraph.edgeSet = A1.walk.toSubgraph.edgeSet := by
      ext e; simp only [w1a', Walk.mem_edges_toSubgraph, Walk.edges_copy]
    have hw1b'_e : w1b'.toSubgraph.edgeSet = B1.walk.toSubgraph.edgeSet := by
      ext e; simp only [w1b', Walk.mem_edges_toSubgraph, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
    have hw2a'_e : w2a'.toSubgraph.edgeSet = A2.walk.toSubgraph.edgeSet := by
      ext e; simp only [w2a', Walk.mem_edges_toSubgraph, Walk.edges_copy]
    have hw2b'_e : w2b'.toSubgraph.edgeSet = B2.walk.toSubgraph.edgeSet := by
      ext e; simp only [w2b', Walk.mem_edges_toSubgraph, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
    have hw1a'_s : ∀ x, x ∈ w1a'.support ↔ x ∈ A1.walk.support := fun x => by simp [w1a', Walk.support_copy]
    have hw1b'_s : ∀ x, x ∈ w1b'.support ↔ x ∈ B1.walk.support := fun x => by simp [w1b', Walk.support_copy, Walk.support_reverse]
    have hw2a'_s : ∀ x, x ∈ w2a'.support ↔ x ∈ A2.walk.support := fun x => by simp [w2a', Walk.support_copy]
    have hw2b'_s : ∀ x, x ∈ w2b'.support ↔ x ∈ B2.walk.support := fun x => by simp [w2b', Walk.support_copy, Walk.support_reverse]
    obtain ⟨s1a, n1a, w1a, hn1a, hs1a, hw1a_p, hw1a_e, hw1a_sup⟩ := hremap_walk w1a' hw1a'_p (hA1f ▸ ht1f.symm)
    obtain ⟨s1b, n1b, w1b, hn1b, hs1b, hw1b_p, hw1b_e, hw1b_sup⟩ := hremap_walk w1b' hw1b'_p (hB1s ▸ ht1s.symm)
    obtain ⟨s2a, n2a, w2a, hn2a, hs2a, hw2a_p, hw2a_e, hw2a_sup⟩ := hremap_walk w2a' hw2a'_p (hA2f ▸ ht2f.symm)
    obtain ⟨s2b, n2b, w2b, hn2b, hs2b, hw2b_p, hw2b_e, hw2b_sup⟩ := hremap_walk w2b' hw2b'_p (hB2s ▸ ht2s.symm)
    rw [hw1a'_e] at hw1a_e; rw [hw1b'_e] at hw1b_e; rw [hw2a'_e] at hw2a_e; rw [hw2b'_e] at hw2b_e
    have hP12_disj := hpd'.1 P₂ List.mem_cons_self
    have hdisj_1a2a : Disjoint A1.walk.toSubgraph.edgeSet A2.walk.toSubgraph.edgeSet :=
      hP12_disj.mono (h1_u ▸ Set.subset_union_left) (h2_u ▸ Set.subset_union_left)
    have hdisj_1a2b : Disjoint A1.walk.toSubgraph.edgeSet B2.walk.toSubgraph.edgeSet :=
      hP12_disj.mono (h1_u ▸ Set.subset_union_left) (h2_u ▸ Set.subset_union_right)
    have hdisj_1b2a : Disjoint B1.walk.toSubgraph.edgeSet A2.walk.toSubgraph.edgeSet :=
      hP12_disj.mono (h1_u ▸ Set.subset_union_right) (h2_u ▸ Set.subset_union_left)
    have hdisj_1b2b : Disjoint B1.walk.toSubgraph.edgeSet B2.walk.toSubgraph.edgeSet :=
      hP12_disj.mono (h1_u ▸ Set.subset_union_right) (h2_u ▸ Set.subset_union_right)
    have hn_ne : ∀ {W1 W2 : Set (Sym2 {z : V // p z})} {x y : {z : V // p z}},
        Disjoint W1 W2 → s(t', x) ∈ W1 → s(t', y) ∈ W2 → x ≠ y := fun hd h1 h2 heq =>
      Set.disjoint_left.mp hd h1 (heq ▸ h2)
    have hn1a' : s(t', n1a) ∈ A1.walk.toSubgraph.edgeSet := hw1a'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn1a
    have hn1b' : s(t', n1b) ∈ B1.walk.toSubgraph.edgeSet := hw1b'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn1b
    have hn2a' : s(t', n2a) ∈ A2.walk.toSubgraph.edgeSet := hw2a'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn2a
    have hn2b' : s(t', n2b) ∈ B2.walk.toSubgraph.edgeSet := hw2b'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn2b
    have hsum2 := htwo_true s1a s1b s2a s2b n1a n1b n2a n2b
      (hn_ne h1_disj hn1a' hn1b') (hn_ne hdisj_1a2a hn1a' hn2a') (hn_ne hdisj_1a2b hn1a' hn2b')
      (hn_ne hdisj_1b2a hn1b' hn2a') (hn_ne hdisj_1b2b hn1b' hn2b') (hn_ne h2_disj hn2a' hn2b')
      hs1a hs1b hs2a hs2b
    -- Subsets of `G'.edgeSet` for `hremap_disj`!
    have hA1_G' : A1.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet A1.walk ((Walk.mem_edges_toSubgraph _).mp he)
    have hB1_G' : B1.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet B1.walk ((Walk.mem_edges_toSubgraph _).mp he)
    have hA2_G' : A2.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet A2.walk ((Walk.mem_edges_toSubgraph _).mp he)
    have hB2_G' : B2.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet B2.walk ((Walk.mem_edges_toSubgraph _).mp he)
    have hR_G' : edgeUnion R ⊆ G'.edgeSet := by
      intro e he; obtain ⟨Q, _, heQ⟩ := Set.mem_iUnion₂.mp he; exact Walk.edges_subset_edgeSet Q.walk ((Walk.mem_edges_toSubgraph _).mp heQ)
    have hU_G' : A1.walk.toSubgraph.edgeSet ∪ B1.walk.toSubgraph.edgeSet ∪
        A2.walk.toSubgraph.edgeSet ∪ B2.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
      have h0 : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
        have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2
        rw [edgeUnion_cons, edgeUnion_cons] at this; rw [Set.union_assoc]; exact this
      rw [← h1_u, ← h2_u] at h0; rw [← h0]; ac_rfl
    have hdisj_R_A1 : Disjoint (edgeUnion R) A1.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hR hA; obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp hR
      exact Set.disjoint_left.mp (hpd'.1 Q (List.mem_cons_of_mem _ hQR)) (h1_u ▸ Or.inl hA) heQ
    have hdisj_R_B1 : Disjoint (edgeUnion R) B1.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hR hB; obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp hR
      exact Set.disjoint_left.mp (hpd'.1 Q (List.mem_cons_of_mem _ hQR)) (h1_u ▸ Or.inr hB) heQ
    have hdisj_R_A2 : Disjoint (edgeUnion R) A2.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hR hA; obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp hR
      exact Set.disjoint_left.mp (hpd2.1 Q hQR) (h2_u ▸ Or.inl hA) heQ
    have hdisj_R_B2 : Disjoint (edgeUnion R) B2.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hR hB; obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp hR
      exact Set.disjoint_left.mp (hpd2.1 Q hQR) (h2_u ▸ Or.inr hB) heQ
    -- Endpoint count helper for `P₁, P₂, R`:
    have hec_P12R : ∀ w : V,
        endCount LR w + (if w = A1.fst.1 ∨ w = B1.snd.1 then 1 else 0) +
          (if w = A2.fst.1 ∨ w = B2.snd.1 then 1 else 0) =
        if hw : p w ∧ w ≠ a then endCount L' ⟨w, hw.1⟩ else 0 := by
      intro w; rw [hecR w]
      by_cases hpw : p w
      · by_cases hwa : w = a
        · rw [dif_pos hpw, dif_neg (fun h => h.2 hwa)]
          have hwt : (⟨w, hpw⟩ : {z : V // p z}) = t' := Subtype.ext hwa
          have hR0 : endCount R ⟨w, hpw⟩ = 0 := by
            by_contra hpos; obtain ⟨Q, _, hpQ, hQe⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount R ⟨w, hpw⟩)
            have hQ_R : Q ∈ R := hpQ.symm.subset (by simp)
            exact hR_nt Q hQ_R (by rw [← hwt]; rcases hQe with h | h; rw [h]; exact Walk.start_mem_support Q.walk; rw [h]; exact Walk.end_mem_support Q.walk)
          have h1n : ¬(w = A1.fst.1 ∨ w = B1.snd.1) := fun h => by
            rw [hA1f, hB1s] at h; rcases h with h | h
            · exact ht1f (Subtype.ext (hwa.symm.trans h))
            · exact ht1s (Subtype.ext (hwa.symm.trans h))
          have h2n : ¬(w = A2.fst.1 ∨ w = B2.snd.1) := fun h => by
            rw [hA2f, hB2s] at h; rcases h with h | h
            · exact ht2f (Subtype.ext (hwa.symm.trans h))
            · exact ht2s (Subtype.ext (hwa.symm.trans h))
          rw [hR0, if_neg h1n, if_neg h2n]
        · rw [dif_pos hpw, dif_pos ⟨hpw, hwa⟩, endCount_of_perm hperm, endCount_cons_eq, endCount_cons_eq]
          have hiff1 : (w = A1.fst.1 ∨ w = B1.snd.1) ↔ (⟨w, hpw⟩ = P₁.fst ∨ ⟨w, hpw⟩ = P₁.snd) := by
            rw [hA1f, hB1s]; constructor <;> rintro (h | h)
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (congrArg Subtype.val h)
          have hiff2 : (w = A2.fst.1 ∨ w = B2.snd.1) ↔ (⟨w, hpw⟩ = P₂.fst ∨ ⟨w, hpw⟩ = P₂.snd) := by
            rw [hA2f, hB2s]; constructor <;> rintro (h | h)
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (congrArg Subtype.val h)
          rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]; omega
      · rw [dif_neg hpw, dif_neg (fun h => hpw h.1)]
        have h1n : ¬(w = A1.fst.1 ∨ w = B1.snd.1) := fun h => h.elim (fun e => hpw (e ▸ A1.fst.2)) (fun e => hpw (e ▸ B1.snd.2))
        have h2n : ¬(w = A2.fst.1 ∨ w = B2.snd.1) := fun h => h.elim (fun e => hpw (e ▸ A2.fst.2)) (fun e => hpw (e ▸ B2.snd.2))
        rw [if_neg h1n, if_neg h2n]
    -- Helper: unmixed `(2, 0)` joiner when `wX1, wX2` end at `x`, `wY1, wY2` end at `y` (`{x, y} = {b, c}`)!
    have hunmixed_20 : ∀ (x y : V) (hax : G.Adj a x) (hay : G.Adj a y) (hxy : G.Adj x y),
        (x = b ∧ y = c) ∨ (x = c ∧ y = b) →
        ∀ (p1 p2 q1 q2 : V) (SX1 SX2 SY1 SY2 : Set (Sym2 {z : V // p z}))
          (wX1 : G.Walk p1 x) (wX2 : G.Walk p2 x) (wY1 : G.Walk q1 y) (wY2 : G.Walk q2 y),
        p1 ≠ p2 → q1 ≠ q2 →
        (p1 ≠ a ∧ p1 ≠ b ∧ p1 ≠ c) → (p2 ≠ a ∧ p2 ≠ b ∧ p2 ≠ c) →
        (q1 ≠ a ∧ q1 ≠ b ∧ q1 ≠ c) → (q2 ≠ a ∧ q2 ≠ b ∧ q2 ≠ c) →
        wX1.IsPath → wX2.IsPath → wY1.IsPath → wY2.IsPath →
        (∀ z ∈ wX1.support, z = x ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) →
        (∀ z ∈ wX2.support, z = x ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) →
        (∀ z ∈ wY1.support, z = y ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) →
        (∀ z ∈ wY2.support, z = y ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) →
        (∀ z, z ∈ wY1.support → z ∈ wY2.support → z = y) →
        SX1 ⊆ G'.edgeSet → SX2 ⊆ G'.edgeSet → SY1 ⊆ G'.edgeSet → SY2 ⊆ G'.edgeSet →
        Disjoint SX1 SX2 → Disjoint SX1 SY1 → Disjoint SX1 SY2 → Disjoint SX2 SY1 → Disjoint SX2 SY2 → Disjoint SY1 SY2 →
        Disjoint (edgeUnion R) SX1 → Disjoint (edgeUnion R) SX2 → Disjoint (edgeUnion R) SY1 → Disjoint (edgeUnion R) SY2 →
        SX1 ∪ SX2 ∪ SY1 ∪ SY2 ∪ edgeUnion R = G'.edgeSet →
        wX1.toSubgraph.edgeSet = remapEdge '' SX1 →
        wX2.toSubgraph.edgeSet = remapEdge '' SX2 →
        wY1.toSubgraph.edgeSet = remapEdge '' SY1 →
        wY2.toSubgraph.edgeSet = remapEdge '' SY2 →
        (∀ w : V, endCount LR w + (if w = p1 ∨ w = p2 then 1 else 0) + (if w = q1 ∨ w = q2 then 1 else 0) =
          if hw : p w ∧ w ≠ a then endCount L' ⟨w, hw.1⟩ else 0) →
        (∃ z : V, (z = a ∨ z = y) ∧ (z ∈ B₀ → 2 ≤ (B₀ ∩ ({a, b, c} : Finset V)).card)) →
        HalfCleanAt G B₀ := by
      intro x y hax hay hxy hxy_bc p1 p2 q1 q2 SX1 SX2 SY1 SY2 wX1 wX2 wY1 wY2
        hp12 hq12 hp13 hp23 hq13 hq23 hwX1 hwX2 hwY1 hwY2 hsX1 hsX2 hsY1 hsY2 hintY
        hSX1 hSX2 hSY1 hSY2 hd12 hd13 hd14 hd23 hd24 hd34 hR1 hR2 hR3 hR4 hU4
        heX1 heX2 heY1 heY2 hec4 ⟨z, hz_ay, hz_B0⟩
      have hT3_eq : ({s(x, y), s(y, a), s(x, a)} : Set (Sym2 V)) = {s(a, b), s(a, c), s(b, c)} := by
        ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · constructor <;> rintro (rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
        · constructor <;> rintro (rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
      have hxa_ne : x ≠ a := hax.ne.symm; have hya_ne : y ≠ a := hay.ne.symm; have hxy_ne : x ≠ y := hxy.ne
      -- Build the 2 tails `T1, T2 : x ⇝ z` covering `{s(a, b), s(a, c), s(b, c)}`!
      have hex_T : ∃ (T1 T2 : G.Walk x z), T1.IsPath ∧ T2.IsPath ∧ x ≠ z ∧
          (∀ w ∈ T1.support, w = a ∨ w = b ∨ w = c) ∧ (∀ w ∈ T2.support, w = a ∨ w = b ∨ w = c) ∧
          Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet ∧
          T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet = {s(a, b), s(a, c), s(b, c)} := by
        rcases hz_ay with hza | hzy
        · subst z
          let T1 : G.Walk x a := Walk.cons hxy (Walk.cons hay.symm Walk.nil)
          let T2 : G.Walk x a := Walk.cons hax.symm Walk.nil
          have hT1e : T1.toSubgraph.edgeSet = {s(x, y), s(y, a)} := by
            ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
              List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
          have hT2e : T2.toSubgraph.edgeSet = {s(x, a)} := by ext e; simp [T2]
          refine ⟨T1, T2, Walk.IsPath.mk' (by simp [T1, hxy_ne, hxa_ne, hya_ne]),
            Walk.IsPath.mk' (by simp [T2, hxa_ne]), hxa_ne,
            fun w hw => by
              simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl | rfl <;> simp,
            fun w hw => by
              simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl <;> simp,
            by rw [hT1e, hT2e, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
               (simp only [Set.mem_singleton_iff] at h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
               first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›,
            by rw [hT1e, hT2e, ← hT3_eq]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
               constructor <;> [rintro ((rfl | rfl) | rfl); rintro (rfl | rfl | rfl)] <;> simp⟩
        · subst z
          let T1 : G.Walk x y := Walk.cons hax.symm (Walk.cons hay Walk.nil)
          let T2 : G.Walk x y := Walk.cons hxy Walk.nil
          have hT1e : T1.toSubgraph.edgeSet = {s(x, a), s(a, y)} := by
            ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
              List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
          have hT2e : T2.toSubgraph.edgeSet = {s(x, y)} := by ext e; simp [T2]
          refine ⟨T1, T2, Walk.IsPath.mk' (by simp [T1, hxa_ne, hxy_ne, hya_ne.symm]),
            Walk.IsPath.mk' (by simp [T2, hxy_ne]), hxy_ne,
            fun w hw => by
              simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl | rfl <;> simp,
            fun w hw => by
              simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl <;> simp,
            by rw [hT1e, hT2e, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
               (simp only [Set.mem_singleton_iff] at h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
               first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›,
            by rw [hT1e, hT2e, ← hT3_eq]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
               constructor
               · rintro ((rfl | rfl) | rfl) <;> simp [Sym2.eq_swap]
               · rintro (rfl | rfl | rfl) <;> simp [Sym2.eq_swap]⟩
      obtain ⟨T1, T2, hT1p, hT2p, hxz, hT1s, hT2s, hT12d, hT12u⟩ := hex_T
      obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail wX1 hwX1 T1 hT1p hxz (fun w h1 h2 => by
        rcases hsX1 w h1 with rfl | ⟨ha, hb, hc⟩
        · rfl
        · rcases hT1s w h2 with rfl | rfl | rfl; exact absurd rfl ha; exact absurd rfl hb; exact absurd rfl hc)
      obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail wX2 hwX2 T2 hT2p hxz (fun w h1 h2 => by
        rcases hsX2 w h1 with rfl | ⟨ha, hb, hc⟩
        · rfl
        · rcases hT2s w h2 with rfl | rfl | rfl; exact absurd rfl ha; exact absurd rfl hb; exact absurd rfl hc)
      obtain ⟨M3, hM3f, hM3s, hM3e, _⟩ := join_walks_at_end wY1 hwY1 wY2 hwY2 hq12 hintY
      have hT1_d : ∀ S, S ⊆ G'.edgeSet → Disjoint (remapEdge '' S) T1.toSubgraph.edgeSet := fun S hS =>
        (hremap_disj_T S hS).mono Set.Subset.rfl (hT12u ▸ Set.subset_union_left)
      have hT2_d : ∀ S, S ⊆ G'.edgeSet → Disjoint (remapEdge '' S) T2.toSubgraph.edgeSet := fun S hS =>
        (hremap_disj_T S hS).mono Set.Subset.rfl (hT12u ▸ Set.subset_union_right)
      have hSY12_G' : SY1 ∪ SY2 ⊆ G'.edgeSet := Set.union_subset hSY1 hSY2
      refine hfinish (M1 :: M2 :: M3 :: LR) (some z) ⟨?_, ?_⟩ ?_ ?_
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, ?_⟩
        · rcases List.mem_cons.mp hQ with rfl | hQ
          · rw [hM1e, hM2e, heX1, heX2, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
            exact ⟨⟨hremap_disj hSX1 hSX2 hd12, hT2_d SX1 hSX1⟩, ⟨(hT1_d SX2 hSX2).symm, hT12d⟩⟩
          rcases List.mem_cons.mp hQ with rfl | hQR
          · rw [hM1e, hM3e, heX1, heY1, heY2, ← Set.image_union, Set.disjoint_union_left]
            exact ⟨hremap_disj hSX1 hSY12_G' (Set.disjoint_union_right.mpr ⟨hd13, hd14⟩), (hT1_d _ hSY12_G').symm⟩
          · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
            rw [hM1e, heX1, Set.disjoint_union_left]
            exact ⟨(hremap_disj hR_G' hSX1 hR1).symm.mono Set.Subset.rfl hQsub, (hT1_d _ hR_G').symm.mono Set.Subset.rfl hQsub⟩
        · rw [List.pairwise_cons]
          refine ⟨fun Q hQ => ?_, ?_⟩
          · rcases List.mem_cons.mp hQ with rfl | hQR
            · rw [hM2e, hM3e, heX2, heY1, heY2, ← Set.image_union, Set.disjoint_union_left]
              exact ⟨hremap_disj hSX2 hSY12_G' (Set.disjoint_union_right.mpr ⟨hd23, hd24⟩), (hT2_d _ hSY12_G').symm⟩
            · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
              rw [hM2e, heX2, Set.disjoint_union_left]
              exact ⟨(hremap_disj hR_G' hSX2 hR2).symm.mono Set.Subset.rfl hQsub, (hT2_d _ hR_G').symm.mono Set.Subset.rfl hQsub⟩
          · rw [List.pairwise_cons]
            refine ⟨fun Q hQR => ?_, hpdR⟩
            have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
            rw [hM3e, heY1, heY2, ← Set.image_union]
            exact (hremap_disj hR_G' hSY12_G' (Set.disjoint_union_right.mpr ⟨hR3, hR4⟩)).symm.mono Set.Subset.rfl hQsub
      · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, hM3e, heX1, heX2, heY1, heY2, huR]
        rw [← hG_cover_T, ← hU4, ← hT12u]
        simp only [Set.image_union]; ac_rfl
      · intro w hw; injection hw with hw; subst hw
        refine ⟨?_, hz_B0⟩
        rcases hz_ay with rfl | rfl
        · exact Or.inl rfl
        · rcases hxy_bc with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)
      · intro w
        rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hM2f, hM2s, hM3f, hM3s, ← hec4 w]
        have hp1z : p1 ≠ z := fun h => by
          rcases hz_ay with rfl | rfl; exact hp13.1 h
          rcases hxy_bc with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hp13.2.2 h; exact hp13.2.1 h
        have hp2z : p2 ≠ z := fun h => by
          rcases hz_ay with rfl | rfl; exact hp23.1 h
          rcases hxy_bc with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hp23.2.2 h; exact hp23.2.1 h
        have h1 : (if w = p1 ∨ w = z then (1 : ℕ) else 0) + (if w = p2 ∨ w = z then 1 else 0) =
            (if w = p1 ∨ w = p2 then 1 else 0) + (if some w = some z then 2 else 0) := by
          by_cases hA : w = p1
          · subst hA; simp [hp12, hp1z]
          · by_cases hB : w = p2
            · subst hB; simp [hA, hp2z]
            · by_cases hz : w = z
              · subst hz; simp [hA, hB]
              · simp [hA, hB, hz]
        omega
    -- Now split `(s1a, s1b)` into Unmixed (`s1a = s1b`) vs Mixed (`s1a ≠ s1b`)!
    have hP1f_3 : A1.fst.1 ≠ a ∧ A1.fst.1 ≠ b ∧ A1.fst.1 ≠ c :=
      ⟨fun h => ht1f (Subtype.ext (hA1f ▸ h.symm)), A1.fst.2.1, A1.fst.2.2⟩
    have hP1s_3 : B1.snd.1 ≠ a ∧ B1.snd.1 ≠ b ∧ B1.snd.1 ≠ c :=
      ⟨fun h => ht1s (Subtype.ext (hB1s ▸ h.symm)), B1.snd.2.1, B1.snd.2.2⟩
    have hP2f_3 : A2.fst.1 ≠ a ∧ A2.fst.1 ≠ b ∧ A2.fst.1 ≠ c :=
      ⟨fun h => ht2f (Subtype.ext (hA2f ▸ h.symm)), A2.fst.2.1, A2.fst.2.2⟩
    have hP2s_3 : B2.snd.1 ≠ a ∧ B2.snd.1 ≠ b ∧ B2.snd.1 ≠ c :=
      ⟨fun h => ht2s (Subtype.ext (hB2s ▸ h.symm)), B2.snd.2.1, B2.snd.2.2⟩
    have hp12_ne : A1.fst.1 ≠ B1.snd.1 := fun h => P₁.ne_ends (Subtype.ext (hA1f ▸ hB1s ▸ h))
    have hq12_ne : A2.fst.1 ≠ B2.snd.1 := fun h => P₂.ne_ends (Subtype.ext (hA2f ▸ hB2s ▸ h))
    have h1_disj_v : ∀ z, z ∈ w1a.support → z ∈ w1b.support → z = (if s1a then b else c) := by
      intro z hz1 hz2
      rcases hw1a_sup z hz1 with h | ⟨ha, hb, hc, x1, hx1, hx1t, rfl⟩
      · exact h
      · rcases hw1b_sup x1.1 hz2 with h | ⟨_, _, _, x2, hx2, _, hx12⟩
        · exfalso; cases s1b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
          · exact hc h
          · exact hb h
        · have hx_eq : x1 = x2 := Subtype.ext hx12.symm
          exact absurd (h1_int x1 ((hw1a'_s x1).mp hx1) ((hw1b'_s x1).mp (hx_eq ▸ hx2))) hx1t
    have h2_disj_v : ∀ z, z ∈ w2a.support → z ∈ w2b.support → z = (if s2a then b else c) := by
      intro z hz1 hz2
      rcases hw2a_sup z hz1 with h | ⟨ha, hb, hc, x1, hx1, hx1t, rfl⟩
      · exact h
      · rcases hw2b_sup x1.1 hz2 with h | ⟨_, _, _, x2, hx2, _, hx12⟩
        · exfalso; cases s2b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
          · exact hc h
          · exact hb h
        · have hx_eq : x1 = x2 := Subtype.ext hx12.symm
          exact absurd (h2_int x1 ((hw2a'_s x1).mp hx1) ((hw2b'_s x1).mp (hx_eq ▸ hx2))) hx1t
    have hcast_b : ∀ {u : V} {fl : Bool} (w : G.Walk u (if fl then b else c)), fl = true →
        ∃ w' : G.Walk u b, (w.IsPath → w'.IsPath) ∧ w'.toSubgraph.edgeSet = w.toSubgraph.edgeSet ∧
          (∀ z, z ∈ w'.support ↔ z ∈ w.support) := by
      intro u fl w hfl; subst hfl; exact ⟨w, id, rfl, fun _ => Iff.rfl⟩
    have hcast_c : ∀ {u : V} {fl : Bool} (w : G.Walk u (if fl then b else c)), fl = false →
        ∃ w' : G.Walk u c, (w.IsPath → w'.IsPath) ∧ w'.toSubgraph.edgeSet = w.toSubgraph.edgeSet ∧
          (∀ z, z ∈ w'.support ↔ z ∈ w.support) := by
      intro u fl w hfl; subst hfl; exact ⟨w, id, rfl, fun _ => Iff.rfl⟩
    by_cases hunm : s1a = s1b
    · -- Unmixed! `s2a = s2b = !s1a`!
      have hs2_eq : s2a = !s1a ∧ s2b = !s1a := by cases s1a <;> cases s1b <;> cases s2a <;> cases s2b <;> simp at hsum2 hunm ⊢
      have hz_pick : ∃ z : V, (z = a ∨ z = c) ∧ (z ∈ B₀ → 2 ≤ (B₀ ∩ ({a, b, c} : Finset V)).card) := by
        by_cases ha_nB : a ∉ B₀
        · exact ⟨a, Or.inl rfl, fun h => absurd h ha_nB⟩
        · by_cases hc_nB : c ∉ B₀
          · exact ⟨c, Or.inr rfl, fun h => absurd h hc_nB⟩
          · exact ⟨a, Or.inl rfl, fun _ => hge2_2 a c hac_ne (by simp) (by simp) (not_not.mp ha_nB) (not_not.mp hc_nB)⟩
      cases hs1 : s1a
      · rw [hs1] at hunm hs2_eq
        obtain ⟨u2a, hu2a_p, hu2a_e, hu2a_s⟩ := hcast_b w2a hs2_eq.1
        obtain ⟨u2b, hu2b_p, hu2b_e, hu2b_s⟩ := hcast_b w2b hs2_eq.2
        obtain ⟨u1a, hu1a_p, hu1a_e, hu1a_s⟩ := hcast_c w1a hs1
        obtain ⟨u1b, hu1b_p, hu1b_e, hu1b_s⟩ := hcast_c w1b hunm.symm
        exact hunmixed_20 b c hab hac hbc (Or.inl ⟨rfl, rfl⟩) A2.fst.1 B2.snd.1 A1.fst.1 B1.snd.1
          A2.walk.toSubgraph.edgeSet B2.walk.toSubgraph.edgeSet A1.walk.toSubgraph.edgeSet B1.walk.toSubgraph.edgeSet
          u2a u2b u1a u1b hq12_ne hp12_ne hP2f_3 hP2s_3 hP1f_3 hP1s_3
          (hu2a_p hw2a_p) (hu2b_p hw2b_p) (hu1a_p hw1a_p) (hu1b_p hw1b_p)
          (fun z hz => by have h := hw2a_sup z ((hu2a_s z).mp hz); rw [hs2_eq.1] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z hz => by have h := hw2b_sup z ((hu2b_s z).mp hz); rw [hs2_eq.2] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z hz => by have h := hw1a_sup z ((hu1a_s z).mp hz); rw [hs1] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z hz => by have h := hw1b_sup z ((hu1b_s z).mp hz); rw [hunm.symm] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z h1 h2 => by have h := h1_disj_v z ((hu1a_s z).mp h1) ((hu1b_s z).mp h2); rw [hs1] at h; exact h)
          hA2_G' hB2_G' hA1_G' hB1_G' h2_disj hdisj_1a2a.symm hdisj_1b2a.symm hdisj_1a2b.symm hdisj_1b2b.symm h1_disj
          hdisj_R_A2 hdisj_R_B2 hdisj_R_A1 hdisj_R_B1 (by rw [← hU_G']; ac_rfl)
          (hu2a_e.trans hw2a_e) (hu2b_e.trans hw2b_e) (hu1a_e.trans hw1a_e) (hu1b_e.trans hw1b_e)
          (fun w => by have := hec_P12R w; omega) hz_pick
      · rw [hs1] at hunm hs2_eq
        obtain ⟨u1a, hu1a_p, hu1a_e, hu1a_s⟩ := hcast_b w1a hs1
        obtain ⟨u1b, hu1b_p, hu1b_e, hu1b_s⟩ := hcast_b w1b hunm.symm
        obtain ⟨u2a, hu2a_p, hu2a_e, hu2a_s⟩ := hcast_c w2a hs2_eq.1
        obtain ⟨u2b, hu2b_p, hu2b_e, hu2b_s⟩ := hcast_c w2b hs2_eq.2
        exact hunmixed_20 b c hab hac hbc (Or.inl ⟨rfl, rfl⟩) A1.fst.1 B1.snd.1 A2.fst.1 B2.snd.1
          A1.walk.toSubgraph.edgeSet B1.walk.toSubgraph.edgeSet A2.walk.toSubgraph.edgeSet B2.walk.toSubgraph.edgeSet
          u1a u1b u2a u2b hp12_ne hq12_ne hP1f_3 hP1s_3 hP2f_3 hP2s_3
          (hu1a_p hw1a_p) (hu1b_p hw1b_p) (hu2a_p hw2a_p) (hu2b_p hw2b_p)
          (fun z hz => by have h := hw1a_sup z ((hu1a_s z).mp hz); rw [hs1] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z hz => by have h := hw1b_sup z ((hu1b_s z).mp hz); rw [hunm.symm] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z hz => by have h := hw2a_sup z ((hu2a_s z).mp hz); rw [hs2_eq.1] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z hz => by have h := hw2b_sup z ((hu2b_s z).mp hz); rw [hs2_eq.2] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z h1 h2 => by have h := h2_disj_v z ((hu2a_s z).mp h1) ((hu2b_s z).mp h2); rw [hs2_eq.1] at h; exact h)
          hA1_G' hB1_G' hA2_G' hB2_G' h1_disj hdisj_1a2a hdisj_1a2b hdisj_1b2a hdisj_1b2b h2_disj
          hdisj_R_A1 hdisj_R_B1 hdisj_R_A2 hdisj_R_B2 hU_G'
          (hu1a_e.trans hw1a_e) (hu1b_e.trans hw1b_e) (hu2a_e.trans hw2a_e) (hu2b_e.trans hw2b_e)
          hec_P12R hz_pick
    · -- **Mixed `(2, 0)`:** `s1a ≠ s1b` and `s2a ≠ s2b` → ZERO endpoints in `{a, b, c}` (`z_opt = none`)!
      have hs2_ne : s2a ≠ s2b := by cases s1a <;> cases s1b <;> cases s2a <;> cases s2b <;> simp at hsum2 hunm ⊢
      -- Orient each of `P₁, P₂` into `(w_b : p ⇝ b, w_c : q ⇝ c)`!
      have horient1 : ∃ (p1 q1 : V) (wb : G.Walk p1 b) (wc : G.Walk q1 c),
          ((p1 = A1.fst.1 ∧ q1 = B1.snd.1) ∨ (p1 = B1.snd.1 ∧ q1 = A1.fst.1)) ∧
          wb.IsPath ∧ wc.IsPath ∧
          (∀ z ∈ wb.support, z = b ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) ∧
          (∀ z ∈ wc.support, z = c ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) ∧
          (∀ z, z ∈ wb.support → z ∉ wc.support) ∧
          wb.toSubgraph.edgeSet ∪ wc.toSubgraph.edgeSet = remapEdge '' P₁.walk.toSubgraph.edgeSet := by
        cases hs1 : s1a
        · have hs1b' : s1b = true := by cases s1b; exact absurd hs1 hunm; rfl
          obtain ⟨ub, hub_p, hub_e, hub_s⟩ := hcast_b w1b hs1b'
          obtain ⟨uc, huc_p, huc_e, huc_s⟩ := hcast_c w1a hs1
          refine ⟨B1.snd.1, A1.fst.1, ub, uc, Or.inr ⟨rfl, rfl⟩, hub_p hw1b_p, huc_p hw1a_p,
            fun z hz => by have h := hw1b_sup z ((hub_s z).mp hz); rw [hs1b'] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z hz => by have h := hw1a_sup z ((huc_s z).mp hz); rw [hs1] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z h1 h2 => by
              have h := h1_disj_v z ((huc_s z).mp h2) ((hub_s z).mp h1); rw [hs1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hb := hw1b_sup z ((hub_s z).mp h1); rw [hs1b'] at hb; simp only [↓reduceIte] at hb
              rcases hb with hb | ⟨_, _, hc, _⟩; exact hbc_ne (hb.symm.trans h); exact hc h,
            by rw [hub_e, huc_e, hw1b_e, hw1a_e, ← Set.image_union, Set.union_comm, h1_u]⟩
        · have hs1b' : s1b = false := by cases s1b; rfl; exact absurd hs1 hunm
          obtain ⟨ub, hub_p, hub_e, hub_s⟩ := hcast_b w1a hs1
          obtain ⟨uc, huc_p, huc_e, huc_s⟩ := hcast_c w1b hs1b'
          refine ⟨A1.fst.1, B1.snd.1, ub, uc, Or.inl ⟨rfl, rfl⟩, hub_p hw1a_p, huc_p hw1b_p,
            fun z hz => by have h := hw1a_sup z ((hub_s z).mp hz); rw [hs1] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z hz => by have h := hw1b_sup z ((huc_s z).mp hz); rw [hs1b'] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z h1 h2 => by
              have h := h1_disj_v z ((hub_s z).mp h1) ((huc_s z).mp h2); rw [hs1] at h; simp only [↓reduceIte] at h
              have hc := hw1b_sup z ((huc_s z).mp h2); rw [hs1b'] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
              rcases hc with hc | ⟨_, hb, _⟩; exact hbc_ne.symm (hc.symm.trans h); exact hb h,
            by rw [hub_e, huc_e, hw1a_e, hw1b_e, ← Set.image_union, h1_u]⟩
      have horient2 : ∃ (p2 q2 : V) (wb : G.Walk p2 b) (wc : G.Walk q2 c),
          ((p2 = A2.fst.1 ∧ q2 = B2.snd.1) ∨ (p2 = B2.snd.1 ∧ q2 = A2.fst.1)) ∧
          wb.IsPath ∧ wc.IsPath ∧
          (∀ z ∈ wb.support, z = b ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) ∧
          (∀ z ∈ wc.support, z = c ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) ∧
          (∀ z, z ∈ wb.support → z ∉ wc.support) ∧
          wb.toSubgraph.edgeSet ∪ wc.toSubgraph.edgeSet = remapEdge '' P₂.walk.toSubgraph.edgeSet := by
        cases hs2 : s2a
        · have hs2b' : s2b = true := by cases s2b; exact absurd hs2 hs2_ne; rfl
          obtain ⟨ub, hub_p, hub_e, hub_s⟩ := hcast_b w2b hs2b'
          obtain ⟨uc, huc_p, huc_e, huc_s⟩ := hcast_c w2a hs2
          refine ⟨B2.snd.1, A2.fst.1, ub, uc, Or.inr ⟨rfl, rfl⟩, hub_p hw2b_p, huc_p hw2a_p,
            fun z hz => by have h := hw2b_sup z ((hub_s z).mp hz); rw [hs2b'] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z hz => by have h := hw2a_sup z ((huc_s z).mp hz); rw [hs2] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z h1 h2 => by
              have h := h2_disj_v z ((huc_s z).mp h2) ((hub_s z).mp h1); rw [hs2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hb := hw2b_sup z ((hub_s z).mp h1); rw [hs2b'] at hb; simp only [↓reduceIte] at hb
              rcases hb with hb | ⟨_, _, hc, _⟩; exact hbc_ne (hb.symm.trans h); exact hc h,
            by rw [hub_e, huc_e, hw2b_e, hw2a_e, ← Set.image_union, Set.union_comm, h2_u]⟩
        · have hs2b' : s2b = false := by cases s2b; rfl; exact absurd hs2 hs2_ne
          obtain ⟨ub, hub_p, hub_e, hub_s⟩ := hcast_b w2a hs2
          obtain ⟨uc, huc_p, huc_e, huc_s⟩ := hcast_c w2b hs2b'
          refine ⟨A2.fst.1, B2.snd.1, ub, uc, Or.inl ⟨rfl, rfl⟩, hub_p hw2a_p, huc_p hw2b_p,
            fun z hz => by have h := hw2a_sup z ((hub_s z).mp hz); rw [hs2] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z hz => by have h := hw2b_sup z ((huc_s z).mp hz); rw [hs2b'] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z h1 h2 => by
              have h := h2_disj_v z ((hub_s z).mp h1) ((huc_s z).mp h2); rw [hs2] at h; simp only [↓reduceIte] at h
              have hc := hw2b_sup z ((huc_s z).mp h2); rw [hs2b'] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
              rcases hc with hc | ⟨_, hb, _⟩; exact hbc_ne.symm (hc.symm.trans h); exact hb h,
            by rw [hub_e, huc_e, hw2a_e, hw2b_e, ← Set.image_union, h2_u]⟩
      obtain ⟨p1, q1, w1bG, w1cG, hp1q1, hw1bG, hw1cG, hs1bG, hs1cG, hd1G, he1G⟩ := horient1
      obtain ⟨p2, q2, w2bG, w2cG, hp2q2, hw2bG, hw2cG, hs2bG, hs2cG, hd2G, he2G⟩ := horient2
      let mid1 : G.Walk b c := Walk.cons hab.symm (Walk.cons hac Walk.nil)
      let mid2 : G.Walk b c := Walk.cons hbc Walk.nil
      have hmid1_p : mid1.IsPath := Walk.IsPath.mk' (by simp [mid1, hab_ne.symm, hbc_ne, hac_ne])
      have hmid2_p : mid2.IsPath := Walk.IsPath.mk' (by simp [mid2, hbc_ne])
      have hmid1_e : mid1.toSubgraph.edgeSet = {s(b, a), s(a, c)} := by
        ext e; simp only [mid1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hmid2_e : mid2.toSubgraph.edgeSet = {s(b, c)} := by ext e; simp [mid2]
      have hp1q1_ne : p1 ≠ q1 := by rcases hp1q1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hp12_ne; exact hp12_ne.symm
      have hp2q2_ne : p2 ≠ q2 := by rcases hp2q2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hq12_ne; exact hq12_ne.symm
      obtain ⟨M1, hM1f, hM1s, hM1e⟩ := join_walks_via_mid w1bG hw1bG mid1 hmid1_p w1cG hw1cG hp1q1_ne
        (fun z h1 h2 => by
          rcases hs1bG z h1 with rfl | ⟨ha, hb, hc⟩; rfl
          simp only [mid1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl; exact absurd rfl hb; exact absurd rfl ha; exact absurd rfl hc)
        (fun z h1 h2 => by
          rcases hs1cG z h1 with rfl | ⟨ha, hb, hc⟩; rfl
          simp only [mid1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl; exact absurd rfl hb; exact absurd rfl ha; exact absurd rfl hc)
        hd1G
      obtain ⟨M2, hM2f, hM2s, hM2e⟩ := join_walks_via_mid w2bG hw2bG mid2 hmid2_p w2cG hw2cG hp2q2_ne
        (fun z h1 h2 => by
          rcases hs2bG z h1 with rfl | ⟨ha, hb, hc⟩; rfl
          simp only [mid2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl; exact absurd rfl hb; exact absurd rfl hc)
        (fun z h1 h2 => by
          rcases hs2cG z h1 with rfl | ⟨ha, hb, hc⟩; rfl
          simp only [mid2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl; exact absurd rfl hb; exact absurd rfl hc)
        hd2G
      have hM1e' : M1.walk.toSubgraph.edgeSet = remapEdge '' P₁.walk.toSubgraph.edgeSet ∪ mid1.toSubgraph.edgeSet := by
        rw [hM1e, ← he1G]; ac_rfl
      have hM2e' : M2.walk.toSubgraph.edgeSet = remapEdge '' P₂.walk.toSubgraph.edgeSet ∪ mid2.toSubgraph.edgeSet := by
        rw [hM2e, ← he2G]; ac_rfl
      have hP1_G' : P₁.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet P₁.walk ((Walk.mem_edges_toSubgraph _).mp he)
      have hP2_G' : P₂.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet P₂.walk ((Walk.mem_edges_toSubgraph _).mp he)
      have hmid12_u : mid1.toSubgraph.edgeSet ∪ mid2.toSubgraph.edgeSet = {s(a, b), s(a, c), s(b, c)} := by
        rw [hmid1_e, hmid2_e]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> [rintro ((rfl | rfl) | rfl); rintro (rfl | rfl | rfl)] <;> simp [Sym2.eq_swap]
      have hmid12_d : Disjoint mid1.toSubgraph.edgeSet mid2.toSubgraph.edgeSet := by
        rw [hmid1_e, hmid2_e, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
          (simp only [Set.mem_singleton_iff] at h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hP12R_u : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
        have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2; rw [edgeUnion_cons, edgeUnion_cons] at this
        rw [Set.union_assoc]; exact this
      refine hfinish (M1 :: M2 :: LR) none ⟨?_, ?_⟩ (fun _ h => absurd h (by simp)) ?_
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, ?_⟩
        · rcases List.mem_cons.mp hQ with rfl | hQR
          · rw [hM1e', hM2e', Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
            exact ⟨⟨hremap_disj hP1_G' hP2_G' hP12_disj, (hremap_disj_T _ hP1_G').mono Set.Subset.rfl (hmid12_u ▸ Set.subset_union_right)⟩,
              ⟨((hremap_disj_T _ hP2_G').mono Set.Subset.rfl (hmid12_u ▸ Set.subset_union_left)).symm, hmid12_d⟩⟩
          · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
            rw [hM1e', Set.disjoint_union_left]
            have hdPR : Disjoint P₁.walk.toSubgraph.edgeSet (edgeUnion R) := by
              rw [Set.disjoint_left]; intro e h1 h2; obtain ⟨Y, hYR, heY⟩ := Set.mem_iUnion₂.mp h2
              exact Set.disjoint_left.mp (hpd'.1 Y (List.mem_cons_of_mem _ hYR)) h1 heY
            exact ⟨(hremap_disj hP1_G' hR_G' hdPR).mono Set.Subset.rfl hQsub,
              ((hremap_disj_T _ hR_G').mono Set.Subset.rfl (hmid12_u ▸ Set.subset_union_left)).symm.mono Set.Subset.rfl hQsub⟩
        · rw [List.pairwise_cons]
          refine ⟨fun Q hQR => ?_, hpdR⟩
          have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
          rw [hM2e', Set.disjoint_union_left]
          have hdPR : Disjoint P₂.walk.toSubgraph.edgeSet (edgeUnion R) := by
            rw [Set.disjoint_left]; intro e h1 h2; obtain ⟨Y, hYR, heY⟩ := Set.mem_iUnion₂.mp h2
            exact Set.disjoint_left.mp (hpd2.1 Y hYR) h1 heY
          exact ⟨(hremap_disj hP2_G' hR_G' hdPR).mono Set.Subset.rfl hQsub,
            ((hremap_disj_T _ hR_G').mono Set.Subset.rfl (hmid12_u ▸ Set.subset_union_right)).symm.mono Set.Subset.rfl hQsub⟩
      · rw [edgeUnion_cons, edgeUnion_cons, hM1e', hM2e', huR, ← hG_cover_T, ← hP12R_u, ← hmid12_u]
        simp only [Set.image_union]; ac_rfl
      · intro w
        rw [endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hM2f, hM2s, ← hec_P12R w]
        have hnone : (if some w = (none : Option V) then 2 else 0) = 0 := by simp
        rw [hnone, add_zero]
        have h1 : (w = p1 ∨ w = q1) ↔ (w = A1.fst.1 ∨ w = B1.snd.1) := by
          rcases hp1q1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Iff.rfl; exact or_comm
        have h2 : (w = p2 ∨ w = q2) ↔ (w = A2.fst.1 ∨ w = B2.snd.1) := by
          rcases hp2q2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Iff.rfl; exact or_comm
        rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]; omega
  · -- **BRANCH 2 (`ec'(t') = 2`): `P₀` internal through `t'`, `P₁, P₂` ending at `t'`!**
    have hpd' : PairwiseEdgeDisj (P₀ :: P₁ :: P₂ :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
    have hpd1 := hpd'.2; rw [List.pairwise_cons] at hpd1
    have hpd2 := hpd1.2; rw [List.pairwise_cons] at hpd2
    obtain ⟨LR, hpdR, huR, hecR⟩ := hlift_R R hR_nt hpd2.2
    obtain ⟨A0, B0, hA0f, hA0s, hB0f, hB0s, h0_disj, h0_u, h0_int, _, _⟩ := split_piece_at_vertex P₀ ht0 ht0f ht0s
    obtain ⟨Q1, hQ1s, hQ1e, hQ1sup⟩ := orient_snd P₁ t' ht1e
    obtain ⟨Q2, hQ2s, hQ2e, hQ2sup⟩ := orient_snd P₂ t' ht2e
    let w0a' : G'.Walk A0.fst t' := A0.walk.copy rfl hA0s
    let w0b' : G'.Walk B0.snd t' := B0.walk.reverse.copy rfl hB0f
    let w1' : G'.Walk Q1.fst t' := Q1.walk.copy rfl hQ1s
    let w2' : G'.Walk Q2.fst t' := Q2.walk.copy rfl hQ2s
    have hw0a'_p : w0a'.IsPath := Walk.IsPath.mk' (by simpa [w0a', Walk.support_copy] using A0.isPath.support_nodup)
    have hw0b'_p : w0b'.IsPath := Walk.IsPath.mk' (by simpa [w0b', Walk.support_copy, Walk.support_reverse] using B0.isPath.reverse.support_nodup)
    have hw1'_p : w1'.IsPath := Walk.IsPath.mk' (by simpa [w1', Walk.support_copy] using Q1.isPath.support_nodup)
    have hw2'_p : w2'.IsPath := Walk.IsPath.mk' (by simpa [w2', Walk.support_copy] using Q2.isPath.support_nodup)
    have hw0a'_e : w0a'.toSubgraph.edgeSet = A0.walk.toSubgraph.edgeSet := by
      ext e; simp only [w0a', Walk.mem_edges_toSubgraph, Walk.edges_copy]
    have hw0b'_e : w0b'.toSubgraph.edgeSet = B0.walk.toSubgraph.edgeSet := by
      ext e; simp only [w0b', Walk.mem_edges_toSubgraph, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
    have hw1'_e : w1'.toSubgraph.edgeSet = P₁.walk.toSubgraph.edgeSet := by
      rw [← hQ1e]; ext e; simp only [w1', Walk.mem_edges_toSubgraph, Walk.edges_copy]
    have hw2'_e : w2'.toSubgraph.edgeSet = P₂.walk.toSubgraph.edgeSet := by
      rw [← hQ2e]; ext e; simp only [w2', Walk.mem_edges_toSubgraph, Walk.edges_copy]
    have hw0a'_s : ∀ x, x ∈ w0a'.support ↔ x ∈ A0.walk.support := fun x => by simp [w0a', Walk.support_copy]
    have hw0b'_s : ∀ x, x ∈ w0b'.support ↔ x ∈ B0.walk.support := fun x => by simp [w0b', Walk.support_copy, Walk.support_reverse]
    obtain ⟨s0a, n0a, w0a, hn0a, hs0a, hw0a_p, hw0a_e, hw0a_sup⟩ := hremap_walk w0a' hw0a'_p (hA0f ▸ ht0f.symm)
    obtain ⟨s0b, n0b, w0b, hn0b, hs0b, hw0b_p, hw0b_e, hw0b_sup⟩ := hremap_walk w0b' hw0b'_p (hB0s ▸ ht0s.symm)
    obtain ⟨s1, n1, w1, hn1, hs1, hw1_p, hw1_e, hw1_sup⟩ := hremap_walk w1' hw1'_p (hQ1s ▸ Q1.ne_ends)
    obtain ⟨s2, n2, w2, hn2, hs2, hw2_p, hw2_e, hw2_sup⟩ := hremap_walk w2' hw2'_p (hQ2s ▸ Q2.ne_ends)
    rw [hw0a'_e] at hw0a_e; rw [hw0b'_e] at hw0b_e; rw [hw1'_e] at hw1_e; rw [hw2'_e] at hw2_e
    have hP01_d := hpd'.1 P₁ List.mem_cons_self
    have hP02_d := hpd'.1 P₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hP12_d := hpd1.1 P₂ List.mem_cons_self
    have hn_ne : ∀ {W1 W2 : Set (Sym2 {z : V // p z})} {x y : {z : V // p z}},
        Disjoint W1 W2 → s(t', x) ∈ W1 → s(t', y) ∈ W2 → x ≠ y := fun hd h1 h2 heq =>
      Set.disjoint_left.mp hd h1 (heq ▸ h2)
    have hsum2 := htwo_true s0a s0b s1 s2 n0a n0b n1 n2
      (hn_ne h0_disj (hw0a'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn0a) (hw0b'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn0b))
      (hn_ne (hP01_d.mono (h0_u ▸ Set.subset_union_left) Set.Subset.rfl) (hw0a'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn0a) (hw1'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn1))
      (hn_ne (hP02_d.mono (h0_u ▸ Set.subset_union_left) Set.Subset.rfl) (hw0a'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn0a) (hw2'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn2))
      (hn_ne (hP01_d.mono (h0_u ▸ Set.subset_union_right) Set.Subset.rfl) (hw0b'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn0b) (hw1'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn1))
      (hn_ne (hP02_d.mono (h0_u ▸ Set.subset_union_right) Set.Subset.rfl) (hw0b'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn0b) (hw2'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn2))
      (hn_ne hP12_d (hw1'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn1) (hw2'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hn2))
      hs0a hs0b hs1 hs2
    have hP0_G' : P₀.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet P₀.walk ((Walk.mem_edges_toSubgraph _).mp he)
    have hP1_G' : P₁.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet P₁.walk ((Walk.mem_edges_toSubgraph _).mp he)
    have hP2_G' : P₂.walk.toSubgraph.edgeSet ⊆ G'.edgeSet := fun _ he => Walk.edges_subset_edgeSet P₂.walk ((Walk.mem_edges_toSubgraph _).mp he)
    have hR_G' : edgeUnion R ⊆ G'.edgeSet := fun e he => by
      obtain ⟨Q, _, heQ⟩ := Set.mem_iUnion₂.mp he; exact Walk.edges_subset_edgeSet Q.walk ((Walk.mem_edges_toSubgraph _).mp heQ)
    have hU_G' : P₀.walk.toSubgraph.edgeSet ∪ P₁.walk.toSubgraph.edgeSet ∪
        P₂.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
      have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2
      rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons] at this; rw [← this]; ac_rfl
    have hR_P0 : Disjoint (edgeUnion R) P₀.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hR h0; obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp hR
      exact Set.disjoint_left.mp (hpd'.1 Q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQR))) h0 heQ
    have hR_P1 : Disjoint (edgeUnion R) P₁.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hR h1; obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp hR
      exact Set.disjoint_left.mp (hpd1.1 Q (List.mem_cons_of_mem _ hQR)) h1 heQ
    have hR_P2 : Disjoint (edgeUnion R) P₂.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e hR h2; obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp hR
      exact Set.disjoint_left.mp (hpd2.1 Q hQR) h2 heQ
    have hQ1f_nt : Q1.fst ≠ t' := hQ1s ▸ Q1.ne_ends
    have hQ2f_nt : Q2.fst ≠ t' := hQ2s ▸ Q2.ne_ends
    have hQ1f_3 : Q1.fst.1 ≠ a ∧ Q1.fst.1 ≠ b ∧ Q1.fst.1 ≠ c := ⟨fun h => hQ1f_nt (Subtype.ext h), Q1.fst.2.1, Q1.fst.2.2⟩
    have hQ2f_3 : Q2.fst.1 ≠ a ∧ Q2.fst.1 ≠ b ∧ Q2.fst.1 ≠ c := ⟨fun h => hQ2f_nt (Subtype.ext h), Q2.fst.2.1, Q2.fst.2.2⟩
    have hP0_ne : A0.fst.1 ≠ B0.snd.1 := fun h => P₀.ne_ends (Subtype.ext (hA0f ▸ hB0s ▸ h))
    have hec_P012R : ∀ w : V,
        endCount LR w + (if w = A0.fst.1 ∨ w = B0.snd.1 then 1 else 0) +
          (if w = Q1.fst.1 then 1 else 0) + (if w = Q2.fst.1 then 1 else 0) =
        if hw : p w ∧ w ≠ a then endCount L' ⟨w, hw.1⟩ else 0 := by
      intro w; rw [hecR w]
      by_cases hpw : p w
      · by_cases hwa : w = a
        · rw [dif_pos hpw, dif_neg (fun h => h.2 hwa)]
          have hwt : (⟨w, hpw⟩ : {z : V // p z}) = t' := Subtype.ext hwa
          have hR0 : endCount R ⟨w, hpw⟩ = 0 := by
            by_contra hpos; obtain ⟨Q, _, hpQ, hQe⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount R ⟨w, hpw⟩)
            exact hR_nt Q (hpQ.symm.subset (by simp))
              (by rw [← hwt]; rcases hQe with h | h; rw [h]; exact Walk.start_mem_support Q.walk; rw [h]; exact Walk.end_mem_support Q.walk)
          have h0n : ¬(w = A0.fst.1 ∨ w = B0.snd.1) := fun h => by
            rw [hA0f, hB0s] at h; rcases h with h | h
            · exact ht0f (Subtype.ext (hwa.symm.trans h))
            · exact ht0s (Subtype.ext (hwa.symm.trans h))
          rw [hR0, if_neg h0n, if_neg (hwa ▸ hQ1f_3.1.symm), if_neg (hwa ▸ hQ2f_3.1.symm)]
        · rw [dif_pos hpw, dif_pos ⟨hpw, hwa⟩, endCount_of_perm hperm, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq]
          have hiff0 : (w = A0.fst.1 ∨ w = B0.snd.1) ↔ (⟨w, hpw⟩ = P₀.fst ∨ ⟨w, hpw⟩ = P₀.snd) := by
            rw [hA0f, hB0s]; constructor <;> rintro (h | h)
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (congrArg Subtype.val h)
          have hiff1 : (w = Q1.fst.1) ↔ (⟨w, hpw⟩ = P₁.fst ∨ ⟨w, hpw⟩ = P₁.snd) := by
            rw [← hQ1sup.2 ⟨w, hpw⟩, hQ1s]
            exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) hwa)⟩
          have hiff2 : (w = Q2.fst.1) ↔ (⟨w, hpw⟩ = P₂.fst ∨ ⟨w, hpw⟩ = P₂.snd) := by
            rw [← hQ2sup.2 ⟨w, hpw⟩, hQ2s]
            exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) hwa)⟩
          rw [if_congr hiff0 rfl rfl, if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]; omega
      · rw [dif_neg hpw, dif_neg (fun h => hpw h.1)]
        have h0n : ¬(w = A0.fst.1 ∨ w = B0.snd.1) := fun h => h.elim (fun e => hpw (e ▸ A0.fst.2)) (fun e => hpw (e ▸ B0.snd.2))
        have h1n : w ≠ Q1.fst.1 := fun e => hpw (e ▸ Q1.fst.2)
        have h2n : w ≠ Q2.fst.1 := fun e => hpw (e ▸ Q2.fst.2)
        rw [if_neg h0n, if_neg h1n, if_neg h2n]
    have h0_disj_v : ∀ z, z ∈ w0a.support → z ∈ w0b.support → z = (if s0a then b else c) := by
      intro z hz1 hz2
      rcases hw0a_sup z hz1 with h | ⟨_, hb, hc, x1, hx1, hx1t, rfl⟩
      · exact h
      · rcases hw0b_sup x1.1 hz2 with h | ⟨_, _, _, x2, hx2, _, hx12⟩
        · exfalso; cases s0b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hc h; exact hb h
        · exact absurd (h0_int x1 ((hw0a'_s x1).mp hx1) ((hw0b'_s x1).mp ((Subtype.ext hx12.symm) ▸ hx2))) hx1t
    have hcast_b : ∀ {u : V} {fl : Bool} (w : G.Walk u (if fl then b else c)), fl = true →
        ∃ w' : G.Walk u b, (w.IsPath → w'.IsPath) ∧ w'.toSubgraph.edgeSet = w.toSubgraph.edgeSet ∧
          (∀ z, z ∈ w'.support ↔ z ∈ w.support) := by
      intro u fl w hfl; subst hfl; exact ⟨w, id, rfl, fun _ => Iff.rfl⟩
    have hcast_c : ∀ {u : V} {fl : Bool} (w : G.Walk u (if fl then b else c)), fl = false →
        ∃ w' : G.Walk u c, (w.IsPath → w'.IsPath) ∧ w'.toSubgraph.edgeSet = w.toSubgraph.edgeSet ∧
          (∀ z, z ∈ w'.support ↔ z ∈ w.support) := by
      intro u fl w hfl; subst hfl; exact ⟨w, id, rfl, fun _ => Iff.rfl⟩
    by_cases hunm : s0a = s0b
    · -- **Unmixed `(1, 2)`:** `s1 = s2 = !s0a`!
      have hs12_eq : s1 = !s0a ∧ s2 = !s0a := by cases s0a <;> cases s0b <;> cases s1 <;> cases s2 <;> simp at hsum2 hunm ⊢
      have hunm_12 : ∀ (x y : V) (hax : G.Adj a x) (hay : G.Adj a y) (hxy : G.Adj x y),
          (x = b ∧ y = c) ∨ (x = c ∧ y = b) →
          ∀ (w0aX : G.Walk A0.fst.1 x) (w0bX : G.Walk B0.snd.1 x)
            (w1Y : G.Walk Q1.fst.1 y) (w2Y : G.Walk Q2.fst.1 y),
          w0aX.IsPath → w0bX.IsPath → w1Y.IsPath → w2Y.IsPath →
          (∀ z, z ∈ w0aX.support → z ∈ w0bX.support → z = x) →
          (∀ z ∈ w1Y.support, z = y ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) →
          (∀ z ∈ w2Y.support, z = y ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) →
          w0aX.toSubgraph.edgeSet ∪ w0bX.toSubgraph.edgeSet = remapEdge '' P₀.walk.toSubgraph.edgeSet →
          w1Y.toSubgraph.edgeSet = remapEdge '' P₁.walk.toSubgraph.edgeSet →
          w2Y.toSubgraph.edgeSet = remapEdge '' P₂.walk.toSubgraph.edgeSet →
          HalfCleanAt G B₀ := by
        intro x y hax hay hxy hxy_bc w0aX w0bX w1Y w2Y hw0aX hw0bX hw1Y hw2Y hint0 hs1Y hs2Y he0 he1 he2
        have hT3_eq : ({s(y, x), s(x, a), s(y, a)} : Set (Sym2 V)) = {s(a, b), s(a, c), s(b, c)} := by
          ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (constructor <;> rintro (rfl | rfl | rfl) <;> simp [Sym2.eq_swap])
        have hxa_ne : x ≠ a := hax.ne.symm; have hya_ne : y ≠ a := hay.ne.symm; have hxy_ne : x ≠ y := hxy.ne
        -- Pick `z ∈ {a, x}` preferring `z ∉ B₀`!
        have hz_ex : ∃ z : V, (z = a ∨ z = x) ∧ (z ∈ B₀ → 2 ≤ (B₀ ∩ ({a, b, c} : Finset V)).card) := by
          by_cases ha_nB : a ∉ B₀
          · exact ⟨a, Or.inl rfl, fun h => absurd h ha_nB⟩
          · by_cases hx_nB : x ∉ B₀
            · exact ⟨x, Or.inr rfl, fun h => absurd h hx_nB⟩
            · exact ⟨a, Or.inl rfl, fun _ => hge2_2 a x hxa_ne.symm (by simp)
                (by rcases hxy_bc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) (not_not.mp ha_nB) (not_not.mp hx_nB)⟩
        obtain ⟨z, hz_ax, hz_B0⟩ := hz_ex
        have hex_T : ∃ (T1 T2 : G.Walk y z), T1.IsPath ∧ T2.IsPath ∧ y ≠ z ∧
            (∀ w ∈ T1.support, w = a ∨ w = b ∨ w = c) ∧ (∀ w ∈ T2.support, w = a ∨ w = b ∨ w = c) ∧
            Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet ∧
            T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet = {s(a, b), s(a, c), s(b, c)} := by
          rcases hz_ax with hza | hzx
          · subst z
            let T1 : G.Walk y a := Walk.cons hxy.symm (Walk.cons hax.symm Walk.nil)
            let T2 : G.Walk y a := Walk.cons hay.symm Walk.nil
            have hT1e : T1.toSubgraph.edgeSet = {s(y, x), s(x, a)} := by
              ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
            have hT2e : T2.toSubgraph.edgeSet = {s(y, a)} := by ext e; simp [T2]
            refine ⟨T1, T2, Walk.IsPath.mk' (by simp [T1, hxy_ne.symm, hya_ne, hxa_ne]),
              Walk.IsPath.mk' (by simp [T2, hya_ne]), hya_ne,
              fun w hw => by
                simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl | rfl <;> simp,
              fun w hw => by
                simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl <;> simp,
              by rw [hT1e, hT2e, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
                 (simp only [Set.mem_singleton_iff] at h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
                 first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›,
              by rw [hT1e, hT2e, ← hT3_eq]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
                 constructor <;> [rintro ((rfl | rfl) | rfl); rintro (rfl | rfl | rfl)] <;> simp⟩
          · subst z
            let T1 : G.Walk y x := Walk.cons hay.symm (Walk.cons hax Walk.nil)
            let T2 : G.Walk y x := Walk.cons hxy.symm Walk.nil
            have hT1e : T1.toSubgraph.edgeSet = {s(y, a), s(a, x)} := by
              ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
            have hT2e : T2.toSubgraph.edgeSet = {s(y, x)} := by ext e; simp [T2]
            refine ⟨T1, T2, Walk.IsPath.mk' (by simp [T1, hya_ne, hxy_ne.symm, hxa_ne.symm]),
              Walk.IsPath.mk' (by simp [T2, hxy_ne.symm]), hxy_ne.symm,
              fun w hw => by
                simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl | rfl <;> simp,
              fun w hw => by
                simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl <;> simp,
              by rw [hT1e, hT2e, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
                 (simp only [Set.mem_singleton_iff] at h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
                 first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›,
              by rw [hT1e, hT2e, ← hT3_eq]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
                 constructor <;> [rintro ((rfl | rfl) | rfl); rintro (rfl | rfl | rfl)] <;> simp [Sym2.eq_swap]⟩
        obtain ⟨T1, T2, hT1p, hT2p, hyz, hT1s, hT2s, hT12d, hT12u⟩ := hex_T
        obtain ⟨M0, hM0f, hM0s, hM0e, _⟩ := join_walks_at_end w0aX hw0aX w0bX hw0bX hP0_ne hint0
        rw [he0] at hM0e
        obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail w1Y hw1Y T1 hT1p hyz (fun w h1 h2 => by
          rcases hs1Y w h1 with rfl | ⟨ha, hb, hc⟩; rfl
          rcases hT1s w h2 with rfl | rfl | rfl; exact absurd rfl ha; exact absurd rfl hb; exact absurd rfl hc)
        obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail w2Y hw2Y T2 hT2p hyz (fun w h1 h2 => by
          rcases hs2Y w h1 with rfl | ⟨ha, hb, hc⟩; rfl
          rcases hT2s w h2 with rfl | rfl | rfl; exact absurd rfl ha; exact absurd rfl hb; exact absurd rfl hc)
        rw [he1] at hM1e; rw [he2] at hM2e
        have hT1_d : ∀ S, S ⊆ G'.edgeSet → Disjoint (remapEdge '' S) T1.toSubgraph.edgeSet := fun S hS =>
          (hremap_disj_T S hS).mono Set.Subset.rfl (hT12u ▸ Set.subset_union_left)
        have hT2_d : ∀ S, S ⊆ G'.edgeSet → Disjoint (remapEdge '' S) T2.toSubgraph.edgeSet := fun S hS =>
          (hremap_disj_T S hS).mono Set.Subset.rfl (hT12u ▸ Set.subset_union_right)
        refine hfinish (M0 :: M1 :: M2 :: LR) (some z) ⟨?_, ?_⟩ ?_ ?_
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun Q hQ => ?_, ?_⟩
          · rcases List.mem_cons.mp hQ with rfl | hQ
            · rw [hM0e, hM1e, Set.disjoint_union_right]; exact ⟨hremap_disj hP0_G' hP1_G' hP01_d, hT1_d _ hP0_G'⟩
            rcases List.mem_cons.mp hQ with rfl | hQR
            · rw [hM0e, hM2e, Set.disjoint_union_right]; exact ⟨hremap_disj hP0_G' hP2_G' hP02_d, hT2_d _ hP0_G'⟩
            · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
              rw [hM0e]; exact (hremap_disj hR_G' hP0_G' hR_P0).symm.mono Set.Subset.rfl hQsub
          · rw [List.pairwise_cons]
            refine ⟨fun Q hQ => ?_, ?_⟩
            · rcases List.mem_cons.mp hQ with rfl | hQR
              · rw [hM1e, hM2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
                exact ⟨⟨hremap_disj hP1_G' hP2_G' hP12_d, hT2_d _ hP1_G'⟩, ⟨(hT1_d _ hP2_G').symm, hT12d⟩⟩
              · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
                rw [hM1e, Set.disjoint_union_left]
                exact ⟨(hremap_disj hR_G' hP1_G' hR_P1).symm.mono Set.Subset.rfl hQsub, (hT1_d _ hR_G').symm.mono Set.Subset.rfl hQsub⟩
            · rw [List.pairwise_cons]
              refine ⟨fun Q hQR => ?_, hpdR⟩
              have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
              rw [hM2e, Set.disjoint_union_left]
              exact ⟨(hremap_disj hR_G' hP2_G' hR_P2).symm.mono Set.Subset.rfl hQsub, (hT2_d _ hR_G').symm.mono Set.Subset.rfl hQsub⟩
        · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM0e, hM1e, hM2e, huR, ← hG_cover_T, ← hU_G', ← hT12u]
          simp only [Set.image_union]; ac_rfl
        · intro w hw; injection hw with hw; subst hw
          refine ⟨?_, hz_B0⟩
          rcases hz_ax with rfl | rfl
          · exact Or.inl rfl
          · rcases hxy_bc with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
        · intro w
          rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM0f, hM0s, hM1f, hM1s, hM2f, hM2s, ← hec_P012R w]
          have hq1z : Q1.fst.1 ≠ z := fun h => by
            rcases hz_ax with rfl | rfl; exact hQ1f_3.1 h
            rcases hxy_bc with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hQ1f_3.2.1 h; exact hQ1f_3.2.2 h
          have hq2z : Q2.fst.1 ≠ z := fun h => by
            rcases hz_ax with rfl | rfl; exact hQ2f_3.1 h
            rcases hxy_bc with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hQ2f_3.2.1 h; exact hQ2f_3.2.2 h
          have h1 : (if w = Q1.fst.1 ∨ w = z then (1 : ℕ) else 0) = (if w = Q1.fst.1 then 1 else 0) + (if w = z then 1 else 0) := by
            by_cases hA : w = Q1.fst.1; · subst hA; simp [hq1z]
            · by_cases hZ : w = z <;> simp [hA, hZ, hq1z.symm]
          have h2 : (if w = Q2.fst.1 ∨ w = z then (1 : ℕ) else 0) = (if w = Q2.fst.1 then 1 else 0) + (if w = z then 1 else 0) := by
            by_cases hA : w = Q2.fst.1; · subst hA; simp [hq2z]
            · by_cases hZ : w = z <;> simp [hA, hZ, hq2z.symm]
          have hzz : (if w = z then (1 : ℕ) else 0) + (if w = z then 1 else 0) = if some w = some z then 2 else 0 := by
            by_cases hZ : w = z <;> simp [hZ]
          omega
      cases hs0 : s0a
      · rw [hs0] at hunm hs12_eq
        obtain ⟨u0a, hu0a_p, hu0a_e, hu0a_s⟩ := hcast_c w0a hs0
        obtain ⟨u0b, hu0b_p, hu0b_e, hu0b_s⟩ := hcast_c w0b hunm.symm
        obtain ⟨u1, hu1_p, hu1_e, hu1_s⟩ := hcast_b w1 hs12_eq.1
        obtain ⟨u2, hu2_p, hu2_e, hu2_s⟩ := hcast_b w2 hs12_eq.2
        exact hunm_12 c b hac hab hbc.symm (Or.inr ⟨rfl, rfl⟩) u0a u0b u1 u2
          (hu0a_p hw0a_p) (hu0b_p hw0b_p) (hu1_p hw1_p) (hu2_p hw2_p)
          (fun z h1 h2 => by have h := h0_disj_v z ((hu0a_s z).mp h1) ((hu0b_s z).mp h2); rw [hs0] at h; exact h)
          (fun z hz => by have h := hw1_sup z ((hu1_s z).mp hz); rw [hs12_eq.1] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z hz => by have h := hw2_sup z ((hu2_s z).mp hz); rw [hs12_eq.2] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (by rw [hu0a_e, hu0b_e, hw0a_e, hw0b_e, ← Set.image_union, h0_u])
          (hu1_e.trans hw1_e) (hu2_e.trans hw2_e)
      · rw [hs0] at hunm hs12_eq
        obtain ⟨u0a, hu0a_p, hu0a_e, hu0a_s⟩ := hcast_b w0a hs0
        obtain ⟨u0b, hu0b_p, hu0b_e, hu0b_s⟩ := hcast_b w0b hunm.symm
        obtain ⟨u1, hu1_p, hu1_e, hu1_s⟩ := hcast_c w1 hs12_eq.1
        obtain ⟨u2, hu2_p, hu2_e, hu2_s⟩ := hcast_c w2 hs12_eq.2
        exact hunm_12 b c hab hac hbc (Or.inl ⟨rfl, rfl⟩) u0a u0b u1 u2
          (hu0a_p hw0a_p) (hu0b_p hw0b_p) (hu1_p hw1_p) (hu2_p hw2_p)
          (fun z h1 h2 => by have h := h0_disj_v z ((hu0a_s z).mp h1) ((hu0b_s z).mp h2); rw [hs0] at h; exact h)
          (fun z hz => by have h := hw1_sup z ((hu1_s z).mp hz); rw [hs12_eq.1] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (fun z hz => by have h := hw2_sup z ((hu2_s z).mp hz); rw [hs12_eq.2] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (by rw [hu0a_e, hu0b_e, hw0a_e, hw0b_e, ← Set.image_union, h0_u])
          (hu1_e.trans hw1_e) (hu2_e.trans hw2_e)
    · -- **Mixed `(1, 2)`:** `s0a ≠ s0b` and `s1 ≠ s2`!
      have hs12_ne : s1 ≠ s2 := by cases s0a <;> cases s0b <;> cases s1 <;> cases s2 <;> simp at hsum2 hunm ⊢
      have horient0 : ∃ (p0 q0 : V) (wb : G.Walk p0 b) (wc : G.Walk q0 c),
          ((p0 = A0.fst.1 ∧ q0 = B0.snd.1) ∨ (p0 = B0.snd.1 ∧ q0 = A0.fst.1)) ∧
          wb.IsPath ∧ wc.IsPath ∧
          (∀ z ∈ wb.support, z = b ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) ∧
          (∀ z ∈ wc.support, z = c ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) ∧
          (∀ z, z ∈ wb.support → z ∉ wc.support) ∧
          wb.toSubgraph.edgeSet ∪ wc.toSubgraph.edgeSet = remapEdge '' P₀.walk.toSubgraph.edgeSet := by
        cases hs0 : s0a
        · have hs0b' : s0b = true := by cases s0b; exact absurd hs0 hunm; rfl
          obtain ⟨ub, hub_p, hub_e, hub_s⟩ := hcast_b w0b hs0b'
          obtain ⟨uc, huc_p, huc_e, huc_s⟩ := hcast_c w0a hs0
          refine ⟨B0.snd.1, A0.fst.1, ub, uc, Or.inr ⟨rfl, rfl⟩, hub_p hw0b_p, huc_p hw0a_p,
            fun z hz => by have h := hw0b_sup z ((hub_s z).mp hz); rw [hs0b'] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z hz => by have h := hw0a_sup z ((huc_s z).mp hz); rw [hs0] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z h1 h2 => by
              have h := h0_disj_v z ((huc_s z).mp h2) ((hub_s z).mp h1); rw [hs0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hb := hw0b_sup z ((hub_s z).mp h1); rw [hs0b'] at hb; simp only [↓reduceIte] at hb
              rcases hb with hb | ⟨_, _, hc, _⟩; exact hbc_ne (hb.symm.trans h); exact hc h,
            by rw [hub_e, huc_e, hw0b_e, hw0a_e, ← Set.image_union, Set.union_comm, h0_u]⟩
        · have hs0b' : s0b = false := by cases s0b; rfl; exact absurd hs0 hunm
          obtain ⟨ub, hub_p, hub_e, hub_s⟩ := hcast_b w0a hs0
          obtain ⟨uc, huc_p, huc_e, huc_s⟩ := hcast_c w0b hs0b'
          refine ⟨A0.fst.1, B0.snd.1, ub, uc, Or.inl ⟨rfl, rfl⟩, hub_p hw0a_p, huc_p hw0b_p,
            fun z hz => by have h := hw0a_sup z ((hub_s z).mp hz); rw [hs0] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z hz => by have h := hw0b_sup z ((huc_s z).mp hz); rw [hs0b'] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z h1 h2 => by
              have h := h0_disj_v z ((hub_s z).mp h1) ((huc_s z).mp h2); rw [hs0] at h; simp only [↓reduceIte] at h
              have hc := hw0b_sup z ((huc_s z).mp h2); rw [hs0b'] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
              rcases hc with hc | ⟨_, hb, _⟩; exact hbc_ne.symm (hc.symm.trans h); exact hb h,
            by rw [hub_e, huc_e, hw0a_e, hw0b_e, ← Set.image_union, h0_u]⟩
      have horient12 : ∃ (p1 p2 : V) (S1 S2 : Set (Sym2 {z : V // p z})) (wb : G.Walk p1 b) (wc : G.Walk p2 c),
          ((p1 = Q1.fst.1 ∧ p2 = Q2.fst.1 ∧ S1 = P₁.walk.toSubgraph.edgeSet ∧ S2 = P₂.walk.toSubgraph.edgeSet) ∨
           (p1 = Q2.fst.1 ∧ p2 = Q1.fst.1 ∧ S1 = P₂.walk.toSubgraph.edgeSet ∧ S2 = P₁.walk.toSubgraph.edgeSet)) ∧
          wb.IsPath ∧ wc.IsPath ∧
          (∀ z ∈ wb.support, z = b ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) ∧
          (∀ z ∈ wc.support, z = c ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) ∧
          wb.toSubgraph.edgeSet = remapEdge '' S1 ∧ wc.toSubgraph.edgeSet = remapEdge '' S2 := by
        cases hs1_eq : s1
        · have hs2_eq : s2 = true := by cases s2; exact absurd hs1_eq hs12_ne; rfl
          obtain ⟨ub, hub_p, hub_e, hub_s⟩ := hcast_b w2 hs2_eq
          obtain ⟨uc, huc_p, huc_e, huc_s⟩ := hcast_c w1 hs1_eq
          exact ⟨Q2.fst.1, Q1.fst.1, P₂.walk.toSubgraph.edgeSet, P₁.walk.toSubgraph.edgeSet, ub, uc,
            Or.inr ⟨rfl, rfl, rfl, rfl⟩, hub_p hw2_p, huc_p hw1_p,
            fun z hz => by have h := hw2_sup z ((hub_s z).mp hz); rw [hs2_eq] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z hz => by have h := hw1_sup z ((huc_s z).mp hz); rw [hs1_eq] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            hub_e.trans hw2_e, huc_e.trans hw1_e⟩
        · have hs2_eq : s2 = false := by cases s2; rfl; exact absurd hs1_eq hs12_ne
          obtain ⟨ub, hub_p, hub_e, hub_s⟩ := hcast_b w1 hs1_eq
          obtain ⟨uc, huc_p, huc_e, huc_s⟩ := hcast_c w2 hs2_eq
          exact ⟨Q1.fst.1, Q2.fst.1, P₁.walk.toSubgraph.edgeSet, P₂.walk.toSubgraph.edgeSet, ub, uc,
            Or.inl ⟨rfl, rfl, rfl, rfl⟩, hub_p hw1_p, huc_p hw2_p,
            fun z hz => by have h := hw1_sup z ((hub_s z).mp hz); rw [hs1_eq] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            fun z hz => by have h := hw2_sup z ((huc_s z).mp hz); rw [hs2_eq] at h; exact h.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
            hub_e.trans hw1_e, huc_e.trans hw2_e⟩
      obtain ⟨p0, q0, w0bG, w0cG, hp0q0, hw0bG, hw0cG, hs0bG, hs0cG, hd0G, he0G⟩ := horient0
      obtain ⟨p1, p2, S1, S2, w1bG, w2cG, h12_or, hw1bG, hw2cG, hs1bG, hs2cG, he1G, he2G⟩ := horient12
      have hp0q0_ne : p0 ≠ q0 := by rcases hp0q0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hP0_ne; exact hP0_ne.symm
      have hp1_3 : p1 ≠ a ∧ p1 ≠ b ∧ p1 ≠ c := by rcases h12_or with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hQ1f_3; exact hQ2f_3
      have hp2_3 : p2 ≠ a ∧ p2 ≠ b ∧ p2 ≠ c := by rcases h12_or with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩; exact hQ2f_3; exact hQ1f_3
      have hS1_G' : S1 ⊆ G'.edgeSet := by rcases h12_or with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hP1_G'; exact hP2_G'
      have hS2_G' : S2 ⊆ G'.edgeSet := by rcases h12_or with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hP2_G'; exact hP1_G'
      have hd_01 : Disjoint P₀.walk.toSubgraph.edgeSet S1 := by rcases h12_or with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hP01_d; exact hP02_d
      have hd_02 : Disjoint P₀.walk.toSubgraph.edgeSet S2 := by rcases h12_or with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hP02_d; exact hP01_d
      have hd_12 : Disjoint S1 S2 := by rcases h12_or with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hP12_d; exact hP12_d.symm
      have hd_R1 : Disjoint (edgeUnion R) S1 := by rcases h12_or with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hR_P1; exact hR_P2
      have hd_R2 : Disjoint (edgeUnion R) S2 := by rcases h12_or with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hR_P2; exact hR_P1
      have hU_S : P₀.walk.toSubgraph.edgeSet ∪ S1 ∪ S2 ∪ edgeUnion R = G'.edgeSet := by
        rcases h12_or with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hU_G'; rw [← hU_G']; ac_rfl
      -- Helper to build the 3 pieces for any `z ∈ {a, b, c}`!
      have hbuild_z : ∀ (z : V), (z = a ∨ z = b ∨ z = c) → (z ∈ B₀ → 2 ≤ (B₀ ∩ ({a, b, c} : Finset V)).card) →
          HalfCleanAt G B₀ := by
        intro z hz3 hz_B0
        have hpieces : ∃ (M0 M1 M2 : PathPiece G) (E0 E1 E2 : Set (Sym2 V)),
            M0.fst = p0 ∧ M0.snd = q0 ∧ M1.fst = p1 ∧ M1.snd = z ∧ M2.fst = p2 ∧ M2.snd = z ∧
            M0.walk.toSubgraph.edgeSet = remapEdge '' P₀.walk.toSubgraph.edgeSet ∪ E0 ∧
            M1.walk.toSubgraph.edgeSet = remapEdge '' S1 ∪ E1 ∧
            M2.walk.toSubgraph.edgeSet = remapEdge '' S2 ∪ E2 ∧
            Disjoint E0 E1 ∧ Disjoint E0 E2 ∧ Disjoint E1 E2 ∧
            E0 ∪ E1 ∪ E2 = {s(a, b), s(a, c), s(b, c)} := by
          rcases hz3 with hz | hz | hz
          · subst z
            let mid0 : G.Walk b c := Walk.cons hbc Walk.nil
            let t1 : G.Walk b a := Walk.cons hab.symm Walk.nil
            let t2 : G.Walk c a := Walk.cons hac.symm Walk.nil
            obtain ⟨M0, h0f, h0s, h0e⟩ := join_walks_via_mid w0bG hw0bG mid0 (Walk.IsPath.mk' (by simp [mid0, hbc_ne])) w0cG hw0cG hp0q0_ne
              (fun w h1 h2 => by rcases hs0bG w h1 with rfl | ⟨_, hb, hc⟩; rfl; simp [mid0] at h2; rcases h2 with rfl | rfl; exact absurd rfl hb; exact absurd rfl hc)
              (fun w h1 h2 => by rcases hs0cG w h1 with rfl | ⟨_, hb, hc⟩; rfl; simp [mid0] at h2; rcases h2 with rfl | rfl; exact absurd rfl hb; exact absurd rfl hc) hd0G
            obtain ⟨M1, h1f, h1s, h1e, _⟩ := walk_append_tail w1bG hw1bG t1 (Walk.IsPath.mk' (by simp [t1, hab_ne.symm])) hab_ne.symm
              (fun w h1 h2 => by rcases hs1bG w h1 with rfl | ⟨ha, hb, _⟩; rfl; simp [t1] at h2; rcases h2 with rfl | rfl; exact absurd rfl hb; exact absurd rfl ha)
            obtain ⟨M2, h2f, h2s, h2e, _⟩ := walk_append_tail w2cG hw2cG t2 (Walk.IsPath.mk' (by simp [t2, hac_ne.symm])) hac_ne.symm
              (fun w h1 h2 => by rcases hs2cG w h1 with rfl | ⟨ha, _, hc⟩; rfl; simp [t2] at h2; rcases h2 with rfl | rfl; exact absurd rfl hc; exact absurd rfl ha)
            have he0' : mid0.toSubgraph.edgeSet = {s(b, c)} := by ext e; simp [mid0]
            have he1' : t1.toSubgraph.edgeSet = {s(b, a)} := by ext e; simp [t1]
            have he2' : t2.toSubgraph.edgeSet = {s(c, a)} := by ext e; simp [t2]
            refine ⟨M0, M1, M2, {s(b, c)}, {s(b, a)}, {s(c, a)}, h0f, h0s, h1f, h1s, h2f, h2s,
              by rw [h0e, ← he0G, he0']; ac_rfl, by rw [h1e, he1G, he1'], by rw [h2e, he2G, he2'], ?_, ?_, ?_, ?_⟩
            · rw [Set.disjoint_singleton]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            · rw [Set.disjoint_singleton]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            · rw [Set.disjoint_singleton]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            · ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor <;> [rintro ((rfl | rfl) | rfl); rintro (rfl | rfl | rfl)] <;> simp [Sym2.eq_swap]
          · subst z
            let mid0 : G.Walk b c := Walk.cons hab.symm (Walk.cons hac Walk.nil)
            let t2 : G.Walk c b := Walk.cons hbc.symm Walk.nil
            obtain ⟨M0, h0f, h0s, h0e⟩ := join_walks_via_mid w0bG hw0bG mid0 (Walk.IsPath.mk' (by simp [mid0, hab_ne.symm, hbc_ne, hac_ne])) w0cG hw0cG hp0q0_ne
              (fun w h1 h2 => by rcases hs0bG w h1 with rfl | ⟨ha, hb, hc⟩; rfl; simp [mid0] at h2; rcases h2 with rfl | rfl | rfl; exact absurd rfl hb; exact absurd rfl ha; exact absurd rfl hc)
              (fun w h1 h2 => by rcases hs0cG w h1 with rfl | ⟨ha, hb, hc⟩; rfl; simp [mid0] at h2; rcases h2 with rfl | rfl | rfl; exact absurd rfl hb; exact absurd rfl ha; exact absurd rfl hc) hd0G
            let M1 : PathPiece G := ⟨p1, b, w1bG, hw1bG, hp1_3.2.1⟩
            obtain ⟨M2, h2f, h2s, h2e, _⟩ := walk_append_tail w2cG hw2cG t2 (Walk.IsPath.mk' (by simp [t2, hbc_ne.symm])) hbc_ne.symm
              (fun w h1 h2 => by rcases hs2cG w h1 with rfl | ⟨_, hb, hc⟩; rfl; simp [t2] at h2; rcases h2 with rfl | rfl; exact absurd rfl hc; exact absurd rfl hb)
            have he0' : mid0.toSubgraph.edgeSet = {s(b, a), s(a, c)} := by
              ext e; simp only [mid0, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
            have he2' : t2.toSubgraph.edgeSet = {s(c, b)} := by ext e; simp [t2]
            refine ⟨M0, M1, M2, {s(b, a), s(a, c)}, ∅, {s(c, b)}, h0f, h0s, rfl, rfl, h2f, h2s,
              by rw [h0e, ← he0G, he0']; ac_rfl, by simp [M1, he1G], by rw [h2e, he2G, he2'],
              disjoint_bot_right, ?_, disjoint_bot_left, ?_⟩
            · rw [Set.disjoint_left]; rintro e (rfl | rfl) h <;>
                (simp only [Set.mem_singleton_iff] at h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
                first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            · ext e; simp only [Set.mem_union, Set.mem_empty_iff_false, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor <;> [rintro ((rfl | rfl) | rfl); rintro (rfl | rfl | rfl)] <;> simp [Sym2.eq_swap]
          · subst z
            let mid0 : G.Walk b c := Walk.cons hab.symm (Walk.cons hac Walk.nil)
            let t1 : G.Walk b c := Walk.cons hbc Walk.nil
            obtain ⟨M0, h0f, h0s, h0e⟩ := join_walks_via_mid w0bG hw0bG mid0 (Walk.IsPath.mk' (by simp [mid0, hab_ne.symm, hbc_ne, hac_ne])) w0cG hw0cG hp0q0_ne
              (fun w h1 h2 => by rcases hs0bG w h1 with rfl | ⟨ha, hb, hc⟩; rfl; simp [mid0] at h2; rcases h2 with rfl | rfl | rfl; exact absurd rfl hb; exact absurd rfl ha; exact absurd rfl hc)
              (fun w h1 h2 => by rcases hs0cG w h1 with rfl | ⟨ha, hb, hc⟩; rfl; simp [mid0] at h2; rcases h2 with rfl | rfl | rfl; exact absurd rfl hb; exact absurd rfl ha; exact absurd rfl hc) hd0G
            obtain ⟨M1, h1f, h1s, h1e, _⟩ := walk_append_tail w1bG hw1bG t1 (Walk.IsPath.mk' (by simp [t1, hbc_ne])) hbc_ne
              (fun w h1 h2 => by rcases hs1bG w h1 with rfl | ⟨_, hb, hc⟩; rfl; simp [t1] at h2; rcases h2 with rfl | rfl; exact absurd rfl hb; exact absurd rfl hc)
            let M2 : PathPiece G := ⟨p2, c, w2cG, hw2cG, hp2_3.2.2⟩
            have he0' : mid0.toSubgraph.edgeSet = {s(b, a), s(a, c)} := by
              ext e; simp only [mid0, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
            have he1' : t1.toSubgraph.edgeSet = {s(b, c)} := by ext e; simp [t1]
            refine ⟨M0, M1, M2, {s(b, a), s(a, c)}, {s(b, c)}, ∅, h0f, h0s, h1f, h1s, rfl, rfl,
              by rw [h0e, ← he0G, he0']; ac_rfl, by rw [h1e, he1G, he1'], by simp [M2, he2G],
              ?_, disjoint_bot_right, disjoint_bot_right, ?_⟩
            · rw [Set.disjoint_left]; rintro e (rfl | rfl) h <;>
                (simp only [Set.mem_singleton_iff] at h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
                first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
            · ext e; simp only [Set.mem_union, Set.mem_empty_iff_false, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor <;> [rintro ((rfl | rfl) | rfl); rintro (rfl | rfl | rfl)] <;> simp [Sym2.eq_swap]
        obtain ⟨M0, M1, M2, E0, E1, E2, h0f, h0s, h1f, h1s, h2f, h2s, h0e, h1e, h2e, hdE01, hdE02, hdE12, hEu⟩ := hpieces
        have hE0_d : ∀ S, S ⊆ G'.edgeSet → Disjoint (remapEdge '' S) E0 := fun S hS =>
          (hremap_disj_T S hS).mono Set.Subset.rfl (hEu ▸ Set.subset_union_left.trans Set.subset_union_left)
        have hE1_d : ∀ S, S ⊆ G'.edgeSet → Disjoint (remapEdge '' S) E1 := fun S hS =>
          (hremap_disj_T S hS).mono Set.Subset.rfl (hEu ▸ Set.subset_union_right.trans Set.subset_union_left)
        have hE2_d : ∀ S, S ⊆ G'.edgeSet → Disjoint (remapEdge '' S) E2 := fun S hS =>
          (hremap_disj_T S hS).mono Set.Subset.rfl (hEu ▸ Set.subset_union_right)
        refine hfinish (M0 :: M1 :: M2 :: LR) (some z) ⟨?_, ?_⟩ (fun w hw => by injection hw with hw; subst hw; exact ⟨hz3, hz_B0⟩) ?_
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun Q hQ => ?_, ?_⟩
          · rcases List.mem_cons.mp hQ with rfl | hQ
            · rw [h0e, h1e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
              exact ⟨⟨hremap_disj hP0_G' hS1_G' hd_01, hE1_d _ hP0_G'⟩, ⟨(hE0_d _ hS1_G').symm, hdE01⟩⟩
            rcases List.mem_cons.mp hQ with rfl | hQR
            · rw [h0e, h2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
              exact ⟨⟨hremap_disj hP0_G' hS2_G' hd_02, hE2_d _ hP0_G'⟩, ⟨(hE0_d _ hS2_G').symm, hdE02⟩⟩
            · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
              rw [h0e, Set.disjoint_union_left]
              exact ⟨(hremap_disj hR_G' hP0_G' hR_P0).symm.mono Set.Subset.rfl hQsub, (hE0_d _ hR_G').symm.mono Set.Subset.rfl hQsub⟩
          · rw [List.pairwise_cons]
            refine ⟨fun Q hQ => ?_, ?_⟩
            · rcases List.mem_cons.mp hQ with rfl | hQR
              · rw [h1e, h2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
                exact ⟨⟨hremap_disj hS1_G' hS2_G' hd_12, hE2_d _ hS1_G'⟩, ⟨(hE1_d _ hS2_G').symm, hdE12⟩⟩
              · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
                rw [h1e, Set.disjoint_union_left]
                exact ⟨(hremap_disj hR_G' hS1_G' hd_R1).symm.mono Set.Subset.rfl hQsub, (hE1_d _ hR_G').symm.mono Set.Subset.rfl hQsub⟩
            · rw [List.pairwise_cons]
              refine ⟨fun Q hQR => ?_, hpdR⟩
              have hQsub : Q.walk.toSubgraph.edgeSet ⊆ remapEdge '' edgeUnion R := fun e he => huR ▸ Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
              rw [h2e, Set.disjoint_union_left]
              exact ⟨(hremap_disj hR_G' hS2_G' hd_R2).symm.mono Set.Subset.rfl hQsub, (hE2_d _ hR_G').symm.mono Set.Subset.rfl hQsub⟩
        · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, h0e, h1e, h2e, huR, ← hG_cover_T, ← hU_S, ← hEu]
          simp only [Set.image_union]; ac_rfl
        · intro w
          rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, h0f, h0s, h1f, h1s, h2f, h2s, ← hec_P012R w]
          have h0iff : (w = p0 ∨ w = q0) ↔ (w = A0.fst.1 ∨ w = B0.snd.1) := by
            rcases hp0q0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Iff.rfl; exact or_comm
          have hp1z : p1 ≠ z := fun h => by rcases hz3 with rfl | rfl | rfl; exact hp1_3.1 h; exact hp1_3.2.1 h; exact hp1_3.2.2 h
          have hp2z : p2 ≠ z := fun h => by rcases hz3 with rfl | rfl | rfl; exact hp2_3.1 h; exact hp2_3.2.1 h; exact hp2_3.2.2 h
          have h1 : (if w = p1 ∨ w = z then (1 : ℕ) else 0) = (if w = p1 then 1 else 0) + (if w = z then 1 else 0) := by
            by_cases hA : w = p1; · subst hA; simp [hp1z]
            · by_cases hZ : w = z <;> simp [hA, hZ, hp1z.symm]
          have h2 : (if w = p2 ∨ w = z then (1 : ℕ) else 0) = (if w = p2 then 1 else 0) + (if w = z then 1 else 0) := by
            by_cases hA : w = p2; · subst hA; simp [hp2z]
            · by_cases hZ : w = z <;> simp [hA, hZ, hp2z.symm]
          have h12_sum : (if w = p1 then (1 : ℕ) else 0) + (if w = p2 then 1 else 0) =
              (if w = Q1.fst.1 then 1 else 0) + (if w = Q2.fst.1 then 1 else 0) := by
            rcases h12_or with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩; rfl; exact add_comm _ _
          have hzz : (if w = z then (1 : ℕ) else 0) + (if w = z then 1 else 0) = if some w = some z then 2 else 0 := by
            by_cases hZ : w = z <;> simp [hZ]
          rw [if_congr h0iff rfl rfl]; omega
      -- Choose `z ∈ {a, b, c}` preferring `z ∉ B₀`!
      by_cases ha_nB : a ∉ B₀
      · exact hbuild_z a (Or.inl rfl) (fun h => absurd h ha_nB)
      · by_cases hb_nB : b ∉ B₀
        · exact hbuild_z b (Or.inr (Or.inl rfl)) (fun h => absurd h hb_nB)
        · exact hbuild_z a (Or.inl rfl) (fun _ => hge2_2 a b hab_ne (by simp) (by simp) (not_not.mp ha_nB) (not_not.mp hb_nB))

/-- **Master `C5_deg2` Lift (`halfClean_C5_deg2_lift`):**
For ANY connected graph `G` with `6 ≤ Fintype.card V`, `Δ(G) ≤ 5`, `B₀ ⊆ V_E(G)`, `NoRule2 G B₀`,
and ANY triangle `(a, b, c)` with `d(a) = 2, d(b) = 4, d(c) ∈ {2, 4}`, proves `HalfCleanAt G B₀`
from the strong induction hypothesis `hIH` on all strictly smaller connected graphs with `Δ ≤ 5`! -/
theorem halfClean_C5_deg2_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v)) (hNR2 : NoRule2 G B₀)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hda : G.degree a = 2) (hdb : G.degree b = 4) (hdc : G.degree c = 2 ∨ G.degree c = 4)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  rcases hdc with hdc2 | hdc4
  · exact halfClean_C5_deg2_5A hconn hcard hΔ hB₀ hab hac hbc hda hdb hdc2 hIH
  · -- `d(b) = d(c) = 4`, `d(a) = 2` → by `NoRule2`, BOTH `b ∈ B₀` and `c ∈ B₀`!
    have hbB : b ∈ B₀ := mem_B0_of_noRule2 hNR2 hdb hab.symm hbc hac.ne (by rw [hda]; decide) (by rw [hdc4]; decide)
    have hcB : c ∈ B₀ := mem_B0_of_noRule2 hNR2 hdc4 hac.symm hbc.symm hab.ne (by rw [hda]; decide) (by rw [hdb]; decide)
    obtain ⟨b₁, b₂, hb12, _, _, _, _, hNb⟩ := finset_card4_other2
      (by rw [G.card_neighborFinset_eq_degree, hdb]) ((mem_neighborFinset G b a).mpr hab.symm)
      ((mem_neighborFinset G b c).mpr hbc) hac.ne
    obtain ⟨c₁, c₂, hc12, _, _, _, _, hNc⟩ := finset_card4_other2
      (by rw [G.card_neighborFinset_eq_degree, hdc4]) ((mem_neighborFinset G c a).mpr hac.symm)
      ((mem_neighborFinset G c b).mpr hbc.symm) hab.ne
    by_cases hdisj : Disjoint ({b₁, b₂} : Finset V) ({c₁, c₂} : Finset V)
    · exact halfClean_C5_deg2_5B1 hconn hΔ hB₀ hab hac hbc hda hdb hdc4 hNb hNc hdisj hb12 hc12 hIH
    · -- `shared = {b₁, b₂} ∩ {c₁, c₂} ≠ ∅`!
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨x, hxb, hxc⟩ := hdisj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxb hxc
      -- Permute `{b₁, b₂}` and `{c₁, c₂}` so `b₁ = x` and `c₁ = x`!
      have hex_sh : ∃ b' c' : V, G.neighborFinset b = {a, c, x, b'} ∧ G.neighborFinset c = {a, b, x, c'} ∧ x ≠ b' ∧ x ≠ c' := by
        rcases hxb with rfl | rfl <;> rcases hxc with h1 | h2
        · exact ⟨b₂, c₂, hNb, h1 ▸ hNc, hb12, h1 ▸ hc12⟩
        · exact ⟨b₂, c₁, hNb, by rw [hNc, h2]; ext z; simp [or_comm], hb12, h2 ▸ hc12.symm⟩
        · exact ⟨b₁, c₂, by rw [hNb]; ext z; simp [or_comm], h1 ▸ hNc, hb12.symm, h1 ▸ hc12⟩
        · exact ⟨b₁, c₁, by rw [hNb]; ext z; simp [or_comm], by rw [hNc, h2]; ext z; simp [or_comm], hb12.symm, h2 ▸ hc12.symm⟩
      obtain ⟨b', c', hNb', hNc', hxb', hxc'⟩ := hex_sh
      have hbx : G.Adj b x := (mem_neighborFinset G b x).mp (hNb' ▸ by simp)
      have hcx : G.Adj c x := (mem_neighborFinset G c x).mp (hNc' ▸ by simp)
      by_cases h1 : ¬G.Adj x b'
      · exact halfClean_C5_deg2_Htri hconn hcard hΔ hB₀ hab hac hbc hda hdb hdc4 hNb' hcx h1 hbB hIH
      · by_cases h2 : ¬G.Adj x c'
        · exact halfClean_C5_deg2_Htri hconn hcard hΔ hB₀ hac hab hbc.symm hda hdc4 hdb hNc' hbx h2 hcB hIH
        · have hxb'_adj : G.Adj x b' := not_not.mp h1
          have hxc'_adj : G.Adj x c' := not_not.mp h2
          by_cases hbc' : b' = c'
          · exact halfClean_C5_deg2_K4 hconn hΔ hB₀ hab hac hbc hxb'_adj hda hdb hdc4 hNb' (hbc' ▸ hNc') hbB hcB hIH
          · by_cases h3 : G.Adj b' c'
            · exact halfClean_C5_deg2_sh1_del hconn hΔ hB₀ hab hac hbc hxb'_adj hxc'_adj h3 hda hdb hdc4 hNb' hNc' hbB hcB hIH
            · exact halfClean_C5_deg2_sh1_add hconn hΔ hB₀ hab hac hbc hxb'_adj hxc'_adj h3 hbc' hda hdb hdc4 hNb' hNc' hbB hcB hIH

end Erdos583.C1HCC5
