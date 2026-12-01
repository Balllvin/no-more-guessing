import C1HCC3
import C1HCC5Deg2

/-!
# HalfClean `C5_444` Part 1: Structure Lemma & `K₅ - e` Block Lifts

Exports in `Erdos583.C1HCC5`:
1. `c5_444_forces_K5_or_K5me`: Under `¬HasC3 G` and `¬HasC4 G`, any triangle `(u, v, w)` with
   `d(u) = d(v) = d(w) = 4` lies in a `K₅` or `K₅ - e` block `{u, v, w, x, y}` where
   `N(u) = {v, w, x, y}`, `N(v) = {u, w, x, y}`, `N(w) = {u, v, x, y}`.
2. `halfClean_C5_444_K5me_cut`: `¬G.Adj x y` with `d(x) = 3, d(y) ∈ {4, 5}` (cut-vertex `y`).
3. `halfClean_C5_444_K5me_2conn`: `¬G.Adj x y` with `d(x), d(y) ∈ {4, 5}` (3-surgery Book proof:
   `p_other`, `ec0`, and Gap #1 `Q`-split via `lift_sub_plus_edge`!).
-/

open SimpleGraph Finset
open Erdos583.C5BlockReduction Erdos583.C5CleanPair
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C1HCBase
open Erdos583.C1HCC3

namespace Erdos583.C1HCC5

lemma walk_copy_props {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') :
    ((w.copy hu hv).IsPath ↔ w.IsPath) ∧
    (w.copy hu hv).toSubgraph.edgeSet = w.toSubgraph.edgeSet ∧
    (∀ z, z ∈ (w.copy hu hv).support ↔ z ∈ w.support) := by
  subst hu; subst hv; exact ⟨Iff.rfl, rfl, fun _ => Iff.rfl⟩

lemma if_or_eq_add {α : Type*} [DecidableEq α] (z a b : α) (hab : a ≠ b) :
    (if z = a ∨ z = b then (1 : ℕ) else 0) = (if z = a then 1 else 0) + (if z = b then 1 else 0) := by
  by_cases ha : z = a
  · subst ha; simp [hab]
  · by_cases hb : z = b
    · subst hb; simp [ha]
    · simp [ha, hb]

lemma if_two_eq_add_one (P : Prop) [Decidable P] :
    (if P then (2 : ℕ) else 0) = (if P then 1 else 0) + (if P then 1 else 0) := by
  split_ifs <;> rfl

lemma union_rearr_a {α : Type*} (P T1 T2 T3 R : Set α) :
    (P ∪ T1) ∪ (T2 ∪ (T3 ∪ R)) = (P ∪ R) ∪ ((T1 ∪ T2) ∪ T3) := by
  ext e; simp only [Set.mem_union]; tauto

lemma union_rearr_b {α : Type*} (A B T1 T2 T3 R : Set α) :
    ((A ∪ T1) ∪ B) ∪ (T2 ∪ (T3 ∪ R)) = ((R ∪ A) ∪ B) ∪ ((T1 ∪ T2) ∪ T3) := by
  ext e; simp only [Set.mem_union]; tauto

lemma union_rearr_c {α : Type*} (A B P T1 T2 T3 R : Set α) :
    ((A ∪ T1) ∪ B) ∪ ((P ∪ T2) ∪ (T3 ∪ R)) = (((P ∪ R) ∪ A) ∪ B) ∪ ((T1 ∪ T2) ∪ T3) := by
  ext e; simp only [Set.mem_union]; tauto

lemma union_rearr_d {α : Type*} (A B C T1 T2 T3 R : Set α) :
    (A ∪ T1) ∪ ((B ∪ T2) ∪ ((C ∪ T3) ∪ R)) = (((A ∪ B) ∪ R) ∪ C) ∪ ((T1 ∪ T2) ∪ T3) := by
  ext e; simp only [Set.mem_union]; tauto

lemma union_rearr_e {α : Type*} (A B T1 T2 T3 R : Set α) :
    (A ∪ T1) ∪ ((B ∪ T2) ∪ (T3 ∪ R)) = ((R ∪ A) ∪ B) ∪ ((T1 ∪ T2) ∪ T3) := by
  ext e; simp only [Set.mem_union]; tauto

lemma union_rearr_f {α : Type*} (A B T1 T2 T3 R : Set α) :
    T3 ∪ ((A ∪ T1) ∪ ((B ∪ T2) ∪ R)) = ((R ∪ A) ∪ B) ∪ ((T1 ∪ T2) ∪ T3) := by
  ext e; simp only [Set.mem_union]; tauto

/-- If every edge of a non-trivial path `w : G.Walk a b` (`a ≠ b`) has both endpoints satisfying `p`,
then every vertex of `w.support` satisfies `p`. -/
lemma support_mem_of_edgeSet_sub {V : Type*} {G : SimpleGraph V} {p : V → Prop}
    {a b : V} (w : G.Walk a b) (hab : a ≠ b)
    (he : ∀ e ∈ w.toSubgraph.edgeSet, ∀ z ∈ e, p z) :
    ∀ z ∈ w.support, p z := by
  have haux : ∀ {x y : V} (u : G.Walk x y), u.edges ≠ [] →
      (∀ e ∈ u.edges, ∀ z ∈ e, p z) → ∀ z ∈ u.support, p z := by
    intro x y u
    induction u with
    | nil => intro hne; exact absurd rfl hne
    | @cons x y c hxy rest ih =>
      intro _ he' z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with hzx | hrest
      · rw [hzx]; exact he' s(x, y) (by simp) x (by simp)
      · cases rest with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hrest
          exact hrest ▸ he' s(x, y) (by simp) y (by simp)
        | @cons _ w' _ hyw tail =>
          exact ih (by simp) (fun e he0 => he' e (List.mem_cons_of_mem _ he0)) z hrest
  have hne : w.edges ≠ [] := by cases w with | nil => exact absurd rfl hab | cons _ _ => simp
  exact haux w hne (fun e he' => he e ((Walk.mem_edges_toSubgraph _).mpr he'))

/-- Under `¬HasC3 G` and `¬HasC4 G`, any triangle `(u, v, w)` with `d(u) = d(v) = d(w) = 4`
forces `∃ x y, x ≠ y` outside `{u, v, w}` with `N(u) = {v, w, x, y}`, `N(v) = {u, w, x, y}`,
`N(w) = {u, v, x, y}` (`K₅` if `G.Adj x y`, `K₅ - e` if `¬G.Adj x y`). -/
theorem c5_444_forces_K5_or_K5me {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnC3 : ¬ HasC3 G) (hnC4 : ¬ HasC4 G)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4) (hdw : G.degree w = 4) :
    ∃ x y : V, x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w ∧ y ≠ u ∧ y ≠ v ∧ y ≠ w ∧
      G.neighborFinset u = {v, w, x, y} ∧
      G.neighborFinset v = {u, w, x, y} ∧
      G.neighborFinset w = {u, v, x, y} := by
  have huv_ne : u ≠ v := huv.ne; have hvw_ne : v ≠ w := hvw.ne; have hwu_ne : w ≠ u := hwu.ne
  -- Helper: extract the 2 other neighbors of `a` outside `{b, c}` for a degree-4 triangle vertex.
  have hother2 : ∀ {a b c : V}, G.Adj a b → G.Adj a c → b ≠ c → G.degree a = 4 →
      ∃ p q : V, p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c ∧
        ((G.neighborFinset a).erase b).erase c = {p, q} ∧
        G.neighborFinset a = {b, c, p, q} := by
    intro a b c hab hac hbc hda
    have hb_in : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
    have hc_in : c ∈ (G.neighborFinset a).erase b :=
      Finset.mem_erase.mpr ⟨hbc.symm, (mem_neighborFinset G a c).mpr hac⟩
    have hc2 : (((G.neighborFinset a).erase b).erase c).card = 2 := by
      rw [Finset.card_erase_of_mem hc_in, Finset.card_erase_of_mem hb_in,
        G.card_neighborFinset_eq_degree, hda]
    obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp hc2
    have hp_m : p ∈ ((G.neighborFinset a).erase b).erase c := heq ▸ by simp
    have hq_m : q ∈ ((G.neighborFinset a).erase b).erase c := heq ▸ by simp
    have hpc : p ≠ c := (Finset.mem_erase.mp hp_m).1
    have hpb : p ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_m).2).1
    have hap : G.Adj a p := (mem_neighborFinset G a p).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_m))
    have hqc : q ≠ c := (Finset.mem_erase.mp hq_m).1
    have hqb : q ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_m).2).1
    have haq : G.Adj a q := (mem_neighborFinset G a q).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_m))
    refine ⟨p, q, hpq, hap.ne.symm, hpb, hpc, haq.ne.symm, hqb, hqc, heq, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases hzb : z = b; · exact Or.inl hzb
      by_cases hzc : z = c; · exact Or.inr (Or.inl hzc)
      have hm : z ∈ ({p, q} : Finset V) := heq ▸ Finset.mem_erase.mpr ⟨hzc, Finset.mem_erase.mpr ⟨hzb, hz⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact Or.inr (Or.inr hm)
    · rintro (h | h | h | h) <;> rw [h]
      · exact (mem_neighborFinset G a b).mpr hab
      · exact (mem_neighborFinset G a c).mpr hac
      · exact (mem_neighborFinset G a p).mpr hap
      · exact (mem_neighborFinset G a q).mpr haq
  -- Helper: if ANY two of `{a, b, c}` share an extra neighbor outside `{a, b, c}`, then all 3 share the same `{x, y}`!
  have hshared : ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj c a →
      G.degree a = 4 → G.degree b = 4 → G.degree c = 4 →
      ∀ {a₁ a₂ b₁ b₂ : V},
        a₁ ≠ a₂ → a₁ ≠ a → a₁ ≠ b → a₁ ≠ c → a₂ ≠ a → a₂ ≠ b → a₂ ≠ c →
        b₁ ≠ b₂ → b₁ ≠ a → b₁ ≠ b → b₁ ≠ c → b₂ ≠ a → b₂ ≠ b → b₂ ≠ c →
        G.neighborFinset a = {b, c, a₁, a₂} → G.neighborFinset b = {a, c, b₁, b₂} →
        ¬Disjoint ({a₁, a₂} : Finset V) ({b₁, b₂} : Finset V) →
        G.neighborFinset b = {a, c, a₁, a₂} ∧ G.neighborFinset c = {a, b, a₁, a₂} := by
    intro a b c hab hbc hca hda hdb hdc a₁ a₂ b₁ b₂ ha12 ha1a ha1b ha1c ha2a ha2b ha2c
      hb12 hb1a hb1b hb1c hb2a hb2b hb2c hNa hNb hndisj
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨p, hpA, hpB⟩ := hndisj
    -- Reorder `{a₁, a₂} = {p, q}` and `{b₁, b₂} = {p, r}`!
    have hA_pq : ∃ q, ({a₁, a₂} : Finset V) = {p, q} ∧ p ≠ q ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpA
      rcases hpA with hp1 | hp2
      · exact ⟨a₂, by rw [hp1], hp1 ▸ ha12, ha2a, ha2b, ha2c, hp1 ▸ ha1a, hp1 ▸ ha1b, hp1 ▸ ha1c⟩
      · exact ⟨a₁, by rw [hp2, Finset.pair_comm], hp2 ▸ ha12.symm, ha1a, ha1b, ha1c, hp2 ▸ ha2a, hp2 ▸ ha2b, hp2 ▸ ha2c⟩
    have hB_pr : ∃ r, ({b₁, b₂} : Finset V) = {p, r} ∧ p ≠ r ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpB
      rcases hpB with hp1 | hp2
      · exact ⟨b₂, by rw [hp1], hp1 ▸ hb12, hb2a, hb2b, hb2c⟩
      · exact ⟨b₁, by rw [hp2, Finset.pair_comm], hp2 ▸ hb12.symm, hb1a, hb1b, hb1c⟩
    obtain ⟨q, hApq, hpq, hqa, hqb, hqc, hpa, hpb, hpc⟩ := hA_pq
    obtain ⟨r, hBpr, hpr, hra, hrb, hrc⟩ := hB_pr
    have hpair_eq : ∀ {s1 s2 t1 t2 x1 x2 : V}, ({t1, t2} : Finset V) = {x1, x2} →
        ({s1, s2, t1, t2} : Finset V) = {s1, s2, x1, x2} := by
      intro s1 s2 t1 t2 x1 x2 h; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      have hz := Finset.ext_iff.mp h z; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      constructor
      · rintro (h0 | h0 | h0 | h0)
        · exact Or.inl h0
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr (hz.mp (Or.inl h0)))
        · exact Or.inr (Or.inr (hz.mp (Or.inr h0)))
      · rintro (h0 | h0 | h0 | h0)
        · exact Or.inl h0
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr (hz.mpr (Or.inl h0)))
        · exact Or.inr (Or.inr (hz.mpr (Or.inr h0)))
    have hNa' : G.neighborFinset a = {b, c, p, q} := hNa.trans (hpair_eq hApq)
    have hNb' : G.neighborFinset b = {a, c, p, r} := hNb.trans (hpair_eq hBpr)
    by_cases hqr : q = r
    · -- `N(a) = {b, c, p, q}` and `N(b) = {a, c, p, q}`!
      subst hqr
      have hNb_eq : G.neighborFinset b = {a, c, a₁, a₂} := hNb'.trans (hpair_eq hApq.symm)
      -- Now check `G.Adj c p` and `G.Adj c q`!
      by_cases hcp : G.Adj c p
      · by_cases hcq : G.Adj c q
        · refine ⟨hNb_eq, ?_⟩
          have hNc_pq : G.neighborFinset c = {a, b, p, q} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h | h | h | h <;> rw [h]
              · exact (mem_neighborFinset G c a).mpr hca
              · exact (mem_neighborFinset G c b).mpr hbc.symm
              · exact (mem_neighborFinset G c p).mpr hcp
              · exact (mem_neighborFinset G c q).mpr hcq
            · rw [G.card_neighborFinset_eq_degree, hdc,
                Finset.card_insert_of_notMem (by simp [hab.ne, hpa.symm, hqa.symm]),
                Finset.card_insert_of_notMem (by simp [hpb.symm, hqb.symm]),
                Finset.card_pair hpq]
          exact hNc_pq.trans (hpair_eq hApq.symm)
        · -- `G.Adj c p ∧ ¬G.Adj c q` → `HasC3` on `(a, c)`!
          exfalso
          have hrem : ((((G.neighborFinset c).erase a).erase b).erase p).card = 1 := by
            have ha_m : a ∈ G.neighborFinset c := (mem_neighborFinset G c a).mpr hca
            have hb_m : b ∈ (G.neighborFinset c).erase a := Finset.mem_erase.mpr ⟨hab.ne.symm, (mem_neighborFinset G c b).mpr hbc.symm⟩
            have hp_m : p ∈ ((G.neighborFinset c).erase a).erase b :=
              Finset.mem_erase.mpr ⟨hpb, Finset.mem_erase.mpr ⟨hpa, (mem_neighborFinset G c p).mpr hcp⟩⟩
            rw [Finset.card_erase_of_mem hp_m, Finset.card_erase_of_mem hb_m, Finset.card_erase_of_mem ha_m,
              G.card_neighborFinset_eq_degree, hdc]
          obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hrem
          have hz₀_m : z₀ ∈ (((G.neighborFinset c).erase a).erase b).erase p := hz₀ ▸ Finset.mem_singleton_self z₀
          have hcz₀ : G.Adj c z₀ :=
            (mem_neighborFinset G c z₀).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₀_m)))
          have hqz₀ : q ≠ z₀ := fun h => hcq (h ▸ hcz₀)
          have hNa_ac : G.neighborFinset a = {c, b, p, q} := by
            rw [hNa']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (h | h | h | h) <;> simp [h]
          have hNc_ac : G.neighborFinset c = {a, b, p, z₀} := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hz
              by_cases hza : z = a; · exact Or.inl hza
              by_cases hzb : z = b; · exact Or.inr (Or.inl hzb)
              by_cases hzp : z = p; · exact Or.inr (Or.inr (Or.inl hzp))
              have hm : z ∈ ({z₀} : Finset V) :=
                hz₀ ▸ Finset.mem_erase.mpr ⟨hzp, Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hz⟩⟩⟩
              exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hm)))
            · rintro (h | h | h | h) <;> rw [h]
              · exact (mem_neighborFinset G c a).mpr hca
              · exact (mem_neighborFinset G c b).mpr hbc.symm
              · exact (mem_neighborFinset G c p).mpr hcp
              · exact (mem_neighborFinset G c z₀).mpr hcz₀
          exact hnC3 ⟨a, c, b, p, q, z₀, hca.symm, hda, hdc, hpb.symm, hqz₀, hNa_ac, hNc_ac⟩
      · by_cases hcq : G.Adj c q
        · -- `¬G.Adj c p ∧ G.Adj c q` → `HasC3` on `(a, c)`!
          exfalso
          have hrem : ((((G.neighborFinset c).erase a).erase b).erase q).card = 1 := by
            have ha_m : a ∈ G.neighborFinset c := (mem_neighborFinset G c a).mpr hca
            have hb_m : b ∈ (G.neighborFinset c).erase a := Finset.mem_erase.mpr ⟨hab.ne.symm, (mem_neighborFinset G c b).mpr hbc.symm⟩
            have hq_m : q ∈ ((G.neighborFinset c).erase a).erase b :=
              Finset.mem_erase.mpr ⟨hqb, Finset.mem_erase.mpr ⟨hqa, (mem_neighborFinset G c q).mpr hcq⟩⟩
            rw [Finset.card_erase_of_mem hq_m, Finset.card_erase_of_mem hb_m, Finset.card_erase_of_mem ha_m,
              G.card_neighborFinset_eq_degree, hdc]
          obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hrem
          have hz₀_m : z₀ ∈ (((G.neighborFinset c).erase a).erase b).erase q := hz₀ ▸ Finset.mem_singleton_self z₀
          have hcz₀ : G.Adj c z₀ :=
            (mem_neighborFinset G c z₀).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₀_m)))
          have hpz₀ : p ≠ z₀ := fun h => hcp (h ▸ hcz₀)
          have hNa_ac : G.neighborFinset a = {c, b, q, p} := by
            rw [hNa']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (h | h | h | h) <;> simp [h]
          have hNc_ac : G.neighborFinset c = {a, b, q, z₀} := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hz
              by_cases hza : z = a; · exact Or.inl hza
              by_cases hzb : z = b; · exact Or.inr (Or.inl hzb)
              by_cases hzq : z = q; · exact Or.inr (Or.inr (Or.inl hzq))
              have hm : z ∈ ({z₀} : Finset V) :=
                hz₀ ▸ Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hz⟩⟩⟩
              exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hm)))
            · rintro (h | h | h | h) <;> rw [h]
              · exact (mem_neighborFinset G c a).mpr hca
              · exact (mem_neighborFinset G c b).mpr hbc.symm
              · exact (mem_neighborFinset G c q).mpr hcq
              · exact (mem_neighborFinset G c z₀).mpr hcz₀
          exact hnC3 ⟨a, c, b, q, p, z₀, hca.symm, hda, hdc, hqb.symm, hpz₀, hNa_ac, hNc_ac⟩
        · -- `¬G.Adj c p ∧ ¬G.Adj c q` → `HasC4` on `(a, b)` with `(c, p, q)` and `(c, q, p)`!
          exfalso
          have hNb_swap : G.neighborFinset b = {a, c, q, p} := by
            rw [hNb']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (h | h | h | h) <;> simp [h]
          have hs_ne : s(c, p) ≠ s(c, q) := fun h => by
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hpq h2; exact hqc.symm h1
          exact hnC4 ⟨a, b, c, p, q, c, q, p, hab, hda, hdb, hNa', hNb_swap, hcp, hcq, hpq.symm, hs_ne⟩
    · -- `q ≠ r` → `HasC3` on `(a, b)` with common neighbors `c, p`!
      exact absurd ⟨a, b, c, p, q, r, hab, hda, hdb, hpc.symm, hqr, hNa', hNb'⟩ hnC3
  -- Now extract extra neighbor pairs for `u, v, w`!
  obtain ⟨u₁, u₂, hu12, hu1u, hu1v, hu1w, hu2u, hu2v, hu2w, _, hNu⟩ := hother2 huv hwu.symm hvw_ne hdu
  obtain ⟨v₁, v₂, hv12, hv1v, hv1u, hv1w, hv2v, hv2u, hv2w, _, hNv⟩ := hother2 huv.symm hvw hwu_ne.symm hdv
  obtain ⟨w₁, w₂, hw12, hw1w, hw1u, hw1v, hw2w, hw2u, hw2v, _, hNw⟩ := hother2 hwu hvw.symm huv_ne hdw
  have hswap12 : ∀ {s1 s2 t1 t2 : V}, ({s1, s2, t1, t2} : Finset V) = {s2, s1, t1, t2} := by
    intro s1 s2 t1 t2; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (h | h | h | h) <;> simp [h]
  by_cases hduv : Disjoint ({u₁, u₂} : Finset V) ({v₁, v₂} : Finset V)
  · by_cases hduw : Disjoint ({u₁, u₂} : Finset V) ({w₁, w₂} : Finset V)
    · by_cases hdvw : Disjoint ({v₁, v₂} : Finset V) ({w₁, w₂} : Finset V)
      · -- All 3 pairs disjoint → `¬G.Adj w u₁` and `¬G.Adj w v₁` → `HasC4` on `(u, v)`!
        exfalso
        have hwu1 : ¬G.Adj w u₁ := fun h => by
          have hm := hNw ▸ (mem_neighborFinset G w u₁).mpr h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact hu1u h1
          · exact hu1v h2
          · exact Finset.disjoint_left.mp hduw (by simp : u₁ ∈ ({u₁, u₂} : Finset V)) (by rw [h3]; simp)
          · exact Finset.disjoint_left.mp hduw (by simp : u₁ ∈ ({u₁, u₂} : Finset V)) (by rw [h4]; simp)
        have hwv1 : ¬G.Adj w v₁ := fun h => by
          have hm := hNw ▸ (mem_neighborFinset G w v₁).mpr h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact hv1u h1
          · exact hv1v h2
          · exact Finset.disjoint_left.mp hdvw (by simp : v₁ ∈ ({v₁, v₂} : Finset V)) (by rw [h3]; simp)
          · exact Finset.disjoint_left.mp hdvw (by simp : v₁ ∈ ({v₁, v₂} : Finset V)) (by rw [h4]; simp)
        have hu2v2 : u₂ ≠ v₂ := fun h =>
          Finset.disjoint_left.mp hduv (by simp : u₂ ∈ ({u₁, u₂} : Finset V)) (by rw [h]; simp)
        have hu1v1 : u₁ ≠ v₁ := fun h =>
          Finset.disjoint_left.mp hduv (by simp : u₁ ∈ ({u₁, u₂} : Finset V)) (by rw [h]; simp)
        have hs_ne : s(w, u₁) ≠ s(w, v₁) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hu1v1 h2; exact hv1w.symm h1
        exact hnC4 ⟨u, v, w, u₁, u₂, w, v₁, v₂, huv, hdu, hdv, hNu, hNv, hwu1, hwv1, hu2v2, hs_ne⟩
      · have hNv' : G.neighborFinset v = {w, u, v₁, v₂} := hNv.trans hswap12
        have hNw' : G.neighborFinset w = {v, u, w₁, w₂} := hNw.trans hswap12
        obtain ⟨hNw_eq, hNu_eq⟩ := hshared hvw hwu huv hdv hdw hdu
          hv12 hv1v hv1w hv1u hv2v hv2w hv2u hw12 hw1v hw1w hw1u hw2v hw2w hw2u hNv' hNw' hdvw
        exact ⟨v₁, v₂, hv12, hv1u, hv1v, hv1w, hv2u, hv2v, hv2w, hNu_eq, hNv, hNw_eq.trans hswap12⟩
    · have hNu' : G.neighborFinset u = {w, v, u₁, u₂} := hNu.trans hswap12
      obtain ⟨hNw_eq, hNv_eq⟩ := hshared hwu.symm hvw.symm huv.symm hdu hdw hdv
        hu12 hu1u hu1w hu1v hu2u hu2w hu2v hw12 hw1u hw1w hw1v hw2u hw2w hw2v hNu' hNw hduw
      exact ⟨u₁, u₂, hu12, hu1u, hu1v, hu1w, hu2u, hu2v, hu2w, hNu, hNv_eq, hNw_eq⟩
  · obtain ⟨hNv_eq, hNw_eq⟩ := hshared huv hvw hwu hdu hdv hdw
      hu12 hu1u hu1v hu1w hu2u hu2v hu2w hv12 hv1u hv1v hv1w hv2u hv2v hv2w hNu hNv hduv
    exact ⟨u₁, u₂, hu12, hu1u, hu1v, hu1w, hu2u, hu2v, hu2w, hNu, hNv_eq, hNw_eq⟩

set_option maxHeartbeats 400000 in
/-- **`C5_444` Case 1A (`K₅ - e` cut-vertex):** `¬G.Adj x y`, `d(x) = 3`, `d(y) ∈ {4, 5}`.
Removes `{u, v, w, x}` leaving connected `G'` with `d'(y') ∈ {1, 2}` and ZERO `exc_full`. -/
theorem halfClean_C5_444_K5me_cut {V : Type*} [Fintype V] [DecidableEq V]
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
    (hnxy : ¬G.Adj x y) (hdx : G.degree x = 3) (hdy4 : 4 ≤ G.degree y)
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
  have hNx : G.neighborFinset x = {u, v, w} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h]
      · exact (mem_neighborFinset G x u).mpr hux.symm
      · exact (mem_neighborFinset G x v).mpr hvx.symm
      · exact (mem_neighborFinset G x w).mpr hwx.symm
    · rw [G.card_neighborFinset_eq_degree, hdx,
        Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]), Finset.card_pair hvw_ne]
  have huB : u ∈ B₀ := mem_B0_of_noRule2 hNR2 hdu huv hwu.symm hvw_ne (by rw [hdv]; decide) (by rw [hdw]; decide)
  have hvB : v ∈ B₀ := mem_B0_of_noRule2 hNR2 hdv huv.symm hvw hwu_ne.symm (by rw [hdu]; decide) (by rw [hdw]; decide)
  have hwB : w ∈ B₀ := mem_B0_of_noRule2 hNR2 hdw hwu hvw.symm huv_ne (by rw [hdu]; decide) (by rw [hdv]; decide)
  have hx_nB : x ∉ B₀ := fun h => by have := hB₀ x h; rw [hdx] at this; exact absurd this (by decide)
  -- Define `p z := z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ x` and `G' := G.induce p`!
  let p : V → Prop := fun z => z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ x
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
  let : DecidableRel G'.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  let y' : {z : V // p z} := ⟨y, hyu, hyv, hyw, hxy_ne.symm⟩
  -- Only `y` has edges into `{u, v, w, x}`!
  have hbdry_y : ∀ (z : V) (t : V), p z → ¬p t → G.Adj z t → z = y := by
    intro z t hz hnt hzt
    have ht4 : t = u ∨ t = v ∨ t = w ∨ t = x := by
      dsimp [p] at hnt; push Not at hnt
      by_cases h1 : t = u; · exact Or.inl h1
      by_cases h2 : t = v; · exact Or.inr (Or.inl h2)
      by_cases h3 : t = w; · exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr (hnt h1 h2 h3)))
    rcases ht4 with ht | ht | ht | ht <;> subst t
    · have hm := hNu ▸ (mem_neighborFinset G u z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact absurd h hz.2.1
      · exact absurd h hz.2.2.1
      · exact absurd h hz.2.2.2
      · exact h
    · have hm := hNv ▸ (mem_neighborFinset G v z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact absurd h hz.1
      · exact absurd h hz.2.2.1
      · exact absurd h hz.2.2.2
      · exact h
    · have hm := hNw ▸ (mem_neighborFinset G w z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact absurd h hz.1
      · exact absurd h hz.2.1
      · exact absurd h hz.2.2.2
      · exact h
    · have hm := hNx ▸ (mem_neighborFinset G x z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd h hz.1
      · exact absurd h hz.2.1
      · exact absurd h hz.2.2.1
  have hconn' : G'.Connected := connected_of_connected_portal hconn y'
    (fun a b hab => SimpleGraph.Adj.reachable hab)
    (fun a b hnb hab => by rw [show a = y' from Subtype.ext (hbdry_y a.1 b a.2 hnb hab)])
  have hdeg' : ∀ z : {z : V // p z}, G'.degree z = if z = y' then G.degree y - 3 else G.degree z.1 := by
    intro z
    by_cases hzy : z = y'
    · subst hzy; rw [if_pos rfl]
      have hbij : (G'.neighborFinset y').image Subtype.val = (((G.neighborFinset y).erase u).erase v).erase w := by
        ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a.2.2.2.1, a.2.2.1, a.2.1, ha⟩
        · rintro ⟨htw, htv, htu, hyt⟩
          have htx : t ≠ x := fun h => hnxy (h ▸ hyt).symm
          exact ⟨⟨t, htu, htv, htw, htx⟩, hyt, rfl⟩
      have hu_m : u ∈ G.neighborFinset y := (mem_neighborFinset G y u).mpr huy.symm
      have hv_m : v ∈ (G.neighborFinset y).erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, (mem_neighborFinset G y v).mpr hvy.symm⟩
      have hw_m : w ∈ ((G.neighborFinset y).erase u).erase v :=
        Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_erase.mpr ⟨hwu_ne, (mem_neighborFinset G y w).mpr hwy.symm⟩⟩
      rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hv_m, Finset.card_erase_of_mem hu_m,
        G.card_neighborFinset_eq_degree]; omega
    · rw [if_neg hzy]
      have hbij : (G'.neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext t; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hzt
          have hpt : p t := by
            by_contra hnt; exact hzy (Subtype.ext (hbdry_y z.1 t z.2 hnt hzt))
          exact ⟨⟨t, hpt⟩, hzt, rfl⟩
      rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        G.card_neighborFinset_eq_degree]
  have hΔ' : ∀ z, G'.degree z ≤ 5 := fun z => by
    rw [hdeg' z]; by_cases hzy : z = y'
    · rw [if_pos hzy]; have := hΔ y; omega
    · rw [if_neg hzy]; exact hΔ z.1
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨u, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀ ∧ z ≠ y')
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => by
    simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [hdeg' z, if_neg hz.2]; exact hB₀ z.1 hz.1
  -- ZERO `exc_full` for `(G', B₀')`!
  have hnot_exc : ¬(IsExcGraph G' ∧ ∀ z, Even (G'.degree z) → z ∈ B₀') := by
    rintro ⟨hexc, hall⟩
    have hdy5 := hΔ y
    have hdy' : G'.degree y' = G.degree y - 3 := by rw [hdeg' y', if_pos rfl]
    by_cases hdy_eq4 : G.degree y = 4
    · have hd1 : G'.degree y' = 1 := by omega
      rcases hexc with hK3 | hK5 | hK5me
      · have := isK3_degree hK3 y'; omega
      · have := isK5_degree hK5 y'; omega
      · obtain ⟨hc5, o₁, o₂, ho, hno, hfull⟩ := hK5me
        have := isK5MinusE_degree hc5 ho hno hfull y'; split_ifs at this <;> omega
    · have hd2 : G'.degree y' = 2 := by omega
      have hy'_in := hall y' (by rw [hd2]; decide)
      simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hy'_in
      exact hy'_in.2 rfl
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).1 hnot_exc
  -- All 9 edges touching `{u, v, w, x}`:
  let K9 : Set (Sym2 V) := {s(y, u), s(u, v), s(v, x), s(y, v), s(v, w), s(w, u), s(y, w), s(w, x), s(x, u)}
  have hG_part : (Sym2.map Subtype.val '' G'.edgeSet) ∪ K9 = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, Set.mem_image, SimpleGraph.mem_edgeSet, K9, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨e', he', hmap⟩ | hK)
      · induction e' using Sym2.ind with | _ a' b' =>
        simp only [SimpleGraph.mem_edgeSet] at he'
        have hm : s(a'.1, b'.1) = s(a, b) := hmap
        rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he'; exact he'.symm
      · rcases hK with h | h | h | h | h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]) <;>
          first
            | exact huy | exact huy.symm | exact huv | exact huv.symm | exact hvx | exact hvx.symm
            | exact hvy | exact hvy.symm | exact hvw | exact hvw.symm | exact hwu | exact hwu.symm
            | exact hwy | exact hwy.symm | exact hwx | exact hwx.symm | exact hux | exact hux.symm
    · intro hab
      by_cases hpa : p a
      · by_cases hpb : p b
        · exact Or.inl ⟨s(⟨a, hpa⟩, ⟨b, hpb⟩), hab, rfl⟩
        · have hay : a = y := hbdry_y a b hpa hpb hab; subst a
          have hb_m : b = u ∨ b = v ∨ b = w := by
            dsimp [p] at hpb; push Not at hpb
            by_cases h1 : b = u; · exact Or.inl h1
            by_cases h2 : b = v; · exact Or.inr (Or.inl h2)
            by_cases h3 : b = w; · exact Or.inr (Or.inr h3)
            exact absurd (hpb h1 h2 h3 ▸ hab.symm) hnxy
          rcases hb_m with hb | hb | hb <;> rw [hb] <;> simp
      · by_cases hpb : p b
        · have hby : b = y := hbdry_y b a hpb hpa hab.symm; subst b
          have ha_m : a = u ∨ a = v ∨ a = w := by
            dsimp [p] at hpa; push Not at hpa
            by_cases h1 : a = u; · exact Or.inl h1
            by_cases h2 : a = v; · exact Or.inr (Or.inl h2)
            by_cases h3 : a = w; · exact Or.inr (Or.inr h3)
            exact absurd (hpa h1 h2 h3 ▸ hab) hnxy
          rcases ha_m with ha | ha | ha <;> rw [ha] <;> simp [Sym2.eq_swap]
        · -- Both `a, b ∈ {u, v, w, x}`!
          have ha4 : a = u ∨ a = v ∨ a = w ∨ a = x := by
            dsimp [p] at hpa; push Not at hpa
            by_cases h1 : a = u; · exact Or.inl h1
            by_cases h2 : a = v; · exact Or.inr (Or.inl h2)
            by_cases h3 : a = w; · exact Or.inr (Or.inr (Or.inl h3))
            exact Or.inr (Or.inr (Or.inr (hpa h1 h2 h3)))
          have hb4 : b = u ∨ b = v ∨ b = w ∨ b = x := by
            dsimp [p] at hpb; push Not at hpb
            by_cases h1 : b = u; · exact Or.inl h1
            by_cases h2 : b = v; · exact Or.inr (Or.inl h2)
            by_cases h3 : b = w; · exact Or.inr (Or.inr (Or.inl h3))
            exact Or.inr (Or.inr (Or.inr (hpb h1 h2 h3)))
          rcases ha4 with ha | ha | ha | ha <;> rcases hb4 with hb | hb | hb | hb <;>
            (rw [ha, hb] at hab ⊢; first | exact absurd rfl (G.ne_of_adj hab) | simp [Sym2.eq_swap])
  have hG'_disj_K9 : Disjoint (Sym2.map Subtype.val '' G'.edgeSet) K9 := by
    rw [Set.disjoint_left]; rintro e ⟨e', _, rfl⟩ hK
    induction e' using Sym2.ind with | _ a' b' =>
    simp only [K9, Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    have ha' := a'.2; have hb' := b'.2
    rcases hK with h | h | h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | exact ha'.1 h1 | exact ha'.2.1 h1 | exact ha'.2.2.1 h1 | exact ha'.2.2.2 h1
        | exact hb'.1 h2 | exact hb'.2.1 h2 | exact hb'.2.2.1 h2 | exact hb'.2.2.2 h2
        | exact ha'.1 h2 | exact ha'.2.1 h2 | exact ha'.2.2.1 h2 | exact ha'.2.2.2 h2
        | exact hb'.1 h1 | exact hb'.2.1 h1 | exact hb'.2.2.1 h1 | exact hb'.2.2.2 h1
  -- The 3 explicit walks on `K9`:
  let T1 : G.Walk y x := Walk.cons huy.symm (Walk.cons huv (Walk.cons hvx Walk.nil))
  let T2 : G.Walk y u := Walk.cons hvy.symm (Walk.cons hvw (Walk.cons hwu Walk.nil))
  let T3 : G.Walk y u := Walk.cons hwy.symm (Walk.cons hwx (Walk.cons hux.symm Walk.nil))
  have hT1_p : T1.IsPath := Walk.IsPath.mk' (by simp [T1, hyu, hyv, hxy_ne.symm, huv_ne, hxu.symm, hxv.symm])
  have hT2_p : T2.IsPath := Walk.IsPath.mk' (by simp [T2, hyv, hyw, hyu, hvw_ne, huv_ne.symm, hwu_ne])
  have hT3_p : T3.IsPath := Walk.IsPath.mk' (by simp [T3, hyw, hxy_ne.symm, hyu, hxw.symm, hwu_ne, hxu])
  have hT1_e : T1.toSubgraph.edgeSet = {s(y, u), s(u, v), s(v, x)} := by
    ext e; simp only [T1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT2_e : T2.toSubgraph.edgeSet = {s(y, v), s(v, w), s(w, u)} := by
    ext e; simp only [T2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT3_e : T3.toSubgraph.edgeSet = {s(y, w), s(w, x), s(x, u)} := by
    ext e; simp only [T3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hT12_d : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet := by
    rw [hT1_e, hT2_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
  have hT13_d : Disjoint T1.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
    rw [hT1_e, hT3_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
  have hT23_d : Disjoint T2.toSubgraph.edgeSet T3.toSubgraph.edgeSet := by
    rw [hT2_e, hT3_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
  have hT123_u : T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet ∪ T3.toSubgraph.edgeSet = K9 := by
    rw [hT1_e, hT2_e, hT3_e]; ext e; simp only [K9, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  have hsubG' : ∀ a b : {z : V // p z}, G'.Adj a b → G.Adj a.1 b.1 := fun _ _ h => h
  have hB0_card : B₀.card = B₀'.card + 3 + if y ∈ B₀ then 1 else 0 := by
    let S' : Finset V := B₀'.image Subtype.val
    have hS'_card : S'.card = B₀'.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hB0_eq : B₀ = S' ∪ ({u, v, w} : Finset V) ∪ (if y ∈ B₀ then {y} else ∅) := by
      ext z; simp only [S', B₀', Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases h1 : z = u; · exact Or.inl (Or.inr (Or.inl h1))
        by_cases h2 : z = v; · exact Or.inl (Or.inr (Or.inr (Or.inl h2)))
        by_cases h3 : z = w; · exact Or.inl (Or.inr (Or.inr (Or.inr h3)))
        by_cases h4 : z = x; · exact absurd (h4 ▸ hz) hx_nB
        by_cases h5 : z = y
        · subst z; rw [if_pos hz]; exact Or.inr (Finset.mem_singleton_self y)
        · exact Or.inl (Or.inl ⟨⟨z, h1, h2, h3, h4⟩, ⟨hz, fun h => h5 (congrArg Subtype.val h)⟩, rfl⟩)
      · rintro ((⟨a, ⟨ha, _⟩, rfl⟩ | (rfl | rfl | rfl)) | hyz)
        · exact ha
        · exact huB
        · exact hvB
        · exact hwB
        · split_ifs at hyz with hyB
          · exact Finset.mem_singleton.mp hyz ▸ hyB
          · simp at hyz
    have hd1 : Disjoint S' ({u, v, w} : Finset V) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [S', Finset.mem_image] at hz1; obtain ⟨a, _, rfl⟩ := hz1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with h | h | h; exact a.2.1 h; exact a.2.2.1 h; exact a.2.2.2.1 h
    have hd2 : Disjoint (S' ∪ {u, v, w}) (if y ∈ B₀ then {y} else ∅) := by
      split_ifs with hyB
      · rw [Finset.disjoint_singleton_right]; intro hm
        simp only [S', B₀', Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with ⟨a, ⟨_, hne⟩, ha⟩ | (h | h | h)
        · exact hne (Subtype.ext ha)
        · exact hyu h
        · exact hyv h
        · exact hyw h
      · exact Finset.disjoint_empty_right _
    have hy_card : (if y ∈ B₀ then ({y} : Finset V) else ∅).card = if y ∈ B₀ then 1 else 0 := by
      split_ifs <;> simp
    conv_lhs => rw [hB0_eq]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hS'_card,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]), Finset.card_pair hvw_ne, hy_card]
  -- Split on `d(y) = 4` vs `d(y) = 5`!
  have hdy5 := hΔ y
  by_cases hdy4_eq : G.degree y = 4
  · -- **`d(y) = 4`, `d'(y') = 1`:** unique piece `P` ends at `y'`!
    have hdy' : G'.degree y' = 1 := by rw [hdeg' y', if_pos rfl, hdy4_eq]
    have hecy' : endCount L' y' = 1 := hcl'.2.1 y' (by rw [hdy']; exact odd_one)
    obtain ⟨P, R, hperm, hPy'⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount L' y')
    obtain ⟨Q, hQs, hQe, hQsup⟩ := orient_snd P y' hPy'
    have hpd' : PairwiseEdgeDisj (P :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
    have hLR_props := liftSub_list_props hsubG' R hpd'.2
    let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
    have hQG_props := liftSub_piece_props hsubG' Q
    let QG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q
    have hQG_s : QG.snd = y := congrArg Subtype.val hQs
    let wQ : G.Walk Q.fst.1 y := QG.walk.copy rfl hQG_s
    have hwQ_pr := walk_copy_props QG.walk rfl hQG_s
    have hwQ_p : wQ.IsPath := hwQ_pr.1.mpr QG.isPath
    have hwQ_e : wQ.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet :=
      hwQ_pr.2.1.trans (hQG_props.2.2.1.trans (congrArg _ hQe))
    have hwQ_sub : ∀ z ∈ wQ.support, p z := fun z hz => by
      obtain ⟨a, _, rfl⟩ := (hQG_props.2.2.2 z).mp ((hwQ_pr.2.2 z).mp hz); exact a.2
    obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail wQ hwQ_p T1 hT1_p hxy_ne.symm (fun z hz1 hz2 => by
      have hpz := hwQ_sub z hz1
      simp only [T1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd rfl hpz.1
      · exact absurd rfl hpz.2.1
      · exact absurd rfl hpz.2.2.2)
    let M2 : PathPiece G := ⟨y, u, T2, hT2_p, hyu⟩
    let M3 : PathPiece G := ⟨y, u, T3, hT3_p, hyu⟩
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
    have hS_T : ∀ (S : Set (Sym2 {z : V // p z})) (T : Set (Sym2 V)), S ⊆ G'.edgeSet → T ⊆ K9 →
        Disjoint (Sym2.map Subtype.val '' S) T := fun S T hS hT =>
      hG'_disj_K9.mono (Set.image_mono hS) hT
    have hT1_sub : T1.toSubgraph.edgeSet ⊆ K9 := hT123_u ▸ Set.subset_union_left.trans Set.subset_union_left
    have hT2_sub : T2.toSubgraph.edgeSet ⊆ K9 := hT123_u ▸ Set.subset_union_right.trans Set.subset_union_left
    have hT3_sub : T3.toSubgraph.edgeSet ⊆ K9 := hT123_u ▸ Set.subset_union_right
    have hec_L : ∀ z : V, endCount (M1 :: M2 :: M3 :: LR) z =
        (if hz : p z ∧ z ≠ y then endCount L' ⟨z, hz.1⟩ else 0) +
          (if z = x then 1 else 0) + (if z = y then 2 else 0) + (if z = u then 2 else 0) := by
      intro z
      rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hLR_props.2.2 z]
      simp only [M2, M3]
      have hQf_ne_y : Q.fst ≠ y' := hQs ▸ Q.ne_ends
      have hQf_ne_x : Q.fst.1 ≠ x := Q.fst.2.2.2.2
      have h1 := if_or_eq_add z Q.fst.1 x hQf_ne_x
      have h2 := if_or_eq_add z y u hyu
      rw [if_two_eq_add_one (z = y), if_two_eq_add_one (z = u)]
      by_cases hpz : p z
      · by_cases hzy : z = y
        · subst z
          rw [dif_pos hpz, dif_neg (fun h => h.2 rfl)]
          have hR0 : endCount R ⟨y, hpz⟩ = 0 := by
            have := endCount_of_perm hperm y'
            rw [endCount_cons_eq, if_pos hPy'] at this
            have heq' : (⟨y, hpz⟩ : {z : V // p z}) = y' := rfl
            rw [heq']; omega
          have hQf_ny : y ≠ Q.fst.1 := fun h => hQf_ne_y (Subtype.ext h.symm)
          rw [h1, h2, hR0, if_neg hQf_ny]; omega
        · rw [dif_pos hpz, dif_pos ⟨hpz, hzy⟩, endCount_of_perm hperm, endCount_cons_eq]
          have hiff : (z = Q.fst.1) ↔ (⟨z, hpz⟩ = P.fst ∨ ⟨z, hpz⟩ = P.snd) := by
            rw [← hQsup.2 ⟨z, hpz⟩, hQs]
            exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) hzy)⟩
          rw [h1, h2, if_congr hiff rfl rfl]; omega
      · rw [dif_neg hpz, dif_neg (fun h => hpz h.1)]
        have hQf_nz : z ≠ Q.fst.1 := fun h => hpz (by rw [h]; exact Q.fst.2)
        rw [h1, h2, if_neg hQf_nz]; omega
    refine ⟨M1 :: M2 :: M3 :: LR, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun X hX => ?_, ?_⟩
      · rcases List.mem_cons.mp hX with rfl | hX
        · rw [hM1e, hwQ_e, Set.disjoint_union_left]; exact ⟨hS_T _ _ hP_sub hT2_sub, hT12_d⟩
        rcases List.mem_cons.mp hX with rfl | hXR
        · rw [hM1e, hwQ_e, Set.disjoint_union_left]; exact ⟨hS_T _ _ hP_sub hT3_sub, hT13_d⟩
        · have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' edgeUnion R := fun e he =>
            hLR_props.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          rw [hM1e, hwQ_e, Set.disjoint_union_left]
          exact ⟨(himg_disj _ _ hPR_d).mono Set.Subset.rfl hXsub, (hS_T _ _ hR_sub hT1_sub).symm.mono Set.Subset.rfl hXsub⟩
      · rw [List.pairwise_cons]
        refine ⟨fun X hX => ?_, ?_⟩
        · rcases List.mem_cons.mp hX with rfl | hXR
          · exact hT23_d
          · have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' edgeUnion R := fun e he =>
              hLR_props.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            exact (hS_T _ _ hR_sub hT2_sub).symm.mono Set.Subset.rfl hXsub
        · rw [List.pairwise_cons]
          refine ⟨fun X hXR => ?_, hLR_props.1⟩
          have hXsub : X.walk.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' edgeUnion R := fun e he =>
            hLR_props.2.1 ▸ Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          exact (hS_T _ _ hR_sub hT3_sub).symm.mono Set.Subset.rfl hXsub
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hwQ_e, hLR_props.2.1]
      change (Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet ∪ T1.toSubgraph.edgeSet) ∪
        (T2.toSubgraph.edgeSet ∪ (T3.toSubgraph.edgeSet ∪ Sym2.map Subtype.val '' edgeUnion R)) = G.edgeSet
      rw [← hG_part, ← hU_PR, ← hT123_u, Set.image_union]; ac_rfl
    · refine ⟨fun z hodd => ?_, fun z hev => ?_⟩
      · rw [hec_L z]
        by_cases hzu : z = u; · subst hzu; rw [hdu] at hodd; exact absurd hodd (by decide)
        by_cases hzv : z = v; · subst hzv; rw [hdv] at hodd; exact absurd hodd (by decide)
        by_cases hzw : z = w; · subst hzw; rw [hdw] at hodd; exact absurd hodd (by decide)
        by_cases hzx : z = x; · subst hzx; simp [p, hxy_ne, hxu]
        have hpz : p z := ⟨hzu, hzv, hzw, hzx⟩
        by_cases hzy : z = y; · subst hzy; rw [hdy4_eq] at hodd; exact absurd hodd (by decide)
        rw [dif_pos ⟨hpz, hzy⟩, if_neg hzx, if_neg hzy, if_neg hzu, add_zero, add_zero, add_zero]
        have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzy (congrArg Subtype.val h))]
        exact hcl'.2.1 ⟨z, hpz⟩ (hd_eq ▸ hodd)
      · rw [hec_L z]
        by_cases hzu : z = u; · subst hzu; simp [p, hyu.symm, hxu.symm]
        by_cases hzv : z = v; · subst hzv; simp [p, hyv.symm, hxv.symm, huv_ne.symm]
        by_cases hzw : z = w; · subst hzw; simp [p, hyw.symm, hxw.symm, hwu_ne]
        by_cases hzx : z = x; · subst hzx; rw [hdx] at hev; exact absurd hev (by decide)
        have hpz : p z := ⟨hzu, hzv, hzw, hzx⟩
        by_cases hzy : z = y; · subst hzy; simp [hpz, hxy_ne.symm, hyu]
        rw [dif_pos ⟨hpz, hzy⟩, if_neg hzx, if_neg hzy, if_neg hzu, add_zero, add_zero, add_zero]
        have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzy (congrArg Subtype.val h))]
        exact hcl'.2.2 ⟨z, hpz⟩ (hd_eq ▸ hev)
    · -- Budget!
      have hsub : B₀ ∩ evenSupport G (M1 :: M2 :: M3 :: LR) ⊆
          (B₀' ∩ evenSupport G' L').image Subtype.val ∪ {u} ∪ (if y ∈ B₀ then {y} else ∅) := by
        intro z hz
        simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨hzB, _, hec_pos⟩
        rw [hec_L z] at hec_pos
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, evenSupport, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hzu : z = u; · exact Or.inl (Or.inr hzu)
        by_cases hzv : z = v; · subst hzv; simp [p, hyv.symm, hxv.symm, huv_ne.symm] at hec_pos
        by_cases hzw : z = w; · subst hzw; simp [p, hyw.symm, hxw.symm, hwu_ne] at hec_pos
        by_cases hzx : z = x; · exact absurd (hzx ▸ hzB) hx_nB
        have hpz : p z := ⟨hzu, hzv, hzw, hzx⟩
        by_cases hzy : z = y
        · subst hzy; rw [if_pos hzB]; exact Or.inr (Finset.mem_singleton_self z)
        · rw [dif_pos ⟨hpz, hzy⟩, if_neg hzx, if_neg hzy, if_neg hzu, add_zero, add_zero, add_zero] at hec_pos
          have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by
            rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzy (congrArg Subtype.val h))]
          refine Or.inl (Or.inl ⟨⟨z, hpz⟩, ⟨?_, ⟨hd_eq ▸ hB₀ z hzB, hec_pos⟩⟩, rfl⟩)
          simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hzB, fun h => hzy (congrArg Subtype.val h)⟩
      have hcard_le := Finset.card_le_card hsub
      have hc1 : ((B₀' ∩ evenSupport G' L').image Subtype.val ∪ {u} ∪ (if y ∈ B₀ then {y} else ∅)).card ≤
          (B₀' ∩ evenSupport G' L').card + 1 + if y ∈ B₀ then 1 else 0 := by
        calc ((B₀' ∩ evenSupport G' L').image Subtype.val ∪ {u} ∪ (if y ∈ B₀ then {y} else ∅)).card
            ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val ∪ {u}).card + (if y ∈ B₀ then ({y} : Finset V) else ∅).card :=
              Finset.card_union_le _ _
          _ ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val).card + ({u} : Finset V).card +
                (if y ∈ B₀ then ({y} : Finset V) else ∅).card := by gcongr; exact Finset.card_union_le _ _
          _ = (B₀' ∩ evenSupport G' L').card + 1 + if y ∈ B₀ then 1 else 0 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton]; split_ifs <;> simp
      by_cases hyB : y ∈ B₀ <;> simp only [hyB, ↓reduceIte] at hB0_card hc1 hcard_le <;> omega
  · -- **`d(y) = 5`, `d'(y') = 2`:** `ec'(y') ∈ {0, 2}` → `two_tail_surgery` with `T2, T3` + `T1`!
    have hdy5_eq : G.degree y = 5 := by omega
    have hdy' : G'.degree y' = 2 := by rw [hdeg' y', if_pos rfl, hdy5_eq]
    have hy_nB : y ∉ B₀ := fun h => by have := hB₀ y h; rw [hdy5_eq] at this; exact absurd this (by decide)
    -- Extract `LR`, `wA : pA ⇝ y`, `wB : y ⇝ pB` covering `G'`!
    have hex_AB : ∃ (LR : List (PathPiece G)) (pA pB : V) (wA : G.Walk pA y) (wB : G.Walk y pB),
        PairwiseEdgeDisj LR ∧ wA.IsPath ∧ wB.IsPath ∧
        (∀ z ∈ wA.support, p z) ∧ (∀ z ∈ wB.support, p z) ∧
        Disjoint wA.toSubgraph.edgeSet wB.toSubgraph.edgeSet ∧
        Disjoint (edgeUnion LR) wA.toSubgraph.edgeSet ∧
        Disjoint (edgeUnion LR) wB.toSubgraph.edgeSet ∧
        edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet = Sym2.map Subtype.val '' G'.edgeSet ∧
        (∀ z : V, endCount LR z + (if z = pA then 1 else 0) + (if z = pB then 1 else 0) =
          if hz : p z ∧ z ≠ y then endCount L' ⟨z, hz.1⟩ else 0) := by
      have hec02 : endCount L' y' = 0 ∨ endCount L' y' = 2 := hcl'.2.2 y' (by rw [hdy']; decide)
      have himg_disj : ∀ S1 S2 : Set (Sym2 {z : V // p z}), Disjoint S1 S2 →
          Disjoint (Sym2.map Subtype.val '' S1) (Sym2.map Subtype.val '' S2) := fun S1 S2 hd =>
        Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hd
      rcases hec02 with h0 | h2
      · -- `ec'(y') = 0`: unique internal piece `P` through `y'`!
        obtain ⟨P, R, hperm, hyP, hyPf, hyPs⟩ := exists_internal_piece_at hcl'.1 (by omega : 0 < G'.degree y') h0
        have hpd' : PairwiseEdgeDisj (P :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
        obtain ⟨A, B, hAf, hAs, hBf, hBs, hABd, hABu, _, _, _⟩ := split_piece_at_vertex P hyP hyPf hyPs
        have hLR_p := liftSub_list_props hsubG' R hpd'.2
        let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
        have hAG_p := liftSub_piece_props hsubG' A
        have hBG_p := liftSub_piece_props hsubG' B
        let AG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective A
        let BG := PathPiece.map (liftSubHom hsubG') Subtype.val_injective B
        let wA : G.Walk A.fst.1 y := AG.walk.copy rfl (congrArg Subtype.val hAs)
        let wB : G.Walk y B.snd.1 := BG.walk.copy (congrArg Subtype.val hBf) rfl
        have hwA_pr := walk_copy_props AG.walk rfl (congrArg Subtype.val hAs)
        have hwB_pr := walk_copy_props BG.walk (congrArg Subtype.val hBf) rfl
        have hwA_e : wA.toSubgraph.edgeSet = Sym2.map Subtype.val '' A.walk.toSubgraph.edgeSet :=
          hwA_pr.2.1.trans hAG_p.2.2.1
        have hwB_e : wB.toSubgraph.edgeSet = Sym2.map Subtype.val '' B.walk.toSubgraph.edgeSet :=
          hwB_pr.2.1.trans hBG_p.2.2.1
        refine ⟨LR, A.fst.1, B.snd.1, wA, wB, hLR_p.1, hwA_pr.1.mpr AG.isPath, hwB_pr.1.mpr BG.isPath,
          fun z hz => by obtain ⟨a, _, rfl⟩ := (hAG_p.2.2.2 z).mp ((hwA_pr.2.2 z).mp hz); exact a.2,
          fun z hz => by obtain ⟨a, _, rfl⟩ := (hBG_p.2.2.2 z).mp ((hwB_pr.2.2 z).mp hz); exact a.2,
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
          fun z => by
            rw [hLR_p.2.2 z]
            have hAB_ne : A.fst.1 ≠ B.snd.1 := fun h => P.ne_ends (Subtype.ext (hAf ▸ hBs ▸ h))
            have hsum_AB := (if_or_eq_add z A.fst.1 B.snd.1 hAB_ne).symm
            by_cases hpz : p z
            · by_cases hzy : z = y
              · subst z; rw [dif_pos hpz, dif_neg (fun h => h.2 rfl)]
                have hR0 : endCount R ⟨y, hpz⟩ = 0 := by
                  have := endCount_of_perm hperm y'
                  rw [endCount_cons_eq, h0] at this
                  have heq' : (⟨y, hpz⟩ : {z : V // p z}) = y' := rfl
                  rw [heq']; omega
                have h1 : y ≠ A.fst.1 := fun h => hyPf (Subtype.ext (hAf ▸ h))
                have h2 : y ≠ B.snd.1 := fun h => hyPs (Subtype.ext (hBs ▸ h))
                rw [hR0, if_neg h1, if_neg h2]
              · rw [dif_pos hpz, dif_pos ⟨hpz, hzy⟩, endCount_of_perm hperm, endCount_cons_eq, add_assoc, hsum_AB]
                have hiff : (z = A.fst.1 ∨ z = B.snd.1) ↔ (⟨z, hpz⟩ = P.fst ∨ ⟨z, hpz⟩ = P.snd) := by
                  rw [hAf, hBs]; constructor <;> rintro (h | h)
                  · exact Or.inl (Subtype.ext h)
                  · exact Or.inr (Subtype.ext h)
                  · exact Or.inl (congrArg Subtype.val h)
                  · exact Or.inr (congrArg Subtype.val h)
                rw [if_congr hiff rfl rfl, add_comm]
            · rw [dif_neg hpz, dif_neg (fun h => hpz h.1),
                if_neg (fun h => hpz (by rw [h]; exact A.fst.2)),
                if_neg (fun h => hpz (by rw [h]; exact B.snd.2))]⟩
      · -- `ec'(y') = 2`: two pieces `P₁, P₂` ending at `y'`!
        obtain ⟨P₁, R₁, hperm1, hP1y'⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount L' y')
        have hecR1 : endCount R₁ y' = 1 := by
          have := endCount_of_perm hperm1 y'; rw [endCount_cons_eq, if_pos hP1y'] at this; omega
        obtain ⟨P₂, R, hperm2, hP2y'⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount R₁ y')
        have hperm : L'.Perm (P₁ :: P₂ :: R) := hperm1.trans (hperm2.cons P₁)
        have hpd' : PairwiseEdgeDisj (P₁ :: P₂ :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
        have hpd2 := hpd'.2; rw [List.pairwise_cons] at hpd2
        obtain ⟨Q1, hQ1s, hQ1e, hQ1sup⟩ := orient_snd P₁ y' hP1y'
        obtain ⟨Q2, hQ2s, hQ2e, hQ2sup⟩ := orient_snd P₂ y' hP2y'
        have hLR_p := liftSub_list_props hsubG' R hpd2.2
        let LR := R.map (PathPiece.map (liftSubHom hsubG') Subtype.val_injective)
        have hQ1G_p := liftSub_piece_props hsubG' Q1
        have hQ2G_p := liftSub_piece_props hsubG' Q2
        let Q1G := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q1
        let Q2G := PathPiece.map (liftSubHom hsubG') Subtype.val_injective Q2
        let wA : G.Walk Q1.fst.1 y := Q1G.walk.copy rfl (congrArg Subtype.val hQ1s)
        let wB : G.Walk y Q2.fst.1 := Q2G.walk.reverse.copy (congrArg Subtype.val hQ2s) rfl
        have hwA_pr := walk_copy_props Q1G.walk rfl (congrArg Subtype.val hQ1s)
        have hwB_pr := walk_copy_props Q2G.walk.reverse (congrArg Subtype.val hQ2s) rfl
        have hwA_e : wA.toSubgraph.edgeSet = Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet :=
          hwA_pr.2.1.trans (hQ1G_p.2.2.1.trans (congrArg _ hQ1e))
        have hwB_e : wB.toSubgraph.edgeSet = Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet := by
          have hrev : Q2G.walk.reverse.toSubgraph.edgeSet = Q2G.walk.toSubgraph.edgeSet := by
            ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
          exact hwB_pr.2.1.trans (hrev.trans (hQ2G_p.2.2.1.trans (congrArg _ hQ2e)))
        refine ⟨LR, Q1.fst.1, Q2.fst.1, wA, wB, hLR_p.1, hwA_pr.1.mpr Q1G.isPath, hwB_pr.1.mpr Q2G.isPath.reverse,
          fun z hz => by obtain ⟨a, _, rfl⟩ := (hQ1G_p.2.2.2 z).mp ((hwA_pr.2.2 z).mp hz); exact a.2,
          fun z hz => by
            have hz' : z ∈ Q2G.walk.support := by simpa [Walk.support_reverse] using (hwB_pr.2.2 z).mp hz
            obtain ⟨a, _, rfl⟩ := (hQ2G_p.2.2.2 z).mp hz'; exact a.2,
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
          fun z => by
            rw [hLR_p.2.2 z]
            by_cases hpz : p z
            · by_cases hzy : z = y
              · subst z; rw [dif_pos hpz, dif_neg (fun h => h.2 rfl)]
                have hR0 : endCount R ⟨y, hpz⟩ = 0 := by
                  have := endCount_of_perm hperm2 y'
                  rw [endCount_cons_eq, if_pos hP2y'] at this
                  have heq' : (⟨y, hpz⟩ : {z : V // p z}) = y' := rfl
                  rw [heq']; omega
                have h1 : y ≠ Q1.fst.1 := fun h => (hQ1s ▸ Q1.ne_ends) (Subtype.ext h.symm)
                have h2 : y ≠ Q2.fst.1 := fun h => (hQ2s ▸ Q2.ne_ends) (Subtype.ext h.symm)
                rw [hR0, if_neg h1, if_neg h2]
              · rw [dif_pos hpz, dif_pos ⟨hpz, hzy⟩, endCount_of_perm hperm, endCount_cons_eq, endCount_cons_eq]
                have hiff1 : (z = Q1.fst.1) ↔ (⟨z, hpz⟩ = P₁.fst ∨ ⟨z, hpz⟩ = P₁.snd) := by
                  rw [← hQ1sup.2 ⟨z, hpz⟩, hQ1s]
                  exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) hzy)⟩
                have hiff2 : (z = Q2.fst.1) ↔ (⟨z, hpz⟩ = P₂.fst ∨ ⟨z, hpz⟩ = P₂.snd) := by
                  rw [← hQ2sup.2 ⟨z, hpz⟩, hQ2s]
                  exact ⟨fun h => Or.inl (Subtype.ext h), fun h => h.elim (congrArg Subtype.val) (fun heq => absurd (congrArg Subtype.val heq) hzy)⟩
                rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]; omega
            · rw [dif_neg hpz, dif_neg (fun h => hpz h.1),
                if_neg (fun h => hpz (by rw [h]; exact Q1.fst.2)),
                if_neg (fun h => hpz (by rw [h]; exact Q2.fst.2))]⟩
    obtain ⟨LR, pA, pB, wA, wB, hpdLR, hwA_p, hwB_p, hwA_sub, hwB_sub, hAB_d, hRA_d, hRB_d, hcov_G', hec_G'⟩ := hex_AB
    have hT1_sub : T1.toSubgraph.edgeSet ⊆ K9 := hT123_u ▸ Set.subset_union_left.trans Set.subset_union_left
    have hT2_sub : T2.toSubgraph.edgeSet ⊆ K9 := hT123_u ▸ Set.subset_union_right.trans Set.subset_union_left
    have hT3_sub : T3.toSubgraph.edgeSet ⊆ K9 := hT123_u ▸ Set.subset_union_right
    have hLR_sub : edgeUnion LR ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_left.trans Set.subset_union_left
    have hwA_esub : wA.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_right.trans Set.subset_union_left
    have hwB_esub : wB.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' G'.edgeSet := hcov_G' ▸ Set.subset_union_right
    obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail wA hwA_p T2 hT2_p hyu (fun z h1 h2 => by
      have hpz := hwA_sub z h1
      simp only [T2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h <;> subst z; rfl; exact absurd rfl hpz.2.1; exact absurd rfl hpz.2.2.1; exact absurd rfl hpz.1)
    obtain ⟨M3, hM3f, hM3s, hM3e, _⟩ := walk_append_tail wB.reverse hwB_p.reverse T3 hT3_p hyu (fun z h1 h2 => by
      have hpz := hwB_sub z (by simpa [Walk.support_reverse] using h1)
      simp only [T3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h <;> subst z; rfl; exact absurd rfl hpz.2.2.1; exact absurd rfl hpz.2.2.2; exact absurd rfl hpz.1)
    have hwB_rev_e : wB.reverse.toSubgraph.edgeSet = wB.toSubgraph.edgeSet := by
      ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
    rw [hwB_rev_e] at hM3e
    let M1 : PathPiece G := ⟨y, x, T1, hT1_p, hxy_ne.symm⟩
    let L2 := M2 :: M3 :: LR
    have hec_L : ∀ z : V, endCount (M1 :: L2) z =
        (if hz : p z ∧ z ≠ y then endCount L' ⟨z, hz.1⟩ else 0) +
          (if z = y then 1 else 0) + (if z = x then 1 else 0) + (if z = u then 2 else 0) := by
      intro z
      rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM2f, hM2s, hM3f, hM3s, ← hec_G' z]
      simp only [M1]
      have hpAu : pA ≠ u := (hwA_sub pA (Walk.start_mem_support _)).1
      have hpBu : pB ≠ u := (hwB_sub pB (Walk.end_mem_support _)).1
      have h1 := if_or_eq_add z y x hxy_ne.symm
      have h2 := if_or_eq_add z pA u hpAu
      have h3 := if_or_eq_add z pB u hpBu
      rw [h1, h2, h3, if_two_eq_add_one (z = u)]; omega
    refine ⟨M1 :: L2, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun X hX => ?_, ?_⟩
      · rcases List.mem_cons.mp hX with rfl | hX
        · rw [hM2e, Set.disjoint_union_right]; exact ⟨(hG'_disj_K9.mono hwA_esub hT1_sub).symm, hT12_d⟩
        rcases List.mem_cons.mp hX with rfl | hXR
        · rw [hM3e, Set.disjoint_union_right]; exact ⟨(hG'_disj_K9.mono hwB_esub hT1_sub).symm, hT13_d⟩
        · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          exact (hG'_disj_K9.mono (hXsub.trans hLR_sub) hT1_sub).symm
      · rw [List.pairwise_cons]
        refine ⟨fun X hX => ?_, ?_⟩
        · rcases List.mem_cons.mp hX with rfl | hXR
          · rw [hM2e, hM3e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
            exact ⟨⟨hAB_d, hG'_disj_K9.mono hwA_esub hT3_sub⟩, ⟨(hG'_disj_K9.mono hwB_esub hT2_sub).symm, hT23_d⟩⟩
          · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            rw [hM2e, Set.disjoint_union_left]
            exact ⟨hRA_d.symm.mono Set.Subset.rfl hXsub, (hG'_disj_K9.mono (hXsub.trans hLR_sub) hT2_sub).symm⟩
        · rw [List.pairwise_cons]
          refine ⟨fun X hXR => ?_, hpdLR⟩
          have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          rw [hM3e, Set.disjoint_union_left]
          exact ⟨hRB_d.symm.mono Set.Subset.rfl hXsub, (hG'_disj_K9.mono (hXsub.trans hLR_sub) hT3_sub).symm⟩
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM2e, hM3e, ← hG_part]
      change T1.toSubgraph.edgeSet ∪ ((_ ∪ _) ∪ ((_ ∪ _) ∪ _)) = _
      rw [← hcov_G', ← hT123_u]; ac_rfl
    · refine ⟨fun z hodd => ?_, fun z hev => ?_⟩
      · rw [hec_L z]
        by_cases hzu : z = u; · subst hzu; rw [hdu] at hodd; exact absurd hodd (by decide)
        by_cases hzv : z = v; · subst hzv; rw [hdv] at hodd; exact absurd hodd (by decide)
        by_cases hzw : z = w; · subst hzw; rw [hdw] at hodd; exact absurd hodd (by decide)
        by_cases hzx : z = x; · subst hzx; simp [p, hxy_ne, hxu]
        have hpz : p z := ⟨hzu, hzv, hzw, hzx⟩
        by_cases hzy : z = y; · subst hzy; simp [hpz, hxy_ne.symm, hyu]
        rw [dif_pos ⟨hpz, hzy⟩, if_neg hzy, if_neg hzx, if_neg hzu, add_zero, add_zero, add_zero]
        have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzy (congrArg Subtype.val h))]
        exact hcl'.2.1 ⟨z, hpz⟩ (hd_eq ▸ hodd)
      · rw [hec_L z]
        by_cases hzu : z = u; · subst hzu; simp [p, hyu.symm, hxu.symm]
        by_cases hzv : z = v; · subst hzv; simp [p, hyv.symm, hxv.symm, huv_ne.symm]
        by_cases hzw : z = w; · subst hzw; simp [p, hyw.symm, hxw.symm, hwu_ne]
        by_cases hzx : z = x; · subst hzx; rw [hdx] at hev; exact absurd hev (by decide)
        have hpz : p z := ⟨hzu, hzv, hzw, hzx⟩
        by_cases hzy : z = y; · subst hzy; rw [hdy5_eq] at hev; exact absurd hev (by decide)
        rw [dif_pos ⟨hpz, hzy⟩, if_neg hzy, if_neg hzx, if_neg hzu, add_zero, add_zero, add_zero]
        have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzy (congrArg Subtype.val h))]
        exact hcl'.2.2 ⟨z, hpz⟩ (hd_eq ▸ hev)
    · have hsub : B₀ ∩ evenSupport G (M1 :: L2) ⊆ (B₀' ∩ evenSupport G' L').image Subtype.val ∪ {u} := by
        intro z hz
        simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨hzB, _, hec_pos⟩
        rw [hec_L z] at hec_pos
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, evenSupport, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hzu : z = u; · exact Or.inr hzu
        by_cases hzv : z = v; · subst hzv; simp [p, hyv.symm, hxv.symm, huv_ne.symm] at hec_pos
        by_cases hzw : z = w; · subst hzw; simp [p, hyw.symm, hxw.symm, hwu_ne] at hec_pos
        by_cases hzx : z = x; · exact absurd (hzx ▸ hzB) hx_nB
        by_cases hzy : z = y; · exact absurd (hzy ▸ hzB) hy_nB
        have hpz : p z := ⟨hzu, hzv, hzw, hzx⟩
        rw [dif_pos ⟨hpz, hzy⟩, if_neg hzy, if_neg hzx, if_neg hzu, add_zero, add_zero, add_zero] at hec_pos
        have hd_eq : G'.degree ⟨z, hpz⟩ = G.degree z := by
          rw [hdeg' ⟨z, hpz⟩, if_neg (fun h => hzy (congrArg Subtype.val h))]
        refine Or.inl ⟨⟨z, hpz⟩, ⟨?_, ⟨hd_eq ▸ hB₀ z hzB, hec_pos⟩⟩, rfl⟩
        simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hzB, fun h => hzy (congrArg Subtype.val h)⟩
      have hc1 : (B₀ ∩ evenSupport G (M1 :: L2)).card ≤ (B₀' ∩ evenSupport G' L').card + 1 := by
        calc (B₀ ∩ evenSupport G (M1 :: L2)).card
            ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val ∪ {u}).card := Finset.card_le_card hsub
          _ ≤ ((B₀' ∩ evenSupport G' L').image Subtype.val).card + ({u} : Finset V).card := Finset.card_union_le _ _
          _ = (B₀' ∩ evenSupport G' L').card + 1 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton]
      rw [if_neg hy_nB] at hB0_card; omega

set_option maxHeartbeats 2000000 in
/-- **`C5_444` Case 1B (`K₅ - e` 2-connected):** `¬G.Adj x y`, `d(x), d(y) ∈ {4, 5}`.
Replaces `{u, v, w}` by `s(x', y')`, calls `lift_sub_plus_edge`, and finishes in 3 surgeries
(`p_other`, `ec0`, and Gap #1 `Q`-split)! -/
theorem halfClean_C5_444_K5me_2conn {V : Type*} [Fintype V] [DecidableEq V]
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
    (hnxy : ¬G.Adj x y) (hdx4 : 4 ≤ G.degree x) (hdy4 : 4 ≤ G.degree y)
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
  have huB : u ∈ B₀ := mem_B0_of_noRule2 hNR2 hdu huv hwu.symm hvw_ne (by rw [hdv]; decide) (by rw [hdw]; decide)
  have hvB : v ∈ B₀ := mem_B0_of_noRule2 hNR2 hdv huv.symm hvw hwu_ne.symm (by rw [hdu]; decide) (by rw [hdw]; decide)
  have hwB : w ∈ B₀ := mem_B0_of_noRule2 hNR2 hdw hwu hvw.symm huv_ne (by rw [hdu]; decide) (by rw [hdv]; decide)
  -- Define `p z := z ≠ u ∧ z ≠ v ∧ z ≠ w` and `G' := (G - {u, v, w}) + s(x', y')`!
  let p : V → Prop := fun z => z ≠ u ∧ z ≠ v ∧ z ≠ w
  let x' : {z : V // p z} := ⟨x, hxu, hxv, hxw⟩
  let y' : {z : V // p z} := ⟨y, hyu, hyv, hyw⟩
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun a b => G.Adj a.1 b.1 ∨ s(a, b) = s(x', y')
      symm := ⟨fun a b h => h.elim (fun hG => Or.inl hG.symm) (fun he => Or.inr (by rw [Sym2.eq_swap]; exact he))⟩
      loopless := ⟨fun a h => h.elim (fun hG => G.ne_of_adj hG rfl) (fun he => by
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hxy_ne (congrArg Subtype.val (h1.symm.trans h2))
        · exact hxy_ne.symm (congrArg Subtype.val (h1.symm.trans h2)))⟩ }
  let : DecidableRel G'.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1 ∨ s(a, b) = s(x', y')))
  have hbdry_xy : ∀ (z t : V), p z → ¬p t → G.Adj z t → z = x ∨ z = y := by
    intro z t hz hnt hzt
    have ht3 : t = u ∨ t = v ∨ t = w := by
      dsimp [p] at hnt; push Not at hnt
      by_cases h1 : t = u; · exact Or.inl h1
      by_cases h2 : t = v; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hnt h1 h2))
    rcases ht3 with ht | ht | ht <;> subst t
    · have hm := hNu ▸ (mem_neighborFinset G u z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.2.1; exact absurd h hz.2.2; exact Or.inl h; exact Or.inr h
    · have hm := hNv ▸ (mem_neighborFinset G v z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.1; exact absurd h hz.2.2; exact Or.inl h; exact Or.inr h
    · have hm := hNw ▸ (mem_neighborFinset G w z).mpr hzt.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h; exact absurd h hz.1; exact absurd h hz.2.1; exact Or.inl h; exact Or.inr h
  have hxy'_adj : G'.Adj x' y' := Or.inr rfl
  have hconn' : G'.Connected := connected_of_connected_portal hconn x'
    (fun a b hab => SimpleGraph.Adj.reachable (Or.inl hab))
    (fun a b hnb hab => by
      rcases hbdry_xy a.1 b a.2 hnb hab with hx | hy
      · rw [show a = x' from Subtype.ext hx]
      · rw [show a = y' from Subtype.ext hy]; exact SimpleGraph.Adj.reachable hxy'_adj.symm)
  have hdeg' : ∀ z : {z : V // p z}, G'.degree z = if z = x' ∨ z = y' then G.degree z.1 - 2 else G.degree z.1 := by
    intro z
    by_cases hzx : z = x'
    · subst hzx; rw [if_pos (Or.inl rfl)]
      have hbij : ((G'.neighborFinset x').erase y').image Subtype.val = (((G.neighborFinset x).erase u).erase v).erase w := by
        ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨a, ⟨hay, ha⟩, rfl⟩
          refine ⟨a.2.2.2, a.2.2.1, a.2.1, ?_⟩
          rcases ha with hG | he
          · exact hG
          · exfalso; rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hay h2
            · exact hxy_ne (congrArg Subtype.val h1)
        · rintro ⟨htw, htv, htu, hxt⟩
          have hty : t ≠ y := fun h => hnxy (h ▸ hxt)
          exact ⟨⟨t, htu, htv, htw⟩, ⟨fun h => hty (congrArg Subtype.val h), Or.inl hxt⟩, rfl⟩
      have hy_in : y' ∈ G'.neighborFinset x' := (mem_neighborFinset G' x' y').mpr hxy'_adj
      have hu_m : u ∈ G.neighborFinset x := (mem_neighborFinset G x u).mpr hux.symm
      have hv_m : v ∈ (G.neighborFinset x).erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, (mem_neighborFinset G x v).mpr hvx.symm⟩
      have hw_m : w ∈ ((G.neighborFinset x).erase u).erase v :=
        Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_erase.mpr ⟨hwu_ne, (mem_neighborFinset G x w).mpr hwx.symm⟩⟩
      have hcard := congrArg Finset.card hbij
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hy_in,
        G'.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hv_m,
        Finset.card_erase_of_mem hu_m, G.card_neighborFinset_eq_degree] at hcard
      have hpos : 1 ≤ G'.degree x' := by
        rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y', hy_in⟩
      change G'.degree x' = G.degree x - 2; omega
    · by_cases hzy : z = y'
      · subst hzy; rw [if_pos (Or.inr rfl)]
        have hbij : ((G'.neighborFinset y').erase x').image Subtype.val = (((G.neighborFinset y).erase u).erase v).erase w := by
          ext t; simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
          constructor
          · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
            refine ⟨a.2.2.2, a.2.2.1, a.2.1, ?_⟩
            rcases ha with hG | he
            · exact hG
            · exfalso; rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hxy_ne.symm (congrArg Subtype.val h1)
              · exact hax h2
          · rintro ⟨htw, htv, htu, hyt⟩
            have htx : t ≠ x := fun h => hnxy (h ▸ hyt).symm
            exact ⟨⟨t, htu, htv, htw⟩, ⟨fun h => htx (congrArg Subtype.val h), Or.inl hyt⟩, rfl⟩
        have hx_in : x' ∈ G'.neighborFinset y' := (mem_neighborFinset G' y' x').mpr hxy'_adj.symm
        have hu_m : u ∈ G.neighborFinset y := (mem_neighborFinset G y u).mpr huy.symm
        have hv_m : v ∈ (G.neighborFinset y).erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, (mem_neighborFinset G y v).mpr hvy.symm⟩
        have hw_m : w ∈ ((G.neighborFinset y).erase u).erase v :=
          Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_erase.mpr ⟨hwu_ne, (mem_neighborFinset G y w).mpr hwy.symm⟩⟩
        have hcard := congrArg Finset.card hbij
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hx_in,
          G'.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hv_m,
          Finset.card_erase_of_mem hu_m, G.card_neighborFinset_eq_degree] at hcard
        have hpos : 1 ≤ G'.degree y' := by
          rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x', hx_in⟩
        change G'.degree y' = G.degree y - 2; omega
      · rw [if_neg (by push Not; exact ⟨hzx, hzy⟩)]
        have hbij : (G'.neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
          ext t; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨a, ha, rfl⟩
            rcases ha with hG | he
            · exact hG
            · exfalso; rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩; exact hzx h1; exact hzy h1
          · intro hzt
            have hpt : p t := by
              by_contra hnt; rcases hbdry_xy z.1 t z.2 hnt hzt with hx | hy
              · exact hzx (Subtype.ext hx)
              · exact hzy (Subtype.ext hy)
            exact ⟨⟨t, hpt⟩, Or.inl hzt, rfl⟩
        rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
          G.card_neighborFinset_eq_degree]
  have hdeg'_par : ∀ z : {z : V // p z}, Even (G'.degree z) ↔ Even (G.degree z.1) := fun z => by
    rw [hdeg' z]; by_cases h : z = x' ∨ z = y'
    · rw [if_pos h]
      have hge2 : 2 ≤ G.degree z.1 := by
        rcases h with rfl | rfl
        · change 2 ≤ G.degree x; omega
        · change 2 ≤ G.degree y; omega
      rw [Nat.even_sub hge2]; simp
    · rw [if_neg h]
  have hΔ' : ∀ z, G'.degree z ≤ 5 := fun z => by
    rw [hdeg' z]; by_cases h : z = x' ∨ z = y'
    · rw [if_pos h]; have := hΔ z.1; omega
    · rw [if_neg h]; exact hΔ z.1
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨u, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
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
        exact Or.inl ⟨⟨z, h1, h2, h3⟩, hz, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | (rfl | rfl | rfl)); exact ha; exact huB; exact hvB; exact hwB
    have hd : Disjoint S' ({u, v, w} : Finset V) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [S', Finset.mem_image] at h1; obtain ⟨a, _, rfl⟩ := h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h; exact a.2.1 h; exact a.2.2.1 h; exact a.2.2.2 h
    rw [hB0_eq, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]), Finset.card_pair hvw_ne]
  -- Pick `X := if x' ∈ B₀' then B₀'.erase x' else B₀'` and obtain `L'`!
  let X : Finset {z : V // p z} := if x' ∈ B₀' then B₀'.erase x' else B₀'
  have hX_ev : ∀ z ∈ X, Even (G'.degree z) := fun z hz => by
    have hzB : z ∈ B₀' := by dsimp [X] at hz; split_ifs at hz; exact Finset.mem_of_mem_erase hz; exact hz
    simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and] at hzB
    exact (hdeg'_par z).mpr (hB₀ z.1 hzB)
  have hex_L' : ∃ L' : List (PathPiece G'), IsCleanDecomp G' L' ∧
      2 * (X ∩ evenSupport G' L').card ≤ if x' ∈ B₀' then B₀'.card - 1 else B₀'.card + 1 := by
    by_cases hxB' : x' ∈ B₀'
    · have hX_eq : X = B₀'.erase x' := if_pos hxB'
      have hx_ev : Even (G'.degree x') := (hdeg'_par x').mpr (hB₀ x (by simpa [B₀'] using hxB'))
      have hne : ¬(IsExcGraph G' ∧ ∀ z, Even (G'.degree z) → z ∈ X) := fun ⟨_, hall⟩ => by
        have := hall x' hx_ev; rw [hX_eq] at this; exact (Finset.mem_erase.mp this).1 rfl
      obtain ⟨L', hcl', hbd'⟩ := (hhc' X hX_ev).1 hne
      refine ⟨L', hcl', ?_⟩
      rw [if_pos hxB', hX_eq]; rw [hX_eq, Finset.card_erase_of_mem hxB'] at hbd'; exact hbd'
    · have hX_eq : X = B₀' := if_neg hxB'
      obtain ⟨L', hcl', hbd'⟩ := (hhc' X hX_ev).2
      refine ⟨L', hcl', ?_⟩
      rw [if_neg hxB', hX_eq]; rw [hX_eq] at hbd'; exact hbd'
  obtain ⟨L', hcl', hbd'⟩ := hex_L'
  -- Partition of `G.edgeSet` into `G_sub` (`{e ∈ G.edgeSet | ∀ z ∈ e, p z}`) and `K9`!
  let K9 : Set (Sym2 V) := {s(x, u), s(u, v), s(v, y), s(x, w), s(w, u), s(x, v), s(v, w), s(w, y), s(y, u)}
  let Gsub : Set (Sym2 V) := {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ z ∈ e, p z}
  have hG_part : Gsub ∪ K9 = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, Gsub, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, K9, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.mem_iff]
    constructor
    · rintro (⟨hab, _⟩ | hK)
      · exact hab
      · rcases hK with h | h | h | h | h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]) <;>
          first
            | exact hux | exact hux.symm | exact huv | exact huv.symm | exact hvy | exact hvy.symm
            | exact hwx | exact hwx.symm | exact hwu | exact hwu.symm | exact hvx | exact hvx.symm
            | exact hvw | exact hvw.symm | exact hwy | exact hwy.symm | exact huy | exact huy.symm
    · intro hab
      by_cases hpa : p a
      · by_cases hpb : p b
        · exact Or.inl ⟨hab, fun z hz => hz.elim (fun h => h ▸ hpa) (fun h => h ▸ hpb)⟩
        · have hb3 : b = u ∨ b = v ∨ b = w := by
            dsimp [p] at hpb; push Not at hpb
            by_cases h1 : b = u; exact Or.inl h1; by_cases h2 : b = v; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (hpb h1 h2))
          rcases hbdry_xy a b hpa hpb hab with ha | ha <;> rcases hb3 with hb | hb | hb <;>
            (rw [ha, hb]; simp [Sym2.eq_swap])
      · by_cases hpb : p b
        · have ha3 : a = u ∨ a = v ∨ a = w := by
            dsimp [p] at hpa; push Not at hpa
            by_cases h1 : a = u; exact Or.inl h1; by_cases h2 : a = v; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (hpa h1 h2))
          rcases hbdry_xy b a hpb hpa hab.symm with hb | hb <;> rcases ha3 with ha | ha | ha <;>
            (rw [ha, hb]; simp [Sym2.eq_swap])
        · have ha3 : a = u ∨ a = v ∨ a = w := by
            dsimp [p] at hpa; push Not at hpa
            by_cases h1 : a = u; exact Or.inl h1; by_cases h2 : a = v; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (hpa h1 h2))
          have hb3 : b = u ∨ b = v ∨ b = w := by
            dsimp [p] at hpb; push Not at hpb
            by_cases h1 : b = u; exact Or.inl h1; by_cases h2 : b = v; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (hpb h1 h2))
          rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb <;>
            (rw [ha, hb] at hab ⊢; first | exact absurd rfl (G.ne_of_adj hab) | simp [Sym2.eq_swap])
  have hGsub_disj_K9 : Disjoint Gsub K9 := by
    rw [Set.disjoint_left]; rintro e ⟨_, hp⟩ hK
    simp only [K9, Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hp u (by simp)).1 rfl
    · exact (hp u (by simp)).1 rfl
    · exact (hp v (by simp)).2.1 rfl
    · exact (hp w (by simp)).2.2 rfl
    · exact (hp u (by simp)).1 rfl
    · exact (hp v (by simp)).2.1 rfl
    · exact (hp v (by simp)).2.1 rfl
    · exact (hp w (by simp)).2.2 rfl
    · exact (hp u (by simp)).1 rfl
  -- Unified finish helper for ALL 3 surgeries!
  have hfinish : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      (∀ z : V, z ≠ u → z ≠ v → z ≠ w → z ≠ x →
        endCount L z = if hz : p z then endCount L' ⟨z, hz⟩ else 0) →
      endCount L u = 2 → endCount L v = 0 → endCount L w = 0 →
      ((Odd (G.degree x) → endCount L x = 1) ∧ (Even (G.degree x) → endCount L x = 0 ∨ endCount L x = 2)) →
      HalfCleanAt G B₀ := by
    intro L hL hec_out hecu hecv hecw hclx
    refine ⟨L, ⟨hL, fun z hodd => ?_, fun z hev => ?_⟩, ?_⟩
    · by_cases hzu : z = u; · subst hzu; rw [hdu] at hodd; exact absurd hodd (by decide)
      by_cases hzv : z = v; · subst hzv; rw [hdv] at hodd; exact absurd hodd (by decide)
      by_cases hzw : z = w; · subst hzw; rw [hdw] at hodd; exact absurd hodd (by decide)
      by_cases hzx : z = x; · subst hzx; exact hclx.1 hodd
      have hpz : p z := ⟨hzu, hzv, hzw⟩
      rw [hec_out z hzu hzv hzw hzx, dif_pos hpz]
      have hodd' : Odd (G'.degree ⟨z, hpz⟩) := by
        rw [← Nat.not_even_iff_odd]; intro hev; exact (Nat.not_even_iff_odd.mpr hodd) ((hdeg'_par ⟨z, hpz⟩).mp hev)
      exact hcl'.2.1 ⟨z, hpz⟩ hodd'
    · by_cases hzu : z = u; · subst hzu; exact Or.inr hecu
      by_cases hzv : z = v; · subst hzv; exact Or.inl hecv
      by_cases hzw : z = w; · subst hzw; exact Or.inl hecw
      by_cases hzx : z = x; · subst hzx; exact hclx.2 hev
      have hpz : p z := ⟨hzu, hzv, hzw⟩
      rw [hec_out z hzu hzv hzw hzx, dif_pos hpz]
      exact hcl'.2.2 ⟨z, hpz⟩ ((hdeg'_par ⟨z, hpz⟩).mpr hev)
    · have hsub : B₀ ∩ evenSupport G L ⊆
          (X ∩ evenSupport G' L').image Subtype.val ∪ {u} ∪ (if x ∈ B₀ then {x} else ∅) := by
        intro z hz
        simp only [Finset.mem_inter, evenSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨hzB, _, hec_pos⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, evenSupport, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hzu : z = u; · exact Or.inl (Or.inr hzu)
        by_cases hzv : z = v; · subst hzv; omega
        by_cases hzw : z = w; · subst hzw; omega
        by_cases hzx : z = x
        · subst hzx; rw [if_pos hzB]; exact Or.inr (Finset.mem_singleton_self z)
        · have hpz : p z := ⟨hzu, hzv, hzw⟩
          rw [hec_out z hzu hzv hzw hzx, dif_pos hpz] at hec_pos
          refine Or.inl (Or.inl ⟨⟨z, hpz⟩, ⟨?_, ⟨(hdeg'_par ⟨z, hpz⟩).mpr (hB₀ z hzB), hec_pos⟩⟩, rfl⟩)
          have hzB' : (⟨z, hpz⟩ : {z : V // p z}) ∈ B₀' := by simpa [B₀'] using hzB
          dsimp [X]; split_ifs
          · exact Finset.mem_erase.mpr ⟨fun h => hzx (congrArg Subtype.val h), hzB'⟩
          · exact hzB'
      have hx_iff : x ∈ B₀ ↔ x' ∈ B₀' := by simp [B₀', x']
      have hc1 : (B₀ ∩ evenSupport G L).card ≤ (X ∩ evenSupport G' L').card + 1 + if x' ∈ B₀' then 1 else 0 := by
        calc (B₀ ∩ evenSupport G L).card
            ≤ ((X ∩ evenSupport G' L').image Subtype.val ∪ {u} ∪ (if x ∈ B₀ then {x} else ∅)).card :=
              Finset.card_le_card hsub
          _ ≤ ((X ∩ evenSupport G' L').image Subtype.val ∪ {u}).card + (if x ∈ B₀ then ({x} : Finset V) else ∅).card :=
              Finset.card_union_le _ _
          _ ≤ ((X ∩ evenSupport G' L').image Subtype.val).card + ({u} : Finset V).card +
                (if x ∈ B₀ then ({x} : Finset V) else ∅).card := by gcongr; exact Finset.card_union_le _ _
          _ = (X ∩ evenSupport G' L').card + 1 + if x' ∈ B₀' then 1 else 0 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton, if_congr hx_iff rfl rfl]
              split_ifs <;> simp
      by_cases hxB' : x' ∈ B₀'
      · have hpos : 1 ≤ B₀'.card := Finset.card_pos.mpr ⟨x', hxB'⟩
        rw [if_pos hxB'] at hbd' hc1; omega
      · rw [if_neg hxB'] at hbd' hc1; omega
  -- Lift `L'` via `lift_sub_plus_edge`!
  obtain ⟨LR, pA, pB, wA, wB, hpdLR, hwA_p, hwB_p, hwA_sub, hwB_sub, hwAB_v, hwAB_e, hLR_A, hLR_B, hcov, hec_eq⟩ :=
    lift_sub_plus_edge hnxy (fun _ _ => Iff.rfl) hcl'.1
  have hpAB_ne : pA ≠ pB := fun h => hwAB_v pA (Walk.start_mem_support wA) (h ▸ Walk.end_mem_support wB)
  have hLR_sub : edgeUnion LR ⊆ Gsub := by dsimp only [Gsub]; rw [← hcov]; exact Set.subset_union_left.trans Set.subset_union_left
  have hwA_esub : wA.toSubgraph.edgeSet ⊆ Gsub := by dsimp only [Gsub]; rw [← hcov]; exact Set.subset_union_right.trans Set.subset_union_left
  have hwB_esub : wB.toSubgraph.edgeSet ⊆ Gsub := by dsimp only [Gsub]; rw [← hcov]; exact Set.subset_union_right
  -- **Dispatch the 3 surgeries!**
  by_cases hec_LR_x : 1 ≤ endCount LR x
  · -- **SURGERY 1 (`p_other` exists in `LR` ending at `x`):**
    obtain ⟨P₂, LR', hpermR, hP2x⟩ := exists_piece_ending_at hec_LR_x
    obtain ⟨Q2, hQ2s, hQ2e, hQ2sup⟩ := orient_snd P₂ x hP2x
    have hpdR' : PairwiseEdgeDisj (P₂ :: LR') := pairwiseEdgeDisj_of_perm hpermR hpdLR
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpdR'
    have hQ2_esub : Q2.walk.toSubgraph.edgeSet ⊆ Gsub := fun e he =>
      hLR_sub (edgeUnion_of_perm hpermR ▸ edgeUnion_cons P₂ LR' ▸ Or.inl (hQ2e ▸ he))
    have hLR'_esub : edgeUnion LR' ⊆ Gsub := fun e he =>
      hLR_sub (edgeUnion_of_perm hpermR ▸ edgeUnion_cons P₂ LR' ▸ Or.inr he)
    have hQ2_p : ∀ z ∈ Q2.walk.support, p z :=
      support_mem_of_edgeSet_sub Q2.walk Q2.ne_ends (fun e he => (hQ2_esub he).2)
    let mid1 : G.Walk x y := Walk.cons hux.symm (Walk.cons huv (Walk.cons hvy Walk.nil))
    let tail2 : G.Walk x u := Walk.cons hwx.symm (Walk.cons hwu Walk.nil)
    let path3 : G.Walk x u := Walk.cons hvx.symm (Walk.cons hvw (Walk.cons hwy (Walk.cons huy.symm Walk.nil)))
    have hmid1_p : mid1.IsPath := Walk.IsPath.mk' (by simp [mid1, hxu, hxv, hxy_ne, huv_ne, hyu.symm, hyv.symm])
    have htail2_p : tail2.IsPath := Walk.IsPath.mk' (by simp [tail2, hxw, hxu, hwu_ne])
    have hpath3_p : path3.IsPath := Walk.IsPath.mk' (by simp [path3, hxv, hxw, hxy_ne, hxu, hvw_ne, hyv.symm, huv_ne.symm, hyw.symm, hwu_ne, hyu])
    have hmid1_e : mid1.toSubgraph.edgeSet = {s(x, u), s(u, v), s(v, y)} := by
      ext e; simp only [mid1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have htail2_e : tail2.toSubgraph.edgeSet = {s(x, w), s(w, u)} := by
      ext e; simp only [tail2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hpath3_e : path3.toSubgraph.edgeSet = {s(x, v), s(v, w), s(w, y), s(y, u)} := by
      ext e; simp only [path3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hd12 : Disjoint mid1.toSubgraph.edgeSet tail2.toSubgraph.edgeSet := by
      rw [hmid1_e, htail2_e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl) (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
    have hd13 : Disjoint mid1.toSubgraph.edgeSet path3.toSubgraph.edgeSet := by
      rw [hmid1_e, hpath3_e, Set.disjoint_left]
      rintro e (rfl | rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
    have hd23 : Disjoint tail2.toSubgraph.edgeSet path3.toSubgraph.edgeSet := by
      rw [htail2_e, hpath3_e, Set.disjoint_left]
      rintro e (rfl | rfl) (h | h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
    have hK9_u : mid1.toSubgraph.edgeSet ∪ tail2.toSubgraph.edgeSet ∪ path3.toSubgraph.edgeSet = K9 := by
      rw [hmid1_e, htail2_e, hpath3_e]; ext e; simp only [K9, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    obtain ⟨M1, hM1f, hM1s, hM1e⟩ := join_walks_via_mid wA hwA_p mid1 hmid1_p wB.reverse hwB_p.reverse hpAB_ne
      (fun z h1 h2 => by
        have hpz := hwA_sub z h1
        simp only [mid1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h | h | h <;> subst z
        · rfl
        · exact absurd rfl hpz.1
        · exact absurd rfl hpz.2.1
        · exact absurd (Walk.start_mem_support wB) (hwAB_v y h1))
      (fun z h1 h2 => by
        have h1' : z ∈ wB.support := by simpa [Walk.support_reverse] using h1
        have hpz := hwB_sub z h1'
        simp only [mid1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h | h | h <;> subst z
        · exact absurd h1' (hwAB_v x (Walk.end_mem_support wA))
        · exact absurd rfl hpz.1
        · exact absurd rfl hpz.2.1
        · rfl)
      (fun z h1 h2 => hwAB_v z h1 (by simpa [Walk.support_reverse] using h2))
    have hwB_rev_e : wB.reverse.toSubgraph.edgeSet = wB.toSubgraph.edgeSet := by
      ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
    rw [hwB_rev_e] at hM1e
    let wQ2 : G.Walk Q2.fst x := Q2.walk.copy rfl hQ2s
    have hwQ2_e : wQ2.toSubgraph.edgeSet = P₂.walk.toSubgraph.edgeSet := by
      rw [← hQ2e]; ext e; simp only [wQ2, Walk.mem_edges_toSubgraph, Walk.edges_copy]
    obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail wQ2
      (Walk.IsPath.mk' (by simpa [wQ2, Walk.support_copy] using Q2.isPath.support_nodup)) tail2 htail2_p hxu
      (fun z h1 h2 => by
        have hpz := hQ2_p z (by simpa [wQ2, Walk.support_copy] using h1)
        simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl; rfl; exact absurd rfl hpz.2.2; exact absurd rfl hpz.1)
    rw [hwQ2_e] at hM2e
    let M3 : PathPiece G := ⟨x, u, path3, hpath3_p, hxu⟩
    have hP2_A : Disjoint P₂.walk.toSubgraph.edgeSet wA.toSubgraph.edgeSet :=
      hLR_A.mono (fun e he => edgeUnion_of_perm hpermR ▸ edgeUnion_cons P₂ LR' ▸ Or.inl he) Set.Subset.rfl
    have hP2_B : Disjoint P₂.walk.toSubgraph.edgeSet wB.toSubgraph.edgeSet :=
      hLR_B.mono (fun e he => edgeUnion_of_perm hpermR ▸ edgeUnion_cons P₂ LR' ▸ Or.inl he) Set.Subset.rfl
    have hLR'_A : Disjoint (edgeUnion LR') wA.toSubgraph.edgeSet :=
      hLR_A.mono (fun e he => edgeUnion_of_perm hpermR ▸ edgeUnion_cons P₂ LR' ▸ Or.inr he) Set.Subset.rfl
    have hLR'_B : Disjoint (edgeUnion LR') wB.toSubgraph.edgeSet :=
      hLR_B.mono (fun e he => edgeUnion_of_perm hpermR ▸ edgeUnion_cons P₂ LR' ▸ Or.inr he) Set.Subset.rfl
    have hP2_LR' : Disjoint P₂.walk.toSubgraph.edgeSet (edgeUnion LR') := by
      rw [Set.disjoint_left]; intro e h1 h2; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp h2
      exact Set.disjoint_left.mp (hpdR'.1 X hXR) h1 heX
    have hS_K : ∀ S T : Set (Sym2 V), S ⊆ Gsub → T ⊆ K9 → Disjoint S T := fun S T hS hT => hGsub_disj_K9.mono hS hT
    have h1_sub : mid1.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_left.trans Set.subset_union_left
    have h2_sub : tail2.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_right.trans Set.subset_union_left
    have h3_sub : path3.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_right
    have hec_all : ∀ z : V, endCount (M1 :: M2 :: M3 :: LR') z =
        (if hz : p z then endCount L' ⟨z, hz⟩ else 0) + if z = u then 2 else 0 := by
      intro z
      rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hM2f, hM2s, ← hec_eq z,
        endCount_of_perm hpermR, endCount_cons_eq]
      simp only [M3]
      have hAB_if := if_or_eq_add z pA pB hpAB_ne
      have hQ2u : Q2.fst ≠ u := (hQ2_p Q2.fst (Walk.start_mem_support _)).1
      have hQ2_if := if_or_eq_add z Q2.fst u hQ2u
      have hxu_if := if_or_eq_add z x u hxu
      have hP2_if : (if z = P₂.fst ∨ z = P₂.snd then (1 : ℕ) else 0) = (if z = Q2.fst then 1 else 0) + (if z = x then 1 else 0) := by
        have hiff : (z = P₂.fst ∨ z = P₂.snd) ↔ (z = Q2.fst ∨ z = x) := by rw [← hQ2sup.2 z, hQ2s]
        rw [if_congr hiff rfl rfl]
        exact if_or_eq_add z Q2.fst x (hQ2s ▸ Q2.ne_ends)
      rw [hAB_if, hQ2_if, hxu_if, hP2_if, if_two_eq_add_one (z = u)]; omega
    refine hfinish (M1 :: M2 :: M3 :: LR') ⟨?_, ?_⟩
      (fun z hzu _ _ _ => by rw [hec_all z, if_neg hzu, add_zero])
      (by rw [hec_all u, dif_neg (fun h => h.1 rfl), if_pos rfl])
      (by rw [hec_all v, dif_neg (fun h => h.2.1 rfl), if_neg huv_ne.symm])
      (by rw [hec_all w, dif_neg (fun h => h.2.2 rfl), if_neg hwu_ne])
      (by rw [hec_all x, dif_pos ⟨hxu, hxv, hxw⟩, if_neg hxu, add_zero]
          refine ⟨fun hodd => hcl'.2.1 x' ?_, fun hev => hcl'.2.2 x' ((hdeg'_par x').mpr hev)⟩
          rw [← Nat.not_even_iff_odd]; intro hev; exact (Nat.not_even_iff_odd.mpr hodd) ((hdeg'_par x').mp hev))
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun X hX => ?_, ?_⟩
      · rcases List.mem_cons.mp hX with rfl | hX
        · rw [hM1e, hM2e, Set.disjoint_union_left, Set.disjoint_union_left, Set.disjoint_union_right,
            Set.disjoint_union_right, Set.disjoint_union_right]
          exact ⟨⟨⟨hP2_A.symm, hS_K _ _ hwA_esub h2_sub⟩, ⟨(hS_K _ _ (hQ2e ▸ hQ2_esub) h1_sub).symm, hd12⟩⟩,
            ⟨hP2_B.symm, hS_K _ _ hwB_esub h2_sub⟩⟩
        rcases List.mem_cons.mp hX with rfl | hXR
        · rw [hM1e, Set.disjoint_union_left, Set.disjoint_union_left]
          exact ⟨⟨hS_K _ _ hwA_esub h3_sub, hd13⟩, hS_K _ _ hwB_esub h3_sub⟩
        · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR' := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          rw [hM1e, Set.disjoint_union_left, Set.disjoint_union_left]
          exact ⟨⟨hLR'_A.symm.mono Set.Subset.rfl hXsub, (hS_K _ _ hLR'_esub h1_sub).symm.mono Set.Subset.rfl hXsub⟩,
            hLR'_B.symm.mono Set.Subset.rfl hXsub⟩
      · rw [List.pairwise_cons]
        refine ⟨fun X hX => ?_, ?_⟩
        · rcases List.mem_cons.mp hX with rfl | hXR
          · rw [hM2e, Set.disjoint_union_left]; exact ⟨hS_K _ _ (hQ2e ▸ hQ2_esub) h3_sub, hd23⟩
          · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR' := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            rw [hM2e, Set.disjoint_union_left]
            exact ⟨hP2_LR'.mono Set.Subset.rfl hXsub, (hS_K _ _ hLR'_esub h2_sub).symm.mono Set.Subset.rfl hXsub⟩
        · rw [List.pairwise_cons]
          refine ⟨fun X hXR => ?_, hpdR'.2⟩
          have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR' := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
          exact (hS_K _ _ hLR'_esub h3_sub).symm.mono Set.Subset.rfl hXsub
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, ← hG_part]
      have hU_LR : P₂.walk.toSubgraph.edgeSet ∪ edgeUnion LR' = edgeUnion LR := by
        rw [← edgeUnion_cons, ← edgeUnion_of_perm hpermR]
      have hM3_e : M3.walk.toSubgraph.edgeSet = path3.toSubgraph.edgeSet := rfl
      rw [hM3_e]; dsimp only [Gsub]; rw [← hcov, ← hU_LR, ← hK9_u]
      exact union_rearr_c _ _ _ _ _ _ _
  · -- **`endCount LR x = 0`!** Split on `pA ≠ x` (`ec0` surgery) vs `pA = x` (`Q`-split surgery)!
    have hLR_x0 : endCount LR x = 0 := by omega
    have hxpB : x ≠ pB := fun h => hwAB_v x (Walk.end_mem_support wA) (h ▸ Walk.end_mem_support wB)
    have hS_K : ∀ S T : Set (Sym2 V), S ⊆ Gsub → T ⊆ K9 → Disjoint S T := fun S T hS hT => hGsub_disj_K9.mono hS hT
    by_cases hpAx : pA = x
    · -- **SURGERY 3 (Gap #1 `Q`-split, `pA = x`):** `d(x) = 5`, `wA = nil`, `∃ Q ∈ LR` internal at `x`!
      have hec'_x : endCount L' x' = 1 := by
        have h := hec_eq x; rw [hLR_x0, if_pos hpAx.symm, if_neg hxpB, dif_pos ⟨hxu, hxv, hxw⟩] at h
        change _ = endCount L' x' at h; omega
      have hdx5 : G.degree x = 5 := by
        have hodd : ¬Even (G'.degree x') := fun hev => by
          rcases hcl'.2.2 x' hev with h0 | h2 <;> omega
        have hoddG : ¬Even (G.degree x) := fun hev => hodd ((hdeg'_par x').mpr hev)
        have hdxle := hΔ x
        by_contra hne; have : G.degree x = 4 := by omega
        exact hoddG (by rw [this]; decide)
      -- `wA` has NO edges (simple walk from `x` to `x`)!
      have hwA_nil : wA.toSubgraph.edgeSet = ∅ := by
        have : wA.edges = [] := by
          cases hwa : wA with
          | nil => rfl
          | @cons a b c hab rest =>
            rw [hwa] at hwA_p
            have hnodup := hwA_p.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnodup
            exact absurd (hpAx ▸ Walk.end_mem_support rest) hnodup.1
        ext e; simp [this]
      -- Find a neighbor `z₀` of `x` satisfying `p z₀` (since `d(x) = 5 > 3`)!
      have hex_z0 : ∃ z₀ : V, p z₀ ∧ G.Adj x z₀ := by
        have hcard_out : ((((G.neighborFinset x).erase u).erase v).erase w).card = 2 := by
          have hu_m : u ∈ G.neighborFinset x := (mem_neighborFinset G x u).mpr hux.symm
          have hv_m : v ∈ (G.neighborFinset x).erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, (mem_neighborFinset G x v).mpr hvx.symm⟩
          have hw_m : w ∈ ((G.neighborFinset x).erase u).erase v :=
            Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_erase.mpr ⟨hwu_ne, (mem_neighborFinset G x w).mpr hwx.symm⟩⟩
          rw [Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hv_m, Finset.card_erase_of_mem hu_m,
            G.card_neighborFinset_eq_degree, hdx5]
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < ((((G.neighborFinset x).erase u).erase v).erase w).card)
        refine ⟨z₀, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).2).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).1, (Finset.mem_erase.mp hz₀).1⟩,
          (mem_neighborFinset G x z₀).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₀)))⟩
      obtain ⟨z₀, hpz₀, hxz₀⟩ := hex_z0
      have he_in_LR : s(x, z₀) ∈ edgeUnion LR := by
        have hmem : s(x, z₀) ∈ edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet := by
          rw [hcov]; refine ⟨hxz₀, fun t ht => ?_⟩
          rcases Sym2.mem_iff.mp ht with rfl | rfl; exact ⟨hxu, hxv, hxw⟩; exact hpz₀
        rcases hmem with (h1 | h2) | h3
        · exact h1
        · rw [hwA_nil] at h2; exact absurd h2 (Set.notMem_empty _)
        · exfalso
          have hx_wB : x ∈ wB.support := Walk.fst_mem_support_of_mem_edges wB ((Walk.mem_edges_toSubgraph _).mp h3)
          exact hwAB_v x (Walk.end_mem_support wA) hx_wB
      obtain ⟨Q, hQ_LR, hQ_e⟩ := Set.mem_iUnion₂.mp he_in_LR
      classical
      let LR' := LR.erase Q
      have hpermQ : LR.Perm (Q :: LR') := List.perm_cons_erase hQ_LR
      have hxQ : x ∈ Q.walk.support := Walk.fst_mem_support_of_mem_edges Q.walk ((Walk.mem_edges_toSubgraph _).mp hQ_e)
      have hQx_ne : x ≠ Q.fst ∧ x ≠ Q.snd := by
        have h := endCount_of_perm hpermQ x; rw [endCount_cons_eq, hLR_x0] at h
        by_contra h1; push Not at h1
        have hdis : x = Q.fst ∨ x = Q.snd := by
          by_cases ha : x = Q.fst; exact Or.inl ha; exact Or.inr (h1 ha)
        rw [if_pos hdis] at h; omega
      have hpdQ : PairwiseEdgeDisj (Q :: LR') := pairwiseEdgeDisj_of_perm hpermQ hpdLR
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpdQ
      have hQ_esub : Q.walk.toSubgraph.edgeSet ⊆ Gsub := fun e he =>
        hLR_sub (edgeUnion_of_perm hpermQ ▸ edgeUnion_cons Q LR' ▸ Or.inl he)
      have hLR'_esub : edgeUnion LR' ⊆ Gsub := fun e he =>
        hLR_sub (edgeUnion_of_perm hpermQ ▸ edgeUnion_cons Q LR' ▸ Or.inr he)
      have hQ_p : ∀ z ∈ Q.walk.support, p z :=
        support_mem_of_edgeSet_sub Q.walk Q.ne_ends (fun e he => (hQ_esub he).2)
      -- Split `Q` at `x` into `w1 : q₁ ⇝ x` and `w2 : q₂ ⇝ x` with `y ∉ w2.support`!
      obtain ⟨QA, QB, hQAf, hQAs, hQBf, hQBs, hQAB_d, hQAB_u, hQAB_int, hQAB_sup, _⟩ :=
        split_piece_at_vertex Q hxQ hQx_ne.1 hQx_ne.2
      have hnot_both_y : ¬(y ∈ QA.walk.support ∧ y ∈ QB.walk.support) := fun ⟨h1, h2⟩ =>
        hxy_ne.symm (hQAB_int y h1 h2)
      have horientQ : ∃ (q₁ q₂ : V) (w1 : G.Walk q₁ x) (w2 : G.Walk q₂ x),
          ((q₁ = Q.fst ∧ q₂ = Q.snd) ∨ (q₁ = Q.snd ∧ q₂ = Q.fst)) ∧
          w1.IsPath ∧ w2.IsPath ∧
          (∀ z ∈ w1.support, p z) ∧ (∀ z ∈ w2.support, p z) ∧ y ∉ w2.support ∧
          Disjoint w1.toSubgraph.edgeSet w2.toSubgraph.edgeSet ∧
          w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet := by
        let wA' : G.Walk QA.fst x := QA.walk.copy rfl hQAs
        let wB' : G.Walk QB.snd x := QB.walk.reverse.copy rfl hQBf
        have hwA'_pr := walk_copy_props QA.walk rfl hQAs
        have hwB'_pr := walk_copy_props QB.walk.reverse rfl hQBf
        have hwA'_e : wA'.toSubgraph.edgeSet = QA.walk.toSubgraph.edgeSet := hwA'_pr.2.1
        have hwB'_e : wB'.toSubgraph.edgeSet = QB.walk.toSubgraph.edgeSet := by
          have hrev : QB.walk.reverse.toSubgraph.edgeSet = QB.walk.toSubgraph.edgeSet := by
            ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
          exact hwB'_pr.2.1.trans hrev
        have hwA'_p : wA'.IsPath := hwA'_pr.1.mpr QA.isPath
        have hwB'_p : wB'.IsPath := hwB'_pr.1.mpr QB.isPath.reverse
        have hwA'_sub : ∀ z ∈ wA'.support, p z := fun z hz => hQ_p z ((hQAB_sup z).mpr (Or.inl ((hwA'_pr.2.2 z).mp hz)))
        have hwB'_sub : ∀ z ∈ wB'.support, p z := fun z hz =>
          hQ_p z ((hQAB_sup z).mpr (Or.inr (by simpa [Walk.support_reverse] using (hwB'_pr.2.2 z).mp hz)))
        by_cases hyB : y ∈ QB.walk.support
        · have hyA : y ∉ QA.walk.support := fun h => hnot_both_y ⟨h, hyB⟩
          refine ⟨QB.snd, QA.fst, wB', wA', Or.inr ⟨hQBs, hQAf⟩, hwB'_p, hwA'_p, hwB'_sub, hwA'_sub,
            fun h => hyA ((hwA'_pr.2.2 y).mp h),
            by rw [hwB'_e, hwA'_e]; exact hQAB_d.symm, by rw [hwB'_e, hwA'_e, Set.union_comm, hQAB_u]⟩
        · refine ⟨QA.fst, QB.snd, wA', wB', Or.inl ⟨hQAf, hQBs⟩, hwA'_p, hwB'_p, hwA'_sub, hwB'_sub,
            fun h => hyB (by simpa [Walk.support_reverse] using (hwB'_pr.2.2 y).mp h),
            by rw [hwA'_e, hwB'_e]; exact hQAB_d, by rw [hwA'_e, hwB'_e, hQAB_u]⟩
      obtain ⟨q₁, q₂, w1, w2, hq12_or, hw1_p, hw2_p, hw1_sub, hw2_sub, hy_nw2, hw12_d, hw12_u⟩ := horientQ
      let t1 : G.Walk x u := Walk.cons hwx.symm (Walk.cons hvw.symm (Walk.cons huv.symm Walk.nil))
      let t2 : G.Walk x u := Walk.cons hvx.symm (Walk.cons hvy (Walk.cons huy.symm Walk.nil))
      let t3 : G.Walk y x := Walk.cons hwy.symm (Walk.cons hwu (Walk.cons hux Walk.nil))
      have ht1_p : t1.IsPath := Walk.IsPath.mk' (by simp [t1, hxw, hxv, hxu, hvw_ne.symm, hwu_ne, huv_ne.symm])
      have ht2_p : t2.IsPath := Walk.IsPath.mk' (by simp [t2, hxv, hxy_ne, hxu, hyv.symm, huv_ne.symm, hyu])
      have ht3_p : t3.IsPath := Walk.IsPath.mk' (by simp [t3, hyw, hyu, hxy_ne.symm, hwu_ne, hxw.symm, hxu.symm])
      have ht1_e : t1.toSubgraph.edgeSet = {s(x, w), s(w, v), s(v, u)} := by
        ext e; simp only [t1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have ht2_e : t2.toSubgraph.edgeSet = {s(x, v), s(v, y), s(y, u)} := by
        ext e; simp only [t2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have ht3_e : t3.toSubgraph.edgeSet = {s(y, w), s(w, u), s(u, x)} := by
        ext e; simp only [t3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hd12 : Disjoint t1.toSubgraph.edgeSet t2.toSubgraph.edgeSet := by
        rw [ht1_e, ht2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hd13 : Disjoint t1.toSubgraph.edgeSet t3.toSubgraph.edgeSet := by
        rw [ht1_e, ht3_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hd23 : Disjoint t2.toSubgraph.edgeSet t3.toSubgraph.edgeSet := by
        rw [ht2_e, ht3_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hK9_u : t1.toSubgraph.edgeSet ∪ t2.toSubgraph.edgeSet ∪ t3.toSubgraph.edgeSet = K9 := by
        rw [ht1_e, ht2_e, ht3_e]; ext e; simp only [K9, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) <;> simp [Sym2.eq_swap]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
      obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail w1 hw1_p t1 ht1_p hxu (fun z h1 h2 => by
        have hpz := hw1_sub z h1
        simp only [t1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl; rfl; exact absurd rfl hpz.2.2; exact absurd rfl hpz.2.1; exact absurd rfl hpz.1)
      obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail w2 hw2_p t2 ht2_p hxu (fun z h1 h2 => by
        have hpz := hw2_sub z h1
        simp only [t2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl; rfl; exact absurd rfl hpz.2.1; exact absurd h1 hy_nw2; exact absurd rfl hpz.1)
      obtain ⟨M3, hM3f, hM3s, hM3e, _⟩ := walk_append_tail wB.reverse hwB_p.reverse t3 ht3_p hxy_ne.symm (fun z h1 h2 => by
        have h1' : z ∈ wB.support := by simpa [Walk.support_reverse] using h1
        have hpz := hwB_sub z h1'
        simp only [t3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h | h | h <;> subst z
        · rfl
        · exact absurd rfl hpz.2.2
        · exact absurd rfl hpz.1
        · exact absurd h1' (hwAB_v x (Walk.end_mem_support wA)))
      have hwB_rev_e : wB.reverse.toSubgraph.edgeSet = wB.toSubgraph.edgeSet := by
        ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
      rw [hwB_rev_e] at hM3e
      have hw1_esub : w1.toSubgraph.edgeSet ⊆ Gsub := fun e he => hQ_esub (hw12_u ▸ Or.inl he)
      have hw2_esub : w2.toSubgraph.edgeSet ⊆ Gsub := fun e he => hQ_esub (hw12_u ▸ Or.inr he)
      have ht1_sub : t1.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_left.trans Set.subset_union_left
      have ht2_sub : t2.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_right.trans Set.subset_union_left
      have ht3_sub : t3.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_right
      have hQ_B : Disjoint Q.walk.toSubgraph.edgeSet wB.toSubgraph.edgeSet :=
        hLR_B.mono (fun e he => edgeUnion_of_perm hpermQ ▸ edgeUnion_cons Q LR' ▸ Or.inl he) Set.Subset.rfl
      have hLR'_B : Disjoint (edgeUnion LR') wB.toSubgraph.edgeSet :=
        hLR_B.mono (fun e he => edgeUnion_of_perm hpermQ ▸ edgeUnion_cons Q LR' ▸ Or.inr he) Set.Subset.rfl
      have hQ_LR' : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion LR') := by
        rw [Set.disjoint_left]; intro e h1 h2; obtain ⟨X, hXR, heX⟩ := Set.mem_iUnion₂.mp h2
        exact Set.disjoint_left.mp (hpdQ.1 X hXR) h1 heX
      have hec_all : ∀ z : V, endCount (M1 :: M2 :: M3 :: LR') z =
          (if hz : p z then endCount L' ⟨z, hz⟩ else 0) + if z = u then 2 else 0 := by
        intro z
        rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hM2f, hM2s, hM3f, hM3s,
          ← hec_eq z, endCount_of_perm hpermQ, endCount_cons_eq, hpAx]
        have hq1u : q₁ ≠ u := (hw1_sub q₁ (Walk.start_mem_support _)).1
        have hq2u : q₂ ≠ u := (hw2_sub q₂ (Walk.start_mem_support _)).1
        have h1 := if_or_eq_add z q₁ u hq1u
        have h2 := if_or_eq_add z q₂ u hq2u
        have h3 := if_or_eq_add z pB x hxpB.symm
        have hq12_ne : q₁ ≠ q₂ := by rcases hq12_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Q.ne_ends; exact Q.ne_ends.symm
        have hQ_if : (if z = Q.fst ∨ z = Q.snd then (1 : ℕ) else 0) = (if z = q₁ then 1 else 0) + (if z = q₂ then 1 else 0) := by
          have hiff : (z = Q.fst ∨ z = Q.snd) ↔ (z = q₁ ∨ z = q₂) := by
            rcases hq12_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Iff.rfl; exact or_comm
          rw [if_congr hiff rfl rfl]; exact if_or_eq_add z q₁ q₂ hq12_ne
        rw [h1, h2, h3, hQ_if, if_two_eq_add_one (z = u)]; omega
      refine hfinish (M1 :: M2 :: M3 :: LR') ⟨?_, ?_⟩
        (fun z hzu _ _ _ => by rw [hec_all z, if_neg hzu, add_zero])
        (by rw [hec_all u, dif_neg (fun h => h.1 rfl), if_pos rfl])
        (by rw [hec_all v, dif_neg (fun h => h.2.1 rfl), if_neg huv_ne.symm])
        (by rw [hec_all w, dif_neg (fun h => h.2.2 rfl), if_neg hwu_ne])
        (by rw [hec_all x, dif_pos ⟨hxu, hxv, hxw⟩, if_neg hxu, add_zero, hec'_x, hdx5]
            exact ⟨fun _ => rfl, fun hev => absurd hev (by decide)⟩)
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun X hX => ?_, ?_⟩
        · rcases List.mem_cons.mp hX with rfl | hX
          · rw [hM1e, hM2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
            exact ⟨⟨hw12_d, hS_K _ _ hw1_esub ht2_sub⟩, ⟨(hS_K _ _ hw2_esub ht1_sub).symm, hd12⟩⟩
          rcases List.mem_cons.mp hX with rfl | hXR
          · rw [hM1e, hM3e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
            exact ⟨⟨hQ_B.mono (hw12_u ▸ Set.subset_union_left) Set.Subset.rfl, hS_K _ _ hw1_esub ht3_sub⟩,
              ⟨(hS_K _ _ hwB_esub ht1_sub).symm, hd13⟩⟩
          · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR' := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            rw [hM1e, Set.disjoint_union_left]
            exact ⟨hQ_LR'.mono (hw12_u ▸ Set.subset_union_left) hXsub,
              (hS_K _ _ hLR'_esub ht1_sub).symm.mono Set.Subset.rfl hXsub⟩
        · rw [List.pairwise_cons]
          refine ⟨fun X hX => ?_, ?_⟩
          · rcases List.mem_cons.mp hX with rfl | hXR
            · rw [hM2e, hM3e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
              exact ⟨⟨hQ_B.mono (hw12_u ▸ Set.subset_union_right) Set.Subset.rfl, hS_K _ _ hw2_esub ht3_sub⟩,
                ⟨(hS_K _ _ hwB_esub ht2_sub).symm, hd23⟩⟩
            · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR' := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
              rw [hM2e, Set.disjoint_union_left]
              exact ⟨hQ_LR'.mono (hw12_u ▸ Set.subset_union_right) hXsub,
                (hS_K _ _ hLR'_esub ht2_sub).symm.mono Set.Subset.rfl hXsub⟩
          · rw [List.pairwise_cons]
            refine ⟨fun X hXR => ?_, hpdQ.2⟩
            have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR' := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            rw [hM3e, Set.disjoint_union_left]
            exact ⟨hLR'_B.symm.mono Set.Subset.rfl hXsub, (hS_K _ _ hLR'_esub ht3_sub).symm.mono Set.Subset.rfl hXsub⟩
      · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, hM3e, ← hG_part]
        have hU_LR : Q.walk.toSubgraph.edgeSet ∪ edgeUnion LR' = edgeUnion LR := by
          rw [← edgeUnion_cons, ← edgeUnion_of_perm hpermQ]
        dsimp only [Gsub]; rw [← hcov, hwA_nil, Set.union_empty, ← hU_LR, ← hw12_u, ← hK9_u]
        exact union_rearr_d _ _ _ _ _ _ _
    · -- **SURGERY 2 (`ec0`, `pA ≠ x`):** `endCount L' x' = 0`, `Even (G.degree x)`!
      have hec'_x : endCount L' x' = 0 := by
        have h := hec_eq x; rw [hLR_x0, if_neg (Ne.symm hpAx), if_neg hxpB, dif_pos ⟨hxu, hxv, hxw⟩] at h
        change _ = endCount L' x' at h; omega
      have hdx_ev : Even (G.degree x) := (hdeg'_par x').mp (by
        by_contra hne
        have h1 := hcl'.2.1 x' (Nat.not_even_iff_odd.mp hne)
        omega)
      let t1 : G.Walk x u := Walk.cons hwx.symm (Walk.cons hwy (Walk.cons hvy.symm (Walk.cons huv.symm Walk.nil)))
      let t2 : G.Walk y x := Walk.cons huy.symm (Walk.cons hux Walk.nil)
      let t3 : G.Walk x u := Walk.cons hvx.symm (Walk.cons hvw (Walk.cons hwu Walk.nil))
      have ht1_p : t1.IsPath := Walk.IsPath.mk' (by simp [t1, hxw, hxy_ne, hxv, hxu, hyw.symm, hvw_ne.symm, hwu_ne, hyv, hyu, huv_ne.symm])
      have ht2_p : t2.IsPath := Walk.IsPath.mk' (by simp [t2, hyu, hxy_ne.symm, hxu.symm])
      have ht3_p : t3.IsPath := Walk.IsPath.mk' (by simp [t3, hxv, hxw, hxu, hvw_ne, huv_ne.symm, hwu_ne])
      have ht1_e : t1.toSubgraph.edgeSet = {s(x, w), s(w, y), s(y, v), s(v, u)} := by
        ext e; simp only [t1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have ht2_e : t2.toSubgraph.edgeSet = {s(y, u), s(u, x)} := by
        ext e; simp only [t2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have ht3_e : t3.toSubgraph.edgeSet = {s(x, v), s(v, w), s(w, u)} := by
        ext e; simp only [t3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hd12 : Disjoint t1.toSubgraph.edgeSet t2.toSubgraph.edgeSet := by
        rw [ht1_e, ht2_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hd13 : Disjoint t1.toSubgraph.edgeSet t3.toSubgraph.edgeSet := by
        rw [ht1_e, ht3_e, Set.disjoint_left]
        rintro e (rfl | rfl | rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hd23 : Disjoint t2.toSubgraph.edgeSet t3.toSubgraph.edgeSet := by
        rw [ht2_e, ht3_e, Set.disjoint_left]
        rintro e (rfl | rfl) (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact absurd h1 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2 ‹_› | exact absurd h2.symm ‹_›
      have hK9_u : t1.toSubgraph.edgeSet ∪ t2.toSubgraph.edgeSet ∪ t3.toSubgraph.edgeSet = K9 := by
        rw [ht1_e, ht2_e, ht3_e]; ext e; simp only [K9, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (((rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl)) <;> simp [Sym2.eq_swap]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
      obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail wA hwA_p t1 ht1_p hxu (fun z h1 h2 => by
        have hpz := hwA_sub z h1
        simp only [t1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h | h | h | h <;> subst z
        · rfl
        · exact absurd rfl hpz.2.2
        · exact absurd (Walk.start_mem_support wB) (hwAB_v y h1)
        · exact absurd rfl hpz.2.1
        · exact absurd rfl hpz.1)
      obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail wB.reverse hwB_p.reverse t2 ht2_p hxy_ne.symm (fun z h1 h2 => by
        have h1' : z ∈ wB.support := by simpa [Walk.support_reverse] using h1
        have hpz := hwB_sub z h1'
        simp only [t2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h | h <;> subst z
        · rfl
        · exact absurd rfl hpz.1
        · exact absurd h1' (hwAB_v x (Walk.end_mem_support wA)))
      have hwB_rev_e : wB.reverse.toSubgraph.edgeSet = wB.toSubgraph.edgeSet := by
        ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
      rw [hwB_rev_e] at hM2e
      let M3 : PathPiece G := ⟨x, u, t3, ht3_p, hxu⟩
      have ht1_sub : t1.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_left.trans Set.subset_union_left
      have ht2_sub : t2.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_right.trans Set.subset_union_left
      have ht3_sub : t3.toSubgraph.edgeSet ⊆ K9 := hK9_u ▸ Set.subset_union_right
      have hec_all : ∀ z : V, endCount (M1 :: M2 :: M3 :: LR) z =
          (if hz : p z then endCount L' ⟨z, hz⟩ else 0) + (if z = u then 2 else 0) + (if z = x then 2 else 0) := by
        intro z
        rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hM2f, hM2s, ← hec_eq z]
        simp only [M3]
        have hpAu : pA ≠ u := (hwA_sub pA (Walk.start_mem_support _)).1
        have h1 := if_or_eq_add z pA u hpAu
        have h2 := if_or_eq_add z pB x hxpB.symm
        have h3 := if_or_eq_add z x u hxu
        rw [h1, h2, h3, if_two_eq_add_one (z = u), if_two_eq_add_one (z = x)]; omega
      refine hfinish (M1 :: M2 :: M3 :: LR) ⟨?_, ?_⟩
        (fun z hzu _ _ hzx => by rw [hec_all z, if_neg hzu, if_neg hzx, add_zero, add_zero])
        (by rw [hec_all u, dif_neg (fun h => h.1 rfl), if_pos rfl, if_neg hxu.symm])
        (by rw [hec_all v, dif_neg (fun h => h.2.1 rfl), if_neg huv_ne.symm, if_neg hxv.symm])
        (by rw [hec_all w, dif_neg (fun h => h.2.2 rfl), if_neg hwu_ne, if_neg hxw.symm])
        (by rw [hec_all x, dif_pos ⟨hxu, hxv, hxw⟩, hec'_x, if_neg hxu, if_pos rfl]
            exact ⟨fun hodd => absurd hdx_ev (Nat.not_even_iff_odd.mpr hodd), fun _ => Or.inr rfl⟩)
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun X hX => ?_, ?_⟩
        · rcases List.mem_cons.mp hX with rfl | hX
          · rw [hM1e, hM2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
            exact ⟨⟨hwAB_e, hS_K _ _ hwA_esub ht2_sub⟩, ⟨(hS_K _ _ hwB_esub ht1_sub).symm, hd12⟩⟩
          rcases List.mem_cons.mp hX with rfl | hXR
          · rw [hM1e, Set.disjoint_union_left]; exact ⟨hS_K _ _ hwA_esub ht3_sub, hd13⟩
          · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            rw [hM1e, Set.disjoint_union_left]
            exact ⟨hLR_A.symm.mono Set.Subset.rfl hXsub, (hS_K _ _ hLR_sub ht1_sub).symm.mono Set.Subset.rfl hXsub⟩
        · rw [List.pairwise_cons]
          refine ⟨fun X hX => ?_, ?_⟩
          · rcases List.mem_cons.mp hX with rfl | hXR
            · rw [hM2e, Set.disjoint_union_left]; exact ⟨hS_K _ _ hwB_esub ht3_sub, hd23⟩
            · have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
              rw [hM2e, Set.disjoint_union_left]
              exact ⟨hLR_B.symm.mono Set.Subset.rfl hXsub, (hS_K _ _ hLR_sub ht2_sub).symm.mono Set.Subset.rfl hXsub⟩
          · rw [List.pairwise_cons]
            refine ⟨fun X hXR => ?_, hpdLR⟩
            have hXsub : X.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨X, hXR, he⟩
            exact (hS_K _ _ hLR_sub ht3_sub).symm.mono Set.Subset.rfl hXsub
      · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, ← hG_part]
        have hM3_e : M3.walk.toSubgraph.edgeSet = t3.toSubgraph.edgeSet := rfl
        rw [hM3_e]; dsimp only [Gsub]; rw [← hcov, ← hK9_u]; exact union_rearr_e _ _ _ _ _ _

end Erdos583.C1HCC5
