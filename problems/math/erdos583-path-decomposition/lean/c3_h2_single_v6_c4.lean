import C3SingleV6C1C3

/-!
# Erdős Problem 583 — `Δ ≤ 6, |V_6| ≤ 1` `C4` Induction Step (`C3SingleV6C4`)

Proves the `C4` induction step (`singleV6Goal_of_HasC4`) for connected graphs `G` with
`MaxDeg6AtMostOneV6 G`, `6 ≤ |V|`, `¬HasC1 G`, `¬HasC3 G`, `¬HasC5Deg2 G`, handling ALL
connected-component topologies of `bpC4Graph` (including arbitrary exception components
in `{K₃, K₅, K₅ - e}` via `endAvoidHyp_proved` and `subdivK5meHyp_proved`, plus at most ONE
component containing the degree-6 vertex via `SingleV6IH`)!
-/

open SimpleGraph
open scoped Classical
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.BonamyPerrett2019
open Erdos583.C3H2SingleV6Complete
open Erdos583.C3SingleV6C1C3

namespace Erdos583.C3SingleV6C4

/- ## Section 0: Small Shared Helpers & `HasC5Deg2_Off` Bridge -/

/-- If `G.degree v₀ = 6`, then `¬HasC5Deg2_Off G v₀ → ¬HasC5Deg2 G`
(since every vertex of a `HasC5Deg2` triangle has degree `2` or `4`, never `6`). -/
lemma not_hasC5Deg2_of_not_off {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V}
    (hv₀ : G.degree v₀ = 6) (h : ¬ HasC5Deg2_Off G v₀) :
    ¬ HasC5Deg2 G := by
  rintro ⟨u, w, z, huw, hwz, hzu, hu4, hw4, hz2⟩
  apply h
  refine ⟨u, z, w, fun heq => by rw [heq, hv₀] at hu4; omega,
    fun heq => by rw [heq, hv₀] at hz2; omega,
    fun heq => by rw [heq, hv₀] at hw4; omega,
    hzu.symm, hwz.symm, huw.symm, hu4, hz2, Or.inr hw4⟩

private lemma card_four_distinct' {V : Type*} [DecidableEq V] {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 : a ∉ ({b, c, d} : Finset V) := fun hm => by
    have hle : ({a, b, c, d} : Finset V).card ≤ 3 := by
      rw [Finset.insert_eq_of_mem hm]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  have hcard3 : ({b, c, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem h1] at h; omega
  have h2 : b ∉ ({c, d} : Finset V) := fun hm => by
    have hle : ({b, c, d} : Finset V).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem hm]
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hcard2 : ({c, d} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem h2] at hcard3; omega
  have hcd : c ≠ d := fun heq => by subst heq; simp at hcard2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, hcd⟩

private lemma card_ne_two' {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {z : V // z ≠ u ∧ z ≠ v} = Fintype.card V - 2 := by
  have h1 : Fintype.card {z : V // z ≠ u ∧ z ≠ v} = ((Finset.univ.erase u).erase v).card := by
    rw [Fintype.card_subtype]; congr 1; ext x; simp [Finset.mem_erase, and_comm]
  rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

private lemma reach_neighbor_of_remove_two' {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V}
    (G' : SimpleGraph {z : V // z ≠ u ∧ z ≠ v})
    (hsub : ∀ a b : {z : V // z ≠ u ∧ z ≠ v}, G.Adj a.1 b.1 → G'.Adj a b)
    (x : {z : V // z ≠ u ∧ z ≠ v}) :
    ∃ y : {z : V // z ≠ u ∧ z ≠ v},
      G'.Reachable x y ∧ (G.Adj u y.1 ∨ G.Adj v y.1) := by
  obtain ⟨p⟩ := hconn x.1 u
  have hex : ∀ {a b : V} (q : G.Walk a b) (ha : a ≠ u ∧ a ≠ v), (b = u ∨ b = v) →
      ∃ y : {z : V // z ≠ u ∧ z ≠ v},
        G'.Reachable ⟨a, ha⟩ y ∧ (G.Adj u y.1 ∨ G.Adj v y.1) := by
    intro a b q; induction q with
    | nil => intro ha hb; rcases hb with rfl | rfl; exact absurd rfl ha.1; exact absurd rfl ha.2
    | @cons w₁ w₂ w₃ h12 rest ih =>
      intro hw₁ hw₃
      by_cases hw₂ : w₂ = u ∨ w₂ = v
      · refine ⟨⟨w₁, hw₁⟩, SimpleGraph.Reachable.refl _, ?_⟩
        rcases hw₂ with rfl | rfl; exact Or.inl h12.symm; exact Or.inr h12.symm
      · push Not at hw₂
        obtain ⟨y, hr, hy⟩ := ih hw₂ hw₃
        exact ⟨y, (hsub ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h12).reachable.trans hr, hy⟩
  exact hex p x.2 (Or.inl rfl)

/- ## Section 1: Direct `K₅ - e` Lift (`c4_direct_K5me_lift'`) -/

private lemma c4_direct_K5me_lift_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (huv : u ≠ v) (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂)
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (S : Set {z : V // z ≠ u ∧ z ≠ v})
    [Fintype S] [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).Adj]
    (hK5e : Erdos583.C3BPComponentAssembly.IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S))
    (h1 : s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet)) :
    let E_H : Set (Sym2 V) :=
      Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet)
    ∃ L_dir : List (PathPiece G),
      L_dir.length ≤ 2 ∧
      PairwiseEdgeDisj L_dir ∧
      edgeUnion L_dir =
        (E_H \ {s(t₁, t₂), s(w₁, w₂)}) ∪
        {s(t₁, u), s(u, t₂)} ∪
        (if s(w₁, w₂) ∈ E_H then {s(w₁, v), s(v, w₂)} else ∅) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let H := G'.induce S
  let E_H : Set (Sym2 V) := Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet)
  obtain ⟨_, ⟨e₁, he₁_H, rfl⟩, he₁_eq⟩ := id h1
  induction e₁ using Sym2.ind with | _ a b =>
  have hab_H : H.Adj a b := he₁_H
  have hab_eq : s(a.1.1, b.1.1) = s(t₁, t₂) := by simpa [Sym2.map_mk] using he₁_eq
  have hab_u : G.Adj u a.1.1 ∧ G.Adj u b.1.1 := by
    rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
        (a.1.1 = t₁ ∧ b.1.1 = t₂) ∨ (a.1.1 = t₂ ∧ b.1.1 = t₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ hut₁, hb ▸ hut₂⟩
    · exact ⟨ha ▸ hut₂, hb ▸ hut₁⟩
  obtain ⟨L_s, hLs_dec, hLs_len⟩ := subdivK5me_of_hyp subdivK5meHyp_proved hK5e hab_H
  let f : Option S → V := fun o => o.elim u (fun x => x.1.1)
  have hf : Function.Injective f := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact absurd h.symm y.1.2.1
    · exact absurd h x.1.2.1
    · exact congrArg some (Subtype.ext (Subtype.ext h))
  have hf_edgeSet : Sym2.map f '' (subdivEdgeGraph H a b).edgeSet =
      (E_H \ {s(t₁, t₂)}) ∪ {s(t₁, u), s(u, t₂)} := by
    have hpair_u : ({s(a.1.1, u), s(u, b.1.1)} : Set (Sym2 V)) = {s(t₁, u), s(u, t₂)} := by
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
          (a.1.1 = t₁ ∧ b.1.1 = t₂) ∨ (a.1.1 = t₂ ∧ b.1.1 = t₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
      · rw [ha, hb]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl); exact Or.inr Sym2.eq_swap; exact Or.inl Sym2.eq_swap
        · rintro (rfl | rfl); exact Or.inr Sym2.eq_swap; exact Or.inl Sym2.eq_swap
    ext e; rw [← hpair_u]
    simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ x y =>
      cases x with
      | none =>
        cases y with
        | none => exact absurd he' id
        | some y =>
          rcases (show y = a ∨ y = b from he') with rfl | rfl
          · right; left; simp [f, Sym2.map_mk, Sym2.eq_swap]
          · right; right; simp [f, Sym2.map_mk]
      | some x =>
        cases y with
        | none =>
          rcases (show x = a ∨ x = b from he') with rfl | rfl
          · right; left; simp [f, Sym2.map_mk]
          · right; right; simp [f, Sym2.map_mk, Sym2.eq_swap]
        | some y =>
          rcases (show H.Adj x y ∧ s(x, y) ≠ s(a, b) from he') with ⟨hxy, hne⟩
          left
          refine ⟨⟨s(x.1, y.1), ⟨s(x, y), hxy, by simp [Sym2.map_mk]⟩, by simp [f, Sym2.map_mk]⟩, ?_⟩
          intro heq; apply hne
          have : s(x.1.1, y.1.1) = s(a.1.1, b.1.1) := by simpa [f, Sym2.map_mk, hab_eq] using heq
          exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
            (by simpa [Sym2.map_mk] using this)
    · rintro (⟨⟨_, ⟨e', he', rfl⟩, rfl⟩, hne⟩ | rfl | rfl)
      · induction e' using Sym2.ind with | _ x y =>
        refine ⟨s(some x, some y), ⟨he', fun h => hne ?_⟩, by simp [f, Sym2.map_mk]⟩
        have := congrArg (Sym2.map (fun p : S => p.1.1)) h
        simpa [Sym2.map_mk, hab_eq] using this
      · exact ⟨s(some a, none), Or.inl rfl, by simp [f, Sym2.map_mk]⟩
      · exact ⟨s(none, some b), Or.inr rfl, by simp [f, Sym2.map_mk]⟩
  by_cases h2 : s(w₁, w₂) ∈ E_H
  · have h2_in : s(w₁, w₂) ∈ Sym2.map f '' edgeUnion L_s := by
      rw [hLs_dec.2, hf_edgeSet]; left; exact ⟨h2, he12.symm⟩
    obtain ⟨L_dir, hlen_dir, hdisj_dir, hunion_dir, _, _⟩ :=
      single_subdivide_pathList (G := G) (G' := subdivEdgeGraph H a b) f hf
        v w₁ w₂ (fun o => by cases o with | none => exact huv | some x => exact x.1.2.2)
        hvw₁ hvw₂
        (fun x y hxy hne => by
          cases x with
          | none =>
            cases y with
            | none => exact absurd hxy id
            | some y => rcases hxy with rfl | rfl; exact hab_u.1; exact hab_u.2
          | some x =>
            cases y with
            | none => rcases hxy with rfl | rfl; exact hab_u.1.symm; exact hab_u.2.symm
            | some y =>
              rcases hxy.1 with hG | he1' | he2'
              · exact hG
              · exfalso; apply hxy.2
                exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
                  (by rw [Sym2.map_mk, Sym2.map_mk]; exact he1'.trans hab_eq.symm)
              · exact absurd he2' hne)
        hLs_dec.1 h2_in
    refine ⟨L_dir, hlen_dir.symm ▸ hLs_len, hdisj_dir, ?_⟩
    rw [hunion_dir, hLs_dec.2, hf_edgeSet, if_pos h2]
    have hnot_w : s(t₁, u) ≠ s(w₁, w₂) ∧ s(u, t₂) ≠ s(w₁, w₂) := by
      have hno_u : u ∉ s(w₁, w₂) := fun hu_w => by
        rcases h2 with ⟨_, ⟨e₂, _, rfl⟩, he₂⟩
        induction e₂ using Sym2.ind with | _ p q =>
        have : u ∈ s(p.1.1, q.1.1) := (by simpa [Sym2.map_mk] using he₂ : s(p.1.1, q.1.1) = s(w₁, w₂)) ▸ hu_w
        rcases Sym2.mem_iff.mp this with hp | hq
        · exact p.1.2.1 hp.symm
        · exact q.1.2.1 hq.symm
      exact ⟨fun h => hno_u (h ▸ Sym2.mem_mk_right t₁ u), fun h => hno_u (h ▸ Sym2.mem_mk_left u t₂)⟩
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (⟨⟨he, hne1⟩ | rfl | rfl, hne2⟩ | rfl | rfl)
      · exact Or.inl (Or.inl ⟨he, hne1, hne2⟩)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((⟨he, hne1, hne2⟩ | rfl | rfl) | rfl | rfl)
      · exact Or.inl ⟨Or.inl ⟨he, hne1⟩, hne2⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), hnot_w.1⟩
      · exact Or.inl ⟨Or.inr (Or.inr rfl), hnot_w.2⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · obtain ⟨L_dir, hlen_dir, hdisj_dir, hunion_dir⟩ :=
      map_pathList_of_edges (G₂ := G) f hf hLs_dec.1 (fun x y hxy => by
        have hadj_s : (subdivEdgeGraph H a b).Adj x y := by
          have hmem := hxy; rw [hLs_dec.2] at hmem; exact hmem
        cases x with
        | none =>
          cases y with
          | none => exact absurd hadj_s id
          | some y => rcases hadj_s with rfl | rfl; exact hab_u.1; exact hab_u.2
        | some x =>
          cases y with
          | none => rcases hadj_s with rfl | rfl; exact hab_u.1.symm; exact hab_u.2.symm
          | some y =>
            rcases hadj_s.1 with hG | he1' | he2'
            · exact hG
            · exfalso; apply hadj_s.2
              exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
                (by rw [Sym2.map_mk, Sym2.map_mk]; exact he1'.trans hab_eq.symm)
            · exact absurd ⟨s(x.1, y.1), ⟨s(x, y), hadj_s.1, by simp [Sym2.map_mk]⟩,
                by simpa [Sym2.map_mk] using he2'⟩ h2)
    refine ⟨L_dir, hlen_dir.symm ▸ hLs_len, hdisj_dir, ?_⟩
    rw [hunion_dir, hLs_dec.2, hf_edgeSet, if_neg h2, Set.union_empty]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (⟨he, hne1⟩ | rfl | rfl)
      · exact Or.inl ⟨he, hne1, fun heq => h2 (heq ▸ he)⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (⟨he, hne1, _⟩ | rfl | rfl)
      · exact Or.inl ⟨he, hne1⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

private lemma c4_direct_K5me_lift' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (huv : u ≠ v) (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂)
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (S : Set {z : V // z ≠ u ∧ z ≠ v})
    [Fintype S] [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).Adj]
    (hK5e : Erdos583.C3BPComponentAssembly.IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S))
    (he_in : s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet) ∨
      s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet)) :
    let E_H : Set (Sym2 V) :=
      Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet)
    ∃ L_dir : List (PathPiece G),
      L_dir.length ≤ 2 ∧
      PairwiseEdgeDisj L_dir ∧
      edgeUnion L_dir =
        (E_H \ {s(t₁, t₂), s(w₁, w₂)}) ∪
        (if s(t₁, t₂) ∈ E_H then {s(t₁, u), s(u, t₂)} else ∅) ∪
        (if s(w₁, w₂) ∈ E_H then {s(w₁, v), s(v, w₂)} else ∅) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let H := G'.induce S
  let E_H : Set (Sym2 V) := Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet)
  by_cases h1 : s(t₁, t₂) ∈ E_H
  · obtain ⟨L_dir, hlen, hdisj, hunion⟩ :=
      c4_direct_K5me_lift_one huv hut₁ hut₂ hvw₁ hvw₂ ht₁₂ hw₁₂ he12 S hK5e h1
    exact ⟨L_dir, hlen, hdisj, by rw [if_pos h1]; exact hunion⟩
  · have h2 : s(w₁, w₂) ∈ E_H := he_in.resolve_left h1
    obtain ⟨_, ⟨e₂, he₂_H, rfl⟩, he₂_eq⟩ := id h2
    induction e₂ using Sym2.ind with | _ a b =>
    have hab_H : H.Adj a b := he₂_H
    have hab_eq : s(a.1.1, b.1.1) = s(w₁, w₂) := by simpa [Sym2.map_mk] using he₂_eq
    have hab_v : G.Adj v a.1.1 ∧ G.Adj v b.1.1 := by
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
          (a.1.1 = w₁ ∧ b.1.1 = w₂) ∨ (a.1.1 = w₂ ∧ b.1.1 = w₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha ▸ hvw₁, hb ▸ hvw₂⟩
      · exact ⟨ha ▸ hvw₂, hb ▸ hvw₁⟩
    obtain ⟨L_s, hLs_dec, hLs_len⟩ := subdivK5me_of_hyp subdivK5meHyp_proved hK5e hab_H
    let f : Option S → V := fun o => o.elim v (fun x => x.1.1)
    have hf : Function.Injective f := by
      rintro (_ | x) (_ | y) h
      · rfl
      · exact absurd h.symm y.1.2.2
      · exact absurd h x.1.2.2
      · exact congrArg some (Subtype.ext (Subtype.ext h))
    have hf_edgeSet : Sym2.map f '' (subdivEdgeGraph H a b).edgeSet =
        (E_H \ {s(w₁, w₂)}) ∪ {s(w₁, v), s(v, w₂)} := by
      have hpair_v : ({s(a.1.1, v), s(v, b.1.1)} : Set (Sym2 V)) = {s(w₁, v), s(v, w₂)} := by
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
            (a.1.1 = w₁ ∧ b.1.1 = w₂) ∨ (a.1.1 = w₂ ∧ b.1.1 = w₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
        · rw [ha, hb]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl); exact Or.inr Sym2.eq_swap; exact Or.inl Sym2.eq_swap
          · rintro (rfl | rfl); exact Or.inr Sym2.eq_swap; exact Or.inl Sym2.eq_swap
      ext e; rw [← hpair_v]
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ x y =>
        cases x with
        | none =>
          cases y with
          | none => exact absurd he' id
          | some y =>
            rcases (show y = a ∨ y = b from he') with rfl | rfl
            · right; left; simp [f, Sym2.map_mk, Sym2.eq_swap]
            · right; right; simp [f, Sym2.map_mk]
        | some x =>
          cases y with
          | none =>
            rcases (show x = a ∨ x = b from he') with rfl | rfl
            · right; left; simp [f, Sym2.map_mk]
            · right; right; simp [f, Sym2.map_mk, Sym2.eq_swap]
          | some y =>
            rcases (show H.Adj x y ∧ s(x, y) ≠ s(a, b) from he') with ⟨hxy, hne⟩
            left
            refine ⟨⟨s(x.1, y.1), ⟨s(x, y), hxy, by simp [Sym2.map_mk]⟩, by simp [f, Sym2.map_mk]⟩, ?_⟩
            intro heq; apply hne
            have : s(x.1.1, y.1.1) = s(a.1.1, b.1.1) := by simpa [f, Sym2.map_mk, hab_eq] using heq
            exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
              (by simpa [Sym2.map_mk] using this)
      · rintro (⟨⟨_, ⟨e', he', rfl⟩, rfl⟩, hne⟩ | rfl | rfl)
        · induction e' using Sym2.ind with | _ x y =>
          refine ⟨s(some x, some y), ⟨he', fun h => hne ?_⟩, by simp [f, Sym2.map_mk]⟩
          have := congrArg (Sym2.map (fun p : S => p.1.1)) h
          simpa [Sym2.map_mk, hab_eq] using this
        · exact ⟨s(some a, none), Or.inl rfl, by simp [f, Sym2.map_mk]⟩
        · exact ⟨s(none, some b), Or.inr rfl, by simp [f, Sym2.map_mk]⟩
    obtain ⟨L_dir, hlen_dir, hdisj_dir, hunion_dir⟩ :=
      map_pathList_of_edges (G₂ := G) f hf hLs_dec.1 (fun x y hxy => by
        have hadj_s : (subdivEdgeGraph H a b).Adj x y := by
          have hmem := hxy; rw [hLs_dec.2] at hmem; exact hmem
        cases x with
        | none =>
          cases y with
          | none => exact absurd hadj_s id
          | some y => rcases hadj_s with rfl | rfl; exact hab_v.1; exact hab_v.2
        | some x =>
          cases y with
          | none => rcases hadj_s with rfl | rfl; exact hab_v.1.symm; exact hab_v.2.symm
          | some y =>
            rcases hadj_s.1 with hG | he1' | he2'
            · exact hG
            · exact absurd ⟨s(x.1, y.1), ⟨s(x, y), hadj_s.1, by simp [Sym2.map_mk]⟩,
                by simpa [Sym2.map_mk] using he1'⟩ h1
            · exfalso; apply hadj_s.2
              exact Sym2.map.injective (fun p q h => Subtype.ext (Subtype.ext h) : Function.Injective (fun p : S => p.1.1))
                (by rw [Sym2.map_mk, Sym2.map_mk]; exact he2'.trans hab_eq.symm))
    refine ⟨L_dir, hlen_dir.symm ▸ hLs_len, hdisj_dir, ?_⟩
    rw [hunion_dir, hLs_dec.2, hf_edgeSet, if_neg h1, if_pos h2, Set.union_empty]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (⟨he, hne2⟩ | rfl | rfl)
      · exact Or.inl ⟨he, fun heq => h1 (heq ▸ he), hne2⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (⟨he, _, hne2⟩ | rfl | rfl)
      · exact Or.inl ⟨he, hne2⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/- ## Section 2: Factored `c4_exc_without_t3_w3_is_K5me'` -/

private lemma c4_exc_has_virt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (hconn : G.Connected)
    (_huv : G.Adj u v) (hdu4 : G.degree u = 4) (hdv4 : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    [Fintype ↑{x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}]
    [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}).Adj]
    (hexc : Erdos583.C3BPComponentAssembly.IsBPException ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (ht3_out : ∀ ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v,
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht₃_ne⟩ ≠ c)
    (hw3_out : ∀ hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v,
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw₃_ne⟩ ≠ c) :
    let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
    let S := {x : {z : V // z ≠ u ∧ z ≠ v} | G'.connectedComponentMk x = c}
    s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' (G'.induce S).edgeSet) ∨
    s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' (G'.induce S).edgeSet) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let S : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  have hdu := card_four_distinct' (by rw [← hNu, G.card_neighborFinset_eq_degree, hdu4])
  have hdv := card_four_distinct' (by rw [← hNv, G.card_neighborFinset_eq_degree, hdv4])
  have hut₁ : G.Adj u t₁ := (mem_neighborFinset G u t₁).mp (hNu ▸ by simp)
  have hut₂ : G.Adj u t₂ := (mem_neighborFinset G u t₂).mp (hNu ▸ by simp)
  have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (hNv ▸ by simp)
  have hvw₂ : G.Adj v w₂ := (mem_neighborFinset G v w₂).mp (hNv ▸ by simp)
  have ht₁_ne : t₁ ≠ u ∧ t₁ ≠ v := ⟨hut₁.ne.symm, hdu.1.symm⟩
  have ht₂_ne : t₂ ≠ u ∧ t₂ ≠ v := ⟨hut₂.ne.symm, hdu.2.1.symm⟩
  have hw₁_ne : w₁ ≠ u ∧ w₁ ≠ v := ⟨hdv.1.symm, hvw₁.ne.symm⟩
  have hw₂_ne : w₂ ≠ u ∧ w₂ ≠ v := ⟨hdv.2.1.symm, hvw₂.ne.symm⟩
  have hpos : 0 < Fintype.card S := by
    have hc := card_of_isBPException hexc; change Fintype.card S = 3 ∨ Fintype.card S = 5 at hc
    rcases hc with h3 | h5 <;> omega
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨y, hr, hy⟩ := reach_neighbor_of_remove_two' hconn G' (fun _ _ h => Or.inl h) x₀.1
  have hyS : y ∈ S := (ConnectedComponent.sound hr).symm.trans x₀.2
  rcases hy with huy | hvy
  · have hy_mem : y.1 ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u y.1).mpr huy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with h | h | h | h
    · exact absurd h y.2.2
    · left
      have ht1S : (⟨t₁, ht₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S := by
        rw [show (⟨t₁, ht₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS
      have ht2S : (⟨t₂, ht₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S :=
        (ConnectedComponent.sound (show G'.Adj ⟨t₁, ht₁_ne⟩ ⟨t₂, ht₂_ne⟩ from Or.inr (Or.inl rfl)).reachable).symm.trans ht1S
      exact ⟨s(⟨t₁, ht₁_ne⟩, ⟨t₂, ht₂_ne⟩), ⟨s(⟨⟨t₁, ht₁_ne⟩, ht1S⟩, ⟨⟨t₂, ht₂_ne⟩, ht2S⟩),
        Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩, by simp [Sym2.map_mk]⟩
    · left
      have ht2S : (⟨t₂, ht₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S := by
        rw [show (⟨t₂, ht₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS
      have ht1S : (⟨t₁, ht₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S :=
        (ConnectedComponent.sound (show G'.Adj ⟨t₂, ht₂_ne⟩ ⟨t₁, ht₁_ne⟩ from Or.inr (Or.inl Sym2.eq_swap)).reachable).symm.trans ht2S
      exact ⟨s(⟨t₁, ht₁_ne⟩, ⟨t₂, ht₂_ne⟩), ⟨s(⟨⟨t₁, ht₁_ne⟩, ht1S⟩, ⟨⟨t₂, ht₂_ne⟩, ht2S⟩),
        Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩, by simp [Sym2.map_mk]⟩
    · exact absurd ((by rw [show (⟨t₃, h ▸ y.2⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS)) (ht3_out (h ▸ y.2))
  · have hy_mem : y.1 ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v y.1).mpr hvy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with h | h | h | h
    · exact absurd h y.2.1
    · right
      have hw1S : (⟨w₁, hw₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S := by
        rw [show (⟨w₁, hw₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS
      have hw2S : (⟨w₂, hw₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S :=
        (ConnectedComponent.sound (show G'.Adj ⟨w₁, hw₁_ne⟩ ⟨w₂, hw₂_ne⟩ from Or.inr (Or.inr rfl)).reachable).symm.trans hw1S
      exact ⟨s(⟨w₁, hw₁_ne⟩, ⟨w₂, hw₂_ne⟩), ⟨s(⟨⟨w₁, hw₁_ne⟩, hw1S⟩, ⟨⟨w₂, hw₂_ne⟩, hw2S⟩),
        Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩, by simp [Sym2.map_mk]⟩
    · right
      have hw2S : (⟨w₂, hw₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S := by
        rw [show (⟨w₂, hw₂_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS
      have hw1S : (⟨w₁, hw₁_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S :=
        (ConnectedComponent.sound (show G'.Adj ⟨w₂, hw₂_ne⟩ ⟨w₁, hw₁_ne⟩ from Or.inr (Or.inr Sym2.eq_swap)).reachable).symm.trans hw2S
      exact ⟨s(⟨w₁, hw₁_ne⟩, ⟨w₂, hw₂_ne⟩), ⟨s(⟨⟨w₁, hw₁_ne⟩, hw1S⟩, ⟨⟨w₂, hw₂_ne⟩, hw2S⟩),
        Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩, by simp [Sym2.map_mk]⟩
    · exact absurd ((by rw [show (⟨w₃, h ▸ y.2⟩ : {z : V // z ≠ u ∧ z ≠ v}) = y from Subtype.ext h.symm]; exact hyS)) (hw3_out (h ▸ y.2))

private lemma c4_exc_not_K3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (hnC1 : ¬ HasC1 G) (hnC5d2 : ¬ HasC5Deg2 G)
    (huv : G.Adj u v) (hdu4 : G.degree u = 4) (hdv4 : G.degree v = 4)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂) (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂)
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂) (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (S : Set {z : V // z ≠ u ∧ z ≠ v})
    [Fintype S] [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).Adj]
    (hdeg_G : ∀ x : S, G.degree x.1.1 = ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).degree x)
    (he_in : s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet) ∨
      s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet)) :
    ¬ Erdos583.C3BPReductions.IsK3 ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let H := G'.induce S
  intro hK3
  have hdeg2 : ∀ x : S, G.degree x.1.1 = 2 := fun x => by
    rw [hdeg_G x]; exact (degree_ge_of_isBPException (Or.inl hK3) x).1 hK3
  by_cases h1 : s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet)
  · rcases h1 with ⟨_, ⟨e₁, _, rfl⟩, he₁_eq⟩
    induction e₁ using Sym2.ind with | _ a b =>
    have hab_eq : s(a.1.1, b.1.1) = s(t₁, t₂) := by simpa [Sym2.map_mk] using he₁_eq
    have ha_ne_b : a ≠ b := fun h => ht₁₂ (by
      rw [h] at hab_eq
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
          (b.1.1 = t₁ ∧ b.1.1 = t₂) ∨ (b.1.1 = t₂ ∧ b.1.1 = t₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1.symm.trans h2
      · exact h2.symm.trans h1)
    by_cases h2 : s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet)
    · rcases h2 with ⟨_, ⟨e₂, _, rfl⟩, he₂_eq⟩
      induction e₂ using Sym2.ind with | _ p q =>
      have hpq_eq : s(p.1.1, q.1.1) = s(w₁, w₂) := by simpa [Sym2.map_mk] using he₂_eq
      have hp_ne_q : p ≠ q := fun h => hw₁₂ (by
        rw [h] at hpq_eq
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hpq_eq :
            (q.1.1 = w₁ ∧ q.1.1 = w₂) ∨ (q.1.1 = w₂ ∧ q.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1.symm.trans h2
        · exact h2.symm.trans h1)
      have hcommon : p = a ∨ p = b ∨ q = a ∨ q = b := by
        by_contra hnone; push Not at hnone
        have h4 : ({a, b, p, q} : Finset S).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [ha_ne_b, hnone.1.symm, hnone.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hnone.2.1.symm, hnone.2.2.2.symm]),
            Finset.card_pair hp_ne_q]
        have hle := Finset.card_le_univ ({a, b, p, q} : Finset S)
        rw [h4, hK3.1] at hle; omega
      have htri : ∀ z : S, (z = a ∨ z = b) → (z = p ∨ z = q) → HasC5Deg2 G := fun z hzab hzpq => by
        have huz : G.Adj u z.1.1 := by
          have hz12 : z.1.1 ∈ s(t₁, t₂) := hab_eq ▸ (hzab.elim (fun h => h ▸ Sym2.mem_mk_left a.1.1 b.1.1)
            (fun h => h ▸ Sym2.mem_mk_right a.1.1 b.1.1))
          rcases Sym2.mem_iff.mp hz12 with h | h <;> rw [h]; exact hut₁; exact hut₂
        have hvz : G.Adj v z.1.1 := by
          have hz12 : z.1.1 ∈ s(w₁, w₂) := hpq_eq ▸ (hzpq.elim (fun h => h ▸ Sym2.mem_mk_left p.1.1 q.1.1)
            (fun h => h ▸ Sym2.mem_mk_right p.1.1 q.1.1))
          rcases Sym2.mem_iff.mp hz12 with h | h <;> rw [h]; exact hvw₁; exact hvw₂
        exact ⟨u, v, z.1.1, huv, hvz, huz.symm, hdu4, hdv4, hdeg2 z⟩
      rcases hcommon with h | h | h | h
      · exact hnC5d2 (htri p (Or.inl h) (Or.inl rfl))
      · exact hnC5d2 (htri p (Or.inr h) (Or.inl rfl))
      · exact hnC5d2 (htri q (Or.inl h) (Or.inr rfl))
      · exact hnC5d2 (htri q (Or.inr h) (Or.inr rfl))
    · have h3rd : ((Finset.univ.erase a).erase b).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hem
        have hcard : ((Finset.univ.erase a).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne_b.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hK3.1]
        rw [hem] at hcard; simp at hcard
      obtain ⟨d, hd⟩ := h3rd
      rw [Finset.mem_erase, Finset.mem_erase] at hd
      have hda_G : G.Adj d.1.1 a.1.1 := by
        rcases hK3.2 d a hd.2.1 with hG | he1' | he2'
        · exact hG
        · exfalso
          have hd_in : d.1.1 ∈ s(a.1.1, b.1.1) := (he1'.trans hab_eq.symm) ▸ Sym2.mem_mk_left d.1.1 a.1.1
          rcases Sym2.mem_iff.mp hd_in with h | h
          · exact hd.2.1 (Subtype.ext (Subtype.ext h))
          · exact hd.1 (Subtype.ext (Subtype.ext h))
        · exact absurd ⟨s(d.1, a.1), ⟨s(d, a), hK3.2 d a hd.2.1, by simp [Sym2.map_mk]⟩,
            by simpa [Sym2.map_mk] using he2'⟩ h2
      have hdb_G : G.Adj d.1.1 b.1.1 := by
        rcases hK3.2 d b hd.1 with hG | he1' | he2'
        · exact hG
        · exfalso
          have hd_in : d.1.1 ∈ s(a.1.1, b.1.1) := (he1'.trans hab_eq.symm) ▸ Sym2.mem_mk_left d.1.1 b.1.1
          rcases Sym2.mem_iff.mp hd_in with h | h
          · exact hd.2.1 (Subtype.ext (Subtype.ext h))
          · exact hd.1 (Subtype.ext (Subtype.ext h))
        · exact absurd ⟨s(d.1, b.1), ⟨s(d, b), hK3.2 d b hd.1, by simp [Sym2.map_mk]⟩,
            by simpa [Sym2.map_mk] using he2'⟩ h2
      have hnab : ¬ G.Adj a.1.1 b.1.1 := by
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
            (a.1.1 = t₁ ∧ b.1.1 = t₂) ∨ (a.1.1 = t₂ ∧ b.1.1 = t₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact hnt
        · rw [ha, hb]; exact fun h => hnt h.symm
      exact hnC1 ⟨d.1.1, a.1.1, b.1.1, hdeg2 d, hda_G, hdb_G, fun h => ha_ne_b (Subtype.ext (Subtype.ext h)), hnab⟩
  · have h2 : s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) := he_in.resolve_left h1
    rcases h2 with ⟨_, ⟨e₂, _, rfl⟩, he₂_eq⟩
    induction e₂ using Sym2.ind with | _ a b =>
    have hab_eq : s(a.1.1, b.1.1) = s(w₁, w₂) := by simpa [Sym2.map_mk] using he₂_eq
    have ha_ne_b : a ≠ b := fun h => hw₁₂ (by
      rw [h] at hab_eq
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
          (b.1.1 = w₁ ∧ b.1.1 = w₂) ∨ (b.1.1 = w₂ ∧ b.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1.symm.trans h2
      · exact h2.symm.trans h1)
    have h3rd : ((Finset.univ.erase a).erase b).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hem
      have hcard : ((Finset.univ.erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne_b.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hK3.1]
      rw [hem] at hcard; simp at hcard
    obtain ⟨d, hd⟩ := h3rd
    rw [Finset.mem_erase, Finset.mem_erase] at hd
    have hda_G : G.Adj d.1.1 a.1.1 := by
      rcases hK3.2 d a hd.2.1 with hG | he1' | he2'
      · exact hG
      · exact absurd ⟨s(d.1, a.1), ⟨s(d, a), hK3.2 d a hd.2.1, by simp [Sym2.map_mk]⟩,
          by simpa [Sym2.map_mk] using he1'⟩ h1
      · exfalso
        have hd_in : d.1.1 ∈ s(a.1.1, b.1.1) := (he2'.trans hab_eq.symm) ▸ Sym2.mem_mk_left d.1.1 a.1.1
        rcases Sym2.mem_iff.mp hd_in with h | h
        · exact hd.2.1 (Subtype.ext (Subtype.ext h))
        · exact hd.1 (Subtype.ext (Subtype.ext h))
    have hdb_G : G.Adj d.1.1 b.1.1 := by
      rcases hK3.2 d b hd.1 with hG | he1' | he2'
      · exact hG
      · exact absurd ⟨s(d.1, b.1), ⟨s(d, b), hK3.2 d b hd.1, by simp [Sym2.map_mk]⟩,
          by simpa [Sym2.map_mk] using he1'⟩ h1
      · exfalso
        have hd_in : d.1.1 ∈ s(a.1.1, b.1.1) := (he2'.trans hab_eq.symm) ▸ Sym2.mem_mk_left d.1.1 b.1.1
        rcases Sym2.mem_iff.mp hd_in with h | h
        · exact hd.2.1 (Subtype.ext (Subtype.ext h))
        · exact hd.1 (Subtype.ext (Subtype.ext h))
    have hnab : ¬ G.Adj a.1.1 b.1.1 := by
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
          (a.1.1 = w₁ ∧ b.1.1 = w₂) ∨ (a.1.1 = w₂ ∧ b.1.1 = w₁)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact hnw
      · rw [ha, hb]; exact fun h => hnw h.symm
    exact hnC1 ⟨d.1.1, a.1.1, b.1.1, hdeg2 d, hda_G, hdb_G, fun h => ha_ne_b (Subtype.ext (Subtype.ext h)), hnab⟩

private lemma c4_exc_not_K5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (hnC3 : ¬ HasC3 G)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂) (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂)
    (he12 : s(t₁, t₂) ≠ s(w₁, w₂)) (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (S : Set {z : V // z ≠ u ∧ z ≠ v})
    [Fintype S] [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).Adj]
    (hdeg_G : ∀ x : S, G.degree x.1.1 = ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).degree x)
    (he_in : s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet) ∨
      s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val ''
        ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S).edgeSet)) :
    ¬ Erdos583.C3BPComponentAssembly.IsK5 ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce S) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let H := G'.induce S
  intro hK5
  have hdeg4 : ∀ x : S, G.degree x.1.1 = 4 := fun x => by
    rw [hdeg_G x]; exact (degree_ge_of_isBPException (Or.inr (Or.inl hK5)) x).2.1 hK5
  let finj : S → V := fun x => x.1.1
  have hfinj : Function.Injective finj := fun x y h => Subtype.ext (Subtype.ext h)
  have k5_gives_C3 : ∀ (u₀ a b c₁ c₂ : V),
      (∀ x : S, x.1.1 ≠ u₀) →
      G.Adj u₀ a → G.Adj u₀ b → a ≠ b → s(a, b) ≠ s(c₁, c₂) →
      (∀ x y : S, x ≠ y → s(x.1.1, y.1.1) ≠ s(a, b) → s(x.1.1, y.1.1) ≠ s(c₁, c₂) → G.Adj x.1.1 y.1.1) →
      s(a, b) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) →
      HasC3 G := by
    intro u₀ a b c₁ c₂ hu₀_out hu₀a hu₀b hab hne_e hreal he_ab
    rcases he_ab with ⟨_, ⟨e_ab, _, rfl⟩, he_eq⟩
    induction e_ab using Sym2.ind with | _ aH bH =>
    have hab_eq : s(aH.1.1, bH.1.1) = s(a, b) := by simpa [Sym2.map_mk] using he_eq
    have haH_ne_bH : aH ≠ bH := fun h => hab (by
      rw [h] at hab_eq
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hab_eq :
          (bH.1.1 = a ∧ bH.1.1 = b) ∨ (bH.1.1 = b ∧ bH.1.1 = a)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1.symm.trans h2
      · exact h2.symm.trans h1)
    have hp_ex : ∃ p p' : S, p ≠ p' ∧ s(p.1.1, p'.1.1) = s(a, b) ∧ p.1.1 ≠ c₁ ∧ p.1.1 ≠ c₂ := by
      by_cases ha_ok : aH.1.1 ≠ c₁ ∧ aH.1.1 ≠ c₂
      · exact ⟨aH, bH, haH_ne_bH, hab_eq, ha_ok.1, ha_ok.2⟩
      · by_cases hb_ok : bH.1.1 ≠ c₁ ∧ bH.1.1 ≠ c₂
        · exact ⟨bH, aH, haH_ne_bH.symm, Sym2.eq_swap.trans hab_eq, hb_ok.1, hb_ok.2⟩
        · exfalso
          have ha_in : aH.1.1 = c₁ ∨ aH.1.1 = c₂ := by
            by_cases h1 : aH.1.1 = c₁; exact Or.inl h1
            exact Or.inr (by by_contra h2; exact ha_ok ⟨h1, h2⟩)
          have hb_in : bH.1.1 = c₁ ∨ bH.1.1 = c₂ := by
            by_cases h1 : bH.1.1 = c₁; exact Or.inl h1
            exact Or.inr (by by_contra h2; exact hb_ok ⟨h1, h2⟩)
          rcases ha_in with ha1 | ha2 <;> rcases hb_in with hb1 | hb2
          · exact haH_ne_bH (hfinj (ha1.trans hb1.symm))
          · exact hne_e (hab_eq.symm.trans (by rw [ha1, hb2]))
          · exact hne_e (hab_eq.symm.trans (by rw [ha2, hb1]; exact Sym2.eq_swap))
          · exact haH_ne_bH (hfinj (ha2.trans hb2.symm))
    obtain ⟨p, p', hpp', hpp'_eq, hpc1, hpc2⟩ := hp_ex
    have hpu₀ : G.Adj p.1.1 u₀ := by
      have hp_in : p.1.1 ∈ s(a, b) := hpp'_eq ▸ Sym2.mem_mk_left p.1.1 p'.1.1
      rcases Sym2.mem_iff.mp hp_in with h | h <;> rw [h]; exact hu₀a.symm; exact hu₀b.symm
    let R : Finset S := (Finset.univ.erase p).erase p'
    have hR_card : R.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpp'.symm, Finset.mem_univ p'⟩),
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hK5.1]
    have hq_ex : ∃ q ∈ R, q.1.1 ≠ c₁ ∧ q.1.1 ≠ c₂ := by
      by_contra hall; push Not at hall
      have hsub : R.image finj ⊆ {c₁, c₂} := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        by_cases h1 : x.1.1 = c₁; simp [finj, h1]; simp [finj, hall x hx h1]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfinj, hR_card] at hle
      have h2 : ({c₁, c₂} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      omega
    obtain ⟨q, hqR, hqc1, hqc2⟩ := hq_ex
    have hqp' : q ≠ p' := (Finset.mem_erase.mp hqR).1
    have hqp : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hqR).2).1
    have hR'_card : (R.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqR, hR_card]
    obtain ⟨r₁, r₂, hr12, hR'_eq⟩ := Finset.card_eq_two.mp hR'_card
    have hr1R : r₁ ∈ R.erase q := by rw [hR'_eq]; simp
    have hr2R : r₂ ∈ R.erase q := by rw [hR'_eq]; simp
    have hr1_ne : r₁ ≠ q ∧ r₁ ≠ p' ∧ r₁ ≠ p :=
      ⟨(Finset.mem_erase.mp hr1R).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr1R).2).1,
       (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr1R).2).2).1⟩
    have hr2_ne : r₂ ≠ q ∧ r₂ ≠ p' ∧ r₂ ≠ p :=
      ⟨(Finset.mem_erase.mp hr2R).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr2R).2).1,
       (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr2R).2).2).1⟩
    have hne_other : ∀ x y : S, (x.1.1 ≠ c₁ ∧ x.1.1 ≠ c₂) → s(x.1.1, y.1.1) ≠ s(c₁, c₂) := by
      intro x y hx heq
      have : x.1.1 ∈ s(c₁, c₂) := heq ▸ Sym2.mem_mk_left x.1.1 y.1.1
      rcases Sym2.mem_iff.mp this with h | h; exact hx.1 h; exact hx.2 h
    have hne_main_p : ∀ y : S, y ≠ p' → s(p.1.1, y.1.1) ≠ s(a, b) := by
      intro y hy heq
      have hpp_eq : s(p.1.1, y.1.1) = s(p.1.1, p'.1.1) := heq.trans hpp'_eq.symm
      rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using hpp_eq :
          (p.1.1 = p.1.1 ∧ y.1.1 = p'.1.1) ∨ (p.1.1 = p'.1.1 ∧ y.1.1 = p.1.1)) with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hy (hfinj h')
      · exact hpp' (hfinj h')
    have hne_main_q : ∀ y : S, s(q.1.1, y.1.1) ≠ s(a, b) := by
      intro y heq
      have hq_in : q.1.1 ∈ s(p.1.1, p'.1.1) := (heq.trans hpp'_eq.symm) ▸ Sym2.mem_mk_left q.1.1 y.1.1
      rcases Sym2.mem_iff.mp hq_in with h | h; exact hqp (hfinj h); exact hqp' (hfinj h)
    have hpq : G.Adj p.1.1 q.1.1 := hreal p q hqp.symm (hne_main_p q hqp') (hne_other p q ⟨hpc1, hpc2⟩)
    have hNp : G.neighborFinset p.1.1 = {q.1.1, r₁.1.1, r₂.1.1, u₀} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (mem_neighborFinset G _ _).mpr hpq
        · exact (mem_neighborFinset G _ _).mpr (hreal p r₁ hr1_ne.2.2.symm (hne_main_p r₁ hr1_ne.2.1) (hne_other p r₁ ⟨hpc1, hpc2⟩))
        · exact (mem_neighborFinset G _ _).mpr (hreal p r₂ hr2_ne.2.2.symm (hne_main_p r₂ hr2_ne.2.1) (hne_other p r₂ ⟨hpc1, hpc2⟩))
        · exact (mem_neighborFinset G _ _).mpr hpu₀
      · rw [G.card_neighborFinset_eq_degree, hdeg4 p]
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hr1_ne.1 (hfinj h).symm, fun h => hr2_ne.1 (hfinj h).symm, hu₀_out q⟩),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hr12 (hfinj h), hu₀_out r₁⟩),
          Finset.card_pair (hu₀_out r₂)]
    have hNq : G.neighborFinset q.1.1 = {p.1.1, r₁.1.1, r₂.1.1, p'.1.1} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (mem_neighborFinset G _ _).mpr hpq.symm
        · exact (mem_neighborFinset G _ _).mpr (hreal q r₁ hr1_ne.1.symm (hne_main_q r₁) (hne_other q r₁ ⟨hqc1, hqc2⟩))
        · exact (mem_neighborFinset G _ _).mpr (hreal q r₂ hr2_ne.1.symm (hne_main_q r₂) (hne_other q r₂ ⟨hqc1, hqc2⟩))
        · exact (mem_neighborFinset G _ _).mpr (hreal q p' hqp' (hne_main_q p') (hne_other q p' ⟨hqc1, hqc2⟩))
      · rw [G.card_neighborFinset_eq_degree, hdeg4 q]
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hr1_ne.2.2 (hfinj h).symm, fun h => hr2_ne.2.2 (hfinj h).symm, fun h => hpp' (hfinj h)⟩),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hr12 (hfinj h), fun h => hr1_ne.2.1 (hfinj h)⟩),
          Finset.card_pair (fun h => hr2_ne.2.1 (hfinj h))]
    exact ⟨p.1.1, q.1.1, r₁.1.1, r₂.1.1, u₀, p'.1.1, hpq, hdeg4 p, hdeg4 q,
      fun h => hr12 (hfinj h), (hu₀_out p').symm, hNp, hNq⟩
  rcases he_in with h1 | h2
  · exact hnC3 (k5_gives_C3 u t₁ t₂ w₁ w₂ (fun x => x.1.2.1) hut₁ hut₂ ht₁₂ he12
      (fun x y hxy h1' h2' => by
        rcases hK5.2 x y hxy with hG | he1' | he2'; exact hG; exact absurd he1' h1'; exact absurd he2' h2') h1)
  · exact hnC3 (k5_gives_C3 v w₁ w₂ t₁ t₂ (fun x => x.1.2.2) hvw₁ hvw₂ hw₁₂ he12.symm
      (fun x y hxy h1' h2' => by
        rcases hK5.2 x y hxy with hG | he1' | he2'; exact hG; exact absurd he1' h2'; exact absurd he2' h1') h2)

private lemma c4_exc_without_t3_w3_is_K5me' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (hconn : G.Connected) (hnC1 : ¬ HasC1 G) (hnC3 : ¬ HasC3 G) (hnC5d2 : ¬ HasC5Deg2 G)
    (huv : G.Adj u v) (hdu4 : G.degree u = 4) (hdv4 : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    [Fintype ↑{x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}]
    [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}).Adj]
    (hexc : Erdos583.C3BPComponentAssembly.IsBPException ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (ht3_out : ∀ ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v,
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht₃_ne⟩ ≠ c)
    (hw3_out : ∀ hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v,
      (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw₃_ne⟩ ≠ c) :
    let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
    let S := {x : {z : V // z ≠ u ∧ z ≠ v} | G'.connectedComponentMk x = c}
    Erdos583.C3BPComponentAssembly.IsK5MinusE (G'.induce S) ∧
    (s(t₁, t₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' (G'.induce S).edgeSet) ∨
     s(w₁, w₂) ∈ Sym2.map Subtype.val '' (Sym2.map Subtype.val '' (G'.induce S).edgeSet)) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let S : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  have hut₁ : G.Adj u t₁ := (mem_neighborFinset G u t₁).mp (hNu ▸ by simp)
  have hut₂ : G.Adj u t₂ := (mem_neighborFinset G u t₂).mp (hNu ▸ by simp)
  have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (hNv ▸ by simp)
  have hvw₂ : G.Adj v w₂ := (mem_neighborFinset G v w₂).mp (hNv ▸ by simp)
  have hdeg_G : ∀ x : S, G.degree x.1.1 = (G'.induce S).degree x := fun x => by
    have hxt : x.1.1 ≠ t₃ := fun h => ht3_out (h ▸ x.1.2) (by
      have : (⟨t₃, h ▸ x.1.2⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 := Subtype.ext h.symm
      rw [this]; exact x.2)
    have hxw : x.1.1 ≠ w₃ := fun h => hw3_out (h ▸ x.1.2) (by
      have : (⟨w₃, h ▸ x.1.2⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 := Subtype.ext h.symm
      rw [this]; exact x.2)
    have hd := bpC4Graph_degree_eq huv hdu4 hdv4 hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ x.1
    simp only [hxt, hxw, ↓reduceIte, add_zero] at hd
    rw [← hd, degree_induce_component c x]
  have he_in := c4_exc_has_virt hconn huv hdu4 hdv4 hNu hNv ht₁₂ hw₁₂ c hexc ht3_out hw3_out
  rcases hexc with hK3 | hK5 | hK5e
  · exact absurd hK3 (c4_exc_not_K3 hnC1 hnC5d2 huv hdu4 hdv4 hut₁ hut₂ hvw₁ hvw₂ hnt hnw ht₁₂ hw₁₂ S hdeg_G he_in)
  · exact absurd hK5 (c4_exc_not_K5 hnC3 hut₁ hut₂ hvw₁ hvw₂ he12 ht₁₂ hw₁₂ S hdeg_G he_in)
  · exact ⟨hK5e, he_in⟩

/- ## Section 3: `c4_exc_with_t3_or_w3_extract'` -/

private lemma c4_exc_with_t3_or_w3_extract' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (hnC5d2 : ¬ HasC5Deg2 G)
    (huv : G.Adj u v) (hdu4 : G.degree u = 4) (hdv4 : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v) (hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v)
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    [Fintype ↑{x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}]
    [DecidableRel ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}).Adj]
    (hexc : Erdos583.C3BPComponentAssembly.IsBPException ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (hhas : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht₃_ne⟩ = c ∨
            (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw₃_ne⟩ = c) :
    let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
    let S := {x : {z : V // z ≠ u ∧ z ≠ v} | G'.connectedComponentMk x = c}
    let H := G'.induce S
    ∃ (P : PathPiece G) (rest : List (PathPiece H)),
      rest.length ≤ Fintype.card S / 2 ∧
      PairwiseEdgeDisj rest ∧
      ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
      (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S) ∧
      s(t₁, t₂) ∉ P.walk.toSubgraph.edgeSet ∧
      s(w₁, w₂) ∉ P.walk.toSubgraph.edgeSet ∧
      Disjoint P.walk.toSubgraph.edgeSet
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) ∧
      P.walk.toSubgraph.edgeSet ∪
        (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) =
        Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) := by
  classical
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let S : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let H := G'.induce S
  have hdu := card_four_distinct' (by rw [← hNu, G.card_neighborFinset_eq_degree, hdu4])
  have hdv := card_four_distinct' (by rw [← hNv, G.card_neighborFinset_eq_degree, hdv4])
  have hut₁ : G.Adj u t₁ := (mem_neighborFinset G u t₁).mp (hNu ▸ by simp)
  have hut₂ : G.Adj u t₂ := (mem_neighborFinset G u t₂).mp (hNu ▸ by simp)
  have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (hNv ▸ by simp)
  have hvw₂ : G.Adj v w₂ := (mem_neighborFinset G v w₂).mp (hNv ▸ by simp)
  let f : S → V := fun x => x.1.1
  have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
  let avoidE : Finset (Sym2 S) :=
    (Finset.univ : Finset (Sym2 S)).filter (fun e => Sym2.map f e = s(t₁, t₂) ∨ Sym2.map f e = s(w₁, w₂))
  have havoidE_card : avoidE.card ≤ 2 := by
    have hsub : avoidE.image (Sym2.map f) ⊆ {s(t₁, t₂), s(w₁, w₂)} := by
      intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rw [Finset.mem_filter] at he'; simpa using he'.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Sym2.map.injective hf)] at hle
    exact hle.trans ((Finset.card_insert_le _ _).trans (by simp))
  have hmem_avoidE : ∀ x y : S, s(x, y) ∈ avoidE ↔ s(x.1.1, y.1.1) = s(t₁, t₂) ∨ s(x.1.1, y.1.1) = s(w₁, w₂) := by
    intro x y; simp [avoidE, f, Sym2.map_mk]
  have finish : ∀ (a : S) (avoidV : Finset S),
      ((a.1.1 = t₃ ∧ ∀ x : S, x.1.1 = w₃ → x ∈ avoidV) ∨
       (a.1.1 = w₃ ∧ ∀ x : S, x.1.1 = t₃ → x ∈ avoidV)) →
      avoidV.card ≤ 1 → a ∉ avoidV →
      (∃ y : S, H.Adj a y ∧ y ∉ avoidV ∧ s(a, y) ∉ avoidE) →
      ∃ (P : PathPiece G) (rest : List (PathPiece H)),
        rest.length ≤ Fintype.card S / 2 ∧
        PairwiseEdgeDisj rest ∧
        ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
        (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S) ∧
        s(t₁, t₂) ∉ P.walk.toSubgraph.edgeSet ∧
        s(w₁, w₂) ∉ P.walk.toSubgraph.edgeSet ∧
        Disjoint P.walk.toSubgraph.edgeSet
          (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) ∧
        P.walk.toSubgraph.edgeSet ∪
          (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) =
          Sym2.map Subtype.val '' (Sym2.map Subtype.val '' H.edgeSet) := by
    intro a avoidV hside hV ha_out hfree
    obtain ⟨P', rest, hdec, hlen, hfst, hnoV, hnoE⟩ :=
      endAvoid_of_hyp endAvoidHyp_proved hexc a avoidV avoidE hV ha_out havoidE_card hfree
    have hrest_le : rest.length ≤ Fintype.card S / 2 := by
      simp only [List.length_cons] at hlen
      change rest.length + 1 ≤ (Fintype.card S + 1) / 2 at hlen
      have hc := card_of_isBPException hexc; change Fintype.card S = 3 ∨ Fintype.card S = 5 at hc
      rcases hc with h3 | h5 <;> omega
    have hpw := List.pairwise_cons.mp hdec.1
    have hP'_no : ∀ x y : S, s(x, y) ∈ P'.walk.edges →
        s(x.1.1, y.1.1) ≠ s(t₁, t₂) ∧ s(x.1.1, y.1.1) ≠ s(w₁, w₂) := by
      intro x y hxy
      have hnot := hnoE s(x, y) ((Walk.mem_edges_toSubgraph _).mpr hxy)
      rw [hmem_avoidE] at hnot; push Not at hnot; exact hnot
    obtain ⟨P, hP_fst, _, hP_supp, hP_edge⟩ := map_piece_of_edges f hf P' (fun x y hxy => by
      have hG' : G'.Adj x.1 y.1 := P'.walk.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph _).mpr hxy)
      rcases hG' with hG | he1' | he2'; exact hG; exact absurd he1' (hP'_no x y hxy).1; exact absurd he2' (hP'_no x y hxy).2)
    have hf_img : ∀ E : Set (Sym2 S),
        Sym2.map f '' E = Sym2.map Subtype.val '' (Sym2.map Subtype.val '' E) := by
      intro E; ext e; simp only [Set.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩
        exact ⟨Sym2.map Subtype.val e', ⟨e', he', rfl⟩,
          by induction e' using Sym2.ind with | _ x y => simp [f, Sym2.map_mk]⟩
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        exact ⟨e', he', by induction e' using Sym2.ind with | _ x y => simp [f, Sym2.map_mk]⟩
    refine ⟨P, rest, hrest_le, hpw.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hside with ⟨ha_t, hav_w⟩ | ⟨ha_w, hav_t⟩
      · left; refine ⟨by rw [hP_fst, hfst]; exact ha_t, fun hw => ?_⟩
        rw [hP_supp, List.mem_map] at hw; rcases hw with ⟨x, hx, hxw⟩; exact hnoV x hx (hav_w x hxw)
      · right; refine ⟨by rw [hP_fst, hfst]; exact ha_w, fun ht => ?_⟩
        rw [hP_supp, List.mem_map] at ht; rcases ht with ⟨x, hx, hxt⟩; exact hnoV x hx (hav_t x hxt)
    · intro z hz; rw [hP_supp, List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; exact ⟨x.1.2, x.2⟩
    · intro he; rw [hP_edge] at he; rcases he with ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      exact (hP'_no x y ((Walk.mem_edges_toSubgraph _).mp he')).1 (by simpa [f, Sym2.map_mk] using heq)
    · intro he; rw [hP_edge] at he; rcases he with ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x y =>
      exact (hP'_no x y ((Walk.mem_edges_toSubgraph _).mp he')).2 (by simpa [f, Sym2.map_mk] using heq)
    · rw [hP_edge, ← hf_img]
      refine Set.disjoint_image_of_injective (Sym2.map.injective hf) ?_
      rw [Set.disjoint_left]; intro e he1 he2
      rcases Set.mem_iUnion₂.mp he2 with ⟨R, hR, heR⟩
      exact Set.disjoint_left.mp (hpw.1 R hR) he1 heR
    · rw [hP_edge, ← hf_img, ← hf_img, ← Set.image_union]
      congr 1; rw [← hdec.2]; ext e; simp only [edgeUnion, Set.mem_union, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro (h | ⟨R, hR, heR⟩); exact ⟨P', Or.inl rfl, h⟩; exact ⟨R, Or.inr hR, heR⟩
      · rintro ⟨R, rfl | hR, heR⟩; exact Or.inl heR; exact Or.inr ⟨R, hR, heR⟩
  have ht3_ne_e1 : ∀ y : V, s(t₃, y) ≠ s(t₁, t₂) := fun y h => by
    have : t₃ ∈ s(t₁, t₂) := h ▸ Sym2.mem_mk_left t₃ y
    rcases Sym2.mem_iff.mp this with h' | h'; exact hdu.2.2.2.2.1 h'.symm; exact hdu.2.2.2.2.2 h'.symm
  have hw3_ne_e2 : ∀ y : V, s(w₃, y) ≠ s(w₁, w₂) := fun y h => by
    have : w₃ ∈ s(w₁, w₂) := h ▸ Sym2.mem_mk_left w₃ y
    rcases Sym2.mem_iff.mp this with h' | h'; exact hdv.2.2.2.2.1 h'.symm; exact hdv.2.2.2.2.2 h'.symm
  by_cases ht3S : G'.connectedComponentMk ⟨t₃, ht₃_ne⟩ = c
  · let t₃H : S := ⟨⟨t₃, ht₃_ne⟩, ht3S⟩
    by_cases hw3S : G'.connectedComponentMk ⟨w₃, hw₃_ne⟩ = c
    · let w₃H : S := ⟨⟨w₃, hw₃_ne⟩, hw3S⟩
      have htwH : t₃H ≠ w₃H := fun h => htw (congrArg f h)
      rcases hexc with hK3 | hK5 | hK5e
      · have hz_ex : ((Finset.univ.erase t₃H).erase w₃H).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hem
          have hc : ((Finset.univ.erase t₃H).erase w₃H).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htwH.symm, Finset.mem_univ w₃H⟩),
              Finset.card_erase_of_mem (Finset.mem_univ t₃H), Finset.card_univ, hK3.1]
          rw [hem] at hc; simp at hc
        obtain ⟨z, hz⟩ := hz_ex
        rw [Finset.mem_erase, Finset.mem_erase] at hz
        by_cases hbad_t : s(t₃, z.1.1) = s(w₁, w₂)
        · by_cases hbad_w : s(w₃, z.1.1) = s(t₁, t₂)
          · exfalso
            have huz : G.Adj u z.1.1 := by
              have : z.1.1 ∈ s(t₁, t₂) := hbad_w ▸ Sym2.mem_mk_right w₃ z.1.1
              rcases Sym2.mem_iff.mp this with h | h <;> rw [h]; exact hut₁; exact hut₂
            have hvz : G.Adj v z.1.1 := by
              have : z.1.1 ∈ s(w₁, w₂) := hbad_t ▸ Sym2.mem_mk_right t₃ z.1.1
              rcases Sym2.mem_iff.mp this with h | h <;> rw [h]; exact hvw₁; exact hvw₂
            have hz_deg2 : G.degree z.1.1 = 2 := by
              have hzt : z.1.1 ≠ t₃ := fun h => hz.2.1 (hf h)
              have hzw : z.1.1 ≠ w₃ := fun h => hz.1 (hf h)
              have hd := bpC4Graph_degree_eq huv hdu4 hdv4 hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ z.1
              simp only [hzt, hzw, ↓reduceIte, add_zero] at hd
              rw [← hd, ← degree_induce_component c z]
              exact (degree_ge_of_isBPException (Or.inl hK3) z).1 hK3
            exact hnC5d2 ⟨u, v, z.1.1, huv, hvz, huz.symm, hdu4, hdv4, hz_deg2⟩
          · exact finish w₃H {t₃H} (Or.inr ⟨rfl, fun x hx => Finset.mem_singleton.mpr (hf hx)⟩)
              (by simp) (by simp [htwH.symm])
              ⟨z, hK3.2 w₃H z hz.1.symm, by simp [hz.2.1], by rw [hmem_avoidE]; push Not; exact ⟨hbad_w, hw3_ne_e2 z.1.1⟩⟩
        · exact finish t₃H {w₃H} (Or.inl ⟨rfl, fun x hx => Finset.mem_singleton.mpr (hf hx)⟩)
            (by simp) (by simp [htwH])
            ⟨z, hK3.2 t₃H z hz.2.1.symm, by simp [hz.1], by rw [hmem_avoidE]; push Not; exact ⟨ht3_ne_e1 z.1.1, hbad_t⟩⟩
      · have hdeg3 : 3 ≤ (H.neighborFinset t₃H).card := by
          rw [H.card_neighborFinset_eq_degree]
          have h4 := (degree_ge_of_isBPException (Or.inr (Or.inl hK5)) t₃H).2.1 hK5
          change H.degree t₃H = 4 at h4; omega
        let bad_w : V := if t₃ = w₁ then w₂ else w₁
        have hfree_ex : ∃ y ∈ H.neighborFinset t₃H, y ≠ w₃H ∧ y.1.1 ≠ bad_w := by
          by_contra hall; push Not at hall
          have hsub : (H.neighborFinset t₃H).image f ⊆ {w₃, bad_w} := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            by_cases hyw : y = w₃H; · subst hyw; simp [f, w₃H]
            · simp [f, hall y hy hyw]
          have hle := Finset.card_le_card hsub; rw [Finset.card_image_of_injective _ hf] at hle
          have h2 : ({w₃, bad_w} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          omega
        obtain ⟨y, hy_mem, hy_nw, hy_nb⟩ := hfree_ex
        exact finish t₃H {w₃H} (Or.inl ⟨rfl, fun x hx => Finset.mem_singleton.mpr (hf hx)⟩)
          (by simp) (by simp [htwH])
          ⟨y, (mem_neighborFinset H t₃H y).mp hy_mem, by simp [hy_nw], by
            rw [hmem_avoidE]; push Not
            refine ⟨ht3_ne_e1 y.1.1, fun heq => ?_⟩
            rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq :
                (t₃ = w₁ ∧ y.1.1 = w₂) ∨ (t₃ = w₂ ∧ y.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hy_nb (by simp [bad_w, h1, h2])
            · exact hy_nb (by simp [bad_w, h1, hw₁₂.symm, h2])⟩
      · have hdeg3 : 3 ≤ (H.neighborFinset t₃H).card := by
          rw [H.card_neighborFinset_eq_degree]
          exact (degree_ge_of_isBPException (Or.inr (Or.inr hK5e)) t₃H).2.2.1 hK5e
        let bad_w : V := if t₃ = w₁ then w₂ else w₁
        have hfree_ex : ∃ y ∈ H.neighborFinset t₃H, y ≠ w₃H ∧ y.1.1 ≠ bad_w := by
          by_contra hall; push Not at hall
          have hsub : (H.neighborFinset t₃H).image f ⊆ {w₃, bad_w} := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            by_cases hyw : y = w₃H; · subst hyw; simp [f, w₃H]
            · simp [f, hall y hy hyw]
          have hle := Finset.card_le_card hsub; rw [Finset.card_image_of_injective _ hf] at hle
          have h2 : ({w₃, bad_w} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          omega
        obtain ⟨y, hy_mem, hy_nw, hy_nb⟩ := hfree_ex
        exact finish t₃H {w₃H} (Or.inl ⟨rfl, fun x hx => Finset.mem_singleton.mpr (hf hx)⟩)
          (by simp) (by simp [htwH])
          ⟨y, (mem_neighborFinset H t₃H y).mp hy_mem, by simp [hy_nw], by
            rw [hmem_avoidE]; push Not
            refine ⟨ht3_ne_e1 y.1.1, fun heq => ?_⟩
            rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq :
                (t₃ = w₁ ∧ y.1.1 = w₂) ∨ (t₃ = w₂ ∧ y.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hy_nb (by simp [bad_w, h1, h2])
            · exact hy_nb (by simp [bad_w, h1, hw₁₂.symm, h2])⟩
    · have hdeg2 : 2 ≤ (H.neighborFinset t₃H).card := by
        rw [H.card_neighborFinset_eq_degree]; exact (degree_ge_of_isBPException hexc t₃H).2.2.2
      let bad_w : V := if t₃ = w₁ then w₂ else w₁
      have hfree_ex : ∃ y ∈ H.neighborFinset t₃H, y.1.1 ≠ bad_w := by
        by_contra hall; push Not at hall
        have hsub : (H.neighborFinset t₃H).image f ⊆ {bad_w} := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; simp [f, hall y hy]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hf, Finset.card_singleton] at hle; omega
      obtain ⟨y, hy_mem, hy_nb⟩ := hfree_ex
      exact finish t₃H ∅ (Or.inl ⟨rfl, fun x hx => absurd (by
        have : (⟨w₃, hw₃_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 := Subtype.ext hx.symm
        rw [this]; exact x.2) hw3S⟩)
        (by simp) (by simp)
        ⟨y, (mem_neighborFinset H t₃H y).mp hy_mem, by simp, by
          rw [hmem_avoidE]; push Not
          refine ⟨ht3_ne_e1 y.1.1, fun heq => ?_⟩
          rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq :
              (t₃ = w₁ ∧ y.1.1 = w₂) ∨ (t₃ = w₂ ∧ y.1.1 = w₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hy_nb (by simp [bad_w, h1, h2])
          · exact hy_nb (by simp [bad_w, h1, hw₁₂.symm, h2])⟩
  · have hw3S : G'.connectedComponentMk ⟨w₃, hw₃_ne⟩ = c := hhas.resolve_left ht3S
    let w₃H : S := ⟨⟨w₃, hw₃_ne⟩, hw3S⟩
    have hdeg2 : 2 ≤ (H.neighborFinset w₃H).card := by
      rw [H.card_neighborFinset_eq_degree]; exact (degree_ge_of_isBPException hexc w₃H).2.2.2
    let bad_t : V := if w₃ = t₁ then t₂ else t₁
    have hfree_ex : ∃ y ∈ H.neighborFinset w₃H, y.1.1 ≠ bad_t := by
      by_contra hall; push Not at hall
      have hsub : (H.neighborFinset w₃H).image f ⊆ {bad_t} := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; simp [f, hall y hy]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hf, Finset.card_singleton] at hle; omega
    obtain ⟨y, hy_mem, hy_nb⟩ := hfree_ex
    exact finish w₃H ∅ (Or.inr ⟨rfl, fun x hx => absurd (by
      have : (⟨t₃, ht₃_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) = x.1 := Subtype.ext hx.symm
      rw [this]; exact x.2) ht3S⟩)
      (by simp) (by simp)
      ⟨y, (mem_neighborFinset H w₃H y).mp hy_mem, by simp, by
        rw [hmem_avoidE]; push Not
        refine ⟨fun heq => ?_, hw3_ne_e2 y.1.1⟩
        rcases (by simpa [Sym2.eq, Sym2.rel_iff'] using heq :
            (w₃ = t₁ ∧ y.1.1 = t₂) ∨ (w₃ = t₂ ∧ y.1.1 = t₁)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hy_nb (by simp [bad_t, h1, h2])
        · exact hy_nb (by simp [bad_t, h1, ht₁₂.symm, h2])⟩

/- ## Section 4: Budget Arithmetic & Master `C4` Step (`singleV6Goal_of_HasC4`) -/

/-- Component-budget helper: if `∑ c, f c = N`, every `c ≠ c₀` satisfies `g c ≤ f c / 2`,
and `c₀` satisfies `g c₀ ≤ (f c₀ + 1) / 2` and `Even (f c₀) → g c₀ ≤ f c₀ / 2`, then
`1 + ∑ c, g c` satisfies the `SingleV6Goal` bounds for `N + 2`! -/
private lemma c4_component_budget_arith {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℕ) (n : ℕ) (h6 : 6 ≤ n) (hsum : ∑ c : α, f c = n - 2)
    (hbound : (∀ c : α, g c ≤ f c / 2) ∨
      ∃ c₀ : α, g c₀ ≤ (f c₀ + 1) / 2 ∧ (Even (f c₀) → g c₀ ≤ f c₀ / 2) ∧
        ∀ c : α, c ≠ c₀ → g c ≤ f c / 2) :
    (1 + ∑ c : α, g c ≤ (n + 1) / 2) ∧ (Even n → 1 + ∑ c : α, g c ≤ n / 2) := by
  have hdiv_le : ∀ s : Finset α, (∑ c ∈ s, f c / 2) ≤ (∑ c ∈ s, f c) / 2 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; omega
  rcases hbound with hall | ⟨c₀, hc0_ceil, hc0_ev, hrest⟩
  · have hle : ∑ c : α, g c ≤ (n - 2) / 2 := by
      calc ∑ c : α, g c ≤ ∑ c : α, f c / 2 := Finset.sum_le_sum (fun c _ => hall c)
        _ ≤ (∑ c : α, f c) / 2 := hdiv_le Finset.univ
        _ = (n - 2) / 2 := by rw [hsum]
    exact ⟨by omega, fun _ => by omega⟩
  · by_cases hev0 : Even (f c₀)
    · have hall : ∀ c : α, g c ≤ f c / 2 := fun c => by
        by_cases hc : c = c₀; subst hc; exact hc0_ev hev0; exact hrest c hc
      have hle : ∑ c : α, g c ≤ (n - 2) / 2 := by
        calc ∑ c : α, g c ≤ ∑ c : α, f c / 2 := Finset.sum_le_sum (fun c _ => hall c)
          _ ≤ (∑ c : α, f c) / 2 := hdiv_le Finset.univ
          _ = (n - 2) / 2 := by rw [hsum]
      exact ⟨by omega, fun _ => by omega⟩
    · have hodd0 : Odd (f c₀) := Nat.not_even_iff_odd.mp hev0
      have hsplit_g : ∑ c : α, g c = g c₀ + ∑ c ∈ Finset.univ.erase c₀, g c :=
        (Finset.add_sum_erase Finset.univ g (Finset.mem_univ c₀)).symm
      have hsplit_f : ∑ c : α, f c = f c₀ + ∑ c ∈ Finset.univ.erase c₀, f c :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ c₀)).symm
      have hrest_le : ∑ c ∈ Finset.univ.erase c₀, g c ≤ (∑ c ∈ Finset.univ.erase c₀, f c) / 2 :=
        (Finset.sum_le_sum (fun c hc => hrest c (Finset.mem_erase.mp hc).1)).trans (hdiv_le _)
      rcases hodd0 with ⟨a, ha⟩
      refine ⟨by omega, fun hev_n => ?_⟩
      rcases hev_n with ⟨k, hk⟩
      omega

private lemma c4_build_direct_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ w₁ w₂ : V}
    (huv : u ≠ v) (_ht₁₂ : t₁ ≠ t₂) (_hw₁₂ : w₁ ≠ w₂)
    (hw₁_ne : w₁ ≠ u ∧ w₁ ≠ v) (hw₂_ne : w₂ ≠ u ∧ w₂ ≠ v)
    (G' : SimpleGraph {z : V // z ≠ u ∧ z ≠ v})
    (E_of : G'.ConnectedComponent → Set (Sym2 V))
    (hE_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (E_of c₁) (E_of c₂))
    (hE_no_uv : ∀ c, ∀ e ∈ E_of c, u ∉ e ∧ v ∉ e)
    (isDirect : G'.ConnectedComponent → Prop)
    (L_dir : G'.ConnectedComponent → List (PathPiece G))
    (hL_dir_spec : ∀ c, isDirect c →
      PairwiseEdgeDisj (L_dir c) ∧
      edgeUnion (L_dir c) =
        (E_of c \ {s(t₁, t₂), s(w₁, w₂)}) ∪
        (if s(t₁, t₂) ∈ E_of c then {s(t₁, u), s(u, t₂)} else ∅) ∪
        (if s(w₁, w₂) ∈ E_of c then {s(w₁, v), s(v, w₂)} else ∅))
    (cs : List G'.ConnectedComponent) (hnd : cs.Nodup) (hdir : ∀ c ∈ cs, isDirect c) :
    let D := (cs.map L_dir).flatten
    D.length = (cs.map (fun c => (L_dir c).length)).sum ∧
    PairwiseEdgeDisj D ∧
    edgeUnion D = ⋃ c ∈ cs, edgeUnion (L_dir c) := by
  induction cs with
  | nil => simp [PairwiseEdgeDisj, edgeUnion]
  | cons c cs' ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hrest_D := ih hnd'.2 (fun c' hc' => hdir c' (List.mem_cons_of_mem c hc'))
    have hc_sp := hL_dir_spec c (hdir c (List.mem_cons_self ..))
    let Dc := L_dir c
    let Dr := (cs'.map L_dir).flatten
    have hflat : ((c :: cs').map L_dir).flatten = Dc ++ Dr := by simp [Dc, Dr]
    have hdisj_c_r : ∀ P ∈ Dc, ∀ Q ∈ Dr, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro P hP Q hQ
      rw [List.mem_flatten] at hQ; rcases hQ with ⟨M, hM, hQM⟩
      rcases List.mem_map.mp hM with ⟨c', hc', rfl⟩
      have hne : c ≠ c' := fun h => hnd'.1 (h ▸ hc')
      have hc'_sp := hL_dir_spec c' (hdir c' (List.mem_cons_of_mem c hc'))
      have hsub1 : P.walk.toSubgraph.edgeSet ⊆ edgeUnion (L_dir c) :=
        fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
      have hsub2 : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion (L_dir c') :=
        fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQM, he⟩
      refine Set.disjoint_of_subset hsub1 hsub2 ?_
      rw [hc_sp.2, hc'_sp.2, Set.disjoint_left]; intro e he1 he2
      have h12_disj : Disjoint (E_of c) (E_of c') := hE_disj c c' hne
      have hnot_u_w : ∀ x ∈ ({s(t₁, u), s(u, t₂)} : Set (Sym2 V)), x ∉ ({s(w₁, v), s(v, w₂)} : Set (Sym2 V)) := by
        intro x hx hw
        rcases hx with rfl | rfl <;> rcases hw with h | h
        · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_right t₁ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv h'
        · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_right t₁ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv h'; exact hw₂_ne.1 h'.symm
        · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_left u t₂
          rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv h'
        · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_left u t₂
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv h'; exact hw₂_ne.1 h'.symm
      rcases he1 with (⟨he1E, _⟩ | h1a) | h1b
      · rcases he2 with (⟨he2E, _⟩ | h2a) | h2b
        · exact Set.disjoint_left.mp h12_disj he1E he2E
        · split_ifs at h2a
          · rcases h2a with rfl | rfl
            · exact (hE_no_uv c _ he1E).1 (Sym2.mem_mk_right t₁ u)
            · exact (hE_no_uv c _ he1E).1 (Sym2.mem_mk_left u t₂)
          · exact h2a
        · split_ifs at h2b
          · rcases h2b with rfl | rfl
            · exact (hE_no_uv c _ he1E).2 (Sym2.mem_mk_right w₁ v)
            · exact (hE_no_uv c _ he1E).2 (Sym2.mem_mk_left v w₂)
          · exact h2b
      · split_ifs at h1a with ht_c
        · rcases he2 with (⟨he2E, _⟩ | h2a) | h2b
          · rcases h1a with rfl | rfl
            · exact (hE_no_uv c' _ he2E).1 (Sym2.mem_mk_right t₁ u)
            · exact (hE_no_uv c' _ he2E).1 (Sym2.mem_mk_left u t₂)
          · split_ifs at h2a with ht_c'; exact Set.disjoint_left.mp h12_disj ht_c ht_c'; exact h2a
          · split_ifs at h2b; exact hnot_u_w e h1a h2b; exact h2b
        · exact h1a
      · split_ifs at h1b with hw_c
        · rcases he2 with (⟨he2E, _⟩ | h2a) | h2b
          · rcases h1b with rfl | rfl
            · exact (hE_no_uv c' _ he2E).2 (Sym2.mem_mk_right w₁ v)
            · exact (hE_no_uv c' _ he2E).2 (Sym2.mem_mk_left v w₂)
          · split_ifs at h2a; exact hnot_u_w e h2a h1b; exact h2a
          · split_ifs at h2b with hw_c'; exact Set.disjoint_left.mp h12_disj hw_c hw_c'; exact h2b
        · exact h1b
    refine ⟨?_, ?_, ?_⟩
    · rw [hflat, List.length_append, hrest_D.1, List.map_cons, List.sum_cons]
    · rw [hflat, PairwiseEdgeDisj, List.pairwise_append]; exact ⟨hc_sp.1, hrest_D.2.1, hdisj_c_r⟩
    · rw [hflat]
      have happ : edgeUnion (Dc ++ Dr) = edgeUnion Dc ∪ edgeUnion Dr := by
        ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
        exact ⟨by rintro ⟨P, h1 | h2, h3⟩; exact Or.inl ⟨P, h1, h3⟩; exact Or.inr ⟨P, h2, h3⟩,
               by rintro (⟨P, h1, h2⟩ | ⟨P, h1, h2⟩); exact ⟨P, Or.inl h1, h2⟩; exact ⟨P, Or.inr h1, h2⟩⟩
      rw [happ, hrest_D.2.2]
      ext e; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
      exact ⟨by rintro (h1 | ⟨c', hc', h2⟩); exact ⟨c, Or.inl rfl, h1⟩; exact ⟨c', Or.inr hc', h2⟩,
             by rintro ⟨c', rfl | hc', h⟩; exact Or.inl h; exact Or.inr ⟨c', hc', h⟩⟩

private lemma c4_merge_Q2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₃ w₃ : V}
    (ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v) (hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v)
    (G' : SimpleGraph {z : V // z ≠ u ∧ z ≠ v})
    (Q₀ : PathPiece G) (hQ₀_fst : Q₀.fst = t₃) (hQ₀_snd : Q₀.snd = w₃)
    (hQ₀_supp : ∀ z ∈ Q₀.walk.support, z = t₃ ∨ z = u ∨ z = v ∨ z = w₃)
    (optP : G'.ConnectedComponent → Option (PathPiece G))
    (hoptP_only : ∀ c, c ≠ G'.connectedComponentMk ⟨t₃, ht₃_ne⟩ →
      c ≠ G'.connectedComponentMk ⟨w₃, hw₃_ne⟩ → optP c = none)
    (hoptP_spec : ∀ c P, optP c = some P →
      ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
      (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, G'.connectedComponentMk ⟨z, hz⟩ = c)) :
    ∃ Q₂ : PathPiece G,
      Q₂.walk.toSubgraph.edgeSet = Q₀.walk.toSubgraph.edgeSet ∪
        ⋃ c : G'.ConnectedComponent, (optP c).elim ∅ (fun P => P.walk.toSubgraph.edgeSet) := by
  let ct : G'.ConnectedComponent := G'.connectedComponentMk ⟨t₃, ht₃_ne⟩
  let cw : G'.ConnectedComponent := G'.connectedComponentMk ⟨w₃, hw₃_ne⟩
  let EP_all : Set (Sym2 V) := ⋃ c : G'.ConnectedComponent, (optP c).elim ∅ (fun P => P.walk.toSubgraph.edgeSet)
  have hEP_two : EP_all =
      (optP ct).elim ∅ (fun P => P.walk.toSubgraph.edgeSet) ∪
      (if cw = ct then ∅ else (optP cw).elim ∅ (fun P => P.walk.toSubgraph.edgeSet)) := by
    ext e; simp only [EP_all, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨c, hc⟩
      by_cases hct : c = ct
      · subst hct; exact Or.inl hc
      · by_cases hcw : c = cw
        · subst hcw; right; rw [if_neg hct]; exact hc
        · rw [hoptP_only c hct hcw] at hc; exact absurd hc (Set.notMem_empty _)
    · rintro (h1 | h2)
      · exact ⟨ct, h1⟩
      · split_ifs at h2; exact absurd h2 (Set.notMem_empty _); exact ⟨cw, h2⟩
  by_cases hsame : cw = ct
  · rw [show (⋃ c : G'.ConnectedComponent, (optP c).elim ∅ (fun P => P.walk.toSubgraph.edgeSet)) = EP_all from rfl,
      hEP_two, if_pos hsame, Set.union_empty]
    cases hpt : optP ct with
    | none => exact ⟨Q₀, by simp⟩
    | some P =>
      obtain ⟨hside, hsupp⟩ := hoptP_spec ct P hpt
      rcases hside with ⟨hfst_t, hno_w⟩ | ⟨hfst_w, hno_t⟩
      · obtain ⟨Q₂, _, _, hQ₂e, _⟩ := merge_piece_start P Q₀ (hfst_t.trans hQ₀_fst.symm) (fun z hzP hzQ => by
          obtain ⟨hz_ne, _⟩ := hsupp z hzP
          rw [hQ₀_fst]
          rcases hQ₀_supp z hzQ with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd rfl hz_ne.1
          · exact absurd rfl hz_ne.2
          · exact absurd hzP hno_w)
        exact ⟨Q₂, by rw [hQ₂e, Set.union_comm]; rfl⟩
      · obtain ⟨Q₂, _, _, hQ₂e, _⟩ := merge_piece_end Q₀ P (hfst_w.trans hQ₀_snd.symm) (fun z hzP hzQ => by
          obtain ⟨hz_ne, _⟩ := hsupp z hzP
          rw [hQ₀_snd]
          rcases hQ₀_supp z hzQ with rfl | rfl | rfl | rfl
          · exact absurd hzP hno_t
          · exact absurd rfl hz_ne.1
          · exact absurd rfl hz_ne.2
          · rfl)
        exact ⟨Q₂, by rw [hQ₂e]; rfl⟩
  · rw [show (⋃ c : G'.ConnectedComponent, (optP c).elim ∅ (fun P => P.walk.toSubgraph.edgeSet)) = EP_all from rfl,
      hEP_two, if_neg hsame]
    have hQ₁_ex : ∃ Q₁ : PathPiece G,
        Q₁.snd = w₃ ∧
        Q₁.walk.toSubgraph.edgeSet = Q₀.walk.toSubgraph.edgeSet ∪
          (optP ct).elim ∅ (fun P => P.walk.toSubgraph.edgeSet) ∧
        (∀ z ∈ Q₁.walk.support, z ∈ Q₀.walk.support ∨ ∃ hz : z ≠ u ∧ z ≠ v, G'.connectedComponentMk ⟨z, hz⟩ = ct) := by
      cases hpt : optP ct with
      | none => exact ⟨Q₀, hQ₀_snd, by simp, fun z hz => Or.inl hz⟩
      | some P =>
        obtain ⟨hside, hsupp⟩ := hoptP_spec ct P hpt
        have hfst_t : P.fst = t₃ := by
          rcases hside with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exfalso
            obtain ⟨hz_ne, hz_S⟩ := hsupp w₃ (h1 ▸ Walk.start_mem_support P.walk)
            exact hsame ((by congr 1 : cw = G'.connectedComponentMk ⟨w₃, hz_ne⟩).trans hz_S)
        obtain ⟨Q₁, _, hQ₁s, hQ₁e, hQ₁supp⟩ := merge_piece_start P Q₀ (hfst_t.trans hQ₀_fst.symm) (fun z hzP hzQ => by
          obtain ⟨hz_ne, hz_S⟩ := hsupp z hzP
          rw [hQ₀_fst]
          rcases hQ₀_supp z hzQ with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd rfl hz_ne.1
          · exact absurd rfl hz_ne.2
          · exact absurd ((by congr 1 : cw = G'.connectedComponentMk ⟨z, hz_ne⟩).trans hz_S) hsame)
        exact ⟨Q₁, hQ₁s.trans hQ₀_snd, by rw [hQ₁e, Set.union_comm]; rfl, fun z hz =>
          ((hQ₁supp z).mp hz).elim (fun h => Or.inr (hsupp z h)) Or.inl⟩
    obtain ⟨Q₁, hQ₁s, hQ₁e, hQ₁supp⟩ := hQ₁_ex
    cases hpw : optP cw with
    | none => exact ⟨Q₁, by simp [hQ₁e]⟩
    | some P =>
      obtain ⟨hside, hsupp⟩ := hoptP_spec cw P hpw
      have hfst_w : P.fst = w₃ := by
        rcases hside with ⟨h1, _⟩ | ⟨h1, _⟩
        · exfalso
          obtain ⟨hz_ne, hz_S⟩ := hsupp t₃ (h1 ▸ Walk.start_mem_support P.walk)
          exact hsame ((by congr 1 : ct = G'.connectedComponentMk ⟨t₃, hz_ne⟩).trans hz_S).symm
        · exact h1
      obtain ⟨Q₂, _, _, hQ₂e, _⟩ := merge_piece_end Q₁ P (hfst_w.trans hQ₁s.symm) (fun z hzP hzQ => by
        obtain ⟨hz_ne, hz_S⟩ := hsupp z hzP
        rw [hQ₁s]
        rcases hQ₁supp z hzQ with hzQ₀ | ⟨hz_ne', hz_S'⟩
        · rcases hQ₀_supp z hzQ₀ with rfl | rfl | rfl | rfl
          · exact absurd ((by congr 1 : ct = G'.connectedComponentMk ⟨z, hz_ne⟩).trans hz_S).symm hsame
          · exact absurd rfl hz_ne.1
          · exact absurd rfl hz_ne.2
          · rfl
        · exact absurd (hz_S.symm.trans hz_S') hsame)
      exact ⟨Q₂, by rw [hQ₂e, hQ₁e, Set.union_assoc]; rfl⟩

/-- **Exact `C4` Step (`singleV6Goal_of_HasC4`):**
Handles ANY connected `MaxDeg6AtMostOneV6` graph `G` with `6 ≤ |V|`, `¬HasC1 G`, `¬HasC3 G`,
`¬HasC5Deg2 G`, and `HasC4 G`! -/
theorem singleV6Goal_of_HasC4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (h6 : MaxDeg6AtMostOneV6 G) (h6_card : 6 ≤ Fintype.card V)
    (hnC1 : ¬ HasC1 G) (hnC3 : ¬ HasC3 G) (hnC5d2 : ¬ HasC5Deg2 G) (hC4 : HasC4 G)
    (hIH : SingleV6IH (Fintype.card V)) :
    SingleV6Goal G := by
  classical
  obtain ⟨u, v, t₁, t₂, t₃, w₁, w₂, w₃, huv, hdu4, hdv4, hNu, hNv, hnt, hnw, htw, he12⟩ := hC4
  have hdu := card_four_distinct' (by rw [← hNu, G.card_neighborFinset_eq_degree, hdu4])
  have hdv := card_four_distinct' (by rw [← hNv, G.card_neighborFinset_eq_degree, hdv4])
  have hut₁ : G.Adj u t₁ := (mem_neighborFinset G u t₁).mp (hNu ▸ by simp)
  have hut₂ : G.Adj u t₂ := (mem_neighborFinset G u t₂).mp (hNu ▸ by simp)
  have hut₃ : G.Adj u t₃ := (mem_neighborFinset G u t₃).mp (hNu ▸ by simp)
  have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (hNv ▸ by simp)
  have hvw₂ : G.Adj v w₂ := (mem_neighborFinset G v w₂).mp (hNv ▸ by simp)
  have hvw₃ : G.Adj v w₃ := (mem_neighborFinset G v w₃).mp (hNv ▸ by simp)
  have ht₁₂ : t₁ ≠ t₂ := hdu.2.2.2.1
  have hw₁₂ : w₁ ≠ w₂ := hdv.2.2.2.1
  have ht₁_ne : t₁ ≠ u ∧ t₁ ≠ v := ⟨hut₁.ne.symm, hdu.1.symm⟩
  have ht₂_ne : t₂ ≠ u ∧ t₂ ≠ v := ⟨hut₂.ne.symm, hdu.2.1.symm⟩
  have ht₃_ne : t₃ ≠ u ∧ t₃ ≠ v := ⟨hut₃.ne.symm, hdu.2.2.1.symm⟩
  have hw₁_ne : w₁ ≠ u ∧ w₁ ≠ v := ⟨hdv.1.symm, hvw₁.ne.symm⟩
  have hw₂_ne : w₂ ≠ u ∧ w₂ ≠ v := ⟨hdv.2.1.symm, hvw₂.ne.symm⟩
  have hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v := ⟨hdv.2.2.1.symm, hvw₃.ne.symm⟩
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hcard' : Fintype.card {z : V // z ≠ u ∧ z ≠ v} = Fintype.card V - 2 := card_ne_two' huv.ne
  have h6' : MaxDeg6AtMostOneV6 G' :=
    maxDeg6AtMostOneV6_of_inj_deg_le h6 Subtype.val Subtype.val_injective (fun x => by
      have hd := bpC4Graph_degree_eq huv hdu4 hdv4 hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ x
      change ((G'.degree x + if x.1 = t₃ then 1 else 0) + if x.1 = w₃ then 1 else 0) = G.degree x.1 at hd
      omega)
  let S_of (c : G'.ConnectedComponent) : Set {z : V // z ≠ u ∧ z ≠ v} :=
    {x | G'.connectedComponentMk x = c}
  let H_of (c : G'.ConnectedComponent) := G'.induce (S_of c)
  let E_of (c : G'.ConnectedComponent) : Set (Sym2 V) :=
    Sym2.map Subtype.val '' (Sym2.map Subtype.val '' (H_of c).edgeSet)
  let ct : G'.ConnectedComponent := G'.connectedComponentMk ⟨t₃, ht₃_ne⟩
  let cw : G'.ConnectedComponent := G'.connectedComponentMk ⟨w₃, hw₃_ne⟩
  have hcard_c_lt : ∀ c : G'.ConnectedComponent, Fintype.card (S_of c) < Fintype.card V := fun c => by
    have hle : Fintype.card (S_of c) ≤ Fintype.card {z : V // z ≠ u ∧ z ≠ v} := Fintype.card_subtype_le _
    omega
  let isDirect (c : G'.ConnectedComponent) : Prop :=
    c ≠ ct ∧ c ≠ cw ∧ Erdos583.C3BPComponentAssembly.IsBPException (H_of c)
  have hdirect_ex : ∀ c : G'.ConnectedComponent, isDirect c →
      ∃ L_dir : List (PathPiece G),
        L_dir.length ≤ Fintype.card (S_of c) / 2 ∧
        PairwiseEdgeDisj L_dir ∧
        edgeUnion L_dir =
          (E_of c \ {s(t₁, t₂), s(w₁, w₂)}) ∪
          (if s(t₁, t₂) ∈ E_of c then {s(t₁, u), s(u, t₂)} else ∅) ∪
          (if s(w₁, w₂) ∈ E_of c then {s(w₁, v), s(v, w₂)} else ∅) := by
    intro c ⟨hct, hcw, hexc⟩
    obtain ⟨hK5e, he_in⟩ := c4_exc_without_t3_w3_is_K5me' hconn hnC1 hnC3 hnC5d2 huv hdu4 hdv4 hNu hNv hnt hnw htw
      he12 ht₁₂ hw₁₂ c hexc (fun _ => hct.symm) (fun _ => hcw.symm)
    obtain ⟨L_dir, hlen, hdisj, hunion⟩ :=
      c4_direct_K5me_lift' huv.ne hut₁ hut₂ hvw₁ hvw₂ ht₁₂ hw₁₂ he12 (S_of c) hK5e he_in
    have h5 : Fintype.card (S_of c) = 5 := hK5e.1
    exact ⟨L_dir, by omega, hdisj, hunion⟩
  have hother_ex : ∀ c : G'.ConnectedComponent, ¬ isDirect c →
      ∃ (optP : Option (PathPiece G)) (rest : List (PathPiece (H_of c))),
        ((∀ x : S_of c, (H_of c).degree x ≤ 5) → rest.length ≤ Fintype.card (S_of c) / 2) ∧
        (rest.length ≤ (Fintype.card (S_of c) + 1) / 2) ∧
        (Even (Fintype.card (S_of c)) → rest.length ≤ Fintype.card (S_of c) / 2) ∧
        PairwiseEdgeDisj rest ∧
        (match optP with
         | none => edgeUnion rest = (H_of c).edgeSet
         | some P =>
           (c = ct ∨ c = cw) ∧
           ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
           (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S_of c) ∧
           s(t₁, t₂) ∉ P.walk.toSubgraph.edgeSet ∧
           s(w₁, w₂) ∉ P.walk.toSubgraph.edgeSet ∧
           Disjoint P.walk.toSubgraph.edgeSet
             (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) ∧
           P.walk.toSubgraph.edgeSet ∪
             (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rest)) = E_of c) := by
    intro c hndir
    by_cases hΔc : ∀ x : S_of c, (H_of c).degree x ≤ 5
    · by_cases hexc : Erdos583.C3BPComponentAssembly.IsBPException (H_of c)
      · have hhas : ct = c ∨ cw = c := by
          by_contra h; push Not at h; exact hndir ⟨h.1.symm, h.2.symm, hexc⟩
        obtain ⟨P, rest, hlen, hdisj, hside, hsupp, hn1, hn2, hPdisj, hPunion⟩ :=
          c4_exc_with_t3_or_w3_extract' hnC5d2 huv hdu4 hdv4 hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
            ht₃_ne hw₃_ne c hexc hhas
        have hlen' : rest.length ≤ Fintype.card (S_of c) / 2 := hlen
        exact ⟨some P, rest, fun _ => hlen', hlen'.trans (by omega), fun _ => hlen', hdisj,
          hhas.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm), hside, hsupp, hn1, hn2, hPdisj, hPunion⟩
      · obtain ⟨L_c, hLc, _, hlen_c⟩ := bonamy_perrett_2019_strong (H_of c) (connected_induce_component c) hΔc
        have hl := hlen_c hexc
        exact ⟨none, L_c, fun _ => hl, hl.trans (by omega), fun _ => hl, hLc.1, hLc.2⟩
    · have h6c : MaxDeg6AtMostOneV6 (H_of c) :=
        maxDeg6AtMostOneV6_of_inj_deg_le h6' Subtype.val Subtype.val_injective (fun x => (degree_induce_component c x).le)
      obtain ⟨L_c, hLc, h1, h2⟩ := singleV6Goal_of_ih_arb hIH (H_of c) (hcard_c_lt c) (connected_induce_component c) h6c
      exact ⟨none, L_c, fun h => absurd h hΔc, h1, h2, hLc.1, hLc.2⟩
  have hdir_choice : ∀ c : G'.ConnectedComponent,
      ∃ Lc : List (PathPiece G), True ∧ (isDirect c →
        Lc.length ≤ Fintype.card (S_of c) / 2 ∧
        PairwiseEdgeDisj Lc ∧
        edgeUnion Lc =
          (E_of c \ {s(t₁, t₂), s(w₁, w₂)}) ∪
          (if s(t₁, t₂) ∈ E_of c then {s(t₁, u), s(u, t₂)} else ∅) ∪
          (if s(w₁, w₂) ∈ E_of c then {s(w₁, v), s(v, w₂)} else ∅)) := fun c => by
    by_cases h : isDirect c
    · obtain ⟨L, hL⟩ := hdirect_ex c h; exact ⟨L, trivial, fun _ => hL⟩
    · exact ⟨[], trivial, fun hd => absurd hd h⟩
  choose L_dir hL_dir_spec_raw using hdir_choice
  have hL_dir_spec := fun c h => (hL_dir_spec_raw c).2 h
  have hoth_choice : ∀ c : G'.ConnectedComponent,
      ∃ (oP : Option (PathPiece G)) (rc : List (PathPiece (H_of c))),
        (isDirect c → oP = none) ∧
        (¬ isDirect c →
          ((∀ x : S_of c, (H_of c).degree x ≤ 5) → rc.length ≤ Fintype.card (S_of c) / 2) ∧
          (rc.length ≤ (Fintype.card (S_of c) + 1) / 2) ∧
          (Even (Fintype.card (S_of c)) → rc.length ≤ Fintype.card (S_of c) / 2) ∧
          PairwiseEdgeDisj rc ∧
          (match oP with
           | none => edgeUnion rc = (H_of c).edgeSet
           | some P =>
             (c = ct ∨ c = cw) ∧
             ((P.fst = t₃ ∧ w₃ ∉ P.walk.support) ∨ (P.fst = w₃ ∧ t₃ ∉ P.walk.support)) ∧
             (∀ z ∈ P.walk.support, ∃ hz : z ≠ u ∧ z ≠ v, ⟨z, hz⟩ ∈ S_of c) ∧
             s(t₁, t₂) ∉ P.walk.toSubgraph.edgeSet ∧
             s(w₁, w₂) ∉ P.walk.toSubgraph.edgeSet ∧
             Disjoint P.walk.toSubgraph.edgeSet
               (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rc)) ∧
             P.walk.toSubgraph.edgeSet ∪
               (Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion rc)) = E_of c)) := fun c => by
    by_cases h : isDirect c
    · exact ⟨none, [], fun _ => rfl, fun hnd => absurd h hnd⟩
    · obtain ⟨oP, rc, hsp⟩ := hother_ex c h; exact ⟨oP, rc, fun hd => absurd hd h, fun _ => hsp⟩
  choose optP rest hoth_all using hoth_choice
  have hoptP_dir : ∀ c, isDirect c → optP c = none := fun c h => (hoth_all c).1 h
  have hrest_spec := fun c h => (hoth_all c).2 h
  have hE_disj : ∀ c₁ c₂ : G'.ConnectedComponent, c₁ ≠ c₂ → Disjoint (E_of c₁) (E_of c₂) := by
    intro c₁ c₂ hne; rw [Set.disjoint_left]
    rintro e ⟨_, ⟨e₁, _, rfl⟩, rfl⟩ ⟨_, ⟨e₂, _, heq⟩, heq2⟩
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    have hx : x₁.1.1 ∈ Sym2.map Subtype.val (Sym2.map Subtype.val s(x₁, y₁)) := by simp [Sym2.map_mk]
    rw [← heq2, ← heq] at hx
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with hx | hx
    · exact hne (x₁.2.symm.trans ((Subtype.ext hx : x₁.1 = x₂.1) ▸ x₂.2))
    · exact hne (x₁.2.symm.trans ((Subtype.ext hx : x₁.1 = y₂.1) ▸ y₂.2))
  have hE_union : (⋃ c : G'.ConnectedComponent, E_of c) = Sym2.map Subtype.val '' G'.edgeSet := by
    ext e; simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, _, ⟨e', he', rfl⟩, rfl⟩
      refine ⟨Sym2.map Subtype.val e', ?_, rfl⟩
      induction e' using Sym2.ind with | _ x y => exact he'
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ x y =>
      let c := G'.connectedComponentMk x
      have hy : G'.connectedComponentMk y = c := (ConnectedComponent.sound (show G'.Adj x y from he').reachable).symm
      exact ⟨c, s(x, y), ⟨s(⟨x, rfl⟩, ⟨y, hy⟩), he', by simp [Sym2.map_mk]⟩, rfl⟩
  have hE_no_uv : ∀ c : G'.ConnectedComponent, ∀ e ∈ E_of c, u ∉ e ∧ v ∉ e := by
    intro c e he
    have he' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := hE_union ▸ Set.mem_iUnion.mpr ⟨c, he⟩
    rcases he' with ⟨e', _, rfl⟩
    induction e' using Sym2.ind with | _ x y =>
    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
    exact ⟨⟨x.2.1.symm, y.2.1.symm⟩, ⟨x.2.2.symm, y.2.2.symm⟩⟩
  let all_cs : List G'.ConnectedComponent := Finset.univ.toList
  have hall_nd : all_cs.Nodup := Finset.nodup_toList Finset.univ
  have hall_mem : ∀ c : G'.ConnectedComponent, c ∈ all_cs := fun c => Finset.mem_toList.mpr (Finset.mem_univ c)
  let dir_cs : List G'.ConnectedComponent := all_cs.filter (fun c => decide (isDirect c))
  let oth_cs : List G'.ConnectedComponent := all_cs.filter (fun c => decide (¬ isDirect c))
  have hdir_nd : dir_cs.Nodup := hall_nd.filter _
  have hoth_nd : oth_cs.Nodup := hall_nd.filter _
  have hdir_mem : ∀ c : G'.ConnectedComponent, c ∈ dir_cs ↔ isDirect c := fun c => by simp [dir_cs, hall_mem c]
  have hoth_mem : ∀ c : G'.ConnectedComponent, c ∈ oth_cs ↔ ¬ isDirect c := fun c => by simp [oth_cs, hall_mem c]
  have hcomb_R := combine_component_lists oth_cs hoth_nd rest (fun c hc => (hrest_spec c ((hoth_mem c).mp hc)).2.2.2.1)
  let R : List (PathPiece G') := (oth_cs.map (fun c => (rest c).map liftInduce)).flatten
  obtain ⟨R_G, hRG_len, hRG_disj, hRG_union⟩ :=
    conditional_double_subdivide huv.ne hut₁ hut₂ hvw₁ hvw₂ hw₁₂ he12
      ht₁_ne ht₂_ne hw₁_ne hw₂_ne G' (fun _ _ h => h) hcomb_R.2.1
  have hD := c4_build_direct_list huv.ne ht₁₂ hw₁₂ hw₁_ne hw₂_ne G' E_of hE_disj hE_no_uv isDirect L_dir
    (fun c hc => ⟨(hL_dir_spec c hc).2.1, (hL_dir_spec c hc).2.2⟩) dir_cs hdir_nd (fun c hc => (hdir_mem c).mp hc)
  let D_G : List (PathPiece G) := (dir_cs.map L_dir).flatten
  let Q₀_walk : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
  have hQ₀_path : Q₀_walk.IsPath := Walk.IsPath.mk' (by
    simp [Q₀_walk, Walk.support_cons, hut₃.ne.symm, ht₃_ne.2, htw, huv.ne, hw₃_ne.1.symm, hvw₃.ne])
  let Q₀ : PathPiece G := ⟨t₃, w₃, Q₀_walk, hQ₀_path, htw⟩
  have hQ₀_edge : Q₀.walk.toSubgraph.edgeSet = {s(t₃, u), s(u, v), s(v, w₃)} := by
    ext e; simp only [Q₀, Q₀_walk, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hQ₀_supp : ∀ z ∈ Q₀.walk.support, z = t₃ ∨ z = u ∨ z = v ∨ z = w₃ := by
    intro z hz; simp [Q₀, Q₀_walk, Walk.support_cons] at hz; exact hz
  let EP_all : Set (Sym2 V) := ⋃ c : G'.ConnectedComponent, (optP c).elim ∅ (fun P => P.walk.toSubgraph.edgeSet)
  have hoptP_only_ct_cw : ∀ c : G'.ConnectedComponent, c ≠ ct → c ≠ cw → optP c = none := by
    intro c h1 h2
    by_cases hd : isDirect c
    · exact hoptP_dir c hd
    · cases hop : optP c with
      | none => rfl
      | some P =>
        have hsp := (hrest_spec c hd).2.2.2.2; rw [hop] at hsp
        exact absurd hsp.1 (not_or.mpr ⟨h1, h2⟩)
  obtain ⟨Q₂, hQ₂_edge⟩ := c4_merge_Q2 ht₃_ne hw₃_ne G' Q₀ rfl rfl hQ₀_supp optP hoptP_only_ct_cw
    (fun c P hP => by
      have hnd : ¬ isDirect c := fun hd => by rw [hoptP_dir c hd] at hP; cases hP
      have hsp := (hrest_spec c hnd).2.2.2.2; rw [hP] at hsp
      exact ⟨hsp.2.1, hsp.2.2.1⟩)
  let E_R : Set (Sym2 V) := Sym2.map Subtype.val '' edgeUnion R
  have hER_eq : E_R = ⋃ c ∈ oth_cs, Sym2.map Subtype.val '' (Sym2.map Subtype.val '' edgeUnion (rest c)) := by
    ext e; simp only [E_R, R, hcomb_R.2.2, Set.mem_image, Set.mem_iUnion]
    exact ⟨by rintro ⟨_, ⟨c, hc, e', he', rfl⟩, rfl⟩; exact ⟨c, hc, Sym2.map Subtype.val e', ⟨e', he', rfl⟩, rfl⟩,
           by rintro ⟨c, hc, _, ⟨e', he', rfl⟩, rfl⟩; exact ⟨Sym2.map Subtype.val e', ⟨c, hc, e', he', rfl⟩, rfl⟩⟩
  have hER_sub_oth : ∀ e ∈ E_R, ∃ c ∈ oth_cs, e ∈ E_of c := by
    intro e he; rw [hER_eq] at he; rcases Set.mem_iUnion₂.mp he with ⟨c, hc, hec⟩
    refine ⟨c, hc, ?_⟩
    have hsp := (hrest_spec c ((hoth_mem c).mp hc)).2.2.2.2
    cases hop : optP c with
    | none => rw [hop] at hsp; dsimp [E_of]; rwa [← hsp]
    | some P => rw [hop] at hsp; rw [← hsp.2.2.2.2.2.2]; exact Or.inr hec
  have hEP_sub_oth : ∀ e ∈ EP_all, ∃ c ∈ oth_cs, e ∈ E_of c ∧ e ≠ s(t₁, t₂) ∧ e ≠ s(w₁, w₂) ∧ e ∉ E_R := by
    intro e he; rcases Set.mem_iUnion.mp he with ⟨c, hc⟩
    cases hop : optP c with
    | none => rw [hop] at hc; exact absurd hc (Set.notMem_empty _)
    | some P =>
      rw [hop] at hc
      have hnd : ¬ isDirect c := fun hd => by rw [hoptP_dir c hd] at hop; cases hop
      have hsp := (hrest_spec c hnd).2.2.2.2; rw [hop] at hsp
      refine ⟨c, (hoth_mem c).mpr hnd, hsp.2.2.2.2.2.2 ▸ Or.inl hc,
        fun h => hsp.2.2.2.1 (h ▸ hc), fun h => hsp.2.2.2.2.1 (h ▸ hc), fun heR => ?_⟩
      rw [hER_eq] at heR; rcases Set.mem_iUnion₂.mp heR with ⟨c', hc', hec'⟩
      by_cases hcc : c = c'
      · subst hcc; exact Set.disjoint_left.mp hsp.2.2.2.2.2.1 hc hec'
      · have hec'_E : e ∈ E_of c' := by
          have hsp' := (hrest_spec c' ((hoth_mem c').mp hc')).2.2.2.2
          cases hop' : optP c' with
          | none => rw [hop'] at hsp'; dsimp [E_of]; rwa [← hsp']
          | some P' => rw [hop'] at hsp'; rw [← hsp'.2.2.2.2.2.2]; exact Or.inr hec'
        exact Set.disjoint_left.mp (hE_disj c c' hcc) (hsp.2.2.2.2.2.2 ▸ Or.inl hc) hec'_E
  have he1_G' : s(t₁, t₂) ∈ Sym2.map Subtype.val '' G'.edgeSet :=
    ⟨s(⟨t₁, ht₁_ne⟩, ⟨t₂, ht₂_ne⟩), Or.inr (Or.inl rfl), by simp [Sym2.map_mk]⟩
  have he2_G' : s(w₁, w₂) ∈ Sym2.map Subtype.val '' G'.edgeSet :=
    ⟨s(⟨w₁, hw₁_ne⟩, ⟨w₂, hw₂_ne⟩), Or.inr (Or.inr rfl), by simp [Sym2.map_mk]⟩
  have hpart_G' : ∀ e ∈ Sym2.map Subtype.val '' G'.edgeSet,
      e ∈ EP_all ∨ e ∈ E_R ∨ ∃ c ∈ dir_cs, e ∈ E_of c := by
    intro e he; rw [← hE_union] at he; rcases Set.mem_iUnion.mp he with ⟨c, hec⟩
    by_cases hd : isDirect c
    · exact Or.inr (Or.inr ⟨c, (hdir_mem c).mpr hd, hec⟩)
    · have hsp := (hrest_spec c hd).2.2.2.2
      cases hop : optP c with
      | none =>
        rw [hop] at hsp; right; left; rw [hER_eq]
        exact Set.mem_iUnion₂.mpr ⟨c, (hoth_mem c).mpr hd, hsp.symm ▸ hec⟩
      | some P =>
        rw [hop] at hsp; rw [← hsp.2.2.2.2.2.2] at hec
        rcases hec with hP | hrest
        · left; exact Set.mem_iUnion.mpr ⟨c, by rw [hop]; exact hP⟩
        · right; left; rw [hER_eq]; exact Set.mem_iUnion₂.mpr ⟨c, (hoth_mem c).mpr hd, hrest⟩
  have hRG_disj_DG : Disjoint (edgeUnion R_G) (edgeUnion D_G) := by
    rw [hRG_union, hD.2.2, Set.disjoint_left]; intro e heR heD
    rcases Set.mem_iUnion₂.mp heD with ⟨c, hc, heDc⟩
    have hc_sp := hL_dir_spec c ((hdir_mem c).mp hc); rw [hc_sp.2.2] at heDc
    have hnot_u_w : ∀ x ∈ ({s(t₁, u), s(u, t₂)} : Set (Sym2 V)), x ∉ ({s(w₁, v), s(v, w₂)} : Set (Sym2 V)) := by
      intro x hx hw
      rcases hx with rfl | rfl <;> rcases hw with h | h
      · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_right t₁ u
        rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
      · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_right t₁ u
        rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
      · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_left u t₂
        rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
      · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_left u t₂
        rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
    rcases heR with (⟨heRE, _⟩ | hRa) | hRb
    · obtain ⟨c', hc', hec'⟩ := hER_sub_oth e heRE
      have hne : c' ≠ c := fun h => (hoth_mem c').mp hc' (h ▸ (hdir_mem c).mp hc)
      rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
      · exact Set.disjoint_left.mp (hE_disj c' c hne) hec' heDE
      · split_ifs at hDa
        · rcases hDa with rfl | rfl
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_right t₁ u)
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_left u t₂)
        · exact hDa
      · split_ifs at hDb
        · rcases hDb with rfl | rfl
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_right w₁ v)
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_left v w₂)
        · exact hDb
    · split_ifs at hRa with he1R
      · obtain ⟨c', hc', hec'⟩ := hER_sub_oth s(t₁, t₂) he1R
        have hne : c' ≠ c := fun h => (hoth_mem c').mp hc' (h ▸ (hdir_mem c).mp hc)
        rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
        · rcases hRa with rfl | rfl
          · exact (hE_no_uv c _ heDE).1 (Sym2.mem_mk_right t₁ u)
          · exact (hE_no_uv c _ heDE).1 (Sym2.mem_mk_left u t₂)
        · split_ifs at hDa with he1c; exact Set.disjoint_left.mp (hE_disj c' c hne) hec' he1c; exact hDa
        · split_ifs at hDb; exact hnot_u_w e hRa hDb; exact hDb
      · exact hRa
    · split_ifs at hRb with he2R
      · obtain ⟨c', hc', hec'⟩ := hER_sub_oth s(w₁, w₂) he2R
        have hne : c' ≠ c := fun h => (hoth_mem c').mp hc' (h ▸ (hdir_mem c).mp hc)
        rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
        · rcases hRb with rfl | rfl
          · exact (hE_no_uv c _ heDE).2 (Sym2.mem_mk_right w₁ v)
          · exact (hE_no_uv c _ heDE).2 (Sym2.mem_mk_left v w₂)
        · split_ifs at hDa; exact hnot_u_w e hDa hRb; exact hDa
        · split_ifs at hDb with he2c; exact Set.disjoint_left.mp (hE_disj c' c hne) hec' he2c; exact hDb
      · exact hRb
  have hQ0_no_sub : ∀ e ∈ Q₀.walk.toSubgraph.edgeSet,
      (u ∈ e ∨ v ∈ e) ∧ e ∉ ({s(t₁, u), s(u, t₂)} : Set (Sym2 V)) ∧ e ∉ ({s(w₁, v), s(v, w₂)} : Set (Sym2 V)) := by
    intro e he; rw [hQ₀_edge] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨Or.inl (Sym2.mem_mk_right t₃ u), ?_, ?_⟩
      · rintro (h | h)
        · have : t₃ ∈ s(t₁, u) := h ▸ Sym2.mem_mk_left t₃ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact hdu.2.2.2.2.1 h'.symm; exact ht₃_ne.1 h'
        · have : t₃ ∈ s(u, t₂) := h ▸ Sym2.mem_mk_left t₃ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact ht₃_ne.1 h'; exact hdu.2.2.2.2.2 h'.symm
      · rintro (h | h)
        · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_right t₃ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
        · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_right t₃ u
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
    · refine ⟨Or.inl (Sym2.mem_mk_left u v), ?_, ?_⟩
      · rintro (h | h)
        · have : v ∈ s(t₁, u) := h ▸ Sym2.mem_mk_right u v
          rcases Sym2.mem_iff.mp this with h' | h'; exact ht₁_ne.2 h'.symm; exact huv.ne.symm h'
        · have : v ∈ s(u, t₂) := h ▸ Sym2.mem_mk_right u v
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne.symm h'; exact ht₂_ne.2 h'.symm
      · rintro (h | h)
        · have : u ∈ s(w₁, v) := h ▸ Sym2.mem_mk_left u v
          rcases Sym2.mem_iff.mp this with h' | h'; exact hw₁_ne.1 h'.symm; exact huv.ne h'
        · have : u ∈ s(v, w₂) := h ▸ Sym2.mem_mk_left u v
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne h'; exact hw₂_ne.1 h'.symm
    · refine ⟨Or.inr (Sym2.mem_mk_left v w₃), ?_, ?_⟩
      · rintro (h | h)
        · have : v ∈ s(t₁, u) := h ▸ Sym2.mem_mk_left v w₃
          rcases Sym2.mem_iff.mp this with h' | h'; exact ht₁_ne.2 h'.symm; exact huv.ne.symm h'
        · have : v ∈ s(u, t₂) := h ▸ Sym2.mem_mk_left v w₃
          rcases Sym2.mem_iff.mp this with h' | h'; exact huv.ne.symm h'; exact ht₂_ne.2 h'.symm
      · rintro (h | h)
        · have : w₃ ∈ s(w₁, v) := h ▸ Sym2.mem_mk_right v w₃
          rcases Sym2.mem_iff.mp this with h' | h'; exact hdv.2.2.2.2.1 h'.symm; exact hw₃_ne.2 h'
        · have : w₃ ∈ s(v, w₂) := h ▸ Sym2.mem_mk_right v w₃
          rcases Sym2.mem_iff.mp this with h' | h'; exact hw₃_ne.2 h'; exact hdv.2.2.2.2.2 h'.symm
  have hQ₂_disj_RG : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion R_G) := by
    rw [hQ₂_edge, hRG_union, Set.disjoint_left]; intro e heQ heR
    rcases heQ with hQ0 | hEP
    · have h0 := hQ0_no_sub e hQ0
      rcases heR with (⟨heRE, _⟩ | hRa) | hRb
      · obtain ⟨c', _, hec'⟩ := hER_sub_oth e heRE
        rcases h0.1 with hu | hv
        · exact (hE_no_uv c' e hec').1 hu
        · exact (hE_no_uv c' e hec').2 hv
      · split_ifs at hRa; exact h0.2.1 hRa; exact hRa
      · split_ifs at hRb; exact h0.2.2 hRb; exact hRb
    · obtain ⟨c', _, hec', _, _, hnotR⟩ := hEP_sub_oth e hEP
      rcases heR with (⟨heRE, _⟩ | hRa) | hRb
      · exact hnotR heRE
      · split_ifs at hRa
        · rcases hRa with rfl | rfl
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_right t₁ u)
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_left u t₂)
        · exact hRa
      · split_ifs at hRb
        · rcases hRb with rfl | rfl
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_right w₁ v)
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_left v w₂)
        · exact hRb
  have hQ₂_disj_DG : Disjoint Q₂.walk.toSubgraph.edgeSet (edgeUnion D_G) := by
    rw [hQ₂_edge, hD.2.2, Set.disjoint_left]; intro e heQ heD
    rcases Set.mem_iUnion₂.mp heD with ⟨c, hc, heDc⟩
    have hc_sp := hL_dir_spec c ((hdir_mem c).mp hc); rw [hc_sp.2.2] at heDc
    rcases heQ with hQ0 | hEP
    · have h0 := hQ0_no_sub e hQ0
      rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
      · rcases h0.1 with hu | hv
        · exact (hE_no_uv c e heDE).1 hu
        · exact (hE_no_uv c e heDE).2 hv
      · split_ifs at hDa; exact h0.2.1 hDa; exact hDa
      · split_ifs at hDb; exact h0.2.2 hDb; exact hDb
    · obtain ⟨c', hc', hec', _, _, _⟩ := hEP_sub_oth e hEP
      have hne : c' ≠ c := fun h => (hoth_mem c').mp hc' (h ▸ (hdir_mem c).mp hc)
      rcases heDc with (⟨heDE, _⟩ | hDa) | hDb
      · exact Set.disjoint_left.mp (hE_disj c' c hne) hec' heDE
      · split_ifs at hDa
        · rcases hDa with rfl | rfl
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_right t₁ u)
          · exact (hE_no_uv c' _ hec').1 (Sym2.mem_mk_left u t₂)
        · exact hDa
      · split_ifs at hDb
        · rcases hDb with rfl | rfl
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_right w₁ v)
          · exact (hE_no_uv c' _ hec').2 (Sym2.mem_mk_left v w₂)
        · exact hDb
  let L_all : List (PathPiece G) := Q₂ :: (R_G ++ D_G)
  have hRD_disj : PairwiseEdgeDisj (R_G ++ D_G) := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    refine ⟨hRG_disj, hD.2.1, fun P hP Q hQ => Set.disjoint_of_subset
      (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hP)
      (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hQ)
      hRG_disj_DG⟩
  have hL_disj : PairwiseEdgeDisj L_all := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => ?_, hRD_disj⟩
    rcases List.mem_append.mp hP with hPR | hPD
    · exact Set.disjoint_of_subset_right
        (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hPR) hQ₂_disj_RG
    · exact Set.disjoint_of_subset_right
        (Set.subset_biUnion_of_mem (u := fun T : PathPiece G => T.walk.toSubgraph.edgeSet) hPD) hQ₂_disj_DG
  have hL_cov : edgeUnion L_all = G.edgeSet := by
    have hunion_all : edgeUnion L_all = Q₂.walk.toSubgraph.edgeSet ∪ edgeUnion R_G ∪ edgeUnion D_G := by
      ext e; simp only [L_all, edgeUnion, Set.mem_iUnion, List.mem_cons, List.mem_append, Set.mem_union]
      exact ⟨by rintro ⟨P, rfl | hR | hD, hP⟩; exact Or.inl (Or.inl hP); exact Or.inl (Or.inr ⟨P, hR, hP⟩); exact Or.inr ⟨P, hD, hP⟩,
             by rintro ((hQ | ⟨P, hR, hP⟩) | ⟨P, hD, hP⟩); exact ⟨Q₂, Or.inl rfl, hQ⟩; exact ⟨P, Or.inr (Or.inl hR), hP⟩; exact ⟨P, Or.inr (Or.inr hD), hP⟩⟩
    ext e; constructor
    · intro he; rcases Set.mem_iUnion₂.mp he with ⟨P, _, hPe⟩; exact P.walk.toSubgraph.edgeSet_subset hPe
    · intro heG
      rw [hunion_all, hQ₂_edge, hRG_union, hD.2.2]
      by_cases huv_in : u ∈ e ∨ v ∈ e
      · rcases huv_in with hu_in | hv_in
        · induction e using Sym2.ind with | _ x y =>
          have hinc : ∀ a b, G.Adj a b → a = u →
              s(a, b) ∈ (Q₀.walk.toSubgraph.edgeSet ∪ EP_all) ∪
                ((E_R \ {s(t₁, t₂), s(w₁, w₂)}) ∪
                  (if s(t₁, t₂) ∈ E_R then {s(t₁, u), s(u, t₂)} else ∅) ∪
                  (if s(w₁, w₂) ∈ E_R then {s(w₁, v), s(v, w₂)} else ∅)) ∪
                ⋃ c ∈ dir_cs, edgeUnion (L_dir c) := by
            intro a b hab ha; subst a
            have hb : b ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u b).mpr hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with hb | hb | hb | hb
            · rw [hb]; exact Or.inl (Or.inl (Or.inl (by rw [hQ₀_edge]; exact Or.inr (Or.inl rfl))))
            · rw [hb]; rcases hpart_G' s(t₁, t₂) he1_G' with hEP | hER | ⟨c, hc, hec⟩
              · obtain ⟨_, _, _, hne, _, _⟩ := hEP_sub_oth s(t₁, t₂) hEP; exact absurd rfl hne
              · exact Or.inl (Or.inr (Or.inl (Or.inr (by rw [if_pos hER]; exact Or.inl Sym2.eq_swap))))
              · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
                rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2, if_pos hec]; exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
            · rw [hb]; rcases hpart_G' s(t₁, t₂) he1_G' with hEP | hER | ⟨c, hc, hec⟩
              · obtain ⟨_, _, _, hne, _, _⟩ := hEP_sub_oth s(t₁, t₂) hEP; exact absurd rfl hne
              · exact Or.inl (Or.inr (Or.inl (Or.inr (by rw [if_pos hER]; exact Or.inr rfl))))
              · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
                rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2, if_pos hec]; exact Or.inl (Or.inr (Or.inr rfl))
            · rw [hb]; exact Or.inl (Or.inl (Or.inl (by rw [hQ₀_edge]; exact Or.inl Sym2.eq_swap)))
          rcases Sym2.mem_iff.mp hu_in with hu_x | hu_y
          · exact hinc x y heG hu_x.symm
          · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x heG.symm hu_y.symm
        · induction e using Sym2.ind with | _ x y =>
          have hinc : ∀ a b, G.Adj a b → a = v →
              s(a, b) ∈ (Q₀.walk.toSubgraph.edgeSet ∪ EP_all) ∪
                ((E_R \ {s(t₁, t₂), s(w₁, w₂)}) ∪
                  (if s(t₁, t₂) ∈ E_R then {s(t₁, u), s(u, t₂)} else ∅) ∪
                  (if s(w₁, w₂) ∈ E_R then {s(w₁, v), s(v, w₂)} else ∅)) ∪
                ⋃ c ∈ dir_cs, edgeUnion (L_dir c) := by
            intro a b hab ha; subst a
            have hb : b ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v b).mpr hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with hb | hb | hb | hb
            · rw [hb]; exact Or.inl (Or.inl (Or.inl (by rw [hQ₀_edge]; exact Or.inr (Or.inl Sym2.eq_swap))))
            · rw [hb]; rcases hpart_G' s(w₁, w₂) he2_G' with hEP | hER | ⟨c, hc, hec⟩
              · obtain ⟨_, _, _, _, hne, _⟩ := hEP_sub_oth s(w₁, w₂) hEP; exact absurd rfl hne
              · exact Or.inl (Or.inr (Or.inr (by rw [if_pos hER]; exact Or.inl Sym2.eq_swap)))
              · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
                rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2, if_pos hec]; exact Or.inr (Or.inl Sym2.eq_swap)
            · rw [hb]; rcases hpart_G' s(w₁, w₂) he2_G' with hEP | hER | ⟨c, hc, hec⟩
              · obtain ⟨_, _, _, _, hne, _⟩ := hEP_sub_oth s(w₁, w₂) hEP; exact absurd rfl hne
              · exact Or.inl (Or.inr (Or.inr (by rw [if_pos hER]; exact Or.inr rfl)))
              · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
                rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2, if_pos hec]; exact Or.inr (Or.inr rfl)
            · rw [hb]; exact Or.inl (Or.inl (Or.inl (by rw [hQ₀_edge]; exact Or.inr (Or.inr rfl))))
          rcases Sym2.mem_iff.mp hv_in with hv_x | hv_y
          · exact hinc x y heG hv_x.symm
          · rw [Sym2.eq_swap (a := x) (b := y)]; exact hinc y x heG.symm hv_y.symm
      · have hne1 : e ≠ s(t₁, t₂) := fun h => hnt (by rw [h] at heG; exact heG)
        have hne2 : e ≠ s(w₁, w₂) := fun h => hnw (by rw [h] at heG; exact heG)
        have heG' : e ∈ Sym2.map Subtype.val '' G'.edgeSet := by
          induction e using Sym2.ind with | _ x y =>
          have hx : x ≠ u ∧ x ≠ v := ⟨fun h => huv_in (Or.inl (h ▸ Sym2.mem_mk_left x y)),
            fun h => huv_in (Or.inr (h ▸ Sym2.mem_mk_left x y))⟩
          have hy : y ≠ u ∧ y ≠ v := ⟨fun h => huv_in (Or.inl (h ▸ Sym2.mem_mk_right x y)),
            fun h => huv_in (Or.inr (h ▸ Sym2.mem_mk_right x y))⟩
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), Or.inl heG, by simp [Sym2.map_mk]⟩
        rcases hpart_G' e heG' with hEP | hER | ⟨c, hc, hec⟩
        · exact Or.inl (Or.inl (Or.inr hEP))
        · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨hER, by simp [hne1, hne2]⟩)))
        · right; refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
          rw [(hL_dir_spec c ((hdir_mem c).mp hc)).2.2]; exact Or.inl (Or.inl ⟨hec, by simp [hne1, hne2]⟩)
  -- Budget accounting via `c4_component_budget_arith`!
  let g_len (c : G'.ConnectedComponent) : ℕ := if isDirect c then (L_dir c).length else (rest c).length
  have hL_len_eq : L_all.length = 1 + ∑ c : G'.ConnectedComponent, g_len c := by
    have hsplit : (oth_cs.map g_len).sum + (dir_cs.map g_len).sum = (all_cs.map g_len).sum := by
      have hgen : ∀ (cs : List G'.ConnectedComponent),
          ((cs.filter (fun c => decide (¬ isDirect c))).map g_len).sum +
          ((cs.filter (fun c => decide (isDirect c))).map g_len).sum = (cs.map g_len).sum := by
        intro cs; induction cs with
        | nil => simp
        | cons c cs' ih =>
          by_cases hd : isDirect c
          · simp only [List.filter_cons, decide_eq_true hd, decide_eq_false (not_not.mpr hd),
              Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
          · simp only [List.filter_cons, decide_eq_true hd, decide_eq_false hd,
              Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
      exact hgen all_cs
    have hoth_eq : (oth_cs.map (fun c => (rest c).length)).sum = (oth_cs.map g_len).sum := by
      congr 1; apply List.map_congr_left; intro c hc; simp [g_len, (hoth_mem c).mp hc]
    have hdir_eq : (dir_cs.map (fun c => (L_dir c).length)).sum = (dir_cs.map g_len).sum := by
      congr 1; apply List.map_congr_left; intro c hc; simp [g_len, (hdir_mem c).mp hc]
    have hall_sum : (all_cs.map g_len).sum = ∑ c : G'.ConnectedComponent, g_len c := by
      have hval : (Finset.univ : Finset G'.ConnectedComponent).val = (all_cs : Multiset G'.ConnectedComponent) :=
        (Finset.coe_toList Finset.univ).symm
      change (all_cs.map g_len).sum = ((Finset.univ : Finset G'.ConnectedComponent).val.map g_len).sum
      rw [hval]; rfl
    have h1 : L_all.length = 1 + (R_G.length + D_G.length) := by simp [L_all]; omega
    rw [h1, hRG_len, hcomb_R.1, hD.1, hoth_eq, hdir_eq, hsplit, hall_sum]
  have hsum_cards : ∑ c : G'.ConnectedComponent, Fintype.card (S_of c) = Fintype.card V - 2 := by
    rw [← hcard']; exact sum_card_components G'
  have hbound : (∀ c, g_len c ≤ Fintype.card (S_of c) / 2) ∨
      ∃ c₀, g_len c₀ ≤ (Fintype.card (S_of c₀) + 1) / 2 ∧
        (Even (Fintype.card (S_of c₀)) → g_len c₀ ≤ Fintype.card (S_of c₀) / 2) ∧
        ∀ c, c ≠ c₀ → g_len c ≤ Fintype.card (S_of c) / 2 := by
    by_cases hex6 : ∃ x : {z : V // z ≠ u ∧ z ≠ v}, G'.degree x = 6
    · obtain ⟨x₀, hx₀⟩ := hex6
      right; refine ⟨G'.connectedComponentMk x₀, ?_, ?_, ?_⟩
      · by_cases hd : isDirect (G'.connectedComponentMk x₀)
        · simp only [g_len, if_pos hd]; exact (hL_dir_spec _ hd).1.trans (by omega)
        · simp only [g_len, if_neg hd]; exact (hrest_spec _ hd).2.1
      · intro hev
        by_cases hd : isDirect (G'.connectedComponentMk x₀)
        · simp only [g_len, if_pos hd]; exact (hL_dir_spec _ hd).1
        · simp only [g_len, if_neg hd]; exact (hrest_spec _ hd).2.2.1 hev
      · intro c hc
        by_cases hd : isDirect c
        · simp only [g_len, if_pos hd]; exact (hL_dir_spec _ hd).1
        · simp only [g_len, if_neg hd]
          apply (hrest_spec c hd).1
          intro x
          have hd_eq : (H_of c).degree x = G'.degree x.1 := degree_induce_component c x
          have hle := h6'.1 x.1
          have hne6 : G'.degree x.1 ≠ 6 := fun h => hc (x.2.symm.trans (by rw [h6'.2 x.1 x₀ h hx₀]))
          omega
    · left; intro c
      by_cases hd : isDirect c
      · simp only [g_len, if_pos hd]; exact (hL_dir_spec _ hd).1
      · simp only [g_len, if_neg hd]
        apply (hrest_spec c hd).1
        intro x
        have hd_eq : (H_of c).degree x = G'.degree x.1 := degree_induce_component c x
        have hle := h6'.1 x.1
        have hne6 : G'.degree x.1 ≠ 6 := fun h => hex6 ⟨x.1, h⟩
        omega
  obtain ⟨hb1, hb2⟩ := c4_component_budget_arith (fun c => Fintype.card (S_of c)) g_len
    (Fintype.card V) h6_card hsum_cards hbound
  exact ⟨L_all, ⟨hL_disj, hL_cov⟩, hL_len_eq ▸ hb1, fun hev => hL_len_eq ▸ hb2 hev⟩

end Erdos583.C3SingleV6C4
