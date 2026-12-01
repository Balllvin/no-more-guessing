import C5R2H1BridgeBase

/-!
# Section 4B Prototype for `C5R2H1Bridge` (`K₅ - e` Short-Path Decomp, `C4` Merge Lifts, Budget, Override & Structural Class)
-/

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

/- ### 4.3 `K₅ - e` Short-Path Clean Decomposition & `exc_full` Pickers -/

/-- On `K₅ - e` (missing `s(a, b)`, deg-4 vertices `s₀, s₁, z₀`), explicit 3-path clean
decomposition `[P₁, P₂, P₃]` where `P₁ = [s₀, s₁]` has ONLY 1 edge `s(s₀, s₁)` and ONLY 2
vertices `{s₀, s₁}` (avoiding BOTH `a` and `b`!) and `endCount L s₀ = 2`, `endCount L s₁ = 2`,
`endCount L z₀ = 0`! -/
private lemma k5MinusE_clean_short_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {a b : V} (hab : a ≠ b)
    (hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ s(u, v) ≠ s(a, b)))
    {s₀ s₁ : V} (hs01 : s₀ ≠ s₁)
    (hs0a : s₀ ≠ a) (hs0b : s₀ ≠ b) (hs1a : s₁ ≠ a) (hs1b : s₁ ≠ b) :
    ∃ (P₁ : PathPiece G) (L : List (PathPiece G)),
      IsCleanDecomp G L ∧
      P₁ ∈ L ∧
      P₁.fst = s₀ ∧ P₁.snd = s₁ ∧
      (∀ z ∈ P₁.walk.support, z = s₀ ∨ z = s₁) ∧
      P₁.walk.toSubgraph.edgeSet = {s(s₀, s₁)} ∧
      endCount L s₀ = 2 ∧ endCount L s₁ = 2 ∧
      2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
  have hc1 : ((((Finset.univ.erase a).erase b).erase s₀).erase s₁).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_erase.mpr ⟨hs1b, Finset.mem_erase.mpr ⟨hs1a, Finset.mem_univ _⟩⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs0b, Finset.mem_erase.mpr ⟨hs0a, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  obtain ⟨z₀, hz0_eq⟩ := Finset.card_eq_one.mp hc1
  have hz0_m : z₀ ∈ (((Finset.univ.erase a).erase b).erase s₀).erase s₁ := hz0_eq ▸ Finset.mem_singleton_self z₀
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz0_m
  obtain ⟨hzs1, hzs0, hzb, hza⟩ := hz0_m
  have hall : ∀ x : V, x = a ∨ x = b ∨ x = z₀ ∨ x = s₀ ∨ x = s₁ := by
    intro x
    by_cases h1 : x = a; exact Or.inl h1
    by_cases h2 : x = b; exact Or.inr (Or.inl h2)
    by_cases h3 : x = s₀; exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : x = s₁; exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    have hx : x ∈ ({z₀} : Finset V) := hz0_eq ▸ Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩⟩
    exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hx)))
  have hadj_ne : ∀ u v : V, u ≠ v → s(u, v) ≠ s(a, b) → G.Adj u v := fun u v huv hne => (hadj u v huv).mpr hne
  have hne_ab : ∀ u v : V, (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b) → s(u, v) ≠ s(a, b) := by
    intro u v h heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 rfl; exact h2 rfl
    · rcases h with ⟨_, h1⟩ | ⟨h2, _⟩; exact h1 rfl; exact h2 rfl
  -- P1 = [s0, s1]
  have e_s0s1 : G.Adj s₀ s₁ := hadj_ne s₀ s₁ hs01 (hne_ab s₀ s₁ (Or.inl ⟨hs0a, hs0b⟩))
  -- P2 = [a, z0, s1, b, s0]
  have e_az0 : G.Adj a z₀ := hadj_ne a z₀ hza.symm (hne_ab a z₀ (Or.inr ⟨hza, hzb⟩))
  have e_z0s1 : G.Adj z₀ s₁ := hadj_ne z₀ s₁ hzs1 (hne_ab z₀ s₁ (Or.inl ⟨hza, hzb⟩))
  have e_s1b : G.Adj s₁ b := hadj_ne s₁ b hs1b (hne_ab s₁ b (Or.inl ⟨hs1a, hs1b⟩))
  have e_bs0 : G.Adj b s₀ := hadj_ne b s₀ hs0b.symm (hne_ab b s₀ (Or.inr ⟨hs0a, hs0b⟩))
  -- P3 = [b, z0, s0, a, s1]
  have e_bz0 : G.Adj b z₀ := hadj_ne b z₀ hzb.symm (hne_ab b z₀ (Or.inr ⟨hza, hzb⟩))
  have e_z0s0 : G.Adj z₀ s₀ := hadj_ne z₀ s₀ hzs0 (hne_ab z₀ s₀ (Or.inl ⟨hza, hzb⟩))
  have e_s0a : G.Adj s₀ a := hadj_ne s₀ a hs0a (hne_ab s₀ a (Or.inl ⟨hs0a, hs0b⟩))
  have e_as1 : G.Adj a s₁ := hadj_ne a s₁ hs1a.symm (hne_ab a s₁ (Or.inr ⟨hs1a, hs1b⟩))
  let w1 : G.Walk s₀ s₁ := Walk.cons e_s0s1 Walk.nil
  let w2 : G.Walk a s₀ := Walk.cons e_az0 (Walk.cons e_z0s1 (Walk.cons e_s1b (Walk.cons e_bs0 Walk.nil)))
  let w3 : G.Walk b s₁ := Walk.cons e_bz0 (Walk.cons e_z0s0 (Walk.cons e_s0a (Walk.cons e_as1 Walk.nil)))
  have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hs01]
  have hp2 : w2.IsPath := by
    rw [Walk.isPath_def]; simp [w2, hza.symm, hs1a.symm, hab, hs0a.symm, hzs1, hzb, hzs0, hs1b, hs01.symm, hs0b.symm]
  have hp3 : w3.IsPath := by
    rw [Walk.isPath_def]; simp [w3, hzb.symm, hs0b.symm, hab.symm, hs1b.symm, hzs0, hza, hzs1, hs0a, hs01, hs1a.symm]
  let P₁ : PathPiece G := ⟨s₀, s₁, w1, hp1, hs01⟩
  let P₂ : PathPiece G := ⟨a, s₀, w2, hp2, hs0a.symm⟩
  let P₃ : PathPiece G := ⟨b, s₁, w3, hp3, hs1b.symm⟩
  let L : List (PathPiece G) := [P₁, P₂, P₃]
  have hE1 : P₁.walk.toSubgraph.edgeSet = {s(s₀, s₁)} := by
    ext e; simp [P₁, w1]
  have hE2 : P₂.walk.toSubgraph.edgeSet = {s(a, z₀), s(z₀, s₁), s(s₁, b), s(b, s₀)} := by
    ext e; simp [P₂, w2]; tauto
  have hE3 : P₃.walk.toSubgraph.edgeSet = {s(b, z₀), s(z₀, s₀), s(s₀, a), s(a, s₁)} := by
    ext e; simp [P₃, w3]; tauto
  have hdisj : PairwiseEdgeDisj L := by
    have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
      rw [hE1, hE2, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have h13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE1, hE3, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have h23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE2, hE3, Set.disjoint_left]
      rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 hs01 | exact absurd h2 hs01 | exact absurd h1.symm hs01 | exact absurd h2.symm hs01 | simp_all
    exact List.Pairwise.cons (fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | h; exact h12; rcases List.mem_singleton.mp h with rfl; exact h13)
      (List.Pairwise.cons (fun Q hQ => by rcases List.mem_singleton.mp hQ with rfl; exact h23)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
  have hunion : edgeUnion L = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨Q, _, he⟩; exact Q.walk.toSubgraph.edgeSet_subset he
    · intro huv
      have hne : u ≠ v := huv.ne
      have hnab : s(u, v) ≠ s(a, b) := (hadj u v hne).mp huv
      rcases hall u with rfl | rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      · exact absurd rfl hnab
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inl rfl⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inr (Or.inr rfl))⟩
      · exact absurd Sym2.eq_swap hnab
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inl rfl⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inl Sym2.eq_swap⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inl Sym2.eq_swap⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inl rfl)⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inl rfl)⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inl Sym2.eq_swap)⟩
      · exact ⟨P₁, Or.inl rfl, by rw [hE1]; rfl⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hE3]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hE2]; exact Or.inr (Or.inl Sym2.eq_swap)⟩
      · exact ⟨P₁, Or.inl rfl, by rw [hE1]; exact Sym2.eq_swap⟩
  have hdeg : ∀ x : V, G.degree x = if x = a ∨ x = b then 3 else 4 :=
    isK5MinusE_degree hcard hab hadj
  have hec_a : endCount L a = 1 := by
    simp [L, P₁, P₂, P₃, endCount, hs0a.symm, hs1a.symm, hab]
  have hec_b : endCount L b = 1 := by
    simp [L, P₁, P₂, P₃, endCount, hs0b.symm, hs1b.symm, hab.symm]
  have hec_s0 : endCount L s₀ = 2 := by
    simp [L, P₁, P₂, P₃, endCount, hs01, hs0a, hs0b]
  have hec_s1 : endCount L s₁ = 2 := by
    simp [L, P₁, P₂, P₃, endCount, hs01.symm, hs1a, hs1b]
  have hec_z0 : endCount L z₀ = 0 := by
    simp [L, P₁, P₂, P₃, endCount, hzs0, hzs1, hza, hzb]
  have hcl : IsCleanDecomp G L := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro x hx
      rcases hall x with h | h | h | h | h
      · rw [h]; exact hec_a
      · rw [h]; exact hec_b
      · rw [h, hdeg z₀, if_neg (by tauto)] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
      · rw [h, hdeg s₀, if_neg (by tauto)] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
      · rw [h, hdeg s₁, if_neg (by tauto)] at hx; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
    · intro x hx
      rcases hall x with h | h | h | h | h
      · rw [h, hdeg a, if_pos (Or.inl rfl)] at hx; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr hx)
      · rw [h, hdeg b, if_pos (Or.inr rfl)] at hx; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr hx)
      · rw [h]; exact Or.inl hec_z0
      · rw [h]; exact Or.inr hec_s0
      · rw [h]; exact Or.inr hec_s1
  have hbud : 2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
    have hS : evenSupport G L = {s₀, s₁} := by
      ext x; rw [mem_evenSupport]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hall x with h | h | h | h | h
      · rw [h]; simp [hdeg a, hec_a, hs0a.symm, hs1a.symm]
      · rw [h]; simp [hdeg b, hec_b, hs0b.symm, hs1b.symm]
      · rw [h]; simp [hdeg z₀, hec_z0, hzs0, hzs1]
      · rw [h, hdeg s₀, if_neg (by tauto), hec_s0]; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨⟨2, rfl⟩, rfl⟩⟩
      · rw [h, hdeg s₁, if_neg (by tauto), hec_s1]; exact ⟨fun _ => Or.inr rfl, fun _ => ⟨⟨2, rfl⟩, rfl⟩⟩
    have hE : C3HalfCleanMasterSkeleton.evenVerts G = {z₀, s₀, s₁} := by
      ext x; simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      rcases hall x with h | h | h | h | h
      · rw [h, hdeg a, if_pos (Or.inl rfl)]; exact ⟨fun h => absurd h (by decide), by simp [hza.symm, hs0a.symm, hs1a.symm]⟩
      · rw [h, hdeg b, if_pos (Or.inr rfl)]; exact ⟨fun h => absurd h (by decide), by simp [hzb.symm, hs0b.symm, hs1b.symm]⟩
      · rw [h, hdeg z₀, if_neg (by tauto)]; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨2, rfl⟩⟩
      · rw [h, hdeg s₀, if_neg (by tauto)]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ⟨2, rfl⟩⟩
      · rw [h, hdeg s₁, if_neg (by tauto)]; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => ⟨2, rfl⟩⟩
    rw [hS, hE, Finset.card_pair hs01,
      Finset.card_insert_of_notMem (by simp [hzs0, hzs1]), Finset.card_pair hs01]
  refine ⟨P₁, L, hcl, List.mem_cons_self, rfl, rfl, ?_, hE1, hec_s0, hec_s1, hbud⟩
  intro z hz; simp [P₁, w1] at hz; exact hz

/-- Picker 1 for `C ∈ {K₃, K₅, K₅ - e}`: given an even vertex `t` (and optional second even vertex `w ≠ t`),
produce a clean decomp `L` of `C` with `endCount L t = 2` (and `endCount L w = 2` if `w` is given)! -/
private lemma exc_c4_pick_even_hit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hexc : C5HalfCleanCore.IsExcGraph G)
    {t : V} (ht_ev : Even (G.degree t))
    (w_opt : Option V) (hw_spec : ∀ w, w_opt = some w → w ≠ t ∧ Even (G.degree w)) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L t = 2 ∧
      (∀ w, w_opt = some w → endCount L w = 2) ∧
      2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
  classical
  -- Helper: given a clean decomp `L` with `x ∉ evenSupport G L`, compute `2 * |S| ≤ |V_E| + 1` AND `endCount = 2` at non-avoided vertices!
  rcases hexc with hK3 | hK5 | hK5e
  · -- `K₃`: 3 even vertices; pick `z ∉ {t}` (and `≠ w` if `w_opt = some w`) to avoid!
    have hcard3 : Fintype.card V = 3 := hK3.1
    have hex_z : ∃ z : V, z ≠ t ∧ ∀ w, w_opt = some w → z ≠ w := by
      cases hw : w_opt with
      | none =>
        have hc : (Finset.univ.erase t).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard3]
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase t).card)
        exact ⟨z, (Finset.mem_erase.mp hz).1, fun _ h => by simp at h⟩
      | some w =>
        have hwt : w ≠ t := (hw_spec w hw).1
        have hc : ((Finset.univ.erase t).erase w).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwt, Finset.mem_univ w⟩),
            Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard3]
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t).erase w).card)
        have hm := Finset.mem_erase.mp hz
        exact ⟨z, (Finset.mem_erase.mp hm.2).1, fun w' hw' => by rcases Option.some.inj hw' with rfl; exact hm.1⟩
    obtain ⟨z, hzt, hzw⟩ := hex_z
    -- Build explicit K₃ decomp hitting the 2 vertices ≠ z (`a, b`):
    have hc2 : (Finset.univ.erase z).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard3]
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hc2
    have haz : a ≠ z := (Finset.mem_erase.mp (hS ▸ Finset.mem_insert_self a {b})).1
    have hbz : b ≠ z := (Finset.mem_erase.mp (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hall : ∀ x : V, x = z ∨ x = a ∨ x = b := by
      intro x; by_cases hxz : x = z; exact Or.inl hxz
      have hm : x ∈ ({a, b} : Finset V) := hS ▸ Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact Or.inr hm
    let w1 : G.Walk a b := Walk.cons (hK3.2 a z haz) (Walk.cons (hK3.2 z b hbz.symm) Walk.nil)
    let w2 : G.Walk a b := Walk.cons (hK3.2 a b hab) Walk.nil
    have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, haz, hab, hbz.symm]
    have hp2 : w2.IsPath := by rw [Walk.isPath_def]; simp [w2, hab]
    let P1 : PathPiece G := ⟨a, b, w1, hp1, hab⟩
    let P2 : PathPiece G := ⟨a, b, w2, hp2, hab⟩
    let L := [P1, P2]
    have hE1 : P1.walk.toSubgraph.edgeSet = {s(a, z), s(z, b)} := by ext e; simp [P1, w1]; tauto
    have hE2 : P2.walk.toSubgraph.edgeSet = {s(a, b)} := by ext e; simp [P2, w2]
    have hdisj : PairwiseEdgeDisj L := by
      refine List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
      rcases List.mem_singleton.mp hQ with rfl
      rw [hE1, hE2, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1.symm haz | exact absurd h2.symm hbz | exact absurd h1 haz | exact absurd h2 hbz | simp_all
    have hunion : edgeUnion L = G.edgeSet := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨Q, _, he⟩; exact Q.walk.toSubgraph.edgeSet_subset he
      · intro hxy
        rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
        all_goals try exact absurd rfl hxy.ne
        · exact ⟨P1, Or.inl rfl, by rw [hE1]; exact Or.inl Sym2.eq_swap⟩
        · exact ⟨P1, Or.inl rfl, by rw [hE1]; exact Or.inr rfl⟩
        · exact ⟨P1, Or.inl rfl, by rw [hE1]; exact Or.inl rfl⟩
        · exact ⟨P2, Or.inr rfl, by rw [hE2]; rfl⟩
        · exact ⟨P1, Or.inl rfl, by rw [hE1]; exact Or.inr Sym2.eq_swap⟩
        · exact ⟨P2, Or.inr rfl, by rw [hE2]; exact Sym2.eq_swap⟩
    have hdeg2 : ∀ x : V, G.degree x = 2 := isK3_degree hK3
    have hec_a : endCount L a = 2 := by simp [L, P1, P2, endCount, hab]
    have hec_b : endCount L b = 2 := by simp [L, P1, P2, endCount, hab.symm]
    have hec_z : endCount L z = 0 := by simp [L, P1, P2, endCount, haz.symm, hbz.symm]
    have hcl : IsCleanDecomp G L := by
      refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
      · intro x hx; rw [hdeg2 x] at hx; exact absurd ⟨1, rfl⟩ (Nat.not_even_iff_odd.mpr hx)
      · intro x _; rcases hall x with rfl | rfl | rfl
        · exact Or.inl hec_z
        · exact Or.inr hec_a
        · exact Or.inr hec_b
    have hbud : 2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
      have hS_sub : evenSupport G L ⊆ (C3HalfCleanMasterSkeleton.evenVerts G).erase z := by
        intro x hx; rw [mem_evenSupport] at hx
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h, hec_z] at hx; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
      have hle := Finset.card_le_card hS_sub
      have hE_eq : C3HalfCleanMasterSkeleton.evenVerts G = Finset.univ := by
        ext x; simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, hdeg2 x]; exact ⟨1, rfl⟩
      rw [hE_eq, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard3] at hle
      rw [hE_eq, Finset.card_univ, hcard3]
      omega
    refine ⟨L, hcl, ?_, ?_, hbud⟩
    · rcases hall t with h | rfl | rfl; exact absurd h.symm hzt; exact hec_a; exact hec_b
    · intro w hw; rcases hall w with h | rfl | rfl; exact absurd h.symm (hzw w hw); exact hec_a; exact hec_b
  · -- `K₅`: 5 even vertices; pick `z0 ≠ z1` avoiding `t` (and `w` if given)!
    have hcard5 : Fintype.card V = 5 := hK5.1
    have hdeg4 : ∀ x : V, G.degree x = 4 := isK5_degree hK5
    have hex_z : ∃ z0 z1 : V, z0 ≠ z1 ∧ z0 ≠ t ∧ z1 ≠ t ∧
        (∀ w, w_opt = some w → z0 ≠ w ∧ z1 ≠ w) := by
      cases hw : w_opt with
      | none =>
        have hc : (Finset.univ.erase t).card = 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard5]
        obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase t).card)
        have hc' : ((Finset.univ.erase t).erase z0).card = 3 := by
          rw [Finset.card_erase_of_mem hz0, hc]
        obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t).erase z0).card)
        exact ⟨z0, z1, (Finset.mem_erase.mp hz1).1.symm, (Finset.mem_erase.mp hz0).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz1).2).1, fun _ h => by simp at h⟩
      | some w =>
        have hwt : w ≠ t := (hw_spec w hw).1
        have hc : ((Finset.univ.erase t).erase w).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwt, Finset.mem_univ w⟩),
            Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard5]
        obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t).erase w).card)
        have hc' : (((Finset.univ.erase t).erase w).erase z0).card = 2 := by
          rw [Finset.card_erase_of_mem hz0, hc]
        obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase t).erase w).erase z0).card)
        have h0 := Finset.mem_erase.mp hz0
        have h1 := Finset.mem_erase.mp hz1
        have h1' := Finset.mem_erase.mp h1.2
        exact ⟨z0, z1, h1.1.symm, (Finset.mem_erase.mp h0.2).1, (Finset.mem_erase.mp h1'.2).1,
          fun w' hw' => by rcases Option.some.inj hw' with rfl; exact ⟨h0.1, h1'.1⟩⟩
    obtain ⟨z0, z1, hz01, hz0t, hz1t, hzw⟩ := hex_z
    -- Use explicit K₅ clean decomp from `k5_clean_avoiding_two`? Wait: we need `endCount L t = 2` (NOT just `z0, z1 ∉ S`, since in K₅ any clean decomp has `|S| ≥ 3`!).
    -- Wait: in `K₅`, EVERY clean decomp has `|S| ≥ 3` because 10 edges require ≥ 3 simple paths (each path has ≤ 4 edges, so 2 paths have ≤ 8 < 10 edges!),
    -- so `∑ endCount = 2 * |L| ≥ 6`, hence `|S| ≥ 3`! And since `z0, z1 ∉ S` leaves ONLY 3 vertices (`{s0, s1, s2}`), ALL THREE of them MUST have `endCount = 2`!!
    obtain ⟨L, hcl, hz0_not, hz1_not⟩ := k5_clean_avoiding_two hK5 hz01
    have hL_ge3 : 3 ≤ L.length := by
      -- Sum of path edge counts ≤ 4 * L.length, and total edges of K₅ is 10!
      have hedge_sum : ∀ M : List (PathPiece G), (M.map (fun P => P.walk.edges.length)).sum ≤ 4 * M.length := by
        intro M; induction M with
        | nil => simp
        | cons P rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hP_le : P.walk.edges.length ≤ 4 := by
            have hnd : P.walk.support.Nodup := P.isPath.support_nodup
            have hle : P.walk.support.length ≤ Fintype.card V := by
              rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
            have hlen : P.walk.support.length = P.walk.length + 1 := Walk.length_support P.walk
            have hed : P.walk.edges.length = P.walk.length := Walk.length_edges P.walk
            omega
          omega
      have htot : 10 ≤ (L.map (fun P => P.walk.edges.length)).sum := by
        have h10 : G.edgeFinset.card = 10 := by
          have htop : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
            ext e; induction e using Sym2.ind with | _ x y =>
            simp only [SimpleGraph.mem_edgeFinset]
            exact ⟨fun h => h.ne, fun h => hK5.2 x y h⟩
          rw [htop]
          have hhs := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
          have hd : ∀ v : V, (⊤ : SimpleGraph V).degree v = 4 := by
            intro v; rw [← (⊤ : SimpleGraph V).card_neighborFinset_eq_degree]
            have : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by ext w; simp [ne_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard5]
          simp only [hd, Finset.sum_const, Finset.card_univ, hcard5, smul_eq_mul] at hhs; omega
        have hsub : G.edgeFinset ⊆ (L.map (fun P => P.walk.edges)).flatten.toFinset := by
          intro e he
          have he' : e ∈ edgeUnion L := by rw [hcl.1.2]; exact G.mem_edgeFinset.mp he
          rcases Set.mem_iUnion₂.mp he' with ⟨P, hP, hPe⟩
          rw [List.mem_toFinset, List.mem_flatten]
          exact ⟨P.walk.edges, List.mem_map.mpr ⟨P, hP, rfl⟩, (Walk.mem_edges_toSubgraph _).mp hPe⟩
        have hle := Finset.card_le_card hsub
        have hle2 : (L.map (fun P => P.walk.edges)).flatten.toFinset.card ≤
            (L.map (fun P => P.walk.edges)).flatten.length := List.toFinset_card_le _
        have hflat : (L.map (fun P => P.walk.edges)).flatten.length =
            (L.map (fun P => P.walk.edges.length)).sum := by
          rw [List.length_flatten, List.map_map]; rfl
        omega
      have := hedge_sum L; omega
    have hsum_ec : ∑ x : V, endCount L x = 2 * L.length := by
      have hgen : ∀ M : List (PathPiece G), ∑ x : V, endCount M x = 2 * M.length := by
        intro M; induction M with
        | nil => simp [endCount]
        | cons P rest ih =>
          simp only [endCount_cons_add, Finset.sum_add_distrib, ih, List.length_cons]
          have h1 : (∑ x : V, if P.fst = x then 1 else 0) = 1 := by simp
          have h2 : (∑ x : V, if P.snd = x then 1 else 0) = 1 := by simp
          omega
      exact hgen L
    have hS_sub : evenSupport G L ⊆ (Finset.univ.erase z0).erase z1 := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => hz1_not (h ▸ hx), Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ hx), Finset.mem_univ x⟩⟩
    have hsum_S : ∑ x : V, endCount L x = 2 * (evenSupport G L).card := by
      have h1 : ∀ x : V, endCount L x = if x ∈ evenSupport G L then 2 else 0 := by
        intro x
        rcases hcl.2.2 x (by rw [hdeg4 x]; exact ⟨2, rfl⟩) with h0 | h2
        · rw [if_neg (by rw [mem_evenSupport]; omega)]; exact h0
        · rw [if_pos (by rw [mem_evenSupport]; exact ⟨by rw [hdeg4 x]; exact ⟨2, rfl⟩, h2⟩)]; exact h2
      simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hS_eq : evenSupport G L = (Finset.univ.erase z0).erase z1 := by
      refine Finset.eq_of_subset_of_card_le hS_sub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, hcard5]
      omega
    have hE_eq : (C3HalfCleanMasterSkeleton.evenVerts G).card = 5 := by
      have : C3HalfCleanMasterSkeleton.evenVerts G = Finset.univ := by
        ext x; simp only [C3HalfCleanMasterSkeleton.evenVerts, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, hdeg4 x]; exact ⟨2, rfl⟩
      rw [this, Finset.card_univ, hcard5]
    refine ⟨L, hcl, ?_, ?_, ?_⟩
    · have ht_in : t ∈ evenSupport G L := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hz1t.symm, Finset.mem_erase.mpr ⟨hz0t.symm, Finset.mem_univ t⟩⟩
      exact (mem_evenSupport.mp ht_in).2
    · intro w hw
      have hw_in : w ∈ evenSupport G L := by
        rw [hS_eq]; exact Finset.mem_erase.mpr ⟨(hzw w hw).2.symm, Finset.mem_erase.mpr ⟨(hzw w hw).1.symm, Finset.mem_univ w⟩⟩
      exact (mem_evenSupport.mp hw_in).2
    · rw [hS_eq, hE_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, hcard5]
  · -- `K₅ - e`: 3 even vertices, 2 odd vertices `a, b`! Use `k5MinusE_clean_short_path`!
    obtain ⟨hcard5, a, b, hab, hadj⟩ := hK5e
    have hdeg := isK5MinusE_degree hcard5 hab hadj
    have hta : t ≠ a := fun h => by rw [h, hdeg a, if_pos (Or.inl rfl)] at ht_ev; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr ht_ev)
    have htb : t ≠ b := fun h => by rw [h, hdeg b, if_pos (Or.inr rfl)] at ht_ev; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr ht_ev)
    have hex_s1 : ∃ s1 : V, s1 ≠ t ∧ s1 ≠ a ∧ s1 ≠ b ∧ ∀ w, w_opt = some w → s1 = w := by
      cases hw : w_opt with
      | none =>
        have hc : (((Finset.univ.erase a).erase b).erase t).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨hta, Finset.mem_univ t⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard5]
        obtain ⟨s1, hs1⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase a).erase b).erase t).card)
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs1
        exact ⟨s1, hs1.1, hs1.2.2, hs1.2.1, fun _ h => by simp at h⟩
      | some w =>
        have hws := hw_spec w hw
        have hwa : w ≠ a := fun h => by rw [h, hdeg a, if_pos (Or.inl rfl)] at hws; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr hws.2)
        have hwb : w ≠ b := fun h => by rw [h, hdeg b, if_pos (Or.inr rfl)] at hws; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr hws.2)
        exact ⟨w, hws.1, hwa, hwb, fun w' hw' => Option.some.inj hw'⟩
    obtain ⟨s1, hs1t, hs1a, hs1b, hs1w⟩ := hex_s1
    obtain ⟨_, L, hcl, _, _, _, _, _, ht2, hs1_2, hbud⟩ :=
      k5MinusE_clean_short_path hcard5 hab hadj hs1t.symm hta htb hs1a hs1b
    exact ⟨L, hcl, ht2, fun w hw => hs1w w hw ▸ hs1_2, hbud⟩

/-- Picker 2 for `K₅ - e` when `t` is even, `w` is odd (`a` or `b`), and we need a piece `P ∈ L`
ending at `t`, avoiding `w`, and avoiding ONE optional forbidden edge `e_forb`! -/
private lemma exc_c4_pick_k5e_avoid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK5e : C5HalfCleanCore.IsK5MinusE G)
    {t w : V} (ht_ev : Even (G.degree t)) (hw_odd : Odd (G.degree w))
    (e_forb : Option (Sym2 V)) :
    ∃ (P : PathPiece G) (L : List (PathPiece G)),
      IsCleanDecomp G L ∧
      P ∈ L ∧ (P.fst = t ∨ P.snd = t) ∧
      w ∉ P.walk.support ∧
      (∀ e, e_forb = some e → e ∉ P.walk.toSubgraph.edgeSet) ∧
      endCount L t = 2 ∧
      2 * (evenSupport G L).card ≤ (C3HalfCleanMasterSkeleton.evenVerts G).card + 1 := by
  obtain ⟨hcard5, a, b, hab, hadj⟩ := hK5e
  have hdeg := isK5MinusE_degree hcard5 hab hadj
  have hta : t ≠ a := fun h => by rw [h, hdeg a, if_pos (Or.inl rfl)] at ht_ev; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr ht_ev)
  have htb : t ≠ b := fun h => by rw [h, hdeg b, if_pos (Or.inr rfl)] at ht_ev; exact absurd ⟨1, rfl⟩ (Nat.not_odd_iff_even.mpr ht_ev)
  have hw_ab : w = a ∨ w = b := by
    by_contra h; rw [hdeg w, if_neg h] at hw_odd
    exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hw_odd)
  -- The remaining 2 even vertices `x₁, x₂` are distinct and ≠ t, a, b!
  have hc2 : (((Finset.univ.erase a).erase b).erase t).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨hta, Finset.mem_univ t⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard5]
  obtain ⟨x₁, x₂, hx12, hS⟩ := Finset.card_eq_two.mp hc2
  have hx1m : x₁ ∈ (((Finset.univ.erase a).erase b).erase t) := hS ▸ Finset.mem_insert_self x₁ {x₂}
  have hx2m : x₂ ∈ (((Finset.univ.erase a).erase b).erase t) := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx1m hx2m
  -- At least one of `s(t, x₁)` and `s(t, x₂)` is `≠ e_forb`!
  have hne_edges : s(t, x₁) ≠ s(t, x₂) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hx12 h2
    · exact hx2m.1 h1.symm
  have hex_s1 : ∃ s1 : V, s1 ≠ t ∧ s1 ≠ a ∧ s1 ≠ b ∧ (∀ e, e_forb = some e → e ≠ s(t, s1)) := by
    cases he : e_forb with
    | none => exact ⟨x₁, hx1m.1, hx1m.2.2, hx1m.2.1, fun _ h => by simp at h⟩
    | some e0 =>
      by_cases h1 : e0 = s(t, x₁)
      · refine ⟨x₂, hx2m.1, hx2m.2.2, hx2m.2.1, fun e he' => ?_⟩
        rcases Option.some.inj he' with rfl; rw [h1]; exact hne_edges
      · refine ⟨x₁, hx1m.1, hx1m.2.2, hx1m.2.1, fun e he' => ?_⟩
        rcases Option.some.inj he' with rfl; exact h1
  obtain ⟨s1, hs1t, hs1a, hs1b, hs1_forb⟩ := hex_s1
  obtain ⟨P₁, L, hcl, hP1_mem, hP1f, _, hP1_supp, hP1_edge, ht2, _, hbud⟩ :=
    k5MinusE_clean_short_path hcard5 hab hadj hs1t.symm hta htb hs1a hs1b
  refine ⟨P₁, L, hcl, hP1_mem, Or.inl hP1f, ?_, ?_, ht2, hbud⟩
  · intro hwP
    rcases hP1_supp w hwP with rfl | rfl
    · rcases hw_ab with rfl | rfl; exact hta rfl; exact htb rfl
    · rcases hw_ab with rfl | rfl; exact hs1a rfl; exact hs1b rfl
  · intro e he heP
    rw [hP1_edge, Set.mem_singleton_iff] at heP
    exact hs1_forb e he heP

/- ### 4.5 Unified `C4` Budget Lemma (`c4_budget_general`) -/

/-- Unified budget lemma for ALL `C4` lifts (normal, slack, single-merge at `u`, single-merge at `v`,
and double-merge at `u` and `v`)! -/
private lemma c4_budget_general {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hR2_u : ¬ (u ∉ B₀ ∧ Even (G.degree t₃)))
    (hR2_v : ¬ (v ∉ B₀ ∧ Even (G.degree w₃)))
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L')
    {L : List (PathPiece G)}
    (hu_le : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v,
      endCount L u = 0 ∨ (Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 ∧ endCount L u = 2))
    (hv_le : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v,
      endCount L v = 0 ∨ (Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 ∧ endCount L v = 2))
    (hz_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount L z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z) :
    let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
    let B₀' : Finset {z : V // z ≠ u ∧ z ≠ v} :=
      Finset.univ.filter (fun z =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)
    (∀ z ∈ B₀', Even (G'.degree z)) ∧
    ∀ (ht3 : t₃ ≠ u ∧ t₃ ≠ v) (hw3 : w₃ ≠ u ∧ w₃ ≠ v),
      2 * (B₀ ∩ evenSupport G L).card + B₀'.card +
        (if u ∈ B₀ ∧ Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 ∧ endCount L u = 0 then 2 else 0) +
        (if v ∈ B₀ ∧ Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 ∧ endCount L v = 0 then 2 else 0) +
        (if u ∈ B₀ ∧ Even (G.degree t₃) ∧ t₃ ∉ B₀ then 1 else 0) +
        (if v ∈ B₀ ∧ Even (G.degree w₃) ∧ w₃ ∉ B₀ then 1 else 0) ≤
      2 * (B₀' ∩ evenSupport G' L').card + B₀.card := by
  classical
  intro G' B₀'
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hdeg' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := by
    intro z hz
    have hzf := (Finset.mem_filter.mp hz).2
    have hdz := hdeg' z
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt] at hzf
      change ((G'.degree z + if z.1 = t₃ then 1 else 0) + if z.1 = w₃ then 1 else 0) = G.degree z.1 at hdz
      rw [if_pos hzt, if_neg hzw] at hdz
      obtain ⟨k, hk⟩ := hzt ▸ hzf.1
      exact ⟨k, by omega⟩
    · rw [if_neg hzt] at hzf
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw] at hzf
        change ((G'.degree z + if z.1 = t₃ then 1 else 0) + if z.1 = w₃ then 1 else 0) = G.degree z.1 at hdz
        rw [if_neg hzt, if_pos hzw] at hdz
        obtain ⟨k, hk⟩ := hzw ▸ hzf.1
        exact ⟨k, by omega⟩
      · rw [if_neg hzw] at hzf
        change ((G'.degree z + if z.1 = t₃ then 1 else 0) + if z.1 = w₃ then 1 else 0) = G.degree z.1 at hdz
        rw [if_neg hzt, if_neg hzw] at hdz
        have : G'.degree z = G.degree z.1 := by omega
        rw [this]; exact hB₀ z.1 hzf
  refine ⟨hB0'_ev, fun ht3 hw3 => ?_⟩
  -- Split `B₀` and `B₀'` into `rest` (`z ∉ {u, v, t₃, w₃}`), `{u, t₃}`-block, and `{v, w₃}`-block!
  let R : Finset V := B₀.filter (fun z => z ≠ u ∧ z ≠ v ∧ z ≠ t₃ ∧ z ≠ w₃)
  let R' : Finset {z : V // z ≠ u ∧ z ≠ v} := B₀'.filter (fun z => z.1 ≠ t₃ ∧ z.1 ≠ w₃)
  have hR_img : R'.image Subtype.val = R := by
    ext z; simp only [R, R', B₀', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨haB, hat, haw⟩, rfl⟩
      rw [if_neg hat, if_neg haw] at haB
      exact ⟨haB, a.2.1, a.2.2, hat, haw⟩
    · rintro ⟨hzB, hzu, hzv, hzt, hzw⟩
      refine ⟨⟨z, hzu, hzv⟩, ⟨?_, hzt, hzw⟩, rfl⟩
      rw [if_neg hzt, if_neg hzw]; exact hzB
  have hR_card : R'.card = R.card := by
    rw [← hR_img, Finset.card_image_of_injective _ Subtype.val_injective]
  have hRS_img : (R' ∩ evenSupport G' L').image Subtype.val = R ∩ evenSupport G L := by
    ext z; simp only [R, R', B₀', Finset.mem_image, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_evenSupport]
    constructor
    · rintro ⟨a, ⟨⟨haB, hat, haw⟩, _, ha2⟩, rfl⟩
      rw [if_neg hat, if_neg haw] at haB
      have hec := hz_ec a; rw [if_neg hat, if_neg haw] at hec
      exact ⟨⟨haB, a.2.1, a.2.2, hat, haw⟩, hB₀ a.1 haB, hec.trans ha2⟩
    · rintro ⟨⟨hzB, hzu, hzv, hzt, hzw⟩, hzE, hz2⟩
      refine ⟨⟨z, hzu, hzv⟩, ⟨⟨?_, hzt, hzw⟩, ?_, ?_⟩, rfl⟩
      · rw [if_neg hzt, if_neg hzw]; exact hzB
      · have hdz := hdeg' ⟨z, hzu, hzv⟩
        change ((G'.degree ⟨z, hzu, hzv⟩ + if z = t₃ then 1 else 0) + if z = w₃ then 1 else 0) = G.degree z at hdz
        rw [if_neg hzt, if_neg hzw] at hdz
        rw [show G'.degree ⟨z, hzu, hzv⟩ = G.degree z by omega]; exact hzE
      · have hec := hz_ec ⟨z, hzu, hzv⟩; dsimp only at hec; rw [if_neg hzt, if_neg hzw] at hec; omega
  have hRS_card : (R' ∩ evenSupport G' L').card = (R ∩ evenSupport G L).card := by
    rw [← hRS_img, Finset.card_image_of_injective _ Subtype.val_injective]
  -- Count `B₀ \ R ⊆ {u, v, t₃, w₃}` and `B₀' \ R' ⊆ {⟨t₃⟩, ⟨w₃⟩}`!
  have h4_card : ∀ (A : Finset V), (∀ z ∈ A, z = u ∨ z = v ∨ z = t₃ ∨ z = w₃) →
      A.card = (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) +
        (if t₃ ∈ A then 1 else 0) + (if w₃ ∈ A then 1 else 0) := by
    intro A hA
    have hsub : A ⊆ {u, v, t₃, w₃} := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hA z hz
    have h1 : A = ({u, v, t₃, w₃} : Finset V).filter (fun z => z ∈ A) := by
      ext z; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    conv_lhs => rw [h1]
    rw [Finset.card_filter]
    have hu_n : u ∉ ({v, t₃, w₃} : Finset V) := by simp [huv.ne, ht3.1.symm, hw3.1.symm]
    have hv_n : v ∉ ({t₃, w₃} : Finset V) := by simp [ht3.2.symm, hw3.2.symm]
    rw [Finset.sum_insert hu_n, Finset.sum_insert hv_n, Finset.sum_pair htw]
    omega
  have h2_card : ∀ (A : Finset {z : V // z ≠ u ∧ z ≠ v}), (∀ z ∈ A, z = ⟨t₃, ht3⟩ ∨ z = ⟨w₃, hw3⟩) →
      A.card = (if ⟨t₃, ht3⟩ ∈ A then 1 else 0) + (if ⟨w₃, hw3⟩ ∈ A then 1 else 0) := by
    intro A hA
    have hsub : A ⊆ {⟨t₃, ht3⟩, ⟨w₃, hw3⟩} := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hA z hz
    have h1 : A = ({⟨t₃, ht3⟩, ⟨w₃, hw3⟩} : Finset {z : V // z ≠ u ∧ z ≠ v}).filter (fun z => z ∈ A) := by
      ext z; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    conv_lhs => rw [h1]
    rw [Finset.card_filter, Finset.sum_pair (fun h => htw (congrArg Subtype.val h))]
  have hB0_split : B₀.card = R.card + (if u ∈ B₀ then 1 else 0) + (if v ∈ B₀ then 1 else 0) +
      (if t₃ ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
    have hRsub : R ⊆ B₀ := Finset.filter_subset _ _
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 := h4_card (B₀ \ R) (fun z hz => by
      have h := Finset.mem_sdiff.mp hz; simp only [R, Finset.mem_filter, not_and, not_not] at h
      by_cases h1 : z = u; exact Or.inl h1
      by_cases h2 : z = v; exact Or.inr (Or.inl h2)
      by_cases h3 : z = t₃; exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr (h.2 h.1 h1 h2 h3))))
    have hm : ∀ x ∈ ({u, v, t₃, w₃} : Finset V), x ∈ B₀ \ R ↔ x ∈ B₀ := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, R, Finset.mem_filter]
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    simp only [hm u (by simp), hm v (by simp), hm t₃ (by simp), hm w₃ (by simp)] at h2; omega
  have hS_split : (B₀ ∩ evenSupport G L).card = (R ∩ evenSupport G L).card +
      (if u ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if v ∈ B₀ ∩ evenSupport G L then 1 else 0) +
      (if t₃ ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if w₃ ∈ B₀ ∩ evenSupport G L then 1 else 0) := by
    have hRsub : R ∩ evenSupport G L ⊆ B₀ ∩ evenSupport G L :=
      Finset.inter_subset_inter_right (Finset.filter_subset _ _)
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 := h4_card ((B₀ ∩ evenSupport G L) \ (R ∩ evenSupport G L)) (fun z hz => by
      have h := Finset.mem_sdiff.mp hz
      have hzB := (Finset.mem_inter.mp h.1).1
      have hzS := (Finset.mem_inter.mp h.1).2
      simp only [R, Finset.mem_inter, Finset.mem_filter, not_and] at h
      by_cases h1 : z = u; exact Or.inl h1
      by_cases h2 : z = v; exact Or.inr (Or.inl h2)
      by_cases h3 : z = t₃; exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr (by by_contra h4; exact h.2 ⟨hzB, h1, h2, h3, h4⟩ hzS))))
    have hm : ∀ x ∈ ({u, v, t₃, w₃} : Finset V),
        x ∈ (B₀ ∩ evenSupport G L) \ (R ∩ evenSupport G L) ↔ x ∈ B₀ ∩ evenSupport G L := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, Finset.mem_inter, R, Finset.mem_filter]
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    simp only [hm u (by simp), hm v (by simp), hm t₃ (by simp), hm w₃ (by simp)] at h2; omega
  have hB0'_split : B₀'.card = R'.card + (if ⟨t₃, ht3⟩ ∈ B₀' then 1 else 0) + (if ⟨w₃, hw3⟩ ∈ B₀' then 1 else 0) := by
    have hRsub : R' ⊆ B₀' := Finset.filter_subset _ _
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 := h2_card (B₀' \ R') (fun z hz => by
      have h := Finset.mem_sdiff.mp hz; simp only [R', Finset.mem_filter, not_and, not_not] at h
      by_cases h1 : z.1 = t₃; exact Or.inl (Subtype.ext h1)
      exact Or.inr (Subtype.ext (h.2 h.1 h1)))
    have hm : ∀ x ∈ ({⟨t₃, ht3⟩, ⟨w₃, hw3⟩} : Finset {z : V // z ≠ u ∧ z ≠ v}), x ∈ B₀' \ R' ↔ x ∈ B₀' := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, R', Finset.mem_filter]
      rcases hx with rfl | rfl <;> simp
    simp only [hm ⟨t₃, ht3⟩ (by simp), hm ⟨w₃, hw3⟩ (by simp)] at h2; omega
  have hS'_split : (B₀' ∩ evenSupport G' L').card = (R' ∩ evenSupport G' L').card +
      (if ⟨t₃, ht3⟩ ∈ B₀' ∩ evenSupport G' L' then 1 else 0) +
      (if ⟨w₃, hw3⟩ ∈ B₀' ∩ evenSupport G' L' then 1 else 0) := by
    have hRsub : R' ∩ evenSupport G' L' ⊆ B₀' ∩ evenSupport G' L' :=
      Finset.inter_subset_inter_right (Finset.filter_subset _ _)
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 := h2_card ((B₀' ∩ evenSupport G' L') \ (R' ∩ evenSupport G' L')) (fun z hz => by
      have h := Finset.mem_sdiff.mp hz
      have hzB := (Finset.mem_inter.mp h.1).1
      have hzS := (Finset.mem_inter.mp h.1).2
      simp only [R', Finset.mem_inter, Finset.mem_filter, not_and] at h
      by_cases h1 : z.1 = t₃; exact Or.inl (Subtype.ext h1)
      exact Or.inr (Subtype.ext (by by_contra h2; exact h.2 ⟨hzB, h1, h2⟩ hzS)))
    have hm : ∀ x ∈ ({⟨t₃, ht3⟩, ⟨w₃, hw3⟩} : Finset {z : V // z ≠ u ∧ z ≠ v}),
        x ∈ (B₀' ∩ evenSupport G' L') \ (R' ∩ evenSupport G' L') ↔ x ∈ B₀' ∩ evenSupport G' L' := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, Finset.mem_inter, R', Finset.mem_filter]
      rcases hx with rfl | rfl <;> simp
    simp only [hm ⟨t₃, ht3⟩ (by simp), hm ⟨w₃, hw3⟩ (by simp)] at h2; omega
  -- Now prove the `u`-side inequality and `v`-side inequality INDEPENDENTLY!
  have hu_side :
      2 * ((if u ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if t₃ ∈ B₀ ∩ evenSupport G L then 1 else 0)) +
        (if ⟨t₃, ht3⟩ ∈ B₀' then 1 else 0) +
        (if u ∈ B₀ ∧ Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 ∧ endCount L u = 0 then 2 else 0) +
        (if u ∈ B₀ ∧ Even (G.degree t₃) ∧ t₃ ∉ B₀ then 1 else 0) ≤
      2 * (if ⟨t₃, ht3⟩ ∈ B₀' ∩ evenSupport G' L' then 1 else 0) +
        (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) := by
    have ht3_in_B0' : ⟨t₃, ht3⟩ ∈ B₀' ↔ Odd (G.degree t₃) ∧ u ∈ B₀ := by simp [B₀']
    by_cases ht_odd : Odd (G.degree t₃)
    · have ht_not_ev : ¬ Even (G.degree t₃) := Nat.not_even_iff_odd.mpr ht_odd
      have ht_not_B0 : t₃ ∉ B₀ := fun h => ht_not_ev (hB₀ t₃ h)
      have ht_not_S : t₃ ∉ B₀ ∩ evenSupport G L := fun h => ht_not_B0 (Finset.mem_inter.mp h).1
      have hd' : Even (G'.degree ⟨t₃, ht3⟩) := by
        have h := hdeg' ⟨t₃, ht3⟩
        change ((G'.degree ⟨t₃, ht3⟩ + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at h
        rw [if_pos rfl, if_neg htw] at h
        obtain ⟨k, hk⟩ := ht_odd; exact ⟨k, by omega⟩
      by_cases huB : u ∈ B₀
      · have htB' : ⟨t₃, ht3⟩ ∈ B₀' := ht3_in_B0'.mpr ⟨ht_odd, huB⟩
        rcases hu_le ht3 with hu0 | ⟨_, hec2, hu2⟩
        · have hu_notS : u ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
          by_cases hec2 : endCount L' ⟨t₃, ht3⟩ = 2
          · have htS' : ⟨t₃, ht3⟩ ∈ B₀' ∩ evenSupport G' L' :=
              Finset.mem_inter.mpr ⟨htB', mem_evenSupport.mpr ⟨hd', hec2⟩⟩
            simp [hu_notS, ht_not_S, htB', htS', huB, ht_odd, hec2, hu0, ht_not_ev, ht_not_B0]
          · simp [hu_notS, ht_not_S, htB', huB, ht_odd, hec2, hu0, ht_not_ev, ht_not_B0]
        · have htS' : ⟨t₃, ht3⟩ ∈ B₀' ∩ evenSupport G' L' :=
            Finset.mem_inter.mpr ⟨htB', mem_evenSupport.mpr ⟨hd', hec2⟩⟩
          simp [ht_not_S, htB', htS', huB, ht_odd, hec2, hu2, ht_not_ev, ht_not_B0]
          split_ifs <;> omega
      · have hu_notS : u ∉ B₀ ∩ evenSupport G L := fun h => huB (Finset.mem_inter.mp h).1
        have ht_notB' : ⟨t₃, ht3⟩ ∉ B₀' := fun h => huB (ht3_in_B0'.mp h).2
        simp [hu_notS, ht_not_S, ht_notB', huB, ht_not_B0]
    · have ht_ev : Even (G.degree t₃) := Nat.not_odd_iff_even.mp ht_odd
      have huB : u ∈ B₀ := by by_contra h; exact hR2_u ⟨h, ht_ev⟩
      have hu0 : endCount L u = 0 := by
        rcases hu_le ht3 with h0 | ⟨ho, _, _⟩; exact h0; exact absurd ho ht_odd
      have hu_notS : u ∉ B₀ ∩ evenSupport G L := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
      have ht_notB' : ⟨t₃, ht3⟩ ∉ B₀' := fun h => ht_odd (ht3_in_B0'.mp h).1
      by_cases htB : t₃ ∈ B₀
      · simp [hu_notS, ht_notB', huB, htB, ht_odd, ht_ev]; split_ifs <;> omega
      · have ht_notS : t₃ ∉ B₀ ∩ evenSupport G L := fun h => htB (Finset.mem_inter.mp h).1
        simp [hu_notS, ht_notS, ht_notB', huB, htB, ht_odd, ht_ev]
  have hv_side :
      2 * ((if v ∈ B₀ ∩ evenSupport G L then 1 else 0) + (if w₃ ∈ B₀ ∩ evenSupport G L then 1 else 0)) +
        (if ⟨w₃, hw3⟩ ∈ B₀' then 1 else 0) +
        (if v ∈ B₀ ∧ Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 ∧ endCount L v = 0 then 2 else 0) +
        (if v ∈ B₀ ∧ Even (G.degree w₃) ∧ w₃ ∉ B₀ then 1 else 0) ≤
      2 * (if ⟨w₃, hw3⟩ ∈ B₀' ∩ evenSupport G' L' then 1 else 0) +
        (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
    have hw3_in_B0' : ⟨w₃, hw3⟩ ∈ B₀' ↔ Odd (G.degree w₃) ∧ v ∈ B₀ := by simp [B₀', htw.symm]
    by_cases hw_odd : Odd (G.degree w₃)
    · have hw_not_ev : ¬ Even (G.degree w₃) := Nat.not_even_iff_odd.mpr hw_odd
      have hw_not_B0 : w₃ ∉ B₀ := fun h => hw_not_ev (hB₀ w₃ h)
      have hw_not_S : w₃ ∉ B₀ ∩ evenSupport G L := fun h => hw_not_B0 (Finset.mem_inter.mp h).1
      have hd' : Even (G'.degree ⟨w₃, hw3⟩) := by
        have h := hdeg' ⟨w₃, hw3⟩
        change ((G'.degree ⟨w₃, hw3⟩ + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at h
        rw [if_neg htw.symm, if_pos rfl] at h
        obtain ⟨k, hk⟩ := hw_odd; exact ⟨k, by omega⟩
      by_cases hvB : v ∈ B₀
      · have hwB' : ⟨w₃, hw3⟩ ∈ B₀' := hw3_in_B0'.mpr ⟨hw_odd, hvB⟩
        rcases hv_le hw3 with hv0 | ⟨_, hec2, hv2⟩
        · have hv_notS : v ∉ B₀ ∩ evenSupport G L := fun h => by
            have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
          by_cases hec2 : endCount L' ⟨w₃, hw3⟩ = 2
          · have hwS' : ⟨w₃, hw3⟩ ∈ B₀' ∩ evenSupport G' L' :=
              Finset.mem_inter.mpr ⟨hwB', mem_evenSupport.mpr ⟨hd', hec2⟩⟩
            simp [hv_notS, hw_not_S, hwB', hwS', hvB, hw_odd, hec2, hv0, hw_not_ev, hw_not_B0]
          · simp [hv_notS, hw_not_S, hwB', hvB, hw_odd, hec2, hv0, hw_not_ev, hw_not_B0]
        · have hwS' : ⟨w₃, hw3⟩ ∈ B₀' ∩ evenSupport G' L' :=
            Finset.mem_inter.mpr ⟨hwB', mem_evenSupport.mpr ⟨hd', hec2⟩⟩
          simp [hw_not_S, hwB', hwS', hvB, hw_odd, hec2, hv2, hw_not_ev, hw_not_B0]
          split_ifs <;> omega
      · have hv_notS : v ∉ B₀ ∩ evenSupport G L := fun h => hvB (Finset.mem_inter.mp h).1
        have hw_notB' : ⟨w₃, hw3⟩ ∉ B₀' := fun h => hvB (hw3_in_B0'.mp h).2
        simp [hv_notS, hw_not_S, hw_notB', hvB, hw_not_B0]
    · have hw_ev : Even (G.degree w₃) := Nat.not_odd_iff_even.mp hw_odd
      have hvB : v ∈ B₀ := by by_contra h; exact hR2_v ⟨h, hw_ev⟩
      have hv0 : endCount L v = 0 := by
        rcases hv_le hw3 with h0 | ⟨ho, _, _⟩; exact h0; exact absurd ho hw_odd
      have hv_notS : v ∉ B₀ ∩ evenSupport G L := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; omega
      have hw_notB' : ⟨w₃, hw3⟩ ∉ B₀' := fun h => hw_odd (hw3_in_B0'.mp h).1
      by_cases hwB : w₃ ∈ B₀
      · simp [hv_notS, hw_notB', hvB, hwB, hw_odd, hw_ev]; split_ifs <;> omega
      · have hw_notS : w₃ ∉ B₀ ∩ evenSupport G L := fun h => hwB (Finset.mem_inter.mp h).1
        simp [hv_notS, hw_notS, hw_notB', hvB, hwB, hw_odd, hw_ev]
  omega

end Erdos583.C5R2H1Bridge
