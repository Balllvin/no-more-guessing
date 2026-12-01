import C5R2H1BridgeBase2

/-! Prototype for Section 4.8B of `c5_r2_h1_bridge.lean`
(`K₅ - e` Detachments Types 5 & 6). -/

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
open scoped Classical

private lemma conn_compl_uv_e {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) {u v : V} (hu : u ∉ S) (huv : G.Adj u v)
    (hcross : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → b = u ∨ b = v) :
    (G.induce Sᶜ).Connected := by
  let R := G.induce Sᶜ
  have hreach_uv : ∀ a b : (Sᶜ : Set V), (a.1 = u ∨ a.1 = v) → (b.1 = u ∨ b.1 = v) → R.Reachable a b := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [show a = b from Subtype.ext (ha.trans hb.symm)]
    · exact (show R.Adj a b by change G.Adj a.1 b.1; rw [ha, hb]; exact huv).reachable
    · exact (show R.Adj a b by change G.Adj a.1 b.1; rw [ha, hb]; exact huv.symm).reachable
    · rw [show a = b from Subtype.ext (ha.trans hb.symm)]
  have hwalk : ∀ (k : ℕ) {a b : V} (w : G.Walk a b), w.length ≤ k →
      (ha : a ∉ S) → (hb : b ∉ S) → R.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro k; induction k with
    | zero => intro a b w hlen ha hb; cases w with | nil => exact Reachable.refl _ | cons _ _ => simp at hlen
    | succ k ih =>
      intro a b w hlen ha hb
      cases w with
      | nil => exact Reachable.refl _
      | @cons a x b hax w' =>
        simp only [Walk.length_cons] at hlen
        by_cases hx : x ∈ S
        · have ha_uv : a = u ∨ a = v := hcross x a hax.symm hx ha
          have hexit : ∀ {p q : V} (wp : G.Walk p q), p ∈ S → q ∉ S →
              ∃ c : V, ∃ hc : c ∉ S, (c = u ∨ c = v) ∧ ∃ ws : G.Walk c q, ws.length ≤ wp.length := by
            intro p q wp; induction wp with
            | nil => intro hp hq; exact absurd hp hq
            | @cons p y q hpy wp' ihp =>
              intro hp hq
              by_cases hy : y ∈ S
              · obtain ⟨c, hc, hc_uv, ws, hws⟩ := ihp hy hq; exact ⟨c, hc, hc_uv, ws, by simp; omega⟩
              · exact ⟨y, hy, hcross p y hpy hp hy, wp', by simp⟩
          obtain ⟨c, hc, hc_uv, ws, hws⟩ := hexit w' hx hb
          exact (hreach_uv ⟨a, ha⟩ ⟨c, hc⟩ ha_uv hc_uv).trans (ih ws (by omega) hc hb)
        · exact (show R.Adj ⟨a, ha⟩ ⟨x, hx⟩ from hax).reachable.trans (ih w' (by omega) hx hb)
  have : Nonempty (Sᶜ : Set V) := ⟨⟨u, hu⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨w⟩ := hconn x.1 y.1
  exact hwalk w.length w le_rfl x.2 y.2

/-- Bridge any two `Fintype (H.neighborSet x)` instances on `H.degree x` in O(1) without `whnf`. -/
private lemma degree_eq_fintype_e {W : Type*} (H : SimpleGraph W) (x : W)
    (i₁ i₂ : Fintype (H.neighborSet x)) :
    @SimpleGraph.degree W H x i₁ = @SimpleGraph.degree W H x i₂ := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma even_degree_of_eq_e {W : Type*} (H : SimpleGraph W) (x : W)
    {i₁ i₂ : Fintype (H.neighborSet x)} {k : ℕ}
    (hk : @SimpleGraph.degree W H x i₁ = k) (hev : Even k) :
    Even (@SimpleGraph.degree W H x i₂) := by
  cases Subsingleton.elim i₁ i₂; rw [hk]; exact hev

/-- Explicit 3-path clean decomposition `[P₁, P₂, P₃]` of `K₅ - s(a, b)` on `{a, b, s₀, s₁, z₀}`:
- `P₁ = s₀ - s₁` (1 edge)
- `P₂ = a - z₀ - s₁ - b - s₀` (4 edges)
- `P₃ = b - z₀ - s₀ - a - s₁` (4 edges)
Exports exact endpoints AND explicit `P₃.walk.toSubgraph.edgeSet` (so `P₃` avoids any chosen edge
by permuting `s₀, s₁, z₀`, AND `a, b` lie on distinct pieces `P₂ ≠ P₃`!). -/
private lemma k5MinusE_clean_with_Pb {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 5)
    {a b s₀ s₁ z₀ : W}
    (hab : a ≠ b) (has0 : a ≠ s₀) (has1 : a ≠ s₁) (haz0 : a ≠ z₀)
    (hbs0 : b ≠ s₀) (hbs1 : b ≠ s₁) (hbz0 : b ≠ z₀)
    (hs01 : s₀ ≠ s₁) (hs0z : s₀ ≠ z₀) (hs1z : s₁ ≠ z₀)
    (hadj : ∀ x y : W, x ≠ y → (H.Adj x y ↔ s(x, y) ≠ s(a, b))) :
    ∃ (P₁ P₂ P₃ : PathPiece H),
      PairwiseEdgeDisj [P₁, P₂, P₃] ∧
      edgeUnion [P₁, P₂, P₃] = H.edgeSet ∧
      P₁.fst = s₀ ∧ P₁.snd = s₁ ∧
      P₂.fst = a ∧ P₂.snd = s₀ ∧
      P₃.fst = b ∧ P₃.snd = s₁ ∧
      P₃.walk.toSubgraph.edgeSet = {s(b, z₀), s(z₀, s₀), s(s₀, a), s(a, s₁)} ∧
      (∀ x : W, endCount [P₁, P₂, P₃] x =
        if x = a ∨ x = b then 1 else if x = s₀ ∨ x = s₁ then 2 else 0) := by
  have hall : ∀ x : W, x = a ∨ x = b ∨ x = s₀ ∨ x = s₁ ∨ x = z₀ := by
    intro x; by_contra h; push Not at h
    have h6 : ({x, a, b, s₀, s₁, z₀} : Finset W).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]),
        Finset.card_insert_of_notMem (by simp [hab, has0, has1, haz0]),
        Finset.card_insert_of_notMem (by simp [hbs0, hbs1, hbz0]),
        Finset.card_insert_of_notMem (by simp [hs01, hs0z]), Finset.card_pair hs1z]
    have := Finset.card_le_univ ({x, a, b, s₀, s₁, z₀} : Finset W); rw [h6, hcard] at this; omega
  have hnp : ∀ p q : W, (p ≠ a ∧ p ≠ b) ∨ (q ≠ a ∧ q ≠ b) → s(p, q) ≠ s(a, b) := by
    intro p q h heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
  have e_s01 : H.Adj s₀ s₁ := (hadj _ _ hs01).mpr (hnp _ _ (Or.inl ⟨has0.symm, hbs0.symm⟩))
  have e_az0 : H.Adj a z₀ := (hadj _ _ haz0).mpr (hnp _ _ (Or.inr ⟨haz0.symm, hbz0.symm⟩))
  have e_z0s1 : H.Adj z₀ s₁ := (hadj _ _ hs1z.symm).mpr (hnp _ _ (Or.inl ⟨haz0.symm, hbz0.symm⟩))
  have e_s1b : H.Adj s₁ b := (hadj _ _ hbs1.symm).mpr (hnp _ _ (Or.inl ⟨has1.symm, hbs1.symm⟩))
  have e_bs0 : H.Adj b s₀ := (hadj _ _ hbs0).mpr (hnp _ _ (Or.inr ⟨has0.symm, hbs0.symm⟩))
  have e_bz0 : H.Adj b z₀ := (hadj _ _ hbz0).mpr (hnp _ _ (Or.inr ⟨haz0.symm, hbz0.symm⟩))
  have e_z0s0 : H.Adj z₀ s₀ := (hadj _ _ hs0z.symm).mpr (hnp _ _ (Or.inl ⟨haz0.symm, hbz0.symm⟩))
  have e_s0a : H.Adj s₀ a := (hadj _ _ has0.symm).mpr (hnp _ _ (Or.inl ⟨has0.symm, hbs0.symm⟩))
  have e_as1 : H.Adj a s₁ := (hadj _ _ has1).mpr (hnp _ _ (Or.inr ⟨has1.symm, hbs1.symm⟩))
  let w1 : H.Walk s₀ s₁ := Walk.cons e_s01 Walk.nil
  let w2 : H.Walk a s₀ := Walk.cons e_az0 (Walk.cons e_z0s1 (Walk.cons e_s1b (Walk.cons e_bs0 Walk.nil)))
  let w3 : H.Walk b s₁ := Walk.cons e_bz0 (Walk.cons e_z0s0 (Walk.cons e_s0a (Walk.cons e_as1 Walk.nil)))
  have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hs01]
  have hp2 : w2.IsPath := by rw [Walk.isPath_def]; simp [w2, haz0, has1, hab, has0, hs1z.symm, hbz0.symm, hs0z.symm, hbs1.symm, hs01.symm, hbs0]
  have hp3 : w3.IsPath := by rw [Walk.isPath_def]; simp [w3, hbz0, hbs0, hab.symm, hbs1, hs0z.symm, haz0.symm, hs1z.symm, has0.symm, hs01, has1]
  let P₁ : PathPiece H := ⟨s₀, s₁, w1, hp1, hs01⟩
  let P₂ : PathPiece H := ⟨a, s₀, w2, hp2, has0⟩
  let P₃ : PathPiece H := ⟨b, s₁, w3, hp3, hbs1⟩
  have hE1 : P₁.walk.toSubgraph.edgeSet = {s(s₀, s₁)} := by ext e; simp [P₁, w1]
  have hE2 : P₂.walk.toSubgraph.edgeSet = {s(a, z₀), s(z₀, s₁), s(s₁, b), s(b, s₀)} := by ext e; simp [P₂, w2]; tauto
  have hE3 : P₃.walk.toSubgraph.edgeSet = {s(b, z₀), s(z₀, s₀), s(s₀, a), s(a, s₁)} := by ext e; simp [P₃, w3]; tauto
  have hdisj : PairwiseEdgeDisj [P₁, P₂, P₃] := by
    have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
      rw [hE1, hE2, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    have h13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE1, hE3, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    have h23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE2, hE3, Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    exact List.Pairwise.cons (fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | h; exact h12; rcases List.mem_singleton.mp h with rfl; exact h13)
      (List.Pairwise.cons (fun Q hQ => by rcases List.mem_singleton.mp hQ with rfl; exact h23)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
  have hunion : edgeUnion [P₁, P₂, P₃] = H.edgeSet := by
    ext e; induction e using Sym2.ind with | _ p q =>
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, hE1, hE2, hE3]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | (h | h | h | h) | (h | h | h | h)) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2])
      · exact e_s01
      · exact e_s01.symm
      · exact e_az0
      · exact e_az0.symm
      · exact e_z0s1
      · exact e_z0s1.symm
      · exact e_s1b
      · exact e_s1b.symm
      · exact e_bs0
      · exact e_bs0.symm
      · exact e_bz0
      · exact e_bz0.symm
      · exact e_z0s0
      · exact e_z0s0.symm
      · exact e_s0a
      · exact e_s0a.symm
      · exact e_as1
      · exact e_as1.symm
    · intro hpq
      have hnab := (hadj p q hpq.ne).mp hpq
      rcases hall p with rfl | rfl | rfl | rfl | rfl <;> rcases hall q with rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hpq.ne
      all_goals try exact absurd rfl hnab
      all_goals try exact absurd Sym2.eq_swap hnab
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
  refine ⟨P₁, P₂, P₃, hdisj, hunion, rfl, rfl, rfl, rfl, rfl, rfl, hE3, fun x => ?_⟩
  simp only [P₁, P₂, P₃, endCount_cons_add, endCount_nil, add_zero]
  rcases hall x with h | h | h | h | h <;> rw [h] <;>
    simp [hab, has0, has1, haz0, hbs0, hbs1, hbz0, hs01, hs0z, hs1z,
      hab.symm, has0.symm, has1.symm, haz0.symm, hbs0.symm, hbs1.symm, hbz0.symm, hs01.symm, hs0z.symm, hs1z.symm]

/-- Helper for Type 5 Subcase 5b: when `Q` is a simple path in `Sᶜ` between `u` and `v`,
cover `E(K₅ - s(a, b)) ∪ {s(a, u), s(b, v)} ∪ E(Q)` with 3 pairwise edge-disjoint simple paths
`[M₁, P_A, P_B]` where:
- `M₁ = s₀ - s₁ - z₀ - a - u - [Q] - v - b` (endpoints `s₀` and `b`)
- `P_A = s₀ - z₀ - b - s₁` (endpoints `s₀` and `s₁`)
- `P_B = b - s₀ - a - s₁` (endpoints `b` and `s₁`)
Hitting ONLY `{s₀, s₁, b}` (and ZERO at `a, z₀, u, v`!). -/
private lemma k5MinusE_merge_Q_uv {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Set V} {u v a b s₀ s₁ z₀ : V}
    (hS : ∀ p : V, p ∈ S ↔ p = a ∨ p = b ∨ p = s₀ ∨ p = s₁ ∨ p = z₀)
    (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v)
    (hab : a ≠ b) (has0 : a ≠ s₀) (has1 : a ≠ s₁) (haz0 : a ≠ z₀)
    (hbs0 : b ≠ s₀) (hbs1 : b ≠ s₁) (hbz0 : b ≠ z₀)
    (hs01 : s₀ ≠ s₁) (hs0z : s₀ ≠ z₀) (hs1z : s₁ ≠ z₀)
    (hau : G.Adj a u) (hbv : G.Adj b v)
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → (p = a ∧ q = u) ∨ (p = b ∧ q = v))
    (hreal : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q → (G.Adj p q ↔ s(p, q) ≠ s(a, b)))
    (Q : PathPiece G) (hQ_ends : (Q.fst = u ∧ Q.snd = v) ∨ (Q.fst = v ∧ Q.snd = u))
    (hQ_supp : ∀ p ∈ Q.walk.support, p ∉ S) :
    ∃ (M₁ P_A P_B : PathPiece G),
      PairwiseEdgeDisj [M₁, P_A, P_B] ∧
      edgeUnion [M₁, P_A, P_B] = Q.walk.toSubgraph.edgeSet ∪ {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} ∧
      (∀ z : V, endCount [M₁, P_A, P_B] z =
        if z = s₀ ∨ z = s₁ ∨ z = b then 2 else 0) := by
  have haS : a ∈ S := (hS a).mpr (Or.inl rfl)
  have hbS : b ∈ S := (hS b).mpr (Or.inr (Or.inl rfl))
  have hs0S : s₀ ∈ S := (hS s₀).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hs1S : s₁ ∈ S := (hS s₁).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hz0S : z₀ ∈ S := (hS z₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hnp : ∀ p q : V, (p ≠ a ∧ p ≠ b) ∨ (q ≠ a ∧ q ≠ b) → s(p, q) ≠ s(a, b) := by
    intro p q h heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
  have e_s01 : G.Adj s₀ s₁ := (hreal _ _ hs0S hs1S hs01).mpr (hnp _ _ (Or.inl ⟨has0.symm, hbs0.symm⟩))
  have e_s1z0 : G.Adj s₁ z₀ := (hreal _ _ hs1S hz0S hs1z).mpr (hnp _ _ (Or.inl ⟨has1.symm, hbs1.symm⟩))
  have e_z0a : G.Adj z₀ a := (hreal _ _ hz0S haS haz0.symm).mpr (hnp _ _ (Or.inl ⟨haz0.symm, hbz0.symm⟩))
  have e_s0z0 : G.Adj s₀ z₀ := (hreal _ _ hs0S hz0S hs0z).mpr (hnp _ _ (Or.inl ⟨has0.symm, hbs0.symm⟩))
  have e_z0b : G.Adj z₀ b := (hreal _ _ hz0S hbS hbz0.symm).mpr (hnp _ _ (Or.inl ⟨haz0.symm, hbz0.symm⟩))
  have e_bs1 : G.Adj b s₁ := (hreal _ _ hbS hs1S hbs1).mpr (hnp _ _ (Or.inr ⟨has1.symm, hbs1.symm⟩))
  have e_bs0 : G.Adj b s₀ := (hreal _ _ hbS hs0S hbs0).mpr (hnp _ _ (Or.inr ⟨has0.symm, hbs0.symm⟩))
  have e_s0a : G.Adj s₀ a := (hreal _ _ hs0S haS has0.symm).mpr (hnp _ _ (Or.inl ⟨has0.symm, hbs0.symm⟩))
  have e_as1 : G.Adj a s₁ := (hreal _ _ haS hs1S has1).mpr (hnp _ _ (Or.inr ⟨has1.symm, hbs1.symm⟩))
  -- Orient `Q` as a path `wQ : G.Walk u v`
  have hwQ_ex : ∃ wQ : G.Walk u v, wQ.IsPath ∧
      wQ.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet ∧
      (∀ p ∈ wQ.support, p ∉ S) := by
    rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨h1 ▸ h2 ▸ Q.walk, ?_, ?_, ?_⟩
      · cases h1; cases h2; exact Q.isPath
      · cases h1; cases h2; rfl
      · cases h1; cases h2; exact hQ_supp
    · refine ⟨h1 ▸ h2 ▸ Q.walk.reverse, ?_, ?_, ?_⟩
      · cases h1; cases h2; exact Q.isPath.reverse
      · cases h1; cases h2; ext e; simp
      · cases h1; cases h2; intro p hp; exact hQ_supp p (by simpa [Walk.support_reverse] using hp)
  obtain ⟨wQ, hwQ_p, hwQ_e, hwQ_s⟩ := hwQ_ex
  let w_vb : G.Walk v b := Walk.cons hbv.symm Walk.nil
  let w_ub : G.Walk u b := wQ.append w_vb
  have hw_ub_p : w_ub.IsPath := by
    rw [Walk.isPath_def]
    have hndQ : wQ.support.Nodup := hwQ_p.support_nodup
    have hsupp : w_ub.support = wQ.support ++ [b] := by
      simp [w_ub, w_vb, Walk.support_append]
    rw [hsupp, List.nodup_append]
    refine ⟨hndQ, List.nodup_singleton b, fun p hp q hq heq => ?_⟩
    rw [List.mem_singleton.mp hq] at heq; exact hwQ_s p hp (heq ▸ hbS)
  let wM1 : G.Walk s₀ b := Walk.cons e_s01 (Walk.cons e_s1z0 (Walk.cons e_z0a (Walk.cons hau w_ub)))
  have hwM1_p : wM1.IsPath := by
    rw [Walk.isPath_def]
    have hnd_ub : w_ub.support.Nodup := hw_ub_p.support_nodup
    have hmem_ub : ∀ p ∈ w_ub.support, p ∉ S ∨ p = b := by
      intro p hp
      have hsupp : w_ub.support = wQ.support ++ [b] := by simp [w_ub, w_vb, Walk.support_append]
      rw [hsupp, List.mem_append, List.mem_singleton] at hp
      exact hp.imp (hwQ_s p) id
    simp only [wM1, Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨hs01, hs0z, has0.symm, fun h => (hmem_ub s₀ h).elim (fun hn => hn hs0S) hbs0.symm⟩,
      ⟨hs1z, has1.symm, fun h => (hmem_ub s₁ h).elim (fun hn => hn hs1S) hbs1.symm⟩,
      ⟨haz0.symm, fun h => (hmem_ub z₀ h).elim (fun hn => hn hz0S) hbz0.symm⟩,
      fun h => (hmem_ub a h).elim (fun hn => hn haS) hab, hnd_ub⟩
  let wPA : G.Walk s₀ s₁ := Walk.cons e_s0z0 (Walk.cons e_z0b (Walk.cons e_bs1 Walk.nil))
  let wPB : G.Walk b s₁ := Walk.cons e_bs0 (Walk.cons e_s0a (Walk.cons e_as1 Walk.nil))
  have hpPA : wPA.IsPath := by rw [Walk.isPath_def]; simp [wPA, hs0z, hbs0.symm, hs01, hbz0.symm, hs1z.symm, hbs1]
  have hpPB : wPB.IsPath := by rw [Walk.isPath_def]; simp [wPB, hbs0, hab.symm, hbs1, has0.symm, hs01, has1]
  let M₁ : PathPiece G := ⟨s₀, b, wM1, hwM1_p, hbs0.symm⟩
  let P_A : PathPiece G := ⟨s₀, s₁, wPA, hpPA, hs01⟩
  let P_B : PathPiece G := ⟨b, s₁, wPB, hpPB, hbs1⟩
  have hEM1 : M₁.walk.toSubgraph.edgeSet =
      Q.walk.toSubgraph.edgeSet ∪ {s(s₀, s₁), s(s₁, z₀), s(z₀, a), s(a, u), s(v, b)} := by
    ext e
    have h1 : w_ub.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet ∪ {s(v, b)} := by
      ext e'; simp only [w_ub, w_vb, Walk.toSubgraph_append, Subgraph.edgeSet_sup, Set.mem_union,
        ← hwQ_e, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
        Set.mem_singleton_iff]
    simp only [M₁, wM1, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
    have h2 : e ∈ w_ub.edges ↔ e ∈ Q.walk.toSubgraph.edgeSet ∪ {s(v, b)} := by
      rw [← h1]; exact (Walk.mem_edges_toSubgraph w_ub).symm
    rw [h2]; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rintro (h | h | h | h | h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hEPA : P_A.walk.toSubgraph.edgeSet = {s(s₀, z₀), s(z₀, b), s(b, s₁)} := by ext e; simp [P_A, wPA]; tauto
  have hEPB : P_B.walk.toSubgraph.edgeSet = {s(b, s₀), s(s₀, a), s(a, s₁)} := by ext e; simp [P_B, wPB]; tauto
  have hQ_disj_S : ∀ e ∈ Q.walk.toSubgraph.edgeSet, ∀ p ∈ e, p ∉ S := by
    intro e he p hp; induction e using Sym2.ind with | _ x y =>
    have hxy : s(x, y) ∈ Q.walk.edges := (Walk.mem_edges_toSubgraph Q.walk).mp he
    rcases Sym2.mem_iff.mp hp with rfl | rfl
    · exact hQ_supp _ (Walk.fst_mem_support_of_mem_edges _ hxy)
    · exact hQ_supp _ (Walk.snd_mem_support_of_mem_edges _ hxy)
  have hdisj : PairwiseEdgeDisj [M₁, P_A, P_B] := by
    have hA_disj : ∀ e ∈ P_A.walk.toSubgraph.edgeSet, e ∉ Q.walk.toSubgraph.edgeSet := by
      rw [hEPA]; rintro e (rfl | rfl | rfl) hQ
      · exact hQ_disj_S _ hQ s₀ (by simp) hs0S
      · exact hQ_disj_S _ hQ z₀ (by simp) hz0S
      · exact hQ_disj_S _ hQ b (by simp) hbS
    have hB_disj : ∀ e ∈ P_B.walk.toSubgraph.edgeSet, e ∉ Q.walk.toSubgraph.edgeSet := by
      rw [hEPB]; rintro e (rfl | rfl | rfl) hQ
      · exact hQ_disj_S _ hQ b (by simp) hbS
      · exact hQ_disj_S _ hQ s₀ (by simp) hs0S
      · exact hQ_disj_S _ hQ a (by simp) haS
    have hau_ne : a ≠ u := fun h => huS (h ▸ haS)
    have hbu_ne : b ≠ u := fun h => huS (h ▸ hbS)
    have hs0u_ne : s₀ ≠ u := fun h => huS (h ▸ hs0S)
    have hs1u_ne : s₁ ≠ u := fun h => huS (h ▸ hs1S)
    have hz0u_ne : z₀ ≠ u := fun h => huS (h ▸ hz0S)
    have hav_ne : a ≠ v := fun h => hvS (h ▸ haS)
    have hbv_ne : b ≠ v := fun h => hvS (h ▸ hbS)
    have hs0v_ne : s₀ ≠ v := fun h => hvS (h ▸ hs0S)
    have hs1v_ne : s₁ ≠ v := fun h => hvS (h ▸ hs1S)
    have hz0v_ne : z₀ ≠ v := fun h => hvS (h ▸ hz0S)
    have h12 : Disjoint M₁.walk.toSubgraph.edgeSet P_A.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e he1 he2
      rw [hEM1] at he1; rcases he1 with heQ | heS
      · exact hA_disj e he2 heQ
      · rw [hEPA] at he2; rcases heS with rfl | rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    have h13 : Disjoint M₁.walk.toSubgraph.edgeSet P_B.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e he1 he3
      rw [hEM1] at he1; rcases he1 with heQ | heS
      · exact hB_disj e he3 heQ
      · rw [hEPB] at he3; rcases heS with rfl | rfl | rfl | rfl | rfl <;> rcases he3 with h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    have h23 : Disjoint P_A.walk.toSubgraph.edgeSet P_B.walk.toSubgraph.edgeSet := by
      rw [hEPA, hEPB, Set.disjoint_left]; rintro e (rfl | rfl | rfl) (h | h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    exact List.Pairwise.cons (fun P hP => by rcases List.mem_cons.mp hP with rfl | h; exact h12; rcases List.mem_singleton.mp h with rfl; exact h13)
      (List.Pairwise.cons (fun P hP => by rcases List.mem_singleton.mp hP with rfl; exact h23)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
  have hunion : edgeUnion [M₁, P_A, P_B] = Q.walk.toSubgraph.edgeSet ∪ {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} := by
    ext e; induction e using Sym2.ind with | _ p q =>
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, hEM1, hEPA, hEPB]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ((hQ | (h | h | h | h | h)) | (h | h | h) | (h | h | h))
      · exact Or.inl hQ
      all_goals (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2])
      · exact Or.inr ⟨e_s01, s₀, by simp, hs0S⟩
      · exact Or.inr ⟨e_s01.symm, s₀, by simp, hs0S⟩
      · exact Or.inr ⟨e_s1z0, s₁, by simp, hs1S⟩
      · exact Or.inr ⟨e_s1z0.symm, s₁, by simp, hs1S⟩
      · exact Or.inr ⟨e_z0a, z₀, by simp, hz0S⟩
      · exact Or.inr ⟨e_z0a.symm, z₀, by simp, hz0S⟩
      · exact Or.inr ⟨hau, a, by simp, haS⟩
      · exact Or.inr ⟨hau.symm, a, by simp, haS⟩
      · exact Or.inr ⟨hbv.symm, b, by simp, hbS⟩
      · exact Or.inr ⟨hbv, b, by simp, hbS⟩
      · exact Or.inr ⟨e_s0z0, s₀, by simp, hs0S⟩
      · exact Or.inr ⟨e_s0z0.symm, s₀, by simp, hs0S⟩
      · exact Or.inr ⟨e_z0b, z₀, by simp, hz0S⟩
      · exact Or.inr ⟨e_z0b.symm, z₀, by simp, hz0S⟩
      · exact Or.inr ⟨e_bs1, b, by simp, hbS⟩
      · exact Or.inr ⟨e_bs1.symm, b, by simp, hbS⟩
      · exact Or.inr ⟨e_bs0, b, by simp, hbS⟩
      · exact Or.inr ⟨e_bs0.symm, b, by simp, hbS⟩
      · exact Or.inr ⟨e_s0a, s₀, by simp, hs0S⟩
      · exact Or.inr ⟨e_s0a.symm, s₀, by simp, hs0S⟩
      · exact Or.inr ⟨e_as1, a, by simp, haS⟩
      · exact Or.inr ⟨e_as1.symm, a, by simp, haS⟩
    · rintro (hQ | ⟨hpq, r, hr, hrS⟩)
      · exact Or.inl (Or.inl hQ)
      · have hmemS : p ∈ S ∨ q ∈ S := by rcases Sym2.mem_iff.mp hr with rfl | rfl; exact Or.inl hrS; exact Or.inr hrS
        by_cases hpS : p ∈ S
        · by_cases hqS : q ∈ S
          · have hnab := (hreal p q hpS hqS hpq.ne).mp hpq
            rcases (hS p).mp hpS with rfl | rfl | rfl | rfl | rfl <;> rcases (hS q).mp hqS with rfl | rfl | rfl | rfl | rfl
            all_goals try exact absurd rfl hpq.ne
            all_goals try exact absurd rfl hnab
            all_goals try exact absurd Sym2.eq_swap hnab
            · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
            · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
            · exact Or.inr (Or.inl (Or.inr (Or.inr Sym2.eq_swap)))
            · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
            · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · rcases hcross p q hpq hpS hqS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))
        · have hqS : q ∈ S := hmemS.resolve_left hpS
          rcases hcross q p hpq.symm hqS hpS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine ⟨M₁, P_A, P_B, hdisj, hunion, fun z => ?_⟩
  simp only [M₁, P_A, P_B, endCount_cons_add, endCount_nil, add_zero]
  by_cases h1 : z = s₀
  · subst h1; simp [hbs0, hs01.symm]
  by_cases h2 : z = s₁
  · subst h2; simp [hs01, hbs1]
  by_cases h3 : z = b
  · subst h3; simp [hbs0.symm, hbs1.symm]
  · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- Merge a path `PG` inside `S` ending at `a₀ ∈ S` and a path `QG` inside `Sᶜ` ending at `u₀ ∉ S`
across the bridge edge `G.Adj a₀ u₀` into a single simple path `M`. -/
private lemma merge_bridge_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Set V) {a₀ u₀ : V} (PG QG : PathPiece G)
    (hPa : PG.fst = a₀ ∨ PG.snd = a₀) (hQu : QG.fst = u₀ ∨ QG.snd = u₀)
    (hau : G.Adj a₀ u₀)
    (hPs : ∀ z ∈ PG.walk.support, z ∈ S) (hQs : ∀ z ∈ QG.walk.support, z ∉ S) :
    ∃ M : PathPiece G,
      M.walk.toSubgraph.edgeSet = PG.walk.toSubgraph.edgeSet ∪ ({s(a₀, u₀)} ∪ QG.walk.toSubgraph.edgeSet) ∧
      (∀ z : V, endCount [M] z + (if z = a₀ then 1 else 0) + (if z = u₀ then 1 else 0) =
        endCount [PG] z + endCount [QG] z) := by
  have hwP_ex : ∃ (x : V) (wP : G.Walk x a₀), wP.IsPath ∧ x ≠ a₀ ∧
      wP.toSubgraph.edgeSet = PG.walk.toSubgraph.edgeSet ∧
      (∀ z ∈ wP.support, z ∈ S) ∧
      (∀ z : V, endCount [PG] z = (if x = z then 1 else 0) + (if a₀ = z then 1 else 0)) := by
    by_cases h : PG.snd = a₀
    · refine ⟨PG.fst, h ▸ PG.walk, ?_, ?_, ?_, ?_, ?_⟩
      · cases h; exact PG.isPath
      · cases h; exact PG.ne_ends
      · cases h; rfl
      · cases h; exact hPs
      · intro z; cases h; exact endCount_singleton_eq PG z
    · have h1 : PG.fst = a₀ := hPa.resolve_right h
      refine ⟨PG.snd, h1 ▸ PG.walk.reverse, ?_, ?_, ?_, ?_, ?_⟩
      · cases h1; exact PG.isPath.reverse
      · cases h1; exact PG.ne_ends.symm
      · cases h1; ext e; simp
      · cases h1; intro z hz; exact hPs z (by simpa [Walk.support_reverse] using hz)
      · intro z; cases h1; rw [endCount_singleton_eq]; omega
  have hwQ_ex : ∃ (y : V) (wQ : G.Walk u₀ y), wQ.IsPath ∧ u₀ ≠ y ∧
      wQ.toSubgraph.edgeSet = QG.walk.toSubgraph.edgeSet ∧
      (∀ z ∈ wQ.support, z ∉ S) ∧
      (∀ z : V, endCount [QG] z = (if u₀ = z then 1 else 0) + (if y = z then 1 else 0)) := by
    by_cases h : QG.fst = u₀
    · refine ⟨QG.snd, h ▸ QG.walk, ?_, ?_, ?_, ?_, ?_⟩
      · cases h; exact QG.isPath
      · cases h; exact QG.ne_ends
      · cases h; rfl
      · cases h; exact hQs
      · intro z; cases h; exact endCount_singleton_eq QG z
    · have h1 : QG.snd = u₀ := hQu.resolve_left h
      refine ⟨QG.fst, h1 ▸ QG.walk.reverse, ?_, ?_, ?_, ?_, ?_⟩
      · cases h1; exact QG.isPath.reverse
      · cases h1; exact QG.ne_ends.symm
      · cases h1; ext e; simp
      · cases h1; intro z hz; exact hQs z (by simpa [Walk.support_reverse] using hz)
      · intro z; cases h1; rw [endCount_singleton_eq]; omega
  obtain ⟨x, wP, hwP_p, _, hwP_e, hwP_s, hwP_ec⟩ := hwP_ex
  obtain ⟨y, wQ, hwQ_p, _, hwQ_e, hwQ_s, hwQ_ec⟩ := hwQ_ex
  let wM : G.Walk x y := wP.append (Walk.cons hau wQ)
  have hxy : x ≠ y := fun h => hwQ_s y wQ.end_mem_support (h ▸ hwP_s x wP.start_mem_support)
  have hwM_p : wM.IsPath := by
    rw [Walk.isPath_def]
    have hsupp : wM.support = wP.support ++ wQ.support := by
      simp [wM, Walk.support_append, Walk.support_cons]
    rw [hsupp, List.nodup_append]
    exact ⟨hwP_p.support_nodup, hwQ_p.support_nodup, fun p hp q hq heq => hwQ_s q hq (heq ▸ hwP_s p hp)⟩
  let M : PathPiece G := ⟨x, y, wM, hwM_p, hxy⟩
  refine ⟨M, ?_, fun z => ?_⟩
  · ext e
    simp only [M, wM, Walk.toSubgraph_append, Subgraph.edgeSet_sup, Set.mem_union,
      hwP_e, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_singleton_iff]
    rw [← Walk.mem_edges_toSubgraph wQ, hwQ_e, Walk.mem_edges_toSubgraph QG.walk]
  · rw [endCount_singleton_eq, hwP_ec z, hwQ_ec z]
    change ((if x = z then 1 else 0) + (if y = z then 1 else 0)) + (if z = a₀ then 1 else 0) + (if z = u₀ then 1 else 0) = _
    by_cases h1 : z = a₀
    · subst h1; simp [hau.ne, hau.ne.symm]; omega
    by_cases h2 : z = u₀
    · subst h2; simp [hau.ne, hau.ne.symm]; omega
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Gluing + cleanliness + budget step for Type 5 detachment (`c4_k5e_detach_t3_w3`),
factored cleanly out of `bpC4Graph` context. Handles BOTH `Q_u ≠ Q_v` (2 separate merges)
and `Q_u = Q_v` (`k5MinusE_merge_Q_uv` oriented so `b ∉ B₀ ∨ v ∈ B₀`). -/
private lemma c4_k5e_detach_t3_w3_glue {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype (Sᶜ : Set V)] {u v t₃ w₃ s₀ s₁ z₀ : V}
    (hS : ∀ p : V, p ∈ S ↔ p = t₃ ∨ p = w₃ ∨ p = s₀ ∨ p = s₁ ∨ p = z₀)
    (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v)
    (htw : t₃ ≠ w₃) (hts0 : t₃ ≠ s₀) (hts1 : t₃ ≠ s₁) (htz0 : t₃ ≠ z₀)
    (hws0 : w₃ ≠ s₀) (hws1 : w₃ ≠ s₁) (hwz0 : w₃ ≠ z₀)
    (hs01 : s₀ ≠ s₁) (hs0z : s₀ ≠ z₀) (hs1z : s₁ ≠ z₀)
    (hut₃ : G.Adj u t₃) (hvw₃ : G.Adj v w₃)
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → (p = t₃ ∧ q = u) ∨ (p = w₃ ∧ q = v))
    (hreal : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q → (G.Adj p q ↔ s(p, q) ≠ s(t₃, w₃)))
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hdeg_S : ∀ p ∈ S, Even (G.degree p))
    (hR_deg : ∀ z : (Sᶜ : Set V), (G.induce Sᶜ).degree z + (if z.1 = u ∨ z.1 = v then 1 else 0) = G.degree z.1)
    {B₀ : Finset V}
    (hs0B : s₀ ∈ B₀) (hs1B : s₁ ∈ B₀) (hz0B : z₀ ∈ B₀)
    (hu_or_t3 : u ∈ B₀ ∨ t₃ ∈ B₀) (hv_or_w3 : v ∈ B₀ ∨ w₃ ∈ B₀) (hu_or_v : u ∈ B₀ ∨ v ∈ B₀)
    {B₀_R : Finset (Sᶜ : Set V)}
    (hB0_R_iff : ∀ z : (Sᶜ : Set V), z ∈ B₀_R ↔ z.1 ∈ B₀ ∧ z.1 ≠ u ∧ z.1 ≠ v)
    {L_R : List (PathPiece (G.induce Sᶜ))} (hcl_R : IsCleanDecomp (G.induce Sᶜ) L_R)
    (hbud_R : 2 * (B₀_R ∩ evenSupport (G.induce Sᶜ) L_R).card ≤ B₀_R.card) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let R := G.induce Sᶜ
  have ht3S : t₃ ∈ S := (hS t₃).mpr (Or.inl rfl)
  have hw3S : w₃ ∈ S := (hS w₃).mpr (Or.inr (Or.inl rfl))
  have hs0S : s₀ ∈ S := (hS s₀).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hs1S : s₁ ∈ S := (hS s₁).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hz0S : z₀ ∈ S := (hS z₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hR_du : R.degree ⟨u, huS⟩ = 3 := by
    have h := hR_deg ⟨u, huS⟩; change R.degree ⟨u, huS⟩ + (if u = u ∨ u = v then 1 else 0) = G.degree u at h
    simp only [true_or, ↓reduceIte] at h; omega
  have hR_dv : R.degree ⟨v, hvS⟩ = 3 := by
    have h := hR_deg ⟨v, hvS⟩; change R.degree ⟨v, hvS⟩ + (if v = u ∨ v = v then 1 else 0) = G.degree v at h
    simp only [or_true, ↓reduceIte] at h; omega
  have hR_ec_u : endCount L_R ⟨u, huS⟩ = 1 := hcl_R.2.1 ⟨u, huS⟩ (by rw [hR_du]; exact ⟨1, rfl⟩)
  have hR_ec_v : endCount L_R ⟨v, hvS⟩ = 1 := hcl_R.2.1 ⟨v, hvS⟩ (by rw [hR_dv]; exact ⟨1, rfl⟩)
  -- Common cardinality calculation for `B₀`:
  have hB0_base : B₀_R.card + 3 + (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) +
      (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) ≤ B₀.card := by
    let F_R : Finset V := B₀_R.image Subtype.val
    let F_ext : Finset V := ({s₀, s₁, z₀} : Finset V) ∪ ({u, t₃, v, w₃} : Finset V).filter (· ∈ B₀)
    have hdisj : Disjoint F_R F_ext := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨w, hw, rfl⟩
      have hiff := (hB0_R_iff w).mp hw
      simp only [F_ext, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hz2
      rcases hz2 with (rfl | rfl | rfl) | ⟨(rfl | rfl | rfl | rfl), _⟩
      · exact w.2 hs0S
      · exact w.2 hs1S
      · exact w.2 hz0S
      · exact hiff.2.1 rfl
      · exact w.2 ht3S
      · exact hiff.2.2 rfl
      · exact w.2 hw3S
    have hsub : F_R ∪ F_ext ⊆ B₀ := by
      intro z hz; rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨w, hw, rfl⟩; exact ((hB0_R_iff w).mp hw).1
      · simp only [F_ext, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hz2
        rcases hz2 with (rfl | rfl | rfl) | ⟨_, hzB⟩
        · exact hs0B
        · exact hs1B
        · exact hz0B
        · exact hzB
    have hcard_R : F_R.card = B₀_R.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hdisj2 : Disjoint ({s₀, s₁, z₀} : Finset V) (({u, t₃, v, w₃} : Finset V).filter (· ∈ B₀)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2.1 with h | h | h | h
      · exact huS (h ▸ hs0S)
      · exact hts0 h.symm
      · exact hvS (h ▸ hs0S)
      · exact hws0 h.symm
      · exact huS (h ▸ hs1S)
      · exact hts1 h.symm
      · exact hvS (h ▸ hs1S)
      · exact hws1 h.symm
      · exact huS (h ▸ hz0S)
      · exact htz0 h.symm
      · exact hvS (h ▸ hz0S)
      · exact hwz0 h.symm
    have hcard_3 : ({s₀, s₁, z₀} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hs01, hs0z]), Finset.card_pair hs1z]
    have hcard_4 : (({u, t₃, v, w₃} : Finset V).filter (· ∈ B₀)).card =
        (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) +
        (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
      have hut_ne : u ≠ t₃ := fun h => huS (h ▸ ht3S)
      have huw_ne : u ≠ w₃ := fun h => huS (h ▸ hw3S)
      have hvt_ne : v ≠ t₃ := fun h => hvS (h ▸ ht3S)
      have hvw_ne : v ≠ w₃ := fun h => hvS (h ▸ hw3S)
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      split_ifs <;> simp [huv, hut_ne, huw_ne, hvt_ne.symm, htw, hvw_ne, Finset.card_insert_of_notMem]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_R, Finset.card_union_of_disjoint hdisj2, hcard_3, hcard_4] at hle
    omega
  -- Extract `Q_u` ending at `⟨u, huS⟩` from `L_R`:
  obtain ⟨Q_u, L_R1, hQu_end, hperm1⟩ := extract_piece_ending_at (by omega : 0 < endCount L_R ⟨u, huS⟩)
  have hQu_ec_u : endCount [Q_u] ⟨u, huS⟩ = 1 := by
    rw [endCount_singleton_eq]; rcases hQu_end with h1 | h1
    · rw [if_pos h1, if_neg (h1 ▸ Q_u.ne_ends.symm)]
    · rw [if_neg (h1 ▸ Q_u.ne_ends), if_pos h1]
  have hLR1_ec_u : endCount L_R1 ⟨u, huS⟩ = 0 := by
    have h1 := perm_endCount hperm1 ⟨u, huS⟩
    rw [hR_ec_u, endCount_cons_add] at h1; rw [endCount_singleton_eq] at hQu_ec_u; omega
  by_cases hQu_v : Q_u.fst = ⟨v, hvS⟩ ∨ Q_u.snd = ⟨v, hvS⟩
  · -- **SUBCASE 5b (`Q_u = Q_v`):** single path `Q_u` between `u` and `v`!
    have hQu_ends : (Q_u.fst = ⟨u, huS⟩ ∧ Q_u.snd = ⟨v, hvS⟩) ∨ (Q_u.fst = ⟨v, hvS⟩ ∧ Q_u.snd = ⟨u, huS⟩) := by
      rcases hQu_end with h1 | h1 <;> rcases hQu_v with h2 | h2
      · exact absurd (congrArg Subtype.val (h1.symm.trans h2)) huv
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd (congrArg Subtype.val (h1.symm.trans h2)) huv
    have hLR1_ec_v : endCount L_R1 ⟨v, hvS⟩ = 0 := by
      have h1 := perm_endCount hperm1 ⟨v, hvS⟩
      have hQv : endCount [Q_u] ⟨v, hvS⟩ = 1 := by
        rw [endCount_singleton_eq]; rcases hQu_v with h | h
        · rw [if_pos h, if_neg (h ▸ Q_u.ne_ends.symm)]
        · rw [if_neg (h ▸ Q_u.ne_ends), if_pos h]
      rw [hR_ec_v, endCount_cons_add] at h1; rw [endCount_singleton_eq] at hQv; omega
    let QG := liftSubPiece Q_u
    let LR1 := L_R1.map liftSubPiece
    have hQG_ends : (QG.fst = u ∧ QG.snd = v) ∨ (QG.fst = v ∧ QG.snd = u) := by
      rcases hQu_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    have hQG_supp : ∀ p ∈ QG.walk.support, p ∉ S := fun p hp => by
      simp only [QG, liftSubPiece, PathPiece.map, Walk.support_map, List.mem_map] at hp
      rcases hp with ⟨w, _, rfl⟩; exact w.2
    have hLR_perm_disj : PairwiseEdgeDisj (Q_u :: L_R1) := perm_pairwiseEdgeDisj hperm1 hcl_R.1.1
    have hLR_perm_un : edgeUnion (Q_u :: L_R1) = R.edgeSet := (perm_edgeUnion hperm1).symm.trans hcl_R.1.2
    -- Helper to finish Subcase 5b for either orientation `(a, b) = (t₃, w₃)` or `(w₃, t₃)`:
    have finish_5b : ∀ (hit_ab : V), (hit_ab = w₃ ∨ hit_ab = t₃) →
        (∃ M₁ P_A P_B : PathPiece G,
          PairwiseEdgeDisj [M₁, P_A, P_B] ∧
          edgeUnion [M₁, P_A, P_B] = QG.walk.toSubgraph.edgeSet ∪ {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} ∧
          (∀ z : V, endCount [M₁, P_A, P_B] z = if z = s₀ ∨ z = s₁ ∨ z = hit_ab then 2 else 0)) →
        (hit_ab ∉ B₀ ∨ (hit_ab = w₃ ∧ v ∈ B₀) ∨ (hit_ab = t₃ ∧ u ∈ B₀)) →
        ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
      intro hit_ab hhit_eq ⟨M₁, P_A, P_B, hM_disj, hM_un, hM_ec⟩ hhit_ok
      let L : List (PathPiece G) := M₁ :: P_A :: P_B :: LR1
      have hLR1_disj : PairwiseEdgeDisj LR1 := by
        rw [PairwiseEdgeDisj, List.pairwise_map]
        refine (List.pairwise_cons.mp hLR_perm_disj).2.imp fun {A B} hAB => ?_
        rw [liftSubPiece_edgeSet A, liftSubPiece_edgeSet B]
        exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB
      have hQG_LR1_disj : ∀ P ∈ LR1, Disjoint QG.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
        intro P hP; rcases List.mem_map.mp hP with ⟨P', hP', rfl⟩
        rw [liftSubPiece_edgeSet Q_u, liftSubPiece_edgeSet P']
        exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective)
          ((List.pairwise_cons.mp hLR_perm_disj).1 P' hP')
      have hLR1_un : edgeUnion (QG :: LR1) = {e ∈ G.edgeSet | ∀ z ∈ e, z ∉ S} := by
        have := liftSubPiece_edgeUnion (S := Sᶜ) hLR_perm_un; simpa [QG, LR1] using this
      have hLR1_edges_Sc : ∀ P ∈ LR1, ∀ e ∈ P.walk.toSubgraph.edgeSet, ∀ z ∈ e, z ∉ S := by
        intro P hP e he z hz
        have h1 : e ∈ edgeUnion (QG :: LR1) := Set.mem_iUnion₂.mpr ⟨P, List.mem_cons_of_mem _ hP, he⟩
        rw [hLR1_un] at h1; exact h1.2 z hz
      have hM_LR1_disj : ∀ P ∈ [M₁, P_A, P_B], ∀ Q ∈ LR1, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
        intro P hP Q hQ; rw [Set.disjoint_left]; intro e heP heQ
        have h1 : e ∈ edgeUnion [M₁, P_A, P_B] := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
        rw [hM_un] at h1
        rcases h1 with heQG | ⟨_, z, hz, hzS⟩
        · exact Set.disjoint_left.mp (hQG_LR1_disj Q hQ) heQG heQ
        · exact hLR1_edges_Sc Q hQ e heQ z hz hzS
      have hdisj_L : PairwiseEdgeDisj L := by
        have h12 := (List.pairwise_cons.mp hM_disj).1 P_A List.mem_cons_self
        have h13 := (List.pairwise_cons.mp hM_disj).1 P_B (by simp)
        have h23 := (List.pairwise_cons.mp (List.pairwise_cons.mp hM_disj).2).1 P_B List.mem_cons_self
        refine List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun Q hQ => ?_) hLR1_disj))
        · rcases List.mem_cons.mp hQ with rfl | hQ'; exact h12
          rcases List.mem_cons.mp hQ' with rfl | hQ''; exact h13
          exact hM_LR1_disj M₁ (by simp) Q hQ''
        · rcases List.mem_cons.mp hQ with rfl | hQ'; exact h23
          exact hM_LR1_disj P_A (by simp) Q hQ'
        · exact hM_LR1_disj P_B (by simp) Q hQ
      have hcov_L : edgeUnion L = G.edgeSet := by
        have h1 : edgeUnion L = edgeUnion [M₁, P_A, P_B] ∪ edgeUnion LR1 := by
          rw [show edgeUnion L = _ from edgeUnion_cons M₁ (P_A :: P_B :: LR1),
            edgeUnion_cons P_A (P_B :: LR1), edgeUnion_cons P_B LR1,
            edgeUnion_cons M₁ [P_A, P_B], edgeUnion_cons P_A [P_B], edgeUnion_cons P_B [],
            edgeUnion_nil, Set.union_empty]
          simp only [Set.union_assoc]
        rw [h1, hM_un, Set.union_right_comm, ← edgeUnion_cons QG LR1, hLR1_un]
        ext e; simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (h | h); exact h.1; exact h.1
        · intro he; by_cases h : ∃ z ∈ e, z ∈ S; exact Or.inr ⟨he, h⟩; push Not at h; exact Or.inl ⟨he, h⟩
      have hec_L : ∀ z : V, endCount L z =
          (if z = s₀ ∨ z = s₁ ∨ z = hit_ab then 2 else 0) +
          (if hz : z ∉ S then endCount L_R1 ⟨z, hz⟩ else 0) := fun z => by
        have h1 : endCount L z = endCount [M₁, P_A, P_B] z + endCount LR1 z := by
          simp only [L, endCount_cons_add, endCount_nil, add_zero]; omega
        rw [h1, hM_ec z, liftSubPiece_endCount (S := Sᶜ) L_R1 z]; rfl
      have hhitS : hit_ab ∈ S := hhit_eq.elim (fun h => h ▸ hw3S) (fun h => h ▸ ht3S)
      have hec_S : ∀ z ∈ S, endCount L z = if z = s₀ ∨ z = s₁ ∨ z = hit_ab then 2 else 0 := by
        intro z hzS; rw [hec_L z, dif_neg (by push Not; exact hzS), add_zero]
      have hec_Sc : ∀ z : (Sᶜ : Set V), endCount L z.1 = if z.1 = u ∨ z.1 = v then 0 else endCount L_R z := by
        intro z
        have hnot3 : ¬(z.1 = s₀ ∨ z.1 = s₁ ∨ z.1 = hit_ab) := by
          rintro (rfl | rfl | rfl); exact z.2 hs0S; exact z.2 hs1S; exact z.2 hhitS
        rw [hec_L z.1, if_neg hnot3, zero_add, dif_pos (show z.1 ∉ S from z.2),
          show (⟨z.1, show z.1 ∉ S from z.2⟩ : (Sᶜ : Set V)) = z from Subtype.ext rfl]
        by_cases huv_z : z.1 = u ∨ z.1 = v
        · rw [if_pos huv_z]; rcases huv_z with h | h
          · rw [show z = ⟨u, huS⟩ from Subtype.ext h]; exact hLR1_ec_u
          · rw [show z = ⟨v, hvS⟩ from Subtype.ext h]; exact hLR1_ec_v
        · rw [if_neg huv_z]
          have hp := perm_endCount hperm1 z
          rw [endCount_cons_add] at hp
          have hQ0 : (if Q_u.fst = z then 1 else 0) + (if Q_u.snd = z then 1 else 0) = 0 := by
            rcases hQu_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            · rw [h1, h2]
              have hne1 : (⟨u, huS⟩ : (Sᶜ : Set V)) ≠ z := fun h => huv_z (Or.inl (congrArg Subtype.val h).symm)
              have hne2 : (⟨v, hvS⟩ : (Sᶜ : Set V)) ≠ z := fun h => huv_z (Or.inr (congrArg Subtype.val h).symm)
              simp [hne1, hne2]
          omega
      have hcl : IsCleanDecomp G L := by
        refine ⟨⟨hdisj_L, hcov_L⟩, ?_, ?_⟩
        · intro z hz; by_cases hzS : z ∈ S
          · exact absurd (hdeg_S z hzS) (Nat.not_even_iff_odd.mpr hz)
          · have hnuv : ¬(z = u ∨ z = v) := by
              rintro (rfl | rfl)
              · rw [hdeg_u] at hz; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
              · rw [hdeg_v] at hz; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
            rw [hec_Sc ⟨z, hzS⟩, if_neg hnuv]
            have hd := hR_deg ⟨z, hzS⟩; rw [if_neg hnuv, add_zero] at hd
            exact hcl_R.2.1 ⟨z, hzS⟩ (by rw [hd]; exact hz)
        · intro z hz; by_cases hzS : z ∈ S
          · rw [hec_S z hzS]; split_ifs; exact Or.inr rfl; exact Or.inl rfl
          · rw [hec_Sc ⟨z, hzS⟩]; by_cases huv_z : z = u ∨ z = v
            · rw [if_pos huv_z]; exact Or.inl rfl
            · rw [if_neg huv_z]
              have hd := hR_deg ⟨z, hzS⟩; rw [if_neg huv_z, add_zero] at hd
              exact hcl_R.2.2 ⟨z, hzS⟩ (by rw [hd]; exact hz)
      have hS_le : (B₀ ∩ evenSupport G L).card ≤ (B₀_R ∩ evenSupport R L_R).card + 2 + (if hit_ab ∈ B₀ then 1 else 0) := by
        let extra : Finset V := ({s₀, s₁} : Finset V) ∪ (if hit_ab ∈ B₀ then {hit_ab} else ∅)
        have hsub : B₀ ∩ evenSupport G L ⊆ extra ∪ (B₀_R ∩ evenSupport R L_R).image Subtype.val := by
          intro z hz
          have ⟨hzB, hzS_G⟩ := Finset.mem_inter.mp hz; have ⟨hzE, hz2⟩ := mem_evenSupport.mp hzS_G
          rw [Finset.mem_union]
          by_cases hzS : z ∈ S
          · left; rw [hec_S z hzS] at hz2
            by_cases h3 : z = s₀ ∨ z = s₁ ∨ z = hit_ab
            · rcases h3 with rfl | rfl | rfl
              · simp [extra]
              · simp [extra]
              · simp [extra, hzB]
            · rw [if_neg h3] at hz2; omega
          · right
            have hnuv : ¬(z = u ∨ z = v) := by
              intro h; have h1 := hec_Sc ⟨z, hzS⟩; change endCount L z = _ at h1; rw [if_pos h] at h1; omega
            rw [Finset.mem_image]
            refine ⟨⟨z, hzS⟩, Finset.mem_inter.mpr ⟨(hB0_R_iff ⟨z, hzS⟩).mpr ⟨hzB, (not_or.mp hnuv).1, (not_or.mp hnuv).2⟩,
              mem_evenSupport.mpr ⟨?_, ?_⟩⟩, rfl⟩
            · have hd := hR_deg ⟨z, hzS⟩; rw [if_neg hnuv, add_zero] at hd; rw [hd]; exact hzE
            · have h1 := hec_Sc ⟨z, hzS⟩; change endCount L z = _ at h1; rw [if_neg hnuv] at h1; omega
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le extra ((B₀_R ∩ evenSupport R L_R).image Subtype.val)
        have h3 : extra.card ≤ 2 + (if hit_ab ∈ B₀ then 1 else 0) := by
          dsimp only [extra]
          have h3a := Finset.card_union_le ({s₀, s₁} : Finset V) (if hit_ab ∈ B₀ then {hit_ab} else ∅)
          rw [Finset.card_pair hs01] at h3a
          split_ifs at h3a ⊢ <;> simp at h3a ⊢ <;> omega
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at h2; omega
      have harith : 2 * (2 + if hit_ab ∈ B₀ then 1 else 0) ≤
          3 + (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) +
          (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
        rcases hhit_ok with hnot | ⟨rfl, hvB⟩ | ⟨rfl, huB⟩
        · rw [if_neg hnot]
          rcases hu_or_t3 with h1 | h1 <;> rcases hv_or_w3 with h2 | h2 <;> simp [h1, h2] <;> split_ifs <;> omega
        · rcases hu_or_t3 with h1 | h1 <;> simp [hvB, h1] <;> split_ifs <;> omega
        · rcases hv_or_w3 with h2 | h2 <;> simp [huB, h2] <;> split_ifs <;> omega
      change 2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card at hbud_R
      exact ⟨L, hcl, by omega⟩
    by_cases hw3_ok : w₃ ∉ B₀ ∨ v ∈ B₀
    · refine finish_5b w₃ (Or.inl rfl)
        (k5MinusE_merge_Q_uv hS huS hvS huv htw hts0 hts1 htz0 hws0 hws1 hwz0 hs01 hs0z hs1z
          hut₃.symm hvw₃.symm hcross hreal QG hQG_ends hQG_supp) ?_
      rcases hw3_ok with h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    · push Not at hw3_ok
      have huB : u ∈ B₀ := hu_or_v.resolve_right hw3_ok.2
      have hS_sw : ∀ p : V, p ∈ S ↔ p = w₃ ∨ p = t₃ ∨ p = s₀ ∨ p = s₁ ∨ p = z₀ := fun p =>
        ⟨fun h => by rcases (hS p).mp h with h1 | h1 | h1; exact Or.inr (Or.inl h1); exact Or.inl h1; exact Or.inr (Or.inr h1),
         fun h => (hS p).mpr (by rcases h with h1 | h1 | h1; exact Or.inr (Or.inl h1); exact Or.inl h1; exact Or.inr (Or.inr h1))⟩
      have hcross_sw : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → (p = w₃ ∧ q = v) ∨ (p = t₃ ∧ q = u) :=
        fun p q hpq hpS hqS => (hcross p q hpq hpS hqS).symm
      have hreal_sw : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q → (G.Adj p q ↔ s(p, q) ≠ s(w₃, t₃)) :=
        fun p q hpS hqS hpq => by rw [Sym2.eq_swap (a := w₃) (b := t₃)]; exact hreal p q hpS hqS hpq
      refine finish_5b t₃ (Or.inr rfl)
        (k5MinusE_merge_Q_uv hS_sw hvS huS huv.symm htw.symm hws0 hws1 hwz0 hts0 hts1 htz0 hs01 hs0z hs1z
          hvw₃.symm hut₃.symm hcross_sw hreal_sw QG hQG_ends.symm hQG_supp)
        (Or.inr (Or.inr ⟨rfl, huB⟩))
  · -- **SUBCASE 5a (`Q_u ≠ Q_v`):** extract `Q_v` from `L_R1`, merge `P₂ + t₃-u + Q_u` and `P₃ + w₃-v + Q_v`!
    have hQu_ec_v : endCount [Q_u] ⟨v, hvS⟩ = 0 := by
      push Not at hQu_v; rw [endCount_singleton_eq, if_neg hQu_v.1, if_neg hQu_v.2]
    have hLR1_ec_v : endCount L_R1 ⟨v, hvS⟩ = 1 := by
      have h1 := perm_endCount hperm1 ⟨v, hvS⟩
      rw [hR_ec_v, endCount_cons_add] at h1; rw [endCount_singleton_eq] at hQu_ec_v; omega
    obtain ⟨Q_v, L_R2, hQv_end, hperm2⟩ := extract_piece_ending_at (by omega : 0 < endCount L_R1 ⟨v, hvS⟩)
    have hperm12 : L_R.Perm (Q_u :: Q_v :: L_R2) := hperm1.trans (hperm2.cons Q_u)
    have hQv_ec_v : endCount [Q_v] ⟨v, hvS⟩ = 1 := by
      rw [endCount_singleton_eq]; rcases hQv_end with h | h
      · rw [if_pos h, if_neg (h ▸ Q_v.ne_ends.symm)]
      · rw [if_neg (h ▸ Q_v.ne_ends), if_pos h]
    have hLR2_ec_v : endCount L_R2 ⟨v, hvS⟩ = 0 := by
      have h1 := perm_endCount hperm2 ⟨v, hvS⟩
      rw [hLR1_ec_v, endCount_cons_add] at h1; rw [endCount_singleton_eq] at hQv_ec_v; omega
    have hLR2_ec_u : endCount L_R2 ⟨u, huS⟩ = 0 := by
      have h1 := perm_endCount hperm2 ⟨u, huS⟩; rw [hLR1_ec_u, endCount_cons_add] at h1; omega
    have hQv_ec_u : endCount [Q_v] ⟨u, huS⟩ = 0 := by
      have h1 := perm_endCount hperm2 ⟨u, huS⟩; rw [hLR1_ec_u, endCount_cons_add] at h1
      rw [endCount_singleton_eq]; omega
    -- Build `[P₁, P₂, P₃]` on `G.induce S` via `k5MinusE_clean_with_Pb`
    have hcard_S : Fintype.card (S : Set V) = 5 := by
      have h5 : (Finset.univ : Finset (S : Set V)) =
          {⟨t₃, ht3S⟩, ⟨w₃, hw3S⟩, ⟨s₀, hs0S⟩, ⟨s₁, hs1S⟩, ⟨z₀, hz0S⟩} := by
        ext ⟨p, hpS⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact (hS p).mp hpS
      rw [← Finset.card_univ, h5,
        Finset.card_insert_of_notMem (by simp [htw, hts0, hts1, htz0]),
        Finset.card_insert_of_notMem (by simp [hws0, hws1, hwz0]),
        Finset.card_insert_of_notMem (by simp [hs01, hs0z]),
        Finset.card_pair (show (⟨s₁, hs1S⟩ : (S : Set V)) ≠ ⟨z₀, hz0S⟩ from fun h => hs1z (congrArg Subtype.val h))]
    have hadj_S : ∀ x y : (S : Set V), x ≠ y → ((G.induce S).Adj x y ↔ s(x, y) ≠ s(⟨t₃, ht3S⟩, ⟨w₃, hw3S⟩)) := by
      intro x y hxy
      change G.Adj x.1 y.1 ↔ _
      rw [hreal x.1 y.1 x.2 y.2 (fun h => hxy (Subtype.ext h))]
      constructor <;> (intro h heq; apply h; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
    obtain ⟨P₁, P₂, P₃, hP_disj, hP_un, hP1f, hP1s, hP2f, hP2s, hP3f, hP3s, _, hP_ec⟩ :=
      k5MinusE_clean_with_Pb (a := (⟨t₃, ht3S⟩ : (S : Set V))) (b := ⟨w₃, hw3S⟩)
        (s₀ := ⟨s₀, hs0S⟩) (s₁ := ⟨s₁, hs1S⟩) (z₀ := ⟨z₀, hz0S⟩) hcard_S
        (fun h => htw (congrArg Subtype.val h)) (fun h => hts0 (congrArg Subtype.val h))
        (fun h => hts1 (congrArg Subtype.val h)) (fun h => htz0 (congrArg Subtype.val h))
        (fun h => hws0 (congrArg Subtype.val h)) (fun h => hws1 (congrArg Subtype.val h))
        (fun h => hwz0 (congrArg Subtype.val h)) (fun h => hs01 (congrArg Subtype.val h))
        (fun h => hs0z (congrArg Subtype.val h)) (fun h => hs1z (congrArg Subtype.val h))
        hadj_S
    let P₁G := liftSubPiece P₁; let P₂G := liftSubPiece P₂; let P₃G := liftSubPiece P₃
    let Q_uG := liftSubPiece Q_u; let Q_vG := liftSubPiece Q_v; let LR2 := L_R2.map liftSubPiece
    have hP2G_end : P₂G.fst = t₃ ∨ P₂G.snd = t₃ := Or.inl (congrArg Subtype.val hP2f)
    have hP3G_end : P₃G.fst = w₃ ∨ P₃G.snd = w₃ := Or.inl (congrArg Subtype.val hP3f)
    have hQuG_end : Q_uG.fst = u ∨ Q_uG.snd = u := by rcases hQu_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
    have hQvG_end : Q_vG.fst = v ∨ Q_vG.snd = v := by rcases hQv_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
    have hP_supp : ∀ (P : PathPiece (G.induce S)), ∀ z ∈ (liftSubPiece P).walk.support, z ∈ S := fun P z hz => by
      simp only [liftSubPiece, PathPiece.map, Walk.support_map, List.mem_map] at hz; rcases hz with ⟨w, _, rfl⟩; exact w.2
    have hQ_supp : ∀ (Q : PathPiece R), ∀ z ∈ (liftSubPiece Q).walk.support, z ∉ S := fun Q z hz => by
      simp only [liftSubPiece, PathPiece.map, Walk.support_map, List.mem_map] at hz; rcases hz with ⟨w, _, rfl⟩; exact w.2
    obtain ⟨M₁, hM1_e, hM1_ec⟩ := merge_bridge_edge S P₂G Q_uG hP2G_end hQuG_end hut₃.symm (hP_supp P₂) (hQ_supp Q_u)
    obtain ⟨M₂, hM2_e, hM2_ec⟩ := merge_bridge_edge S P₃G Q_vG hP3G_end hQvG_end hvw₃.symm (hP_supp P₃) (hQ_supp Q_v)
    let L : List (PathPiece G) := M₁ :: M₂ :: P₁G :: LR2
    have hPG_disj : PairwiseEdgeDisj [P₁G, P₂G, P₃G] := by
      have hmap : ([P₁, P₂, P₃].map liftSubPiece) = [P₁G, P₂G, P₃G] := rfl
      rw [← hmap, PairwiseEdgeDisj, List.pairwise_map]
      refine hP_disj.imp fun {A B} hAB => ?_
      rw [liftSubPiece_edgeSet A, liftSubPiece_edgeSet B]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB
    have hPG_un : edgeUnion [P₁G, P₂G, P₃G] = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := by
      have := liftSubPiece_edgeUnion (S := S) hP_un; simpa [P₁G, P₂G, P₃G] using this
    have hQG_disj : PairwiseEdgeDisj (Q_uG :: Q_vG :: LR2) := by
      have h1 : PairwiseEdgeDisj (Q_u :: Q_v :: L_R2) := perm_pairwiseEdgeDisj hperm12 hcl_R.1.1
      have hmap : ((Q_u :: Q_v :: L_R2).map liftSubPiece) = Q_uG :: Q_vG :: LR2 := rfl
      rw [← hmap, PairwiseEdgeDisj, List.pairwise_map]
      refine h1.imp fun {A B} hAB => ?_
      rw [liftSubPiece_edgeSet A, liftSubPiece_edgeSet B]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB
    have hQG_un : edgeUnion (Q_uG :: Q_vG :: LR2) = {e ∈ G.edgeSet | ∀ z ∈ e, z ∉ S} := by
      have h1 : edgeUnion (Q_u :: Q_v :: L_R2) = R.edgeSet := (perm_edgeUnion hperm12).symm.trans hcl_R.1.2
      have := liftSubPiece_edgeUnion (S := Sᶜ) h1; simpa [Q_uG, Q_vG, LR2] using this
    have hPQ_disj : ∀ P ∈ [P₁G, P₂G, P₃G], ∀ Q ∈ (Q_uG :: Q_vG :: LR2),
        Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro P hP Q hQ; rw [Set.disjoint_left]; intro e heP heQ
      have h1 : e ∈ edgeUnion [P₁G, P₂G, P₃G] := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
      have h2 : e ∈ edgeUnion (Q_uG :: Q_vG :: LR2) := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hPG_un] at h1; rw [hQG_un] at h2
      induction e using Sym2.ind with | _ p q => exact h2.2 p (by simp) (h1.2 p (by simp))
    have hbridge_not_S : ∀ {a₀ u₀ : V}, a₀ ∈ S → u₀ ∉ S → ∀ P ∈ [P₁G, P₂G, P₃G],
        Disjoint ({s(a₀, u₀)} : Set (Sym2 V)) P.walk.toSubgraph.edgeSet := by
      intro a₀ u₀ _ hu₀ P hP; rw [Set.disjoint_left]; rintro e rfl heP
      have h1 : s(a₀, u₀) ∈ edgeUnion [P₁G, P₂G, P₃G] := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
      rw [hPG_un] at h1; exact hu₀ (h1.2 u₀ (by simp))
    have hbridge_not_Sc : ∀ {a₀ u₀ : V}, a₀ ∈ S → u₀ ∉ S → ∀ Q ∈ (Q_uG :: Q_vG :: LR2),
        Disjoint ({s(a₀, u₀)} : Set (Sym2 V)) Q.walk.toSubgraph.edgeSet := by
      intro a₀ u₀ ha₀ _ Q hQ; rw [Set.disjoint_left]; rintro e rfl heQ
      have h1 : s(a₀, u₀) ∈ edgeUnion (Q_uG :: Q_vG :: LR2) := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [hQG_un] at h1; exact h1.2 a₀ (by simp) ha₀
    have hbridges_ne : Disjoint ({s(t₃, u)} : Set (Sym2 V)) ({s(w₃, v)} : Set (Sym2 V)) := by
      rw [Set.disjoint_left]; rintro e rfl h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact htw h1
      · exact hvS (h1 ▸ ht3S)
    have hdisj_L : PairwiseEdgeDisj L := by
      have hP12 := (List.pairwise_cons.mp hPG_disj).1 P₂G List.mem_cons_self
      have hP13 := (List.pairwise_cons.mp hPG_disj).1 P₃G (by simp)
      have hP23 := (List.pairwise_cons.mp (List.pairwise_cons.mp hPG_disj).2).1 P₃G List.mem_cons_self
      have hQuv := (List.pairwise_cons.mp hQG_disj).1 Q_vG List.mem_cons_self
      have hQur := fun Q hQ => (List.pairwise_cons.mp hQG_disj).1 Q (List.mem_cons_of_mem _ hQ)
      have hQvr := (List.pairwise_cons.mp (List.pairwise_cons.mp hQG_disj).2).1
      have hrr := (List.pairwise_cons.mp (List.pairwise_cons.mp hQG_disj).2).2
      refine List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun Q hQ => ?_) hrr))
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · rw [hM1_e, hM2_e]
          refine (hP23.union_right ((hbridge_not_S hw3S hvS P₂G (by simp)).symm.union_right (hPQ_disj P₂G (by simp) Q_vG (by simp)))).union_left ?_
          refine ((hbridge_not_S ht3S huS P₃G (by simp)).union_right (hbridges_ne.union_right (hbridge_not_Sc ht3S huS Q_vG (by simp)))).union_left ?_
          exact (hPQ_disj P₃G (by simp) Q_uG (by simp)).symm.union_right ((hbridge_not_Sc hw3S hvS Q_uG (by simp)).symm.union_right hQuv)
        · rcases List.mem_cons.mp hQ' with rfl | hQ''
          · rw [hM1_e]
            exact hP12.symm.union_left ((hbridge_not_S ht3S huS P₁G (by simp)).union_left (hPQ_disj P₁G (by simp) Q_uG (by simp)).symm)
          · rw [hM1_e]
            exact (hPQ_disj P₂G (by simp) Q (by simp [hQ''])).union_left
              ((hbridge_not_Sc ht3S huS Q (by simp [hQ''])).union_left (hQur Q hQ''))
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · rw [hM2_e]
          exact hP13.symm.union_left ((hbridge_not_S hw3S hvS P₁G (by simp)).union_left (hPQ_disj P₁G (by simp) Q_vG (by simp)).symm)
        · rw [hM2_e]
          exact (hPQ_disj P₃G (by simp) Q (by simp [hQ'])).union_left
            ((hbridge_not_Sc hw3S hvS Q (by simp [hQ'])).union_left (hQvr Q hQ'))
      · exact hPQ_disj P₁G (by simp) Q (by simp [hQ])
    have hcov_L : edgeUnion L = G.edgeSet := by
      have h1 : edgeUnion L = edgeUnion [P₁G, P₂G, P₃G] ∪ edgeUnion (Q_uG :: Q_vG :: LR2) ∪ {s(t₃, u), s(w₃, v)} := by
        rw [show edgeUnion L = _ from edgeUnion_cons M₁ (M₂ :: P₁G :: LR2),
          edgeUnion_cons M₂ (P₁G :: LR2), edgeUnion_cons P₁G LR2, hM1_e, hM2_e,
          edgeUnion_cons P₁G [P₂G, P₃G], edgeUnion_cons P₂G [P₃G], edgeUnion_cons P₃G [], edgeUnion_nil, Set.union_empty,
          edgeUnion_cons Q_uG (Q_vG :: LR2), edgeUnion_cons Q_vG LR2]
        ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((h | h | h) | (h | h | h) | h | h)
          · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · rintro (((h | h | h) | (h | h | h)) | (h | h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      rw [h1, hPG_un, hQG_un]; ext e; induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ((h | h) | (h | h))
        · exact h.1
        · exact h.1
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₃.symm; exact hut₃
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₃.symm; exact hvw₃
      · intro hpq
        by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
        · exact Or.inl (Or.inl ⟨hpq, fun r hr => by rcases Sym2.mem_iff.mp hr with rfl | rfl; exact hpS; exact hqS⟩)
        · rcases hcross p q hpq hpS hqS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rcases hcross q p hpq.symm hqS hpS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inl (Or.inr ⟨hpq, fun r hr => by rcases Sym2.mem_iff.mp hr with rfl | rfl; exact hpS; exact hqS⟩)
    have hec_L : ∀ z : V, endCount L z + (if z = t₃ then 1 else 0) + (if z = u then 1 else 0) +
        (if z = w₃ then 1 else 0) + (if z = v then 1 else 0) =
        endCount [P₁G, P₂G, P₃G] z + endCount (Q_uG :: Q_vG :: LR2) z := fun z => by
      have h1 := hM1_ec z; have h2 := hM2_ec z
      rw [endCount_singleton_eq, endCount_singleton_eq, endCount_singleton_eq] at h1 h2
      simp only [L, endCount_cons_add, endCount_nil, add_zero]
      omega
    have hec_PG_lift : ∀ z : V, endCount [P₁G, P₂G, P₃G] z =
        if hz : z ∈ S then endCount [P₁, P₂, P₃] ⟨z, hz⟩ else 0 := by
      intro z; have := liftSubPiece_endCount (S := S) [P₁, P₂, P₃] z
      simpa [P₁G, P₂G, P₃G] using this
    have hec_QG_lift : ∀ z : V, endCount (Q_uG :: Q_vG :: LR2) z =
        if hz : z ∉ S then endCount L_R ⟨z, hz⟩ else 0 := by
      intro z; have := liftSubPiece_endCount (S := Sᶜ) (Q_u :: Q_v :: L_R2) z
      rw [show endCount (Q_uG :: Q_vG :: LR2) z = endCount ((Q_u :: Q_v :: L_R2).map liftSubPiece) z from rfl, this]
      by_cases hz : z ∉ S
      · rw [dif_pos (show z ∈ Sᶜ from hz), dif_pos hz]
        exact (perm_endCount hperm12 ⟨z, hz⟩).symm
      · rw [dif_neg (show z ∉ Sᶜ from hz), dif_neg hz]
    have hec_S : ∀ z ∈ S, endCount L z = if z = s₀ ∨ z = s₁ then 2 else 0 := by
      intro z hzS
      have h1 := hec_L z
      rw [hec_PG_lift z, dif_pos hzS, hec_QG_lift z, dif_neg (by push Not; exact hzS), add_zero, hP_ec ⟨z, hzS⟩] at h1
      have hzu : z ≠ u := fun h => huS (h ▸ hzS)
      have hzv : z ≠ v := fun h => hvS (h ▸ hzS)
      rw [if_neg hzu, if_neg hzv] at h1
      rcases (hS z).mp hzS with rfl | rfl | rfl | rfl | rfl
      · simp [htw, hts0, hts1] at h1 ⊢; omega
      · simp [htw.symm, hws0, hws1] at h1 ⊢; omega
      · simp [hts0.symm, hws0.symm] at h1 ⊢; omega
      · simp [hts1.symm, hws1.symm] at h1 ⊢; omega
      · simp [htz0.symm, hwz0.symm, hs0z.symm, hs1z.symm] at h1 ⊢; omega
    have hec_Sc : ∀ z : (Sᶜ : Set V), endCount L z.1 = if z.1 = u ∨ z.1 = v then 0 else endCount L_R z := by
      intro z
      have h1 := hec_L z.1
      rw [hec_PG_lift z.1, dif_neg z.2, zero_add, hec_QG_lift z.1, dif_pos (show z.1 ∉ S from z.2),
        show (⟨z.1, show z.1 ∉ S from z.2⟩ : (Sᶜ : Set V)) = z from Subtype.ext rfl] at h1
      have hzt : z.1 ≠ t₃ := fun h => z.2 (h ▸ ht3S)
      have hzw : z.1 ≠ w₃ := fun h => z.2 (h ▸ hw3S)
      rw [if_neg hzt, if_neg hzw] at h1
      by_cases hzu : z.1 = u
      · rw [if_pos hzu, if_neg (hzu ▸ huv), show z = ⟨u, huS⟩ from Subtype.ext hzu, hR_ec_u] at h1
        dsimp only at h1; rw [hzu, if_pos (Or.inl rfl)]; omega
      by_cases hzv : z.1 = v
      · rw [if_neg hzu, if_pos hzv, show z = ⟨v, hvS⟩ from Subtype.ext hzv, hR_ec_v] at h1
        dsimp only at h1; rw [hzv, if_pos (Or.inr rfl)]; omega
      · rw [if_neg hzu, if_neg hzv] at h1; rw [if_neg (not_or.mpr ⟨hzu, hzv⟩)]; omega
    have hcl : IsCleanDecomp G L := by
      refine ⟨⟨hdisj_L, hcov_L⟩, ?_, ?_⟩
      · intro z hz; by_cases hzS : z ∈ S
        · exact absurd (hdeg_S z hzS) (Nat.not_even_iff_odd.mpr hz)
        · have hnuv : ¬(z = u ∨ z = v) := by
            rintro (rfl | rfl)
            · rw [hdeg_u] at hz; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
            · rw [hdeg_v] at hz; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
          rw [hec_Sc ⟨z, hzS⟩, if_neg hnuv]
          have hd := hR_deg ⟨z, hzS⟩; rw [if_neg hnuv, add_zero] at hd
          exact hcl_R.2.1 ⟨z, hzS⟩ (by rw [hd]; exact hz)
      · intro z hz; by_cases hzS : z ∈ S
        · rw [hec_S z hzS]; split_ifs; exact Or.inr rfl; exact Or.inl rfl
        · rw [hec_Sc ⟨z, hzS⟩]; by_cases huv_z : z = u ∨ z = v
          · rw [if_pos huv_z]; exact Or.inl rfl
          · rw [if_neg huv_z]
            have hd := hR_deg ⟨z, hzS⟩; rw [if_neg huv_z, add_zero] at hd
            exact hcl_R.2.2 ⟨z, hzS⟩ (by rw [hd]; exact hz)
    have hS_le : (B₀ ∩ evenSupport G L).card ≤ (B₀_R ∩ evenSupport R L_R).card + 2 := by
      have hsub : B₀ ∩ evenSupport G L ⊆ ({s₀, s₁} : Finset V) ∪ (B₀_R ∩ evenSupport R L_R).image Subtype.val := by
        intro z hz
        have ⟨hzB, hzS_G⟩ := Finset.mem_inter.mp hz; have ⟨hzE, hz2⟩ := mem_evenSupport.mp hzS_G
        rw [Finset.mem_union]
        by_cases hzS : z ∈ S
        · left; rw [hec_S z hzS] at hz2
          by_cases h2 : z = s₀ ∨ z = s₁
          · rcases h2 with rfl | rfl <;> simp
          · rw [if_neg h2] at hz2; omega
        · right
          have hnuv : ¬(z = u ∨ z = v) := by
            intro h; have h1 := hec_Sc ⟨z, hzS⟩; change endCount L z = _ at h1; rw [if_pos h] at h1; omega
          rw [Finset.mem_image]
          refine ⟨⟨z, hzS⟩, Finset.mem_inter.mpr ⟨(hB0_R_iff ⟨z, hzS⟩).mpr ⟨hzB, (not_or.mp hnuv).1, (not_or.mp hnuv).2⟩,
            mem_evenSupport.mpr ⟨?_, ?_⟩⟩, rfl⟩
          · have hd := hR_deg ⟨z, hzS⟩; rw [if_neg hnuv, add_zero] at hd; rw [hd]; exact hzE
          · have h1 := hec_Sc ⟨z, hzS⟩; change endCount L z = _ at h1; rw [if_neg hnuv] at h1; omega
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ({s₀, s₁} : Finset V) ((B₀_R ∩ evenSupport R L_R).image Subtype.val)
      rw [Finset.card_pair hs01, Finset.card_image_of_injective _ Subtype.val_injective] at h2; omega
    have h5_ge : 5 ≤ 3 + (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) +
        (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
      rcases hu_or_t3 with h1 | h1 <;> rcases hv_or_w3 with h2 | h2 <;> simp [h1, h2] <;> split_ifs <;> omega
    change 2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card at hbud_R
    exact ⟨L, hcl, by omega⟩

/-- Construct the `hIH` decomposition on `R = G.induce Sᶜ` for Type 5 (`d(u) = 3, d(v) = 3, Adj u v ⇒ ¬IsBPException`). -/
private lemma c4_k5e_detach_t3_w3_R {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ z : V, G.degree z ≤ 5)
    {S : Set V} [Fintype (Sᶜ : Set V)] {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    (ht1_ne_v : t₁ ≠ v) (ht2_ne_v : t₂ ≠ v) (hw1_ne_u : w₁ ≠ u) (hw2_ne_u : w₂ ≠ u)
    (huS : u ∉ S) (hvS : v ∉ S) (ht3S : t₃ ∈ S) (hw3S : w₃ ∈ S)
    (ht1S : t₁ ∉ S) (ht2S : t₂ ∉ S) (hw1S : w₁ ∉ S) (hw2S : w₂ ∉ S)
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → (p = t₃ ∧ q = u) ∨ (p = w₃ ∧ q = v))
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hIH : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → (∀ z, H.degree z ≤ 5) →
        C3HalfCleanMasterSkeleton.HalfCleanExc H) :
    let R := G.induce Sᶜ
    (∀ z : (Sᶜ : Set V), R.degree z + (if z.1 = u ∨ z.1 = v then 1 else 0) = G.degree z.1) ∧
    ∃ (B₀_R : Finset (Sᶜ : Set V)) (L_R : List (PathPiece R)),
      (∀ z : (Sᶜ : Set V), z ∈ B₀_R ↔ z.1 ∈ B₀ ∧ z.1 ≠ u ∧ z.1 ≠ v) ∧
      IsCleanDecomp R L_R ∧
      2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card := by
  let R := G.induce Sᶜ
  have hut₁ : G.Adj u t₁ := (G.mem_neighborFinset u t₁).mp (by rw [hNu]; simp)
  have hut₂ : G.Adj u t₂ := (G.mem_neighborFinset u t₂).mp (by rw [hNu]; simp)
  have hvw₁ : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp (by rw [hNv]; simp)
  have hvw₂ : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp (by rw [hNv]; simp)
  have hR_conn : R.Connected :=
    conn_compl_uv_e hconn S huS huv (fun a b hab ha hb => (hcross a b hab ha hb).imp (fun h => h.2) (fun h => h.2))
  have hcard_R_lt : Fintype.card (Sᶜ : Set V) < Fintype.card V := by
    have hpos : 0 < Fintype.card {z : V // z ∈ S} := Fintype.card_pos_iff.mpr ⟨⟨t₃, ht3S⟩⟩
    have hsum := Fintype.card_subtype_compl (fun z : V => z ∈ S)
    have hle := Fintype.card_subtype_le (fun z : V => z ∈ S)
    have h1 : Fintype.card (Sᶜ : Set V) = Fintype.card {z : V // ¬ z ∈ S} := Fintype.card_congr (Equiv.refl _)
    omega
  have hR_deg : ∀ z : (Sᶜ : Set V), R.degree z + (if z.1 = u ∨ z.1 = v then 1 else 0) = G.degree z.1 := by
    intro z; by_cases hzu : z.1 = u
    · rw [if_pos (Or.inl hzu), hzu, hdeg_u]
      have hN : R.neighborFinset z = {⟨v, hvS⟩, ⟨t₁, ht1S⟩, ⟨t₂, ht2S⟩} := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hm : w.1 ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u w.1).mpr (hzu ▸ hw)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Or.inl (Subtype.ext h))
          · exact Or.inr (Or.inr (Subtype.ext h))
          · exact absurd (h ▸ ht3S) w.2
        · rintro (rfl | rfl | rfl)
          · change G.Adj z.1 v; rw [hzu]; exact huv
          · change G.Adj z.1 t₁; rw [hzu]; exact hut₁
          · change G.Adj z.1 t₂; rw [hzu]; exact hut₂
      rw [← R.card_neighborFinset_eq_degree, hN,
        Finset.card_insert_of_notMem (by simp [ht1_ne_v.symm, ht2_ne_v.symm]),
        Finset.card_pair (fun h => ht₁₂ (congrArg Subtype.val h))]
    by_cases hzv : z.1 = v
    · rw [if_pos (Or.inr hzv), hzv, hdeg_v]
      have hN : R.neighborFinset z = {⟨u, huS⟩, ⟨w₁, hw1S⟩, ⟨w₂, hw2S⟩} := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hm : w.1 ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v w.1).mpr (hzv ▸ hw)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Or.inl (Subtype.ext h))
          · exact Or.inr (Or.inr (Subtype.ext h))
          · exact absurd (h ▸ hw3S) w.2
        · rintro (rfl | rfl | rfl)
          · change G.Adj z.1 u; rw [hzv]; exact huv.symm
          · change G.Adj z.1 w₁; rw [hzv]; exact hvw₁
          · change G.Adj z.1 w₂; rw [hzv]; exact hvw₂
      rw [← R.card_neighborFinset_eq_degree, hN,
        Finset.card_insert_of_notMem (by simp [hw1_ne_u.symm, hw2_ne_u.symm]),
        Finset.card_pair (fun h => hw₁₂ (congrArg Subtype.val h))]
    · rw [if_neg (not_or.mpr ⟨hzu, hzv⟩), add_zero]
      have hN : (R.neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨w', hw', h⟩ => h ▸ hw',
          fun hw => ⟨⟨w, fun h => (hcross w z.1 hw.symm h z.2).elim (fun h' => hzu h'.2) (fun h' => hzv h'.2)⟩, hw, rfl⟩⟩
      rw [← R.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hN,
        Finset.card_image_of_injective _ Subtype.val_injective]
  have hR_du : R.degree ⟨u, huS⟩ = 3 := by
    have h := hR_deg ⟨u, huS⟩; change R.degree ⟨u, huS⟩ + (if u = u ∨ u = v then 1 else 0) = G.degree u at h
    simp only [true_or, ↓reduceIte] at h; omega
  have hR_dv : R.degree ⟨v, hvS⟩ = 3 := by
    have h := hR_deg ⟨v, hvS⟩; change R.degree ⟨v, hvS⟩ + (if v = u ∨ v = v then 1 else 0) = G.degree v at h
    simp only [or_true, ↓reduceIte] at h; omega
  have hR_Δ : ∀ z : (Sᶜ : Set V), R.degree z ≤ 5 := fun z => by have h := hR_deg z; have := hΔ z.1; omega
  have hR_notExc : ¬ IsBPException R := by
    rintro (hK3 | hK5 | hK5eR)
    · have := (degree_ge_of_isBPException (Or.inl hK3) ⟨u, huS⟩).1 hK3; omega
    · have := (degree_ge_of_isBPException (Or.inr (Or.inl hK5)) ⟨u, huS⟩).2.1 hK5; omega
    · obtain ⟨hcR, aR, bR, habR, hadjR⟩ := c3IsK5MinusE_iff_c5IsK5MinusE.mp hK5eR
      have hdegR := isK5MinusE_degree hcR habR hadjR
      have hu_ab : (⟨u, huS⟩ : (Sᶜ : Set V)) = aR ∨ (⟨u, huS⟩ : (Sᶜ : Set V)) = bR := by
        by_contra h; have h4 := hdegR ⟨u, huS⟩; rw [if_neg h] at h4
        have : R.degree ⟨u, huS⟩ = 4 := (degree_eq_fintype_e R ⟨u, huS⟩ _ _).trans h4; omega
      have hv_ab : (⟨v, hvS⟩ : (Sᶜ : Set V)) = aR ∨ (⟨v, hvS⟩ : (Sᶜ : Set V)) = bR := by
        by_contra h; have h4 := hdegR ⟨v, hvS⟩; rw [if_neg h] at h4
        have : R.degree ⟨v, hvS⟩ = 4 := (degree_eq_fintype_e R ⟨v, hvS⟩ _ _).trans h4; omega
      have huv_R : (⟨u, huS⟩ : (Sᶜ : Set V)) ≠ ⟨v, hvS⟩ := fun h => huv.ne (congrArg Subtype.val h)
      have hnotadj : ¬ R.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := by
        rw [hadjR _ _ huv_R]; push Not
        rcases hu_ab with h1 | h1 <;> rcases hv_ab with h2 | h2
        · exact absurd (h1.trans h2.symm) huv_R
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) huv_R
      exact hnotadj huv
  let eR : (Sᶜ : Set V) ≃ Fin (Fintype.card (Sᶜ : Set V)) := Fintype.equivFin (Sᶜ : Set V)
  let Rfin : SimpleGraph (Fin (Fintype.card (Sᶜ : Set V))) := SimpleGraph.comap eR.symm R
  have hR_iso : R ≃g Rfin := { toEquiv := eR, map_rel_iff' := fun {a b} => by simp [Rfin] }
  have hR_hc : C3HalfCleanMasterSkeleton.HalfCleanExc R :=
    halfCleanExc_of_iso hR_iso.symm (hIH (Fin (Fintype.card (Sᶜ : Set V))) Rfin
      (by rw [Fintype.card_fin]; exact hcard_R_lt) (hR_iso.connected_iff.mp hR_conn)
      (fun x => by rw [← hR_iso.symm.degree_eq x]; exact hR_Δ _))
  let B₀_R : Finset (Sᶜ : Set V) := Finset.univ.filter (fun z : (Sᶜ : Set V) => z.1 ∈ B₀ ∧ z.1 ≠ u ∧ z.1 ≠ v)
  have hB0_R_ev : ∀ z ∈ B₀_R, Even (R.degree z) := by
    intro z hz; have h := (Finset.mem_filter.mp hz).2
    have h1 := hB₀ z.1 h.1; have h2 := hR_deg z
    rw [if_neg (not_or.mpr ⟨h.2.1, h.2.2⟩), add_zero] at h2; rw [h2]; exact h1
  obtain ⟨L_R, hcl_R, hbud_R⟩ := hR_hc B₀_R hB0_R_ev
  rw [if_neg (fun h => hR_notExc h.1), add_zero] at hbud_R
  exact ⟨hR_deg, B₀_R, L_R, fun z => by simp [B₀_R], hcl_R, hbud_R⟩

/-- **Type 5 Detachment (`c4_k5e_detach_t3_w3`):**
If `H_of c = K₅ - e` contains ONLY `{t₃, w₃}` (`Even (G.degree t₃)`, `Even (G.degree w₃)`,
`t₁, t₂, w₁, w₂ ∉ c`), `c ∈ E_full`, and `¬HasRule2 G B₀` (giving `u ∈ B₀ ∨ t₃ ∈ B₀`,
`v ∈ B₀ ∨ w₃ ∈ B₀`, `u ∈ B₀ ∨ v ∈ B₀`), then `G` is solved DIRECTLY via `hIH` on
`G.induce Sᶜ` (`d(u) = 3, d(v) = 3, Adj u v ⇒ ¬IsBPException`)! -/
lemma c4_k5e_detach_t3_w3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ z : V, G.degree z ≤ 5)
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hu_or_t3 : u ∈ B₀ ∨ t₃ ∈ B₀) (hv_or_w3 : v ∈ B₀ ∨ w₃ ∈ B₀) (hu_or_v : u ∈ B₀ ∨ v ∈ B₀)
    (hIH : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → (∀ z, H.degree z ≤ 5) →
        C3HalfCleanMasterSkeleton.HalfCleanExc H)
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (hK5e : C5HalfCleanCore.IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (hfull : ∀ x : {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c},
      Even (((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
        {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}).degree x) →
      x.1.1 ∈ B₀)
    (ht3_ev : Even (G.degree t₃)) (hw3_ev : Even (G.degree w₃))
    (ht3_in : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ = c)
    (hw3_in : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ = c)
    (ht1_out : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ ≠ c)
    (ht2_out : ∀ ht2 : t₂ ≠ u ∧ t₂ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₂, ht2⟩ ≠ c)
    (hw1_out : ∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ ≠ c)
    (hw2_out : ∀ hw2 : w₂ ≠ u ∧ w₂ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₂, hw2⟩ ≠ c) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let Sc : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let Hc := G'.induce Sc
  let S : Set V := {z : V | ∃ hz : z ≠ u ∧ z ≠ v, G'.connectedComponentMk ⟨z, hz⟩ = c}
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have huS : u ∉ S := fun ⟨h, _⟩ => h.1 rfl
  have hvS : v ∉ S := fun ⟨h, _⟩ => h.2 rfl
  have ht3S : t₃ ∈ S := ⟨ht3_ne, ht3_in ht3_ne⟩
  have hw3S : w₃ ∈ S := ⟨hw3_ne, hw3_in hw3_ne⟩
  have ht1S : t₁ ∉ S := fun ⟨_, h⟩ => ht1_out ht1_ne h
  have ht2S : t₂ ∉ S := fun ⟨_, h⟩ => ht2_out ht2_ne h
  have hw1S : w₁ ∉ S := fun ⟨_, h⟩ => hw1_out hw1_ne h
  have hw2S : w₂ ∉ S := fun ⟨_, h⟩ => hw2_out hw2_ne h
  have hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → (p = t₃ ∧ q = u) ∨ (p = w₃ ∧ q = v) := by
    intro p q hpq hpS hqS
    by_cases hqu : q = u
    · left; refine ⟨?_, hqu⟩
      have hp : p ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u p).mpr (hqu ▸ hpq.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact absurd hpS hvS
      · exact absurd hpS ht1S
      · exact absurd hpS ht2S
      · rfl
    by_cases hqv : q = v
    · right; refine ⟨?_, hqv⟩
      have hp : p ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v p).mpr (hqv ▸ hpq.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact absurd hpS huS
      · exact absurd hpS hw1S
      · exact absurd hpS hw2S
      · rfl
    · exfalso; rcases hpS with ⟨hp_ne, hp_c⟩
      exact hqS ⟨⟨hqu, hqv⟩, (ConnectedComponent.sound (show G'.Adj ⟨p, hp_ne⟩ ⟨q, hqu, hqv⟩ from Or.inl hpq).reachable).symm.trans hp_c⟩
  obtain ⟨hR_deg, B₀_R, L_R, hB0_R_iff, hcl_R, hbud_R⟩ :=
    c4_k5e_detach_t3_w3_R hconn hΔ huv hdeg_u hdeg_v hNu hNv ht₁₂ hw₁₂
      ht1_ne.2 ht2_ne.2 hw1_ne.1 hw2_ne.1 huS hvS ht3S hw3S ht1S ht2S hw1S hw2S hcross hB₀ hIH
  -- Extract the 5 vertices `{t₃, w₃, s₀, s₁, z₀}` of `S` from `Hc = K₅ - e`:
  obtain ⟨hcard5, a₀, b₀, ha0b0, hadj_Hc⟩ := hK5e
  have hdeg_Hc := isK5MinusE_degree hcard5 ha0b0 hadj_Hc
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  let t3c : Sc := ⟨⟨t₃, ht3_ne⟩, ht3_in ht3_ne⟩
  let w3c : Sc := ⟨⟨w₃, hw3_ne⟩, hw3_in hw3_ne⟩
  have ht3w3c : t3c ≠ w3c := fun h => htw (congrArg (fun k : Sc => k.1.1) h)
  have ht3_ab : t3c = a₀ ∨ t3c = b₀ := by
    by_contra h; have hd := hdeg_Hc t3c; rw [if_neg h] at hd
    have h1 := hdeg_G' t3c.1
    change ((G'.degree t3c.1 + if t₃ = t₃ then 1 else 0) + if t₃ = w₃ then 1 else 0) = G.degree t₃ at h1
    rw [if_pos rfl, if_neg htw, add_zero, ← degree_induce_component c t3c,
      (degree_eq_fintype_e Hc t3c _ _).trans hd] at h1
    rw [← h1] at ht3_ev; exact absurd ht3_ev (by decide)
  have hw3_ab : w3c = a₀ ∨ w3c = b₀ := by
    by_contra h; have hd := hdeg_Hc w3c; rw [if_neg h] at hd
    have h1 := hdeg_G' w3c.1
    change ((G'.degree w3c.1 + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at h1
    rw [if_neg htw.symm, if_pos rfl, add_zero, ← degree_induce_component c w3c,
      (degree_eq_fintype_e Hc w3c _ _).trans hd] at h1
    rw [← h1] at hw3_ev; exact absurd hw3_ev (by decide)
  have hsab_eq : s(t3c, w3c) = s(a₀, b₀) := by
    rcases ht3_ab with h1 | h1 <;> rcases hw3_ab with h2 | h2
    · exact absurd (h1.trans h2.symm) ht3w3c
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) ht3w3c
  have h3_card : ((Finset.univ.erase t3c).erase w3c).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht3w3c.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
  obtain ⟨s0c, hs0m⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase t3c).erase w3c).card)
  have h2_card : (((Finset.univ.erase t3c).erase w3c).erase s0c).card = 2 := by
    rw [Finset.card_erase_of_mem hs0m, h3_card]
  obtain ⟨s1c, z0c, hs1z_c, h2_eq⟩ := Finset.card_eq_two.mp h2_card
  have hs1m : s1c ∈ (((Finset.univ.erase t3c).erase w3c).erase s0c) := h2_eq ▸ Finset.mem_insert_self s1c {z0c}
  have hz0m : z0c ∈ (((Finset.univ.erase t3c).erase w3c).erase s0c) := h2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z0c)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs0m hs1m hz0m
  have hneV : ∀ p q : Sc, p ≠ q → p.1.1 ≠ q.1.1 := fun _ _ h h' => h (Subtype.ext (Subtype.ext h'))
  have hS_five : ∀ p : V, p ∈ S ↔ p = t₃ ∨ p = w₃ ∨ p = s0c.1.1 ∨ p = s1c.1.1 ∨ p = z0c.1.1 := by
    intro p; constructor
    · intro hpS
      let pc : Sc := ⟨⟨p, hpS.choose⟩, hpS.choose_spec⟩
      have hall : pc = t3c ∨ pc = w3c ∨ pc = s0c ∨ pc = s1c ∨ pc = z0c := by
        by_contra h; push Not at h
        have h6 : ({pc, t3c, w3c, s0c, s1c, z0c} : Finset Sc).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]),
            Finset.card_insert_of_notMem (by simp [ht3w3c, hs0m.2.symm, hs1m.2.2.symm, hz0m.2.2.symm]),
            Finset.card_insert_of_notMem (by simp [hs0m.1.symm, hs1m.2.1.symm, hz0m.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hs1m.1.symm, hz0m.1.symm]), Finset.card_pair hs1z_c]
        have := Finset.card_le_univ ({pc, t3c, w3c, s0c, s1c, z0c} : Finset Sc); rw [h6, hcard5] at this; omega
      rcases hall with h | h | h | h | h
      · exact Or.inl (congrArg (fun k : Sc => k.1.1) h)
      · exact Or.inr (Or.inl (congrArg (fun k : Sc => k.1.1) h))
      · exact Or.inr (Or.inr (Or.inl (congrArg (fun k : Sc => k.1.1) h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg (fun k : Sc => k.1.1) h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg (fun k : Sc => k.1.1) h))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ht3S
      · exact hw3S
      · exact ⟨s0c.1.2, s0c.2⟩
      · exact ⟨s1c.1.2, s1c.2⟩
      · exact ⟨z0c.1.2, z0c.2⟩
  have hreal_S : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q → (G.Adj p q ↔ s(p, q) ≠ s(t₃, w₃)) := by
    intro p q hpS hqS hpq
    let pc : Sc := ⟨⟨p, hpS.choose⟩, hpS.choose_spec⟩
    let qc : Sc := ⟨⟨q, hqS.choose⟩, hqS.choose_spec⟩
    have hpc_ne : pc ≠ qc := fun h => hpq (congrArg (fun k : Sc => k.1.1) h)
    have h1 := hadj_Hc pc qc hpc_ne
    rw [← hsab_eq] at h1
    have h_tw : s(p, q) = s(t₃, w₃) ↔ s(pc, qc) = s(t3c, w3c) := by
      constructor <;> (intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg (fun k : Sc => k.1.1) h1, congrArg (fun k : Sc => k.1.1) h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg (fun k : Sc => k.1.1) h1, congrArg (fun k : Sc => k.1.1) h2⟩)
    constructor
    · intro hG htw_eq; exact (h1.mp (Or.inl hG)) (h_tw.mp htw_eq)
    · intro hntw
      rcases h1.mpr (fun h => hntw (h_tw.mpr h)) with hG | he1 | he2
      · exact hG
      · exfalso; rcases Sym2.eq_iff.mp he1 with ⟨h', _⟩ | ⟨h', _⟩
        · exact ht1S (h' ▸ hpS)
        · exact ht2S (h' ▸ hpS)
      · exfalso; rcases Sym2.eq_iff.mp he2 with ⟨h', _⟩ | ⟨h', _⟩
        · exact hw1S (h' ▸ hpS)
        · exact hw2S (h' ▸ hpS)
  have hdeg_S_ev : ∀ p ∈ S, Even (G.degree p) := by
    intro p hpS; rcases (hS_five p).mp hpS with rfl | rfl | rfl | rfl | rfl
    · exact ht3_ev
    · exact hw3_ev
    · have hd := hdeg_G' s0c.1
      change ((G'.degree s0c.1 + if s0c.1.1 = t₃ then 1 else 0) + if s0c.1.1 = w₃ then 1 else 0) = G.degree s0c.1.1 at hd
      rw [if_neg (hneV _ _ hs0m.2), if_neg (hneV _ _ hs0m.1), add_zero, add_zero, ← degree_induce_component c s0c] at hd
      have hnotab : ¬(s0c = a₀ ∨ s0c = b₀) := by
        intro h; have : s0c ∈ s(t3c, w3c) := hsab_eq.symm ▸ (h.elim (fun h' => h' ▸ Sym2.mem_mk_left _ _) (fun h' => h' ▸ Sym2.mem_mk_right _ _))
        rcases Sym2.mem_iff.mp this with h' | h'; exact hs0m.2 h'; exact hs0m.1 h'
      have h4 := hdeg_Hc s0c; rw [if_neg hnotab] at h4
      rw [← hd, (degree_eq_fintype_e Hc s0c _ _).trans h4]; exact ⟨2, rfl⟩
    · have hd := hdeg_G' s1c.1
      change ((G'.degree s1c.1 + if s1c.1.1 = t₃ then 1 else 0) + if s1c.1.1 = w₃ then 1 else 0) = G.degree s1c.1.1 at hd
      rw [if_neg (hneV _ _ hs1m.2.2), if_neg (hneV _ _ hs1m.2.1), add_zero, add_zero, ← degree_induce_component c s1c] at hd
      have hnotab : ¬(s1c = a₀ ∨ s1c = b₀) := by
        intro h; have : s1c ∈ s(t3c, w3c) := hsab_eq.symm ▸ (h.elim (fun h' => h' ▸ Sym2.mem_mk_left _ _) (fun h' => h' ▸ Sym2.mem_mk_right _ _))
        rcases Sym2.mem_iff.mp this with h' | h'; exact hs1m.2.2 h'; exact hs1m.2.1 h'
      have h4 := hdeg_Hc s1c; rw [if_neg hnotab] at h4
      rw [← hd, (degree_eq_fintype_e Hc s1c _ _).trans h4]; exact ⟨2, rfl⟩
    · have hd := hdeg_G' z0c.1
      change ((G'.degree z0c.1 + if z0c.1.1 = t₃ then 1 else 0) + if z0c.1.1 = w₃ then 1 else 0) = G.degree z0c.1.1 at hd
      rw [if_neg (hneV _ _ hz0m.2.2), if_neg (hneV _ _ hz0m.2.1), add_zero, add_zero, ← degree_induce_component c z0c] at hd
      have hnotab : ¬(z0c = a₀ ∨ z0c = b₀) := by
        intro h; have : z0c ∈ s(t3c, w3c) := hsab_eq.symm ▸ (h.elim (fun h' => h' ▸ Sym2.mem_mk_left _ _) (fun h' => h' ▸ Sym2.mem_mk_right _ _))
        rcases Sym2.mem_iff.mp this with h' | h'; exact hz0m.2.2 h'; exact hz0m.2.1 h'
      have h4 := hdeg_Hc z0c; rw [if_neg hnotab] at h4
      rw [← hd, (degree_eq_fintype_e Hc z0c _ _).trans h4]; exact ⟨2, rfl⟩
  have hfull_ev : ∀ x : Sc, x ≠ t3c → x ≠ w3c → x.1.1 ∈ B₀ := by
    intro x hxt hxw
    have hnotab : ¬(x = a₀ ∨ x = b₀) := by
      intro h; have : x ∈ s(t3c, w3c) := hsab_eq.symm ▸ (h.elim (fun h' => h' ▸ Sym2.mem_mk_left _ _) (fun h' => h' ▸ Sym2.mem_mk_right _ _))
      rcases Sym2.mem_iff.mp this with h' | h'; exact hxt h'; exact hxw h'
    have h4 := hdeg_Hc x; rw [if_neg hnotab] at h4
    exact hfull x (even_degree_of_eq_e Hc x h4 ⟨2, rfl⟩)
  exact c4_k5e_detach_t3_w3_glue hS_five huS hvS huv.ne htw
    (hneV _ _ hs0m.2.symm) (hneV _ _ hs1m.2.2.symm) (hneV _ _ hz0m.2.2.symm)
    (hneV _ _ hs0m.1.symm) (hneV _ _ hs1m.2.1.symm) (hneV _ _ hz0m.2.1.symm)
    (hneV _ _ hs1m.1.symm) (hneV _ _ hz0m.1.symm) (hneV _ _ hs1z_c)
    hut₃ hvw₃ hcross hreal_S hdeg_u hdeg_v hdeg_S_ev hR_deg
    (hfull_ev s0c hs0m.2 hs0m.1) (hfull_ev s1c hs1m.2.2 hs1m.2.1) (hfull_ev z0c hz0m.2.2 hz0m.2.1)
    hu_or_t3 hv_or_w3 hu_or_v hB0_R_iff hcl_R hbud_R

end Erdos583.C5R2H1Bridge
