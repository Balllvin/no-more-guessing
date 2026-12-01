import C5R2H1BridgeBase2

/-! Prototype for Section 4.8C of `c5_r2_h1_bridge.lean`
(`K₅ - e` Detachment Type 6: ONLY `{e₁, w₃}` with `Even (G.degree w₃)`). -/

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

private lemma degree_eq_fintype_f {W : Type*} (H : SimpleGraph W) (x : W)
    (i₁ i₂ : Fintype (H.neighborSet x)) :
    @SimpleGraph.degree W H x i₁ = @SimpleGraph.degree W H x i₂ := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma even_degree_of_eq_f {W : Type*} (H : SimpleGraph W) (x : W)
    {i₁ i₂ : Fintype (H.neighborSet x)} {k : ℕ}
    (hk : @SimpleGraph.degree W H x i₁ = k) (hev : Even k) :
    Even (@SimpleGraph.degree W H x i₂) := by
  cases Subsingleton.elim i₁ i₂; rw [hk]; exact hev

private lemma conn_compl_uv_f {V : Type*}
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

private lemma merge_bridge_edge_f {V : Type*} [DecidableEq V] {G : SimpleGraph V}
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

private lemma k5MinusE_clean_with_Pb_f {W : Type*} [Fintype W] [DecidableEq W]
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

/-- Construct the `hIH` decomposition on `R = G.induce Sᶜ` for Type 6 (`d(u) = 2, d(v) = 3 ⇒ ¬IsBPException`). -/
private lemma c4_k5e_detach_e1_w3_R {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ z : V, G.degree z ≤ 5)
    {S : Set V} [Fintype (Sᶜ : Set V)] {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃}) (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hw₁₂ : w₁ ≠ w₂) (ht3_ne_v : t₃ ≠ v) (hw1_ne_u : w₁ ≠ u) (hw2_ne_u : w₂ ≠ u)
    (huS : u ∉ S) (hvS : v ∉ S) (ht1S : t₁ ∈ S) (ht2S : t₂ ∈ S) (hw3S : w₃ ∈ S)
    (ht3S : t₃ ∉ S) (hw1S : w₁ ∉ S) (hw2S : w₂ ∉ S)
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → (q = u ∧ (p = t₁ ∨ p = t₂)) ∨ (q = v ∧ p = w₃))
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hIH : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → (∀ z, H.degree z ≤ 5) →
        C3HalfCleanMasterSkeleton.HalfCleanExc H) :
    let R := G.induce Sᶜ
    (∀ z : (Sᶜ : Set V), R.degree z + (if z.1 = u then 2 else if z.1 = v then 1 else 0) = G.degree z.1) ∧
    ∃ (B₀_R : Finset (Sᶜ : Set V)) (L_R : List (PathPiece R)),
      (∀ z : (Sᶜ : Set V), z ∈ B₀_R ↔ z.1 ∈ B₀ ∧ z.1 ≠ v) ∧
      IsCleanDecomp R L_R ∧
      2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card := by
  let R := G.induce Sᶜ
  have hut₃ : G.Adj u t₃ := (G.mem_neighborFinset u t₃).mp (by rw [hNu]; simp)
  have hvw₁ : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp (by rw [hNv]; simp)
  have hvw₂ : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp (by rw [hNv]; simp)
  have hR_conn : R.Connected :=
    conn_compl_uv_f hconn S huS huv (fun a b hab ha hb => (hcross a b hab ha hb).imp (fun h => h.1) (fun h => h.1))
  have hcard_R_lt : Fintype.card (Sᶜ : Set V) < Fintype.card V := by
    have hpos : 0 < Fintype.card {z : V // z ∈ S} := Fintype.card_pos_iff.mpr ⟨⟨w₃, hw3S⟩⟩
    have hsum := Fintype.card_subtype_compl (fun z : V => z ∈ S)
    have hle := Fintype.card_subtype_le (fun z : V => z ∈ S)
    have h1 : Fintype.card (Sᶜ : Set V) = Fintype.card {z : V // ¬ z ∈ S} := Fintype.card_congr (Equiv.refl _)
    omega
  have hR_deg : ∀ z : (Sᶜ : Set V), R.degree z + (if z.1 = u then 2 else if z.1 = v then 1 else 0) = G.degree z.1 := by
    intro z; by_cases hzu : z.1 = u
    · rw [if_pos hzu, hzu, hdeg_u]
      have hN : R.neighborFinset z = {⟨v, hvS⟩, ⟨t₃, ht3S⟩} := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hm : w.1 ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u w.1).mpr (hzu ▸ hw)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact absurd (h ▸ ht1S) w.2
          · exact absurd (h ▸ ht2S) w.2
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · change G.Adj z.1 v; rw [hzu]; exact huv
          · change G.Adj z.1 t₃; rw [hzu]; exact hut₃
      rw [← R.card_neighborFinset_eq_degree, hN, Finset.card_pair (fun h => ht3_ne_v (congrArg Subtype.val h).symm)]
    by_cases hzv : z.1 = v
    · rw [if_neg hzu, if_pos hzv, hzv, hdeg_v]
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
    · rw [if_neg hzu, if_neg hzv, add_zero]
      have hN : (R.neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨w', hw', h⟩ => h ▸ hw',
          fun hw => ⟨⟨w, fun h => (hcross w z.1 hw.symm h z.2).elim (fun h' => hzu h'.1) (fun h' => hzv h'.1)⟩, hw, rfl⟩⟩
      rw [← R.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hN,
        Finset.card_image_of_injective _ Subtype.val_injective]
  have hR_du : R.degree ⟨u, huS⟩ = 2 := by
    have h := hR_deg ⟨u, huS⟩; change R.degree ⟨u, huS⟩ + (if u = u then 2 else _) = G.degree u at h
    simp only [↓reduceIte] at h; omega
  have hR_dv : R.degree ⟨v, hvS⟩ = 3 := by
    have h := hR_deg ⟨v, hvS⟩; change R.degree ⟨v, hvS⟩ + (if v = u then 2 else if v = v then 1 else 0) = G.degree v at h
    simp only [huv.ne.symm, ↓reduceIte] at h; omega
  have hR_Δ : ∀ z : (Sᶜ : Set V), R.degree z ≤ 5 := fun z => by have h := hR_deg z; have := hΔ z.1; split_ifs at h <;> omega
  have hR_notExc : ¬ IsBPException R := by
    rintro (hK3 | hK5 | hK5eR)
    · have := (degree_ge_of_isBPException (Or.inl hK3) ⟨v, hvS⟩).1 hK3; omega
    · have := (degree_ge_of_isBPException (Or.inr (Or.inl hK5)) ⟨u, huS⟩).2.1 hK5; omega
    · have := (degree_ge_of_isBPException (Or.inr (Or.inr hK5eR)) ⟨u, huS⟩).2.2.1 hK5eR; omega
  let eR : (Sᶜ : Set V) ≃ Fin (Fintype.card (Sᶜ : Set V)) := Fintype.equivFin (Sᶜ : Set V)
  let Rfin : SimpleGraph (Fin (Fintype.card (Sᶜ : Set V))) := SimpleGraph.comap eR.symm R
  have hR_iso : R ≃g Rfin := { toEquiv := eR, map_rel_iff' := fun {a b} => by simp [Rfin] }
  have hR_hc : C3HalfCleanMasterSkeleton.HalfCleanExc R :=
    halfCleanExc_of_iso hR_iso.symm (hIH (Fin (Fintype.card (Sᶜ : Set V))) Rfin
      (by rw [Fintype.card_fin]; exact hcard_R_lt) (hR_iso.connected_iff.mp hR_conn)
      (fun x => by rw [← hR_iso.symm.degree_eq x]; exact hR_Δ _))
  let B₀_R : Finset (Sᶜ : Set V) := Finset.univ.filter (fun z : (Sᶜ : Set V) => z.1 ∈ B₀ ∧ z.1 ≠ v)
  have hB0_R_ev : ∀ z ∈ B₀_R, Even (R.degree z) := by
    intro z hz; have h := (Finset.mem_filter.mp hz).2
    have h1 := hB₀ z.1 h.1; have h2 := hR_deg z
    by_cases hzu : z.1 = u
    · rw [if_pos hzu] at h2; obtain ⟨k, hk⟩ := h1; exact ⟨k - 1, by omega⟩
    · rw [if_neg hzu, if_neg h.2, add_zero] at h2; rw [h2]; exact h1
  obtain ⟨L_R, hcl_R, hbud_R⟩ := hR_hc B₀_R hB0_R_ev
  rw [if_neg (fun h => hR_notExc h.1), add_zero] at hbud_R
  exact ⟨hR_deg, B₀_R, L_R, fun z => by simp [B₀_R], hcl_R, hbud_R⟩

/-- Gluing + cleanliness + budget step for Type 6 detachment (`c4_k5e_detach_e1_w3`).
Subdivides `[P₁, P₂]` by `u` (`single_subdivide_pathList`), lifts `P₃` to `G` (`liftPieceOfEdges`),
and merges `P₃G + (w₃ - v) + Q_vG` (`merge_bridge_edge_f`)! -/
private lemma c4_k5e_detach_e1_w3_glue {V Sc : Type*} [Fintype V] [DecidableEq V]
    [Fintype Sc] [DecidableEq Sc]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Hc : SimpleGraph Sc} [DecidableRel Hc.Adj]
    {S : Set V} [Fintype (Sᶜ : Set V)] {u v t₁ t₂ w₃ : V}
    (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂) (hvw₃ : G.Adj v w₃)
    (val : Sc → V) (hval_inj : Function.Injective val) (hval_mem : ∀ x : Sc, val x ∈ S)
    (hS_sub : ∀ p ∈ S, ∃ x : Sc, val x = p)
    {a b s₀ s₁ z₀ : Sc} (hab : a ≠ b) (hs01 : s₀ ≠ s₁) (hs0z : s₀ ≠ z₀) (hs1z : s₁ ≠ z₀)
    (has0 : a ≠ s₀) (has1 : a ≠ s₁) (haz0 : a ≠ z₀)
    (hbs0 : b ≠ s₀) (hbs1 : b ≠ s₁) (hbz0 : b ≠ z₀)
    (hb_val : val b = w₃)
    (hHc_real : ∀ x y : Sc, Hc.Adj x y → s(val x, val y) ≠ s(t₁, t₂) → G.Adj (val x) (val y))
    (hG_in_Hc : ∀ x y : Sc, G.Adj (val x) (val y) → Hc.Adj x y ∧ s(val x, val y) ≠ s(t₁, t₂))
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → (q = u ∧ (p = t₁ ∨ p = t₂)) ∨ (q = v ∧ p = w₃))
    (hdeg_S : ∀ x : Sc, G.degree (val x) = if x = a then 3 else 4)
    (hR_deg : ∀ z : (Sᶜ : Set V), (G.induce Sᶜ).degree z + (if z.1 = u then 2 else if z.1 = v then 1 else 0) = G.degree z.1)
    {B₀ : Finset V}
    (hs0B : val s₀ ∈ B₀) (hs1B : val s₁ ∈ B₀) (hz0B : val z₀ ∈ B₀)
    (hv_or_w3 : v ∈ B₀ ∨ w₃ ∈ B₀)
    {B₀_R : Finset (Sᶜ : Set V)} (hB0_R_iff : ∀ z : (Sᶜ : Set V), z ∈ B₀_R ↔ z.1 ∈ B₀ ∧ z.1 ≠ v)
    {L_R : List (PathPiece (G.induce Sᶜ))} (hcl_R : IsCleanDecomp (G.induce Sᶜ) L_R)
    (hbud_R : 2 * (B₀_R ∩ evenSupport (G.induce Sᶜ) L_R).card ≤ B₀_R.card)
    {P₁ P₂ P₃ : PathPiece Hc}
    (hP_disj : PairwiseEdgeDisj [P₁, P₂, P₃])
    (hP_un : edgeUnion [P₁, P₂, P₃] = Hc.edgeSet)
    (hP3f : P₃.fst = b)
    (he1_in_12 : s(t₁, t₂) ∈ Sym2.map val '' edgeUnion [P₁, P₂])
    (he1_not_3 : s(t₁, t₂) ∉ Sym2.map val '' P₃.walk.toSubgraph.edgeSet)
    (hP_ec : ∀ x : Sc, endCount [P₁, P₂, P₃] x =
      if x = a ∨ x = b then 1 else if x = s₀ ∨ x = s₁ then 2 else 0) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let R := G.induce Sᶜ
  have hw3S : w₃ ∈ S := hb_val ▸ hval_mem b
  have hs0S : val s₀ ∈ S := hval_mem s₀
  have hs1S : val s₁ ∈ S := hval_mem s₁
  have hz0S : val z₀ ∈ S := hval_mem z₀
  -- Step 1: Subdivide `[P₁, P₂]` by `u` in `G`!
  have h12_disj : PairwiseEdgeDisj [P₁, P₂] := by
    refine List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
    rcases List.mem_singleton.mp hQ with h; rw [h]
    exact (List.pairwise_cons.mp hP_disj).1 P₂ List.mem_cons_self
  obtain ⟨L_sub, _, hLsub_disj, hLsub_un, hLsub_ec_S, hLsub_ec_out⟩ :=
    single_subdivide_pathList (G := G) (G' := Hc) val hval_inj u t₁ t₂
      (fun x h => huS (h ▸ hval_mem x)) hut₁ hut₂ hHc_real h12_disj he1_in_12
  -- Step 2: Lift `P₃` to `G` (every edge of `P₃` avoids `s(t₁, t₂)` so is real in `G`!)
  obtain ⟨P₃G, hP3G_f, hP3G_s, hP3G_supp, hP3G_e⟩ :=
    liftPieceOfEdges val hval_inj P₃ (fun x y hxy => by
      have hH : Hc.Adj x y := P₃.walk.adj_of_mem_edges ((Walk.mem_edges_toSubgraph P₃.walk).mp hxy)
      refine hHc_real x y hH (fun heq => he1_not_3 ⟨s(x, y), hxy, by simpa [Sym2.map_mk] using heq⟩))
  have hP3G_ec : ∀ z : V, endCount [P₃G] z = if hz : ∃ x : Sc, val x = z then endCount [P₃] hz.choose else 0 := by
    intro z
    by_cases hz : ∃ x : Sc, val x = z
    · rw [dif_pos hz, endCount_singleton_eq, endCount_singleton_eq, hP3G_f, hP3G_s]
      have h1 : val P₃.fst = z ↔ P₃.fst = hz.choose :=
        ⟨fun h => hval_inj (h.trans hz.choose_spec.symm), fun h => (congrArg val h).trans hz.choose_spec⟩
      have h2 : val P₃.snd = z ↔ P₃.snd = hz.choose :=
        ⟨fun h => hval_inj (h.trans hz.choose_spec.symm), fun h => (congrArg val h).trans hz.choose_spec⟩
      simp only [h1, h2]
    · rw [dif_neg hz, endCount_singleton_eq, hP3G_f, hP3G_s]
      push Not at hz; simp [hz P₃.fst, hz P₃.snd]
  -- Step 3: Extract `Q_v` at `⟨v, hvS⟩` from `L_R` and merge `P₃G + (w₃ - v) + Q_vG`!
  have hR_dv : R.degree ⟨v, hvS⟩ = 3 := by
    have h := hR_deg ⟨v, hvS⟩; change R.degree ⟨v, hvS⟩ + (if v = u then 2 else if v = v then 1 else 0) = G.degree v at h
    simp only [huv.symm, ↓reduceIte] at h; omega
  have hR_ec_v : endCount L_R ⟨v, hvS⟩ = 1 := hcl_R.2.1 ⟨v, hvS⟩ (by rw [hR_dv]; exact ⟨1, rfl⟩)
  obtain ⟨Q_v, L_R1, hQv_end, hperm1⟩ := extract_piece_ending_at (by omega : 0 < endCount L_R ⟨v, hvS⟩)
  let Q_vG := liftSubPiece Q_v
  let LR1 := L_R1.map liftSubPiece
  have hP3G_end : P₃G.fst = w₃ ∨ P₃G.snd = w₃ := Or.inl (hP3G_f.trans (by rw [hP3f, hb_val]))
  have hQvG_end : Q_vG.fst = v ∨ Q_vG.snd = v := by
    rcases hQv_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
  have hP3G_in_S : ∀ z ∈ P₃G.walk.support, z ∈ S := fun z hz => by
    rcases (hP3G_supp z).mp hz with ⟨x, _, rfl⟩; exact hval_mem x
  have hQvG_out_S : ∀ z ∈ Q_vG.walk.support, z ∉ S := fun z hz => by
    simp only [Q_vG, liftSubPiece, PathPiece.map, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨w, _, rfl⟩; exact w.2
  obtain ⟨M, hM_e, hM_ec⟩ := merge_bridge_edge_f S P₃G Q_vG hP3G_end hQvG_end hvw₃.symm hP3G_in_S hQvG_out_S
  let L : List (PathPiece G) := M :: (L_sub ++ LR1)
  -- Step 4: Verify `PairwiseEdgeDisj L` and `edgeUnion L = G.edgeSet`!
  have hLR_perm_disj : PairwiseEdgeDisj (Q_v :: L_R1) := perm_pairwiseEdgeDisj hperm1 hcl_R.1.1
  have hLR_perm_un : edgeUnion (Q_v :: L_R1) = R.edgeSet := (perm_edgeUnion hperm1).symm.trans hcl_R.1.2
  have hQG_disj : PairwiseEdgeDisj (Q_vG :: LR1) := by
    have hmap : ((Q_v :: L_R1).map liftSubPiece) = Q_vG :: LR1 := rfl
    rw [← hmap, PairwiseEdgeDisj, List.pairwise_map]
    refine hLR_perm_disj.imp fun {A B} hAB => ?_
    rw [liftSubPiece_edgeSet A, liftSubPiece_edgeSet B]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB
  have hQG_un : edgeUnion (Q_vG :: LR1) = {e ∈ G.edgeSet | ∀ z ∈ e, z ∉ S} := by
    have := liftSubPiece_edgeUnion (S := Sᶜ) hLR_perm_un; simpa [Q_vG, LR1] using this
  have hLsub_in_Su : ∀ e ∈ edgeUnion L_sub, ∃ z ∈ e, z ∈ S := by
    intro e he; rw [hLsub_un] at he
    rcases he with ⟨⟨e', _, rfl⟩, _⟩ | (rfl | rfl)
    · induction e' using Sym2.ind with | _ x y => exact ⟨val x, by simp [Sym2.map_mk], hval_mem x⟩
    · exact ⟨t₁, by simp, by
        rcases he1_in_12 with ⟨e0, _, he0⟩; induction e0 using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk] at he0
        rcases Sym2.eq_iff.mp he0 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hval_mem x
        · exact h2 ▸ hval_mem y⟩
    · exact ⟨t₂, by simp, by
        rcases he1_in_12 with ⟨e0, _, he0⟩; induction e0 using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk] at he0
        rcases Sym2.eq_iff.mp he0 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ hval_mem y
        · exact h1 ▸ hval_mem x⟩
  have hP3G_in_S_e : ∀ e ∈ P₃G.walk.toSubgraph.edgeSet, ∀ z ∈ e, z ∈ S := by
    intro e he z hz; rw [hP3G_e] at he
    rcases he with ⟨e', _, rfl⟩; induction e' using Sym2.ind with | _ x y =>
    simp only [Sym2.map_mk] at hz; rcases Sym2.mem_iff.mp hz with rfl | rfl; exact hval_mem x; exact hval_mem y
  have hLsub_P3G_disj : Disjoint (edgeUnion L_sub) P₃G.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e he1 he3
    rw [hLsub_un] at he1; rw [hP3G_e] at he3
    rcases he3 with ⟨e3, he3_mem, rfl⟩
    rcases he1 with ⟨⟨e12, he12_mem, heq⟩, _⟩ | (heq | heq)
    · have he12_eq : e12 = e3 := Sym2.map.injective hval_inj heq
      rw [he12_eq] at he12_mem
      rcases Set.mem_iUnion₂.mp he12_mem with ⟨P, hP, heP⟩
      rcases List.mem_cons.mp hP with rfl | hP'
      · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hP_disj).1 P₃ (by simp)) heP he3_mem
      · rcases List.mem_singleton.mp hP' with rfl
        exact Set.disjoint_left.mp ((List.pairwise_cons.mp (List.pairwise_cons.mp hP_disj).2).1 P₃ List.mem_cons_self) heP he3_mem
    · induction e3 using Sym2.ind with | _ x y =>
      have : u ∈ s(val x, val y) := by rw [← Sym2.map_mk, heq]; simp
      rcases Sym2.mem_iff.mp this with h | h; exact huS (h ▸ hval_mem x); exact huS (h ▸ hval_mem y)
    · induction e3 using Sym2.ind with | _ x y =>
      have : u ∈ s(val x, val y) := by rw [← Sym2.map_mk, heq]; simp
      rcases Sym2.mem_iff.mp this with h | h; exact huS (h ▸ hval_mem x); exact huS (h ▸ hval_mem y)
  have hbridge_not_Lsub : s(w₃, v) ∉ edgeUnion L_sub := by
    intro h; rw [hLsub_un] at h
    rcases h with ⟨⟨e', _, heq⟩, _⟩ | (heq | heq)
    · induction e' using Sym2.ind with | _ x y =>
      have : v ∈ s(val x, val y) := by rw [← Sym2.map_mk, heq]; simp
      rcases Sym2.mem_iff.mp this with h | h; exact hvS (h ▸ hval_mem x); exact hvS (h ▸ hval_mem y)
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact huv h2.symm
      · exact huS (h1.symm ▸ hw3S)
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huS (h1.symm ▸ hw3S)
      · exact huv h2.symm
  have hLsub_QG_disj : ∀ A ∈ L_sub, ∀ B ∈ (Q_vG :: LR1), Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A hA B hB; rw [Set.disjoint_left]; intro e heA heB
    have ⟨z, hz, hzS⟩ := hLsub_in_Su e (Set.mem_iUnion₂.mpr ⟨A, hA, heA⟩)
    have h2 : e ∈ edgeUnion (Q_vG :: LR1) := Set.mem_iUnion₂.mpr ⟨B, hB, heB⟩
    rw [hQG_un] at h2; exact h2.2 z hz hzS
  have hP3G_QG_disj : ∀ B ∈ (Q_vG :: LR1), Disjoint P₃G.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro B hB; rw [Set.disjoint_left]; intro e heP heB
    have h2 : e ∈ edgeUnion (Q_vG :: LR1) := Set.mem_iUnion₂.mpr ⟨B, hB, heB⟩
    rw [hQG_un] at h2
    induction e using Sym2.ind with | _ p q => exact h2.2 p (by simp) (hP3G_in_S_e _ heP p (by simp))
  have hbridge_not_QG : ∀ B ∈ (Q_vG :: LR1), Disjoint ({s(w₃, v)} : Set (Sym2 V)) B.walk.toSubgraph.edgeSet := by
    intro B hB; rw [Set.disjoint_left]; rintro e rfl heB
    have h2 : s(w₃, v) ∈ edgeUnion (Q_vG :: LR1) := Set.mem_iUnion₂.mpr ⟨B, hB, heB⟩
    rw [hQG_un] at h2; exact h2.2 w₃ (by simp) hw3S
  have hdisj_L : PairwiseEdgeDisj L := by
    have hLR1_disj : PairwiseEdgeDisj LR1 := (List.pairwise_cons.mp hQG_disj).2
    have hQv_LR1 : ∀ B ∈ LR1, Disjoint Q_vG.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet :=
      (List.pairwise_cons.mp hQG_disj).1
    have htail_disj : PairwiseEdgeDisj (L_sub ++ LR1) :=
      List.pairwise_append.mpr ⟨hLsub_disj, hLR1_disj, fun A hA B hB => hLsub_QG_disj A hA B (List.mem_cons_of_mem _ hB)⟩
    refine List.Pairwise.cons (fun Q hQ => ?_) htail_disj
    rw [hM_e]; rcases List.mem_append.mp hQ with hQ1 | hQ2
    · refine Disjoint.union_left ?_ (Disjoint.union_left ?_ (hLsub_QG_disj Q hQ1 Q_vG List.mem_cons_self).symm)
      · exact Set.disjoint_left.mpr fun e he3 heQ => Set.disjoint_left.mp hLsub_P3G_disj (Set.mem_iUnion₂.mpr ⟨Q, hQ1, heQ⟩) he3
      · exact Set.disjoint_left.mpr fun e he heQ => hbridge_not_Lsub (he ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ1, heQ⟩)
    · exact (hP3G_QG_disj Q (List.mem_cons_of_mem _ hQ2)).union_left
        ((hbridge_not_QG Q (List.mem_cons_of_mem _ hQ2)).union_left (hQv_LR1 Q hQ2))
  have hcov_L : edgeUnion L = G.edgeSet := by
    have h1 : edgeUnion L = (edgeUnion L_sub ∪ P₃G.walk.toSubgraph.edgeSet) ∪ ({s(w₃, v)} ∪ edgeUnion (Q_vG :: LR1)) := by
      have happ : edgeUnion (L_sub ++ LR1) = edgeUnion L_sub ∪ edgeUnion LR1 := by
        ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
        constructor
        · rintro ⟨P, hP | hP, he⟩; exact Or.inl ⟨P, hP, he⟩; exact Or.inr ⟨P, hP, he⟩
        · rintro (⟨P, hP, he⟩ | ⟨P, hP, he⟩); exact ⟨P, Or.inl hP, he⟩; exact ⟨P, Or.inr hP, he⟩
      rw [show edgeUnion L = _ from edgeUnion_cons M (L_sub ++ LR1), happ, hM_e, edgeUnion_cons Q_vG LR1]
      ext e; simp only [Set.mem_union]
      constructor
      · rintro ((h | h | h) | (h | h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro ((h | h) | (h | (h | h)))
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h)
    have hSP : edgeUnion L_sub ∪ P₃G.walk.toSubgraph.edgeSet =
        (Sym2.map val '' Hc.edgeSet \ {s(t₁, t₂)}) ∪ {s(t₁, u), s(u, t₂)} := by
      rw [hLsub_un, hP3G_e, ← hP_un, edgeUnion_cons P₁ [P₂, P₃], edgeUnion_cons P₂ [P₃], edgeUnion_cons P₃ [],
        edgeUnion_nil, Set.union_empty, edgeUnion_cons P₁ [P₂], edgeUnion_cons P₂ [], edgeUnion_nil, Set.union_empty]
      ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((⟨⟨e', h12, rfl⟩, hne⟩ | (rfl | rfl)) | ⟨e', h3, rfl⟩)
        · exact Or.inl ⟨⟨e', h12.imp id Or.inl, rfl⟩, hne⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨⟨e', Or.inr (Or.inr h3), rfl⟩, fun h => he1_not_3 ⟨e', h3, h⟩⟩
      · rintro (⟨⟨e', (h1 | h2 | h3), rfl⟩, hne⟩ | (rfl | rfl))
        · exact Or.inl (Or.inl ⟨⟨e', Or.inl h1, rfl⟩, hne⟩)
        · exact Or.inl (Or.inl ⟨⟨e', Or.inr h2, rfl⟩, hne⟩)
        · exact Or.inr ⟨e', h3, rfl⟩
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
    rw [h1, hSP, hQG_un]; ext e; induction e using Sym2.ind with | _ p q =>
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ((⟨⟨e', he', heq⟩, hne⟩ | (h | h)) | (h | h))
      · induction e' using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hHc_real x y he' hne
        · exact (hHc_real x y he' (by rw [Sym2.eq_swap]; exact hne)).symm
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₁.symm; exact hut₁
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₂; exact hut₂.symm
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₃.symm; exact hvw₃
      · exact h.1
    · intro hpq
      by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
      · obtain ⟨x, rfl⟩ := hS_sub p hpS; obtain ⟨y, rfl⟩ := hS_sub q hqS
        have ⟨hHc, hne⟩ := hG_in_Hc x y hpq
        exact Or.inl (Or.inl ⟨⟨s(x, y), hHc, rfl⟩, hne⟩)
      · rcases hcross p q hpq hpS hqS with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
        · exact Or.inr (Or.inl rfl)
      · rcases hcross q p hpq.symm hqS hpS with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr ⟨hpq, fun r hr => by rcases Sym2.mem_iff.mp hr with rfl | rfl; exact hpS; exact hqS⟩)
  -- Step 5: Compute `endCount L z` everywhere!
  have hec_L : ∀ z : V, endCount L z + (if z = w₃ then 1 else 0) + (if z = v then 1 else 0) =
      endCount L_sub z + endCount [P₃G] z + endCount (Q_vG :: LR1) z := fun z => by
    have h1 := hM_ec z
    have h2 : endCount L z = endCount [M] z + endCount L_sub z + endCount LR1 z := by
      rw [show endCount L z = _ from endCount_cons_add M (L_sub ++ LR1) z, endCount_append, endCount_singleton_eq]; omega
    have h3 : endCount (Q_vG :: LR1) z = endCount [Q_vG] z + endCount LR1 z := by
      rw [endCount_cons_add, endCount_singleton_eq]
    omega
  have hec_QG_lift : ∀ z : V, endCount (Q_vG :: LR1) z = if hz : z ∉ S then endCount L_R ⟨z, hz⟩ else 0 := by
    intro z; have := liftSubPiece_endCount (S := Sᶜ) (Q_v :: L_R1) z
    rw [show endCount (Q_vG :: LR1) z = endCount ((Q_v :: L_R1).map liftSubPiece) z from rfl, this]
    by_cases hz : z ∉ S
    · rw [dif_pos (show z ∈ Sᶜ from hz), dif_pos hz]
      exact (perm_endCount hperm1 ⟨z, hz⟩).symm
    · rw [dif_neg (show z ∉ Sᶜ from hz), dif_neg hz]
  have hec_S : ∀ x : Sc, endCount L (val x) = if x = a then 1 else if x = s₀ ∨ x = s₁ then 2 else 0 := by
    intro x
    have h1 := hec_L (val x)
    have hxv : val x ≠ v := fun h => hvS (h ▸ hval_mem x)
    have hP3x : endCount [P₃G] (val x) = endCount [P₃] x := by
      rw [endCount_singleton_eq, endCount_singleton_eq, hP3G_f, hP3G_s]
      simp only [hval_inj.eq_iff]
    rw [if_neg hxv, add_zero, hLsub_ec_S x, hP3x,
      hec_QG_lift (val x), dif_neg (by push Not; exact hval_mem x), add_zero] at h1
    have hsum : endCount [P₁, P₂] x + endCount [P₃] x = endCount [P₁, P₂, P₃] x := by
      simp only [endCount_cons_add, endCount_nil, add_zero]; omega
    rw [hsum, hP_ec x] at h1
    have hxw : val x = w₃ ↔ x = b := ⟨fun h => hval_inj (h.trans hb_val.symm), fun h => h ▸ hb_val⟩
    rw [show (if val x = w₃ then 1 else 0) = if x = b then 1 else 0 by simp only [hxw]] at h1
    by_cases hxa : x = a
    · rw [if_pos (Or.inl hxa), if_neg (hxa ▸ hab)] at h1; rw [if_pos hxa]; omega
    by_cases hxb : x = b
    · rw [if_pos (Or.inr hxb), if_pos hxb] at h1
      rw [if_neg hxa, if_neg (by rintro (h | h); exact hbs0 (hxb ▸ h); exact hbs1 (hxb ▸ h))]; omega
    · rw [if_neg (not_or.mpr ⟨hxa, hxb⟩), if_neg hxb] at h1; rw [if_neg hxa]; omega
  have hec_Sc : ∀ z : (Sᶜ : Set V), endCount L z.1 = if z.1 = v then 0 else endCount L_R z := by
    intro z
    have h1 := hec_L z.1
    have hzw : z.1 ≠ w₃ := fun h => z.2 (h ▸ hw3S)
    have hP3z : endCount [P₃G] z.1 = 0 := by
      rw [hP3G_ec z.1, dif_neg (fun ⟨x, hx⟩ => z.2 (hx ▸ hval_mem x))]
    have hLsub_z : endCount L_sub z.1 = 0 :=
      hLsub_ec_out z.1 (fun x hx => z.2 (hx ▸ hval_mem x))
    rw [if_neg hzw, add_zero, hLsub_z, hP3z, zero_add, zero_add, hec_QG_lift z.1,
      dif_pos (show z.1 ∉ S from z.2),
      show (⟨z.1, show z.1 ∉ S from z.2⟩ : (Sᶜ : Set V)) = z from Subtype.ext rfl] at h1
    by_cases hzv : z.1 = v
    · rw [if_pos hzv, show z = ⟨v, hvS⟩ from Subtype.ext hzv, hR_ec_v] at h1
      dsimp only at h1; rw [hzv, if_pos rfl]; omega
    · rw [if_neg hzv] at h1 ⊢; omega
  -- Step 6: Cleanliness + Budget!
  have hcl : IsCleanDecomp G L := by
    refine ⟨⟨hdisj_L, hcov_L⟩, ?_, ?_⟩
    · intro z hz; by_cases hzS : z ∈ S
      · obtain ⟨x, rfl⟩ := hS_sub z hzS
        have h1 := hec_S x; have hd := hdeg_S x
        by_cases hxa : x = a
        · rw [if_pos hxa] at h1; exact h1
        · rw [if_neg hxa] at hd; exact absurd (by rw [hd]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hz)
      · have hzv : z ≠ v := fun h => by rw [h, hdeg_v] at hz; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
        rw [hec_Sc ⟨z, hzS⟩, if_neg hzv]
        have hd := hR_deg ⟨z, hzS⟩
        by_cases hzu : z = u
        · rw [hzu, hdeg_u] at hz; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
        · rw [if_neg hzu, if_neg hzv, add_zero] at hd; exact hcl_R.2.1 ⟨z, hzS⟩ (by rw [hd]; exact hz)
    · intro z hz; by_cases hzS : z ∈ S
      · obtain ⟨x, rfl⟩ := hS_sub z hzS
        have h1 := hec_S x; have hd := hdeg_S x
        by_cases hxa : x = a
        · rw [if_pos hxa] at hd; exact absurd (by rw [hd]; exact ⟨1, rfl⟩) (Nat.not_odd_iff_even.mpr hz)
        · rw [if_neg hxa] at h1; split_ifs at h1; exact Or.inr h1; exact Or.inl h1
      · rw [hec_Sc ⟨z, hzS⟩]; by_cases hzv : z = v
        · rw [if_pos hzv]; exact Or.inl rfl
        · rw [if_neg hzv]
          have hd := hR_deg ⟨z, hzS⟩
          by_cases hzu : z = u
          · rw [if_pos hzu] at hd; change R.degree ⟨z, hzS⟩ + 2 = G.degree z at hd
            obtain ⟨k, hk⟩ := hz
            exact hcl_R.2.2 ⟨z, hzS⟩ ⟨k - 1, by change R.degree ⟨z, hzS⟩ = _; omega⟩
          · rw [if_neg hzu, if_neg hzv, add_zero] at hd; change R.degree ⟨z, hzS⟩ = G.degree z at hd
            exact hcl_R.2.2 ⟨z, hzS⟩ (by rw [hd]; exact hz)
  have hB0_ge : B₀_R.card + 4 ≤ B₀.card := by
    let F_R : Finset V := B₀_R.image Subtype.val
    let extra_b : V := if v ∈ B₀ then v else w₃
    have hextra_B : extra_b ∈ B₀ := by dsimp only [extra_b]; split_ifs with hvB; exact hvB; exact hv_or_w3.resolve_left hvB
    have hdisj : Disjoint F_R {val s₀, val s₁, val z₀, extra_b} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨w, hw, rfl⟩
      have hiff := (hB0_R_iff w).mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with h | h | h | h
      · exact w.2 (h ▸ hs0S)
      · exact w.2 (h ▸ hs1S)
      · exact w.2 (h ▸ hz0S)
      · dsimp only [extra_b] at h; split_ifs at h
        · exact hiff.2 h
        · exact w.2 (h ▸ hw3S)
    have hsub : F_R ∪ {val s₀, val s₁, val z₀, extra_b} ⊆ B₀ := by
      intro z hz; rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨w, hw, rfl⟩; exact ((hB0_R_iff w).mp hw).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl | rfl | rfl; exact hs0B; exact hs1B; exact hz0B; exact hextra_B
    have hcard4 : ({val s₀, val s₁, val z₀, extra_b} : Finset V).card = 4 := by
      have hex_ne : ∀ x : Sc, x ≠ b → val x ≠ extra_b := fun x hxb => by
        dsimp only [extra_b]; split_ifs
        · exact fun h => hvS (h ▸ hval_mem x)
        · exact fun h => hxb (hval_inj (h.trans hb_val.symm))
      rw [Finset.card_insert_of_notMem (by simp [hval_inj.eq_iff, hs01, hs0z, hex_ne s₀ hbs0.symm]),
        Finset.card_insert_of_notMem (by simp [hval_inj.eq_iff, hs1z, hex_ne s₁ hbs1.symm]),
        Finset.card_pair (hex_ne z₀ hbz0.symm)]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective, hcard4] at hle
    omega
  have hS_le : (B₀ ∩ evenSupport G L).card ≤ (B₀_R ∩ evenSupport R L_R).card + 2 := by
    have hsub : B₀ ∩ evenSupport G L ⊆ ({val s₀, val s₁} : Finset V) ∪ (B₀_R ∩ evenSupport R L_R).image Subtype.val := by
      intro z hz
      have ⟨hzB, hzS_G⟩ := Finset.mem_inter.mp hz; have ⟨hzE, hz2⟩ := mem_evenSupport.mp hzS_G
      rw [Finset.mem_union]
      by_cases hzS : z ∈ S
      · left; obtain ⟨x, rfl⟩ := hS_sub z hzS
        have h1 := hec_S x; rw [hz2] at h1
        by_cases hxa : x = a
        · rw [if_pos hxa] at h1; omega
        · rw [if_neg hxa] at h1
          by_cases h2 : x = s₀ ∨ x = s₁
          · rcases h2 with rfl | rfl <;> simp
          · rw [if_neg h2] at h1; omega
      · right
        have hzv : z ≠ v := fun h => by
          have h1 := hec_Sc ⟨z, hzS⟩; change endCount L z = _ at h1; rw [if_pos h] at h1; omega
        rw [Finset.mem_image]
        refine ⟨⟨z, hzS⟩, Finset.mem_inter.mpr ⟨(hB0_R_iff ⟨z, hzS⟩).mpr ⟨hzB, hzv⟩,
          mem_evenSupport.mpr ⟨?_, ?_⟩⟩, rfl⟩
        · have hd := hR_deg ⟨z, hzS⟩
          by_cases hzu : z = u
          · rw [if_pos hzu] at hd; change R.degree ⟨z, hzS⟩ + 2 = G.degree z at hd
            obtain ⟨k, hk⟩ := hzE; exact ⟨k - 1, by omega⟩
          · rw [if_neg hzu, if_neg hzv, add_zero] at hd; change R.degree ⟨z, hzS⟩ = G.degree z at hd
            rw [hd]; exact hzE
        · have h1 := hec_Sc ⟨z, hzS⟩; change endCount L z = _ at h1; rw [if_neg hzv] at h1; omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({val s₀, val s₁} : Finset V) ((B₀_R ∩ evenSupport R L_R).image Subtype.val)
    rw [Finset.card_pair (fun h => hs01 (hval_inj h)), Finset.card_image_of_injective _ Subtype.val_injective] at h2
    omega
  change 2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card at hbud_R
  exact ⟨L, hcl, by omega⟩

/-- **Type 6 Detachment (`c4_k5e_detach_e1_w3`):**
If `H_of c = K₅ - e` contains ONLY `{e₁, w₃}` (`Even (G.degree w₃)`, `t₃, w₁, w₂ ∉ c`,
`w₃` MAY equal `t₁` or `t₂`!), `c ∈ E_full`, and `v ∈ B₀ ∨ w₃ ∈ B₀` (from `¬HasRule2`),
then `G` is solved DIRECTLY via `hIH` on `G.induce Sᶜ` (`d(u) = 2, d(v) = 3 ⇒ ¬IsBPException`)! -/
lemma c4_k5e_detach_e1_w3 {V : Type*} [Fintype V] [DecidableEq V]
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
    (hv_or_w3 : v ∈ B₀ ∨ w₃ ∈ B₀)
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
    (hw3_ev : Even (G.degree w₃))
    (ht1_in : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c)
    (ht2_in : ∀ ht2 : t₂ ≠ u ∧ t₂ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₂, ht2⟩ = c)
    (hw3_in : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ = c)
    (ht3_out : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ ≠ c)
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
  have ht1S : t₁ ∈ S := ⟨ht1_ne, ht1_in ht1_ne⟩
  have ht2S : t₂ ∈ S := ⟨ht2_ne, ht2_in ht2_ne⟩
  have hw3S : w₃ ∈ S := ⟨hw3_ne, hw3_in hw3_ne⟩
  have ht3S : t₃ ∉ S := fun ⟨_, h⟩ => ht3_out ht3_ne h
  have hw1S : w₁ ∉ S := fun ⟨_, h⟩ => hw1_out hw1_ne h
  have hw2S : w₂ ∉ S := fun ⟨_, h⟩ => hw2_out hw2_ne h
  have hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → (q = u ∧ (p = t₁ ∨ p = t₂)) ∨ (q = v ∧ p = w₃) := by
    intro p q hpq hpS hqS
    by_cases hqu : q = u
    · left; refine ⟨hqu, ?_⟩
      have hp : p ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u p).mpr (hqu ▸ hpq.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact absurd hpS hvS
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hpS ht3S
    by_cases hqv : q = v
    · right; refine ⟨hqv, ?_⟩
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
    c4_k5e_detach_e1_w3_R hconn hΔ huv hdeg_u hdeg_v hNu hNv hw₁₂
      ht3_ne.2 hw1_ne.1 hw2_ne.1 huS hvS ht1S ht2S hw3S ht3S hw1S hw2S hcross hB₀ hIH
  obtain ⟨hcard5, a₀, b₀, ha0b0, hadj_Hc⟩ := hK5e
  have hdeg_Hc := isK5MinusE_degree hcard5 ha0b0 hadj_Hc
  have hdeg_G' := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  let t1c : Sc := ⟨⟨t₁, ht1_ne⟩, ht1_in ht1_ne⟩
  let t2c : Sc := ⟨⟨t₂, ht2_ne⟩, ht2_in ht2_ne⟩
  let w3c : Sc := ⟨⟨w₃, hw3_ne⟩, hw3_in hw3_ne⟩
  have ht12c : t1c ≠ t2c := fun h => ht₁₂ (congrArg (fun k : Sc => k.1.1) h)
  -- `w3c` is odd in `Hc`, so `w3c ∈ {a₀, b₀}`! Orient `{a, b}` so `b = w3c`!
  have hw3_ab : w3c = a₀ ∨ w3c = b₀ := by
    by_contra h; have hd := hdeg_Hc w3c; rw [if_neg h] at hd
    have h1 := hdeg_G' w3c.1
    change ((G'.degree w3c.1 + if w₃ = t₃ then 1 else 0) + if w₃ = w₃ then 1 else 0) = G.degree w₃ at h1
    rw [if_neg htw.symm, if_pos rfl, add_zero, ← degree_induce_component c w3c,
      (degree_eq_fintype_f Hc w3c _ _).trans hd] at h1
    rw [← h1] at hw3_ev; exact absurd hw3_ev (by decide)
  obtain ⟨a, hab, hsab_eq⟩ : ∃ a : Sc, a ≠ w3c ∧ s(a, w3c) = s(a₀, b₀) := by
    rcases hw3_ab with h | h
    · exact ⟨b₀, h ▸ ha0b0.symm, by rw [h, Sym2.eq_swap]⟩
    · exact ⟨a₀, h ▸ ha0b0, by rw [h]⟩
  have hadj_aw : ∀ x y : Sc, x ≠ y → (Hc.Adj x y ↔ s(x, y) ≠ s(a, w3c)) := fun x y hxy => by
    rw [hsab_eq]; exact hadj_Hc x y hxy
  have ht12_not_aw : s(t1c, t2c) ≠ s(a, w3c) := (hadj_aw t1c t2c ht12c).mp (Or.inr (Or.inl rfl))
  have h3_card : ((Finset.univ.erase a).erase w3c).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
  -- Pick `(s₀, s₁, z₀)` among the 3 even vertices of `Hc` so that `s(t1c, t2c) ∉ {s(w3c, z₀), s(z₀, s₀), s(s₀, a), s(a, s₁)}`!
  have hpick_3 : ∃ s₀ s₁ z₀ : Sc,
      a ≠ s₀ ∧ a ≠ s₁ ∧ a ≠ z₀ ∧ w3c ≠ s₀ ∧ w3c ≠ s₁ ∧ w3c ≠ z₀ ∧
      s₀ ≠ s₁ ∧ s₀ ≠ z₀ ∧ s₁ ≠ z₀ ∧
      s(t1c, t2c) ∉ ({s(w3c, z₀), s(z₀, s₀), s(s₀, a), s(a, s₁)} : Set (Sym2 Sc)) := by
    have hnp2 : ∀ p q r s : Sc, (p ≠ r ∧ p ≠ s) ∨ (q ≠ r ∧ q ≠ s) → s(p, q) ≠ s(r, s) := by
      intro p q r s h heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
    by_cases h_a : t1c = a ∨ t2c = a
    · obtain ⟨x, hx_eq⟩ : ∃ x : Sc, x ≠ a ∧ x ≠ w3c ∧ s(t1c, t2c) = s(x, a) := by
        rcases h_a with h1 | h2
        · refine ⟨t2c, fun h => ht12c (h1.trans h.symm), fun h => ht12_not_aw (by rw [h1, h]), by rw [h1, Sym2.eq_swap]⟩
        · refine ⟨t1c, fun h => ht12c (h.trans h2.symm), fun h => ht12_not_aw (by rw [h, h2, Sym2.eq_swap]), by rw [h2]⟩
      have hc2 : (((Finset.univ.erase a).erase w3c).erase x).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx_eq.2.1, Finset.mem_erase.mpr ⟨hx_eq.1, Finset.mem_univ _⟩⟩), h3_card]
      obtain ⟨s₀, s₁, hs01, h2eq⟩ := Finset.card_eq_two.mp hc2
      have hs0m : s₀ ∈ (((Finset.univ.erase a).erase w3c).erase x) := h2eq ▸ Finset.mem_insert_self s₀ {s₁}
      have hs1m : s₁ ∈ (((Finset.univ.erase a).erase w3c).erase x) := h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₁)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs0m hs1m
      refine ⟨s₀, s₁, x, hs0m.2.2.symm, hs1m.2.2.symm, hx_eq.1.symm, hs0m.2.1.symm, hs1m.2.1.symm, hx_eq.2.1.symm,
        hs01, hs0m.1, hs1m.1, ?_⟩
      rw [hx_eq.2.2]; rintro (h | h | h | h)
      · exact hnp2 _ _ _ _ (Or.inr ⟨hab, hx_eq.1.symm⟩) h
      · exact hnp2 _ _ _ _ (Or.inr ⟨hx_eq.1.symm, hs0m.2.2.symm⟩) h
      · exact hnp2 _ _ _ _ (Or.inl ⟨hs0m.1.symm, hx_eq.1⟩) h
      · exact hnp2 _ _ _ _ (Or.inl ⟨hx_eq.1, hs1m.1.symm⟩) h
    · push Not at h_a
      by_cases h_w : t1c = w3c ∨ t2c = w3c
      · obtain ⟨x, hx_eq⟩ : ∃ x : Sc, x ≠ a ∧ x ≠ w3c ∧ s(t1c, t2c) = s(x, w3c) := by
          rcases h_w with h1 | h2
          · exact ⟨t2c, h_a.2, fun h => ht12c (h1.trans h.symm), by rw [h1, Sym2.eq_swap]⟩
          · exact ⟨t1c, h_a.1, fun h => ht12c (h.trans h2.symm), by rw [h2]⟩
        have hc2 : (((Finset.univ.erase a).erase w3c).erase x).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx_eq.2.1, Finset.mem_erase.mpr ⟨hx_eq.1, Finset.mem_univ _⟩⟩), h3_card]
        obtain ⟨s₁, z₀, hs1z, h2eq⟩ := Finset.card_eq_two.mp hc2
        have hs1m : s₁ ∈ (((Finset.univ.erase a).erase w3c).erase x) := h2eq ▸ Finset.mem_insert_self s₁ {z₀}
        have hz0m : z₀ ∈ (((Finset.univ.erase a).erase w3c).erase x) := h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₀)
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs1m hz0m
        refine ⟨x, s₁, z₀, hx_eq.1.symm, hs1m.2.2.symm, hz0m.2.2.symm, hx_eq.2.1.symm, hs1m.2.1.symm, hz0m.2.1.symm,
          hs1m.1.symm, hz0m.1.symm, hs1z, ?_⟩
        rw [hx_eq.2.2]; rintro (h | h | h | h)
        · exact hnp2 _ _ _ _ (Or.inl ⟨hx_eq.2.1, hz0m.1.symm⟩) h
        · exact hnp2 _ _ _ _ (Or.inr ⟨hz0m.2.1.symm, hx_eq.2.1.symm⟩) h
        · exact hnp2 _ _ _ _ (Or.inr ⟨hx_eq.2.1.symm, hab.symm⟩) h
        · exact hnp2 _ _ _ _ (Or.inr ⟨hab.symm, hs1m.2.1.symm⟩) h
      · push Not at h_w
        have hc1 : ((((Finset.univ.erase a).erase w3c).erase t1c).erase t2c).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht12c.symm, Finset.mem_erase.mpr ⟨h_w.2, Finset.mem_erase.mpr ⟨h_a.2, Finset.mem_univ _⟩⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h_w.1, Finset.mem_erase.mpr ⟨h_a.1, Finset.mem_univ _⟩⟩), h3_card]
        obtain ⟨z₀, hz_eq⟩ := Finset.card_eq_one.mp hc1
        have hz0m : z₀ ∈ ((((Finset.univ.erase a).erase w3c).erase t1c).erase t2c) := hz_eq ▸ Finset.mem_singleton_self z₀
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz0m
        refine ⟨t1c, t2c, z₀, h_a.1.symm, h_a.2.symm, hz0m.2.2.2.symm, h_w.1.symm, h_w.2.symm, hz0m.2.2.1.symm,
          ht12c, hz0m.2.1.symm, hz0m.1.symm, ?_⟩
        rintro (h | h | h | h)
        · exact hnp2 _ _ _ _ (Or.inl ⟨h_w.1, hz0m.2.1.symm⟩) h
        · exact hnp2 _ _ _ _ (Or.inr ⟨hz0m.1.symm, ht12c.symm⟩) h
        · exact hnp2 _ _ _ _ (Or.inr ⟨ht12c.symm, h_a.2⟩) h
        · exact hnp2 _ _ _ _ (Or.inl ⟨h_a.1, ht12c⟩) h
  obtain ⟨s₀, s₁, z₀, has0, has1, haz0, hws0, hws1, hwz0, hs01, hs0z, hs1z, he1_not_P3⟩ := hpick_3
  obtain ⟨P₁, P₂, P₃, hP_disj, hP_un, _, _, _, _, hP3f, _, hP3_e, hP_ec⟩ :=
    k5MinusE_clean_with_Pb_f hcard5 hab has0 has1 haz0 hws0 hws1 hwz0 hs01 hs0z hs1z hadj_aw
  have hval_inj : Function.Injective (fun x : Sc => x.1.1) := fun _ _ h => Subtype.ext (Subtype.ext h)
  have he1_not_3 : s(t₁, t₂) ∉ Sym2.map (fun x : Sc => x.1.1) '' P₃.walk.toSubgraph.edgeSet := by
    rintro ⟨e', he', heq⟩
    have he'_eq : e' = s(t1c, t2c) := Sym2.map.injective hval_inj (by simpa [Sym2.map_mk] using heq)
    rw [he'_eq, hP3_e] at he'; exact he1_not_P3 he'
  have he1_in_12 : s(t₁, t₂) ∈ Sym2.map (fun x : Sc => x.1.1) '' edgeUnion [P₁, P₂] := by
    have he1_Hc : s(t1c, t2c) ∈ edgeUnion [P₁, P₂, P₃] := by rw [hP_un]; exact Or.inr (Or.inl rfl)
    rw [edgeUnion_cons P₁ [P₂, P₃], edgeUnion_cons P₂ [P₃], edgeUnion_cons P₃ [], edgeUnion_nil, Set.union_empty] at he1_Hc
    rcases he1_Hc with h1 | h2 | h3
    · exact ⟨s(t1c, t2c), by rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty]; exact Or.inl h1, rfl⟩
    · exact ⟨s(t1c, t2c), by rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty]; exact Or.inr h2, rfl⟩
    · exact absurd (hP3_e ▸ h3) he1_not_P3
  have hHc_real : ∀ x y : Sc, Hc.Adj x y → s(x.1.1, y.1.1) ≠ s(t₁, t₂) → G.Adj x.1.1 y.1.1 := by
    intro x y hxy hne; rcases hxy with hG | he1 | he2
    · exact hG
    · exact absurd he1 hne
    · exfalso; rcases Sym2.eq_iff.mp he2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hw1S (h1 ▸ ⟨x.1.2, x.2⟩)
      · exact hw2S (h1 ▸ ⟨x.1.2, x.2⟩)
  have hG_in_Hc : ∀ x y : Sc, G.Adj x.1.1 y.1.1 → Hc.Adj x y ∧ s(x.1.1, y.1.1) ≠ s(t₁, t₂) := by
    intro x y hG; refine ⟨Or.inl hG, fun heq => ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hG; exact hnt hG
    · rw [h1, h2] at hG; exact hnt hG.symm
  have hdeg_S_eq : ∀ x : Sc, G.degree x.1.1 = if x = a then 3 else 4 := fun x => by
    have hd := hdeg_G' x.1
    have hxt : x.1.1 ≠ t₃ := fun h => ht3S (h ▸ ⟨x.1.2, x.2⟩)
    change ((G'.degree x.1 + if x.1.1 = t₃ then 1 else 0) + if x.1.1 = w₃ then 1 else 0) = G.degree x.1.1 at hd
    rw [if_neg hxt, add_zero, ← degree_induce_component c x] at hd
    have hHc_d : Hc.degree x = if x = a₀ ∨ x = b₀ then 3 else 4 :=
      (degree_eq_fintype_f Hc x _ _).trans (hdeg_Hc x)
    have hxw : x.1.1 = w₃ ↔ x = w3c := ⟨fun h => Subtype.ext (Subtype.ext h), congrArg (fun k : Sc => k.1.1)⟩
    have hxab : (x = a₀ ∨ x = b₀) ↔ (x = a ∨ x = w3c) := by
      have : x ∈ s(a₀, b₀) ↔ x ∈ s(a, w3c) := by rw [← hsab_eq]
      simpa only [Sym2.mem_iff] using this
    rw [hHc_d] at hd; simp only [hxab] at hd
    by_cases hxa : x = a
    · rw [if_pos (Or.inl hxa), if_neg (by intro h; exact hab (hxa.symm.trans (hxw.mp h)))] at hd
      rw [if_pos hxa]; omega
    by_cases hxwb : x = w3c
    · rw [if_pos (Or.inr hxwb), if_pos (hxw.mpr hxwb)] at hd
      rw [if_neg hxa]; omega
    · rw [if_neg (not_or.mpr ⟨hxa, hxwb⟩), if_neg (fun h => hxwb (hxw.mp h))] at hd
      rw [if_neg hxa]; omega
  have hfull_ev : ∀ x : Sc, x ≠ a → x ≠ w3c → x.1.1 ∈ B₀ := by
    intro x hxa hxw
    have hnotab : ¬(x = a₀ ∨ x = b₀) := by
      intro h; have : x ∈ s(a, w3c) := hsab_eq.symm ▸ (h.elim (fun h' => h' ▸ Sym2.mem_mk_left _ _) (fun h' => h' ▸ Sym2.mem_mk_right _ _))
      rcases Sym2.mem_iff.mp this with h' | h'; exact hxa h'; exact hxw h'
    have h4 := hdeg_Hc x; rw [if_neg hnotab] at h4
    exact hfull x (even_degree_of_eq_f Hc x h4 ⟨2, rfl⟩)
  exact c4_k5e_detach_e1_w3_glue huS hvS huv.ne hdeg_u hdeg_v hut₁ hut₂ hvw₃
    (fun x : Sc => x.1.1) hval_inj (fun x => show x.1.1 ∈ S from ⟨x.1.2, x.2⟩)
    (fun p hpS => ⟨⟨⟨p, hpS.choose⟩, hpS.choose_spec⟩, rfl⟩)
    hab hs01 hs0z hs1z has0 has1 haz0 hws0 hws1 hwz0 rfl
    hHc_real hG_in_Hc hcross hdeg_S_eq hR_deg
    (hfull_ev s₀ has0.symm hws0.symm) (hfull_ev s₁ has1.symm hws1.symm) (hfull_ev z₀ haz0.symm hwz0.symm)
    hv_or_w3 hB0_R_iff hcl_R hbud_R hP_disj hP_un hP3f he1_in_12 he1_not_3 hP_ec

end Erdos583.C5R2H1Bridge
