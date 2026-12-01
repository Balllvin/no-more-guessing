import C6MinCE

/-!
# Erdős Problem 583 — Odd-Order Minimum Degree ≥ 3 Reduction (Coworker 6)

Builds on `C6MinCE.olean` (Odd-Order 2-Connectivity) to prove with ZERO sorry:
1. `hasPathDecomp_of_ih`: clean transfer of strong IH across arbitrary `[Fintype W]`.
2. `extend_induce_decomp_by_one_path`: adding a single path covering all edges outside `G[S]`.
3. `connected_delVert_of_deg_one`: deleting a degree-1 vertex preserves connectivity (`n ≥ 2`).
4. `odd_order_deg_le_two_reduces`: **δ(G) ≥ 3** for every odd-order minimal counterexample (`n ≥ 3`)!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C6MinCE

namespace Erdos583.C6MinCE2

/-! ## 1. Helper: Transferring `hIH` to arbitrary `[Fintype W]` -/

lemma hasPathDecomp_of_ih {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) (hH : H.Connected) (hlt : Fintype.card W < Fintype.card V)
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (K : SimpleGraph (Fin m)), K.Connected →
      HasPathDecomp K ((m + 1) / 2)) :
    HasPathDecomp H ((Fintype.card W + 1) / 2) := by
  classical
  let eqv : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap eqv.symm
  let iso : H ≃g H' := { toEquiv := eqv, map_rel_iff' := by intro a b; simp [H'] }
  obtain ⟨D', hP', hDec', hCard'⟩ := hIH (Fintype.card W) hlt H' (hH.map iso.toHom iso.surjective)
  refine ⟨D'.image (Subgraph.map iso.symm.toHom), ?_, isDecomposition_map_iso iso.symm hDec',
    le_trans Finset.card_image_le hCard'⟩
  intro K hK
  rcases Finset.mem_image.mp hK with ⟨K', hK', rfl⟩
  exact IsPathSubgraph.map_of_injective iso.symm.toHom iso.symm.injective (hP' K' hK')

/-! ## 2. Adding a Single Path Covering All Edges Incident to a Deleted Vertex Set -/

/-- If `G.induce S` has a path decomposition `D'` and the remaining edges `G.edgeSet \ E(G[S])`
are covered by a single simple path `p` in `G` (disjoint from `E(G[S])`), then
`HasPathDecomp G (D'.card + 1)`. -/
lemma extend_induce_decomp_by_one_path {V : Type*}
    {G : SimpleGraph V} {S : Set V}
    {D' : Finset (G.induce S).Subgraph}
    (hP' : ∀ H ∈ D', Erdos583.IsPathSubgraph H)
    (hDec' : IsDecomposition (G.induce S) D')
    {u w : V} (p : G.Walk u w) (hp : p.IsPath)
    (hdisj : ∀ e ∈ p.toSubgraph.edgeSet, ∀ a b : V, e = s(a, b) → ¬(a ∈ S ∧ b ∈ S))
    (hcover : ∀ a b : V, G.Adj a b → ¬(a ∈ S ∧ b ∈ S) → s(a, b) ∈ p.toSubgraph.edgeSet) :
    HasPathDecomp G (D'.card + 1) := by
  classical
  let f := indHom G S
  have hf := indHom_injective G S
  let E := D'.image (Subgraph.map f)
  have hp_disj_E : ∀ H ∈ E, Disjoint p.toSubgraph.edgeSet H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨K, _, rfl⟩
    rw [Subgraph.edgeSet_map, Set.disjoint_left]
    rintro e hep ⟨e₀, _, rfl⟩
    induction e₀ using Sym2.ind with | _ a b =>
    exact hdisj _ hep a.val b.val rfl ⟨a.property, b.property⟩
  refine ⟨insert p.toSubgraph E, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hE
    · exact ⟨u, w, p, hp, rfl⟩
    · rcases Finset.mem_image.mp hE with ⟨K, hK, rfl⟩
      exact IsPathSubgraph.map_induce G S (hP' K hK)
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with rfl | h1 <;> rcases hH₂ with rfl | h2
    · exact absurd rfl hne
    · exact hp_disj_E H₂ h2
    · exact (hp_disj_E H₁ h1).symm
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map f).edgeSet (K₂.map f).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hf) (hDec'.1 hK₁ hK₂ hKne)
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
    constructor
    · rintro ⟨H, rfl | hE, he⟩
      · induction e using Sym2.ind with | _ a b => exact p.toSubgraph.adj_sub he
      · rcases Finset.mem_image.mp hE with ⟨K, _, rfl⟩
        rw [Subgraph.edgeSet_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ a b => exact K.adj_sub he₀
    · intro heG
      induction e using Sym2.ind with | _ a b =>
      by_cases hab : a ∈ S ∧ b ∈ S
      · have heS : s((⟨a, hab.1⟩ : S), ⟨b, hab.2⟩) ∈ (G.induce S).edgeSet := heG
        rw [← hDec'.2] at heS
        rcases Set.mem_iUnion₂.mp heS with ⟨K, hK, heK⟩
        refine ⟨K.map f, Or.inr (Finset.mem_image.mpr ⟨K, hK, rfl⟩), ?_⟩
        rw [Subgraph.edgeSet_map]
        exact ⟨s(⟨a, hab.1⟩, ⟨b, hab.2⟩), heK, rfl⟩
      · exact ⟨p.toSubgraph, Or.inl rfl, hcover a b heG hab⟩
  · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_image_le 1)

/-! ## 3. Degree-1 and Degree-2 Reductions on Odd Order (`δ(G) ≥ 3`!) -/

/-- Deleting a degree-1 vertex `v` from a connected graph on `n ≥ 2` vertices leaves a connected graph. -/
lemma connected_delVert_of_deg_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (v : V) (hdeg : G.degree v = 1) (hn : 2 ≤ Fintype.card V) :
    (delVert G v).Connected := by
  classical
  have hne : Nonempty {x : V // x ≠ v} := by
    have : 1 < Fintype.card V := by omega
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card this v
    exact ⟨⟨w, hw⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p⟩ := hG a.val b.val
  let q := p.toPath.val
  have hq : q.IsPath := p.toPath.property
  have hv_not : v ∉ q.support := by
    intro hmem
    rw [Walk.mem_support_iff_exists_getVert] at hmem
    rcases hmem with ⟨i, hi_eq, hi_le⟩
    have hi0 : i ≠ 0 := by intro h0; subst h0; simp at hi_eq; exact a.property hi_eq
    have hil : i ≠ q.length := by intro hl; subst hl; simp at hi_eq; exact b.property hi_eq
    have hnc2 : (q.toSubgraph.neighborSet (q.getVert i)).ncard = 2 :=
      hq.ncard_neighborSet_toSubgraph_internal_eq_two hi0 (lt_of_le_of_ne hi_le hil)
    rw [hi_eq] at hnc2
    have hsub : q.toSubgraph.neighborSet v ⊆ G.neighborSet v :=
      fun w hw => q.toSubgraph.adj_sub hw
    have hle : (q.toSubgraph.neighborSet v).ncard ≤ (G.neighborSet v).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hdeg_eq : (G.neighborSet v).ncard = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      congr 1; ext w; simp
    omega
  have hlift : ∀ {u₁ u₂ : V} (w : G.Walk u₁ u₂), v ∉ w.support →
      ∀ (hu₁ : u₁ ≠ v) (hu₂ : u₂ ≠ v), (delVert G v).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
    intro u₁ u₂ w
    induction w with
    | nil => intro _ hu₁ hu₂; exact Reachable.refl _
    | cons hadj w' ih =>
      rename_i x y z
      intro hnot hx hz
      have hy : y ≠ v := fun h => hnot (by subst h; simp [Walk.support_cons, Walk.start_mem_support])
      have hnot' : v ∉ w'.support := fun h => hnot (by simp [Walk.support_cons, h])
      exact (Adj.reachable (show (delVert G v).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)).trans (ih hnot' hy hz)
  exact hlift q hv_not a.property b.property

/-- **Odd-Order Minimum Degree ≥ 3 (`δ(G) ≥ 3`):**
If `G` is a connected graph on ODD order `n ≥ 3` containing a vertex `v` of degree `≤ 2`,
and Gallai's conjecture holds for all connected graphs on strictly fewer than `n` vertices,
then Gallai's conjecture holds for `G`! -/
theorem odd_order_deg_le_two_reduces {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hodd : Odd (Fintype.card V)) (hn3 : 3 ≤ Fintype.card V)
    (v : V) (hdeg : G.degree v ≤ 2)
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)), H.Connected →
      HasPathDecomp H ((m + 1) / 2)) :
    HasPathDecomp G ((Fintype.card V + 1) / 2) := by
  classical
  have hdeg_pos : 1 ≤ G.degree v := by
    have : 1 < Fintype.card V := by omega
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card this v
    obtain ⟨p⟩ := hG v w
    cases p with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨u, (mem_neighborFinset G v u).mpr hadj⟩
  have hcard_del : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hdel_lt : Fintype.card {x : V // x ≠ v} < Fintype.card V := by omega
  have hbud : (Fintype.card {x : V // x ≠ v} + 1) / 2 + 1 = (Fintype.card V + 1) / 2 := by
    rcases hodd with ⟨k, hk⟩; omega
  -- Case 1: `G.degree v = 1`
  by_cases hdeg1 : G.degree v = 1
  · have hconn_del := connected_delVert_of_deg_one G hG v hdeg1 (by omega)
    obtain ⟨D', hP', hDec', hC'⟩ := hasPathDecomp_of_ih (delVert G v) hconn_del hdel_lt hIH
    have hcard1 : (G.neighborFinset v).card = 1 := by rwa [G.card_neighborFinset_eq_degree]
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
    have hva : G.Adj v a := (mem_neighborFinset G v a).mp (by rw [ha_eq]; simp)
    let p : G.Walk v a := Walk.cons hva Walk.nil
    have hp : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hva.ne])
    obtain ⟨D, hP, hDec, hC⟩ := extend_induce_decomp_by_one_path (S := {x : V | x ≠ v})
      hP' hDec' p hp
      (by
        intro e he x y hxy hmem
        simp only [p, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_singleton] at he
        rw [he] at hxy
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmem.1 rfl
        · exact hmem.2 rfl)
      (by
        intro x y hxy hnot
        have hxv_or_yv : x = v ∨ y = v := by
          by_contra h; push Not at h; exact hnot ⟨h.1, h.2⟩
        simp only [p, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_singleton]
        rcases hxv_or_yv with rfl | rfl
        · have hy : y = a := by
            have := (mem_neighborFinset G x y).mpr hxy
            rw [ha_eq, Finset.mem_singleton] at this; exact this
          subst hy; rfl
        · have hx : x = a := by
            have := (mem_neighborFinset G y x).mpr hxy.symm
            rw [ha_eq, Finset.mem_singleton] at this; exact this
          subst hx; exact Sym2.eq_swap)
    exact ⟨D, hP, hDec, by omega⟩
  · -- Case 2: `G.degree v = 2`!
    have hdeg2 : G.degree v = 2 := by omega
    have hcard2 : (G.neighborFinset v).card = 2 := by rwa [G.card_neighborFinset_eq_degree]
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Finset.card_eq_two.mp hcard2
    have hva : G.Adj v a := (mem_neighborFinset G v a).mp (by rw [hab_eq]; simp)
    have hvb : G.Adj v b := (mem_neighborFinset G v b).mp (by rw [hab_eq]; simp)
    by_cases hconn_del : (delVert G v).Connected
    · -- Subcase 2a: `G - v` is connected! Use IH on `G - v` + the 2-edge path `a - v - b`!
      obtain ⟨D', hP', hDec', hC'⟩ := hasPathDecomp_of_ih (delVert G v) hconn_del hdel_lt hIH
      let p : G.Walk a b := Walk.cons hva.symm (Walk.cons hvb Walk.nil)
      have hp : p.IsPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hvb.ne]), ?_⟩
        simp [Walk.support_cons, hva.ne.symm, hab_ne]
      obtain ⟨D, hP, hDec, hC⟩ := extend_induce_decomp_by_one_path (S := {x : V | x ≠ v})
        hP' hDec' p hp
        (by
          intro e he x y hxy hmem
          simp only [p, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hxy
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem.2 rfl
            · exact hmem.1 rfl
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hxy
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem.1 rfl
            · exact hmem.2 rfl)
        (by
          intro x y hxy hnot
          have hxv_or_yv : x = v ∨ y = v := by
            by_contra h; push Not at h; exact hnot ⟨h.1, h.2⟩
          simp only [p, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false]
          rcases hxv_or_yv with rfl | rfl
          · have hy := (mem_neighborFinset G x y).mpr hxy
            rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · left; exact Sym2.eq_swap
            · right; rfl
          · have hx := (mem_neighborFinset G y x).mpr hxy.symm
            rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · left; rfl
            · right; exact Sym2.eq_swap)
      exact ⟨D, hP, hDec, by omega⟩
    · -- Subcase 2b: `G - v` is disconnected! Then `v` is a cut-vertex!
      let a' : {x : V // x ≠ v} := ⟨a, hva.ne.symm⟩
      let b' : {x : V // x ≠ v} := ⟨b, hvb.ne.symm⟩
      have hlift_del : ∀ {u₁ u₂ : V} (z : G.Walk u₁ u₂), v ∉ z.support →
          ∀ (hu₁ : u₁ ≠ v) (hu₂ : u₂ ≠ v),
            (delVert G v).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
        intro u₁ u₂ z
        induction z with
        | nil => intro _ _ _; exact Reachable.refl _
        | cons hadj z' ih =>
          rename_i x₁ y₁ z₁
          intro hnot hx₁ hz₁
          have hy₁ : y₁ ≠ v := fun h => hnot (by subst h; simp [Walk.support_cons, Walk.start_mem_support])
          have hnot' : v ∉ z'.support := fun h => hnot (by simp [Walk.support_cons, h])
          exact (Adj.reachable (show (delVert G v).Adj ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ from hadj)).trans
            (ih hnot' hy₁ hz₁)
      have hreach_ab_aux : ∀ {z : V} (q : G.Walk v z), q.IsPath → ∀ (hz : z ≠ v),
          (delVert G v).Reachable a' ⟨z, hz⟩ ∨ (delVert G v).Reachable b' ⟨z, hz⟩ := by
        intro z q hq hz
        cases q with
        | nil => exact absurd rfl hz
        | @cons _ mid _ hstep q' =>
          have hmid_mem := (mem_neighborFinset G v mid).mpr hstep
          rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hmid_mem
          have hv_not_q' : v ∉ q'.support := ((Walk.cons_isPath_iff hstep q').mp hq).2
          rcases hmid_mem with rfl | rfl
          · left; exact hlift_del q' hv_not_q' hva.ne.symm hz
          · right; exact hlift_del q' hv_not_q' hvb.ne.symm hz
      have hreach_ab : ∀ u : {x : V // x ≠ v},
          (delVert G v).Reachable a' u ∨ (delVert G v).Reachable b' u := by
        intro u
        obtain ⟨w⟩ := hG v u.val
        exact hreach_ab_aux w.toPath.val w.toPath.property u.property
      have hnot_reach_ab : ¬ (delVert G v).Reachable a' b' := by
        intro hr
        apply hconn_del
        have : Nonempty {x : V // x ≠ v} := ⟨a'⟩
        refine SimpleGraph.Connected.mk fun x y => ?_
        have hax : (delVert G v).Reachable a' x :=
          (hreach_ab x).elim id (fun hb => hr.trans hb)
        have hay : (delVert G v).Reachable a' y :=
          (hreach_ab y).elim id (fun hb => hr.trans hb)
        exact hax.symm.trans hay
      let S₁ : Set V := {u : V | u = v ∨ ∃ (hu : u ≠ v), (delVert G v).Reachable a' ⟨u, hu⟩}
      let S₂ : Set V := {u : V | u = v ∨ ∃ (hu : u ≠ v), (delVert G v).Reachable b' ⟨u, hu⟩}
      refine odd_order_cut_vertex_reduces G S₁ S₂ v hodd ?_ ?_ ?_ ?_ ?_ ?_ ?_ hIH
      · ext u; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases huv : u = v
        · exact Or.inl (Or.inl huv)
        · rcases hreach_ab ⟨u, huv⟩ with h | h
          · exact Or.inl (Or.inr ⟨huv, h⟩)
          · exact Or.inr (Or.inr ⟨huv, h⟩)
      · ext u; simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | ⟨hu, ha⟩, h2 | ⟨_, hb⟩⟩
          · exact h1
          · exact h1
          · exact h2
          · exact absurd (ha.trans hb.symm) hnot_reach_ab
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · intro x y hxy
        by_cases hxv : x = v
        · subst hxv
          have hy := (mem_neighborFinset G x y).mpr hxy
          rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · left; exact ⟨Or.inl rfl, Or.inr ⟨hva.ne.symm, Reachable.refl a'⟩⟩
          · right; exact ⟨Or.inl rfl, Or.inr ⟨hvb.ne.symm, Reachable.refl b'⟩⟩
        · by_cases hyv : y = v
          · subst hyv
            have hx := (mem_neighborFinset G y x).mpr hxy.symm
            rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · left; exact ⟨Or.inr ⟨hva.ne.symm, Reachable.refl a'⟩, Or.inl rfl⟩
            · right; exact ⟨Or.inr ⟨hvb.ne.symm, Reachable.refl b'⟩, Or.inl rfl⟩
          · rcases hreach_ab ⟨x, hxv⟩ with ha | hb
            · left
              have hy : (delVert G v).Reachable a' ⟨y, hyv⟩ :=
                ha.trans (Adj.reachable (show (delVert G v).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy))
              exact ⟨Or.inr ⟨hxv, ha⟩, Or.inr ⟨hyv, hy⟩⟩
            · right
              have hy : (delVert G v).Reachable b' ⟨y, hyv⟩ :=
                hb.trans (Adj.reachable (show (delVert G v).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy))
              exact ⟨Or.inr ⟨hxv, hb⟩, Or.inr ⟨hyv, hy⟩⟩
      · have hv₁ : v ∈ S₁ := Or.inl rfl
        have ha₁ : a ∈ S₁ := Or.inr ⟨hva.ne.symm, Reachable.refl a'⟩
        have : Nonempty S₁ := ⟨⟨v, hv₁⟩⟩
        refine SimpleGraph.Connected.mk fun x y => ?_
        have hto_v : ∀ z : S₁, (G.induce S₁).Reachable ⟨v, hv₁⟩ z := by
          intro z
          rcases z.property with hzv | ⟨hzv, hr⟩
          · have heq : (⟨v, hv₁⟩ : S₁) = z := Subtype.ext hzv.symm
            rw [heq]
          · have hstep : (G.induce S₁).Reachable ⟨v, hv₁⟩ ⟨a, ha₁⟩ := Adj.reachable hva
            have hlift : ∀ {u₁ u₂ : {w : V // w ≠ v}},
                (delVert G v).Reachable a' u₁ → (delVert G v).Reachable u₁ u₂ →
                ∀ (h1 : u₁.val ∈ S₁) (h2 : u₂.val ∈ S₁),
                  (G.induce S₁).Reachable ⟨u₁.val, h1⟩ ⟨u₂.val, h2⟩ := by
              intro u₁ u₂ hru₁ ⟨w⟩
              induction w with
              | nil => intro _ _; exact Reachable.refl _
              | cons hadj w' ih =>
                rename_i p₁ p₂ p₃
                intro h1 h3
                have hr2 : (delVert G v).Reachable a' p₂ := hru₁.trans (Adj.reachable hadj)
                have h2 : p₂.val ∈ S₁ := Or.inr ⟨p₂.property, hr2⟩
                exact (Adj.reachable (show (G.induce S₁).Adj ⟨p₁.val, h1⟩ ⟨p₂.val, h2⟩ from hadj)).trans
                  (ih hr2 h2 h3)
            exact hstep.trans (hlift (Reachable.refl a') hr ha₁ z.property)
        exact (hto_v x).symm.trans (hto_v y)
      · have hv₂ : v ∈ S₂ := Or.inl rfl
        have hb₂ : b ∈ S₂ := Or.inr ⟨hvb.ne.symm, Reachable.refl b'⟩
        have : Nonempty S₂ := ⟨⟨v, hv₂⟩⟩
        refine SimpleGraph.Connected.mk fun x y => ?_
        have hto_v : ∀ z : S₂, (G.induce S₂).Reachable ⟨v, hv₂⟩ z := by
          intro z
          rcases z.property with hzv | ⟨hzv, hr⟩
          · have heq : (⟨v, hv₂⟩ : S₂) = z := Subtype.ext hzv.symm
            rw [heq]
          · have hstep : (G.induce S₂).Reachable ⟨v, hv₂⟩ ⟨b, hb₂⟩ := Adj.reachable hvb
            have hlift : ∀ {u₁ u₂ : {w : V // w ≠ v}},
                (delVert G v).Reachable b' u₁ → (delVert G v).Reachable u₁ u₂ →
                ∀ (h1 : u₁.val ∈ S₂) (h2 : u₂.val ∈ S₂),
                  (G.induce S₂).Reachable ⟨u₁.val, h1⟩ ⟨u₂.val, h2⟩ := by
              intro u₁ u₂ hru₁ ⟨w⟩
              induction w with
              | nil => intro _ _; exact Reachable.refl _
              | cons hadj w' ih =>
                rename_i p₁ p₂ p₃
                intro h1 h3
                have hr2 : (delVert G v).Reachable b' p₂ := hru₁.trans (Adj.reachable hadj)
                have h2 : p₂.val ∈ S₂ := Or.inr ⟨p₂.property, hr2⟩
                exact (Adj.reachable (show (G.induce S₂).Adj ⟨p₁.val, h1⟩ ⟨p₂.val, h2⟩ from hadj)).trans
                  (ih hr2 h2 h3)
            exact hstep.trans (hlift (Reachable.refl b') hr hb₂ z.property)
        exact (hto_v x).symm.trans (hto_v y)
      · have hsub : ({v, a} : Set V) ⊆ S₁ := by
          intro z hz; rcases hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨hva.ne.symm, Reachable.refl a'⟩
        have h2 : ({v, a} : Set V).ncard = 2 := Set.ncard_pair hva.ne
        exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite S₁)
      · have hsub : ({v, b} : Set V) ⊆ S₂ := by
          intro z hz; rcases hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨hvb.ne.symm, Reachable.refl b'⟩
        have h2 : ({v, b} : Set V).ncard = 2 := Set.ncard_pair hvb.ne
        exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite S₂)

end Erdos583.C6MinCE2
