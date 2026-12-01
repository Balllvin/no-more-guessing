/-
`c2_four_reg_close.lean` — Coworker 2:
1. Odd-order `deg(v) ≤ 5` even-neighbor lift (ALL `Δ`!) via `C3FanDelta4.fan_absorb_at_isolated_pivot`,
   generalizing `erdos_583_eulerian_delta_le_four` to arbitrary `Δ` and `G.degree v ≤ 5`.
2. Unconditional 4-cycle absorption (`c4_absorb_any_path`, ALL `Δ`!) via `S1` + `S4_internal`
   (`C2FourRegTri244.cycle_path_internal_posa`) with exact `endCount +2` at a single vertex,
   plus length-3 wrapper `triangle_absorb_any_path_of_length_three`.
3. Exact vertex-disjoint cycle decomposition (`two_regular_cycle_decomp`) of every finite
   2-regular simple graph (plugs directly into `petersen_four_regular_two_factors`).
4. Complete 4-regular `n = 6` (`K_{2,2,2}`) two-Hamiltonian-6-cycle decomposition, giving
   `HasCleanPair`, `PTreeStrong`, and 3-path decomposition.
5. Unconditional `Erdos583` for EVERY Hamiltonian 4-regular graph (`n ≥ 5`) and every
   `Hamiltonian cycle ⊔ 2-factor` (`n = 5` or `n ≥ 7`).
6. Arbitrary-`Δ` minimal-cycle `S4_internal` chord lock (`minimal_no_S4_internal`,
   `minimal_first_hit_cycle_nbr_pred_in_cycle`, `minimal_path_touching_cycle_two_chords`)
   and all-even `Δ ≤ 4` no-endpoint-on-cycle lock (`no_path_endpoint_on_cycle_of_all_even`).
-/

import C2FourRegTri244
import C3FanDelta4
import C3Deg2Inline
import C1Delta4VertexLock

set_option linter.style.moduleDocstring false
set_option maxHeartbeats 400000

namespace Erdos583.C2FourRegClose

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C3CycleKill
open Erdos583.C1LocalPivot
open Erdos583.C3FanDelta4
open Erdos583.C3Deg2Inline
open Erdos583.C2FourRegTri244
open Erdos583.C6LovaszFull
open Erdos583.C6LovaszExtremal
open Erdos583.C1Delta4VertexLock

/-! ## 1. Odd-Order `deg(v) ≤ 5` Even-Neighbor Lift (Arbitrary `Δ`!) -/

/-- **Odd-Order `deg(v) ≤ 5` Even-Neighbor Lift (Path-List Form, Arbitrary `Δ`!):**
Let `G` have **ODD** order `|V| = 2k + 1` and a vertex `v` with `G.degree v ≤ 5` such that
every neighbor `u` of `v` has **even** degree in `G`.
If `G - v` admits a path decomposition of size `≤ (|V| - 1) / 2`, then `G` admits a path
decomposition of size `≤ (|V| + 1) / 2`!
(Uses `C3FanDelta4.fan_absorb_at_isolated_pivot`: `(5 / 2 + 1) / 2 = 1`!) -/
theorem hasPathListDecomp_odd_of_delete_vertex_le_five_even_nbrs
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    (v : V) (hv_deg : G.degree v ≤ 5)
    (heven_nbr : ∀ u : V, G.Adj v u → Even (G.degree u))
    (hSub : ∃ L' : List (PathPiece (G.induce ({v}ᶜ : Set V))),
      IsPathListDecomp (G.induce ({v}ᶜ : Set V)) L' ∧
      L'.length ≤ (Fintype.card V - 1) / 2) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  classical
  obtain ⟨L', ⟨hpd', hu'⟩, hlen'⟩ := hSub
  let S : Set V := ({v}ᶜ : Set V)
  let emb : G.induce S →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  let L : List (PathPiece G) := L'.map (PathPiece.map emb hemb_inj)
  have hL_pd : PairwiseEdgeDisj L := hpd'.map emb hemb_inj
  have hL_len : L.length = L'.length := List.length_map _
  have hL_avoid : ∀ P ∈ L, v ∉ P.walk.support := by
    intro P hPL hvP
    rcases List.mem_map.mp hPL with ⟨Q, _, rfl⟩
    rw [PathPiece.map_support] at hvP
    rcases List.mem_map.mp hvP with ⟨u, _, hu_eq⟩
    exact u.property (Set.mem_singleton_iff.mpr hu_eq)
  let B : Finset V := G.neighborFinset v
  have hB_card : B.card ≤ 5 := by rw [card_neighborFinset_eq_degree]; exact hv_deg
  have hB_adj : ∀ b ∈ B, G.Adj v b := fun b hb => (mem_neighborFinset G v b).mp hb
  have hB_end : ∀ b ∈ B, 1 ≤ endCount L b := by
    intro b hbB
    have hvb : G.Adj v b := hB_adj b hbB
    have hbv : b ≠ v := hvb.ne.symm
    let b' : S := ⟨b, hbv⟩
    have hodd_b' : Odd ((G.induce S).degree b') := by
      have hnb_eq : G.neighborFinset b =
          insert v (((G.induce S).neighborFinset b').image Subtype.val) := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Subtype.exists]
        constructor
        · intro hbx
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨x, hxv, hbx, rfl⟩
        · rintro (rfl | ⟨x, _, hbx, rfl⟩)
          · exact hvb.symm
          · exact hbx
      have hv_not_img : v ∉ ((G.induce S).neighborFinset b').image Subtype.val := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
        exact u.property (Set.mem_singleton_iff.mpr hu)
      have hdeg_eq : G.degree b = (G.induce S).degree b' + 1 := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb_eq,
          Finset.card_insert_of_notMem hv_not_img,
          Finset.card_image_of_injective _ Subtype.val_injective]
      rcases heven_nbr b hvb with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have h1 : 1 ≤ endCount L' b' := one_le_endCount_of_odd_degree ⟨hpd', hu'⟩ hodd_b'
    have heq : endCount L b = endCount L' b' := endCount_map_apply emb hemb_inj L' b'
    omega
  obtain ⟨L_final, hfinal_pd, hfinal_union, hfinal_len⟩ :=
    fan_absorb_at_isolated_pivot L hL_pd v hL_avoid B hB_adj hB_end
  have hfinal_dec : IsPathListDecomp G L_final := by
    refine ⟨hfinal_pd, ?_⟩
    rw [hfinal_union, edgeUnion_map, hu']
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (⟨e₀, he₀, heq⟩ | ⟨b, hbB, heq⟩)
      · induction e₀ using Sym2.ind with | _ a c =>
        simp only [SimpleGraph.mem_edgeSet] at he₀
        have : s(emb a, emb c) = s(x, y) := heq
        change s(x, y) ∈ G.edgeSet
        rw [← this]; exact he₀
      · change s(x, y) ∈ G.edgeSet
        rw [heq]; exact hB_adj b hbB
    · intro hxy
      by_cases hxv : x = v
      · subst hxv
        exact Or.inr ⟨y, (mem_neighborFinset G x y).mpr hxy, rfl⟩
      · by_cases hyv : y = v
        · subst hyv
          exact Or.inr ⟨x, (mem_neighborFinset G y x).mpr hxy.symm, Sym2.eq_swap⟩
        · left
          exact ⟨s(⟨x, hxv⟩, ⟨y, hyv⟩), hxy, rfl⟩
  refine ⟨L_final, hfinal_dec, ?_⟩
  rcases hodd with ⟨k, hk⟩
  omega

/-- **Odd-Order `deg(v) ≤ 5` Even-Neighbor Lift (`Erdos583` Form, Arbitrary `Δ`!):**
Directly yields the exact `Erdos583` path decomposition bound `D.card ≤ ⌈|V| / 2⌉₊`. -/
theorem erdos_583_odd_of_delete_vertex_le_five_even_nbrs
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    (v : V) (hv_deg : G.degree v ≤ 5)
    (heven_nbr : ∀ u : V, G.Adj v u → Even (G.degree u))
    (hSub : ∃ L' : List (PathPiece (G.induce ({v}ᶜ : Set V))),
      IsPathListDecomp (G.induce ({v}ᶜ : Set V)) L' ∧
      L'.length ≤ (Fintype.card V - 1) / 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hLdec, hLlen⟩ :=
    hasPathListDecomp_odd_of_delete_vertex_le_five_even_nbrs G hodd v hv_deg heven_nbr hSub
  obtain ⟨D, hDP, hDdec, hDcard⟩ := hLdec.toFinset_decomp
  refine ⟨D, hDP, hDdec, ?_⟩
  rw [ceil_div_two_eq]
  omega

/-- Immediate corollary for any odd-order 4-regular graph: `Erdos583 (G - v) → Erdos583 G`. -/
theorem erdos_583_odd_four_regular_of_delete_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    (h4reg : ∀ u : V, G.degree u = 4)
    (v : V)
    (hSub : ∃ L' : List (PathPiece (G.induce ({v}ᶜ : Set V))),
      IsPathListDecomp (G.induce ({v}ᶜ : Set V)) L' ∧
      L'.length ≤ (Fintype.card V - 1) / 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  erdos_583_odd_of_delete_vertex_le_five_even_nbrs G hodd v (by rw [h4reg v]; omega)
    (fun u _ => ⟨2, by rw [h4reg u]⟩) hSub

/-! ## 2. Unconditional 4-Cycle Absorption (`c4_absorb_any_path`, Arbitrary `Δ`!) -/

/-- Local helper: split a walk `p : a ⇝ b` at its FIRST hit in `S` when `a ∉ S`. -/
private lemma split_first_hit_avoid_start {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (S : Finset V) (ha : a ∉ S) (hex : ∃ u ∈ p.support, u ∈ S) :
    ∃ (w y : V) (p₁ : G.Walk a w) (hwy : G.Adj w y) (p₂ : G.Walk y b),
      y ∈ S ∧ (∀ u ∈ p₁.support, u ∉ S) ∧ p = p₁.append (Walk.cons hwy p₂) := by
  induction p with
  | nil =>
    rcases hex with ⟨u, hu, huS⟩
    simp only [Walk.support_nil, List.mem_singleton] at hu
    exact absurd (hu ▸ huS) ha
  | @cons a r b har p' ih =>
    by_cases hrS : r ∈ S
    · exact ⟨a, r, Walk.nil, har, p', hrS,
        by intro u hu; simp only [Walk.support_nil, List.mem_singleton] at hu; exact hu ▸ ha, rfl⟩
    · have hex' : ∃ u ∈ p'.support, u ∈ S := by
        rcases hex with ⟨u, hu, huS⟩
        rw [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact absurd huS ha
        · exact ⟨u, hu', huS⟩
      obtain ⟨w, y, p₁, hwy, p₂, hyS, hwS, hp'_eq⟩ := ih hrS hex'
      refine ⟨w, y, Walk.cons har p₁, hwy, p₂, hyS, ?_, by rw [hp'_eq]; rfl⟩
      intro u hu
      rw [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact ha
      · exact hwS u hu'

/-- Length-3 wrapper around `C2FourRegTri244.triangle_absorb_any_path`. -/
theorem triangle_absorb_any_path_of_length_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {v₀ : V} (c : G.Walk v₀ v₀) (hc3 : c.length = 3)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hhit : ∃ u ∈ P.walk.support, u ∈ c.support) :
    ∃ (z : V) (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      (∀ v : V, endCount [P₁, P₂] v = endCount [P] v + (if v = z then 2 else 0)) := by
  cases c with
  | nil => simp at hc3
  | @cons _ b _ hab c1 =>
    cases c1 with
    | nil => simp at hc3
    | @cons _ d _ hbd c2 =>
      cases c2 with
      | nil => simp at hc3
      | cons hda c3 =>
        cases c3 with
        | nil =>
          have hhit3 : v₀ ∈ P.walk.support ∨ b ∈ P.walk.support ∨ d ∈ P.walk.support := by
            rcases hhit with ⟨u, huP, huC⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at huC
            rcases huC with rfl | rfl | rfl | rfl
            · exact Or.inl huP
            · exact Or.inr (Or.inl huP)
            · exact Or.inr (Or.inr huP)
            · exact Or.inl huP
          exact triangle_absorb_any_path P hab hbd hda hdisj hhit3
        | cons _ _ => simp at hc3

/-- **Unconditional 4-Cycle Absorption (`c4_absorb_any_path`, Arbitrary `Δ`!):**
Given ANY simple path `P` and ANY edge-disjoint 4-cycle `c` (`c.length = 4`) touching `P`,
there exists a vertex `z` and two edge-disjoint simple paths `P₁, P₂` covering `P ∪ c` with
`endCount [P₁, P₂] v = endCount [P] v + (if v = z then 2 else 0)`. -/
theorem c4_absorb_any_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {v₀ : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hc4 : c.length = 4)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hhit : ∃ u ∈ P.walk.support, u ∈ c.support) :
    ∃ (z : V) (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      (∀ v : V, endCount [P₁, P₂] v = endCount [P] v + (if v = z then 2 else 0)) := by
  obtain ⟨x, hxP, hx_c, hfirst⟩ := exists_first_hit P.walk {u | u ∈ c.support} hhit
  let c' : G.Walk x x := c.rotate x hx_c
  have hc' : c'.IsCycle := hc.rotate hx_c
  have hc'_len : c'.length = 4 := by rw [Walk.length_rotate]; exact hc4
  have hc'_supp : ∀ u, u ∈ c'.support ↔ u ∈ c.support := fun u => Walk.mem_support_rotate_iff c x hx_c
  have hc'_edges : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e => by
    rw [← Walk.mem_edges_toSubgraph, congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c hx_c),
      Walk.mem_edges_toSubgraph]
  cases hc'_eq : c' with
  | nil => rw [hc'_eq] at hc'_len; simp at hc'_len
  | @cons _ b _ hxb w1 =>
    cases w1 with
    | nil => rw [hc'_eq] at hc'_len; simp at hc'_len
    | @cons _ d _ hbd w2 =>
      cases w2 with
      | nil => rw [hc'_eq] at hc'_len; simp at hc'_len
      | @cons _ e _ hde w3 =>
        cases w3 with
        | nil => rw [hc'_eq] at hc'_len; simp at hc'_len
        | @cons _ x' _ hex w4 =>
          cases w4 with
          | cons _ _ => rw [hc'_eq] at hc'_len; simp at hc'_len
          | nil =>
            have hnd : ([b, d, e, x] : List V).Nodup := by
              have h := hc'.support_nodup
              rw [hc'_eq] at h
              simpa [Walk.support_cons, Walk.support_nil] using h
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true] at hnd
            rcases hnd with ⟨⟨hbd_ne, hbe_ne, hbx_ne⟩, ⟨hde_ne, hdx_ne⟩, hex_ne, _⟩
            have hxb_ne : x ≠ b := fun h => hbx_ne h.symm
            have hxd_ne : x ≠ d := fun h => hdx_ne h.symm
            have hxe_ne : x ≠ e := fun h => hex_ne h.symm
            have hc_supp_iff : ∀ u : V, u ∈ c.support ↔ u = x ∨ u = b ∨ u = d ∨ u = e := by
              intro u
              rw [← hc'_supp u, hc'_eq]
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false]
              tauto
            have he_xb : s(x, b) ∈ c.edges := (hc'_edges _).mp (by rw [hc'_eq]; simp)
            have he_bd : s(b, d) ∈ c.edges := (hc'_edges _).mp (by rw [hc'_eq]; simp)
            have he_de : s(d, e) ∈ c.edges := (hc'_edges _).mp (by rw [hc'_eq]; simp)
            have he_xe : s(x, e) ∈ c.edges := (hc'_edges _).mp (by
              rw [hc'_eq]; simp [Sym2.eq_swap])
            let p₀ : G.Walk P.fst x := P.walk.takeUntil x hxP
            let q : G.Walk x P.snd := P.walk.dropUntil x hxP
            have hPq : P.walk = p₀.append q := (Walk.take_spec P.walk hxP).symm
            by_cases hb_q : b ∉ q.support
            · obtain ⟨P₁, P₂, h12, hcov, hend⟩ :=
                cycle_path_first_hit_split P c hc hdisj hxP hfirst he_xb hb_q
              exact ⟨b, P₁, P₂, h12, hcov, hend⟩
            · push Not at hb_q
              by_cases he_q : e ∉ q.support
              · obtain ⟨P₁, P₂, h12, hcov, hend⟩ :=
                  cycle_path_first_hit_split P c hc hdisj hxP hfirst he_xe he_q
                exact ⟨e, P₁, P₂, h12, hcov, hend⟩
              · push Not at he_q
                have hx_not_bde : x ∉ ({b, d, e} : Finset V) := by
                  simp [hxb_ne, hxd_ne, hxe_ne]
                obtain ⟨w, y, q₁, hwy, q₂, hyS, hq₁_avoid, hq_eq⟩ :=
                  split_first_hit_avoid_start q {b, d, e} hx_not_bde
                    ⟨b, hb_q, by simp⟩
                have hP_split : P.walk = p₀.append (q₁.append (Walk.cons hwy q₂)) := by
                  rw [hPq, hq_eq]
                have hw_avoid : w ∉ ({b, d, e} : Finset V) := hq₁_avoid w (Walk.end_mem_support q₁)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
                rcases hyS with hy_eq | hy_eq | hy_eq
                · subst y
                  have hwx : w ≠ x := by
                    intro h; subst h
                    have hmemP : s(w, b) ∈ P.walk.toSubgraph.edgeSet := by
                      rw [Walk.mem_edges_toSubgraph, hP_split, Walk.edges_append, Walk.edges_append,
                        Walk.edges_cons]
                      simp
                    exact Set.disjoint_left.mp hdisj hmemP ((Walk.mem_edges_toSubgraph c).mpr he_xb)
                  have hw_not_c : w ∉ c.support := by
                    rw [hc_supp_iff]; simp only [Finset.mem_insert, Finset.mem_singleton,
                      not_or] at hw_avoid; tauto
                  obtain ⟨P₁, P₂, h12, hcov, hend⟩ :=
                    cycle_path_internal_posa P p₀ q₁ hwy q₂ hP_split c hc hdisj hfirst he_xb hw_not_c
                  exact ⟨w, P₁, P₂, h12, hcov, hend⟩
                · subst y
                  have hb_q₂ : b ∈ q₂.support := by
                    rw [hq_eq, Walk.support_append, Walk.support_cons, List.tail_cons,
                      List.mem_append] at hb_q
                    rcases hb_q with hb1 | hb2
                    · exact absurd (by simp : b ∈ ({b, d, e} : Finset V)) (hq₁_avoid b hb1)
                    · exact hb2
                  have hdb_ne : d ≠ b := fun h => hbd_ne h.symm
                  have hd_not_be : d ∉ ({b, e} : Finset V) := by
                    simp [hdb_ne, hde_ne]
                  obtain ⟨w', y', r₁, hw'y', r₂, hy'S, hr₁_avoid, hq₂_eq⟩ :=
                    split_first_hit_avoid_start q₂ {b, e} hd_not_be ⟨b, hb_q₂, by simp⟩
                  let p₁ : G.Walk x w' := q₁.append (Walk.cons hwy r₁)
                  have hP_split' : P.walk = p₀.append (p₁.append (Walk.cons hw'y' r₂)) := by
                    have hq_reassoc : q = p₁.append (Walk.cons hw'y' r₂) := by
                      rw [hq_eq, hq₂_eq]
                      exact Walk.append_assoc q₁ (Walk.cons hwy r₁) (Walk.cons hw'y' r₂)
                    rw [hPq, hq_reassoc]
                  have hw'_avoid : w' ∉ ({b, e} : Finset V) := hr₁_avoid w' (Walk.end_mem_support r₁)
                  have hq_path : q.IsPath := (hPq ▸ P.isPath).of_append_right
                  have hnd_q : (q₁.support ++ q₂.support).Nodup := by
                    have h := (hq_eq ▸ hq_path).support_nodup
                    rw [Walk.support_append, Walk.support_cons, List.tail_cons] at h
                    exact h
                  have hw'_in_q₂ : w' ∈ q₂.support := by
                    rw [hq₂_eq, Walk.support_append, List.mem_append]
                    exact Or.inl (Walk.end_mem_support r₁)
                  have hw'x : w' ≠ x := by
                    intro h; subst h
                    exact List.disjoint_of_nodup_append hnd_q (Walk.start_mem_support q₁) hw'_in_q₂
                  have he_xy' : s(x, y') ∈ c.edges := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'S
                    rcases hy'S with hy'_eq | hy'_eq <;> subst y'
                    · exact he_xb
                    · exact he_xe
                  have he_dy' : s(d, y') ∈ c.edges := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'S
                    rcases hy'S with hy'_eq | hy'_eq <;> subst y'
                    · rw [Sym2.eq_swap]; exact he_bd
                    · exact he_de
                  have hw'd : w' ≠ d := by
                    intro h; subst h
                    have hmemP : s(w', y') ∈ P.walk.toSubgraph.edgeSet := by
                      rw [Walk.mem_edges_toSubgraph, hP_split', Walk.edges_append,
                        Walk.edges_append, Walk.edges_cons]
                      simp
                    exact Set.disjoint_left.mp hdisj hmemP ((Walk.mem_edges_toSubgraph c).mpr he_dy')
                  have hw'_not_c : w' ∉ c.support := by
                    rw [hc_supp_iff]
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'_avoid
                    tauto
                  obtain ⟨P₁, P₂, h12, hcov, hend⟩ :=
                    cycle_path_internal_posa P p₀ p₁ hw'y' r₂ hP_split' c hc hdisj hfirst
                      he_xy' hw'_not_c
                  exact ⟨w', P₁, P₂, h12, hcov, hend⟩
                · subst y
                  have hwx : w ≠ x := by
                    intro h; subst h
                    have hmemP : s(w, e) ∈ P.walk.toSubgraph.edgeSet := by
                      rw [Walk.mem_edges_toSubgraph, hP_split, Walk.edges_append, Walk.edges_append,
                        Walk.edges_cons]
                      simp
                    exact Set.disjoint_left.mp hdisj hmemP ((Walk.mem_edges_toSubgraph c).mpr he_xe)
                  have hw_not_c : w ∉ c.support := by
                    rw [hc_supp_iff]; simp only [Finset.mem_insert, Finset.mem_singleton,
                      not_or] at hw_avoid; tauto
                  obtain ⟨P₁, P₂, h12, hcov, hend⟩ :=
                    cycle_path_internal_posa P p₀ q₁ hwy q₂ hP_split c hc hdisj hfirst he_xe hw_not_c
                  exact ⟨w, P₁, P₂, h12, hcov, hend⟩

/-! ## 3. Exact Vertex-Disjoint Cycle Decomposition of Every 2-Regular Graph -/

/-- Lift a `CyclePiece F` along a subgraph inclusion `F ≤ B`. -/
def mapCyclePieceLe {V : Type*} {F B : SimpleGraph V} (hle : F ≤ B) (C : CyclePiece F) :
    CyclePiece B where
  base := C.base
  walk := C.walk.mapLe hle
  isCycle := C.isCycle.mapLe hle

lemma mapCyclePieceLe_support {V : Type*} {F B : SimpleGraph V} (hle : F ≤ B) (C : CyclePiece F) :
    (mapCyclePieceLe hle C).walk.support = C.walk.support := by
  simp [mapCyclePieceLe, Walk.mapLe, Walk.support_map]

lemma mapCyclePieceLe_length {V : Type*} {F B : SimpleGraph V} (hle : F ≤ B) (C : CyclePiece F) :
    (mapCyclePieceLe hle C).walk.length = C.walk.length := by
  simp [mapCyclePieceLe]

lemma mapCyclePieceLe_edgeSet {V : Type*} {F B : SimpleGraph V} (hle : F ≤ B) (C : CyclePiece F) :
    (mapCyclePieceLe hle C).walk.toSubgraph.edgeSet = C.walk.toSubgraph.edgeSet := by
  ext e
  simp only [mapCyclePieceLe, Walk.mapLe, Walk.mem_edges_toSubgraph, Walk.edges_map]
  have hid : (Hom.ofLE hle : F →g B) = (id : V → V) := rfl
  simp [hid]

/-- Lift a walk in `F` whose vertices all lie in `S` to a walk in `F.induce S`. -/
private def liftWalkToInduce {V : Type*} {F : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (p : F.Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      (∀ w ∈ p.support, w ∈ S) → (F.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, Walk.nil, _, _, _ => Walk.nil
  | _, _, @Walk.cons _ _ _ r _ hadj q, hu, hv, h =>
    have hr : r ∈ S := h r (by simp)
    have hq : ∀ w ∈ q.support, w ∈ S := fun w hw => h w (by simp [hw])
    @Walk.cons _ (F.induce S) ⟨_, hu⟩ ⟨r, hr⟩ ⟨_, hv⟩ hadj (liftWalkToInduce S q hr hv hq)

/-- Helper: every connected component of a finite 2-regular graph is a simple cycle! -/
private lemma component_cycle_of_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (h2reg : ∀ v : V, F.degree v = 2)
    (comp : F.ConnectedComponent) :
    ∃ C : CyclePiece F,
      (∀ v : V, v ∈ C.walk.support ↔ F.connectedComponentMk v = comp) ∧
      (∀ e : Sym2 V, e ∈ C.walk.toSubgraph.edgeSet ↔
        e ∈ F.edgeSet ∧ ∀ u ∈ e, F.connectedComponentMk u = comp) ∧
      C.walk.length =
        (by classical exact (Finset.univ.filter (fun v : V => F.connectedComponentMk v = comp)).card) := by
  classical
  let S : Set V := {v : V | F.connectedComponentMk v = comp}
  have : Nonempty S := by
    obtain ⟨v, hv⟩ := comp.exists_rep
    exact ⟨⟨v, hv⟩⟩
  have hS_conn : (F.induce S).Connected := by
    refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ => ?_⟩
    have hreach : F.Reachable u w := ConnectedComponent.exact (hu.trans hw.symm)
    obtain ⟨p⟩ := hreach
    have hpS : ∀ z ∈ p.support, z ∈ S := by
      intro z hz
      have hrz : F.Reachable u z := ⟨p.takeUntil z hz⟩
      change F.connectedComponentMk z = comp
      rw [← hu]
      exact (ConnectedComponent.sound hrz).symm
    exact ⟨liftWalkToInduce S p hu hw hpS⟩
  have hS_deg : ∀ x : S, (F.induce S).degree x = 2 := by
    intro ⟨u, hu⟩
    have hnb : ((F.induce S).neighborFinset ⟨u, hu⟩).image Subtype.val = F.neighborFinset u := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset, Subtype.exists]
      constructor
      · rintro ⟨w, _, huw, rfl⟩; exact huw
      · intro huw
        have hwS : w ∈ S := by
          change F.connectedComponentMk w = comp
          rw [← hu]
          exact (ConnectedComponent.sound (Adj.reachable huw)).symm
        exact ⟨w, hwS, huw, rfl⟩
    rw [← card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ Subtype.val_injective, hnb,
      card_neighborFinset_eq_degree]
    exact h2reg u
  obtain ⟨v₀, c, hc_cyc, hc_edge, hc_ham⟩ :=
    isCycleGraph_of_connected_two_regular (F.induce S) hS_conn hS_deg
  let emb : F.induce S →g F := ⟨Subtype.val, fun h => h⟩
  let cF : F.Walk v₀.val v₀.val := c.map emb
  have hcF_cyc : cF.IsCycle := by
    have hinj : Function.Injective emb := Subtype.val_injective
    have htrail : cF.IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_map]
      exact hc_cyc.edges_nodup.map (Sym2.map.injective hinj)
    have hne : cF ≠ Walk.nil := by
      intro heq
      cases hc_eq : c with
      | nil => exact hc_cyc.ne_nil hc_eq
      | cons _ _ =>
        simp only [cF, hc_eq, Walk.map_cons] at heq
        cases heq
    have hnd : cF.support.tail.Nodup := by
      cases hc_eq : c with
      | nil => exact absurd hc_eq hc_cyc.ne_nil
      | cons _ p =>
        have hp_nd : p.support.Nodup := by
          have := hc_cyc.support_nodup
          rw [hc_eq, Walk.support_cons, List.tail_cons] at this
          exact this
        simp only [cF, hc_eq, Walk.map_cons, Walk.support_cons, List.tail_cons, Walk.support_map]
        exact hp_nd.map hinj
    exact ⟨⟨htrail, hne⟩, hnd⟩
  let C : CyclePiece F := ⟨v₀.val, cF, hcF_cyc⟩
  have hC_supp : ∀ v : V, v ∈ C.walk.support ↔ F.connectedComponentMk v = comp := by
    intro v
    simp only [C, cF, Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨⟨w, hw⟩, _, rfl⟩; exact hw
    · intro hv
      exact ⟨⟨v, hv⟩, hc_ham ⟨v, hv⟩, rfl⟩
  have hC_edge : ∀ e : Sym2 V, e ∈ C.walk.toSubgraph.edgeSet ↔
      e ∈ F.edgeSet ∧ ∀ u ∈ e, F.connectedComponentMk u = comp := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    simp only [C, cF, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      have hxy : (F.induce S).Adj x y := by
        have hmem : s(x, y) ∈ (F.induce S).edgeSet := by
          rw [← hc_edge, Walk.mem_edges_toSubgraph]; exact he₀
        exact hmem
      have hs : s(x.val, y.val) = s(a, b) := heq
      refine ⟨?_, ?_⟩
      · change s(a, b) ∈ F.edgeSet; rw [← hs]; exact hxy
      · intro u hu
        rw [← hs, Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact x.property
        · exact y.property
    · rintro ⟨hab, hall⟩
      have haS : a ∈ S := hall a (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := hall b (Sym2.mem_mk_right a b)
      refine ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), ?_, rfl⟩
      rw [← Walk.mem_edges_toSubgraph, hc_edge]
      exact hab
  have hC_len : C.walk.length =
      (Finset.univ.filter (fun v : V => F.connectedComponentMk v = comp)).card := by
    have h1 : C.walk.length = C.walk.support.tail.length := by
      rw [List.length_tail, Walk.length_support]; omega
    rw [h1, ← List.toFinset_card_of_nodup C.isCycle.support_nodup]
    congr 1
    ext v
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hC_supp v]
    constructor
    · exact List.mem_of_mem_tail
    · intro hv
      cases hcw : C.walk with
      | nil => exact absurd hcw C.isCycle.ne_nil
      | cons hadj r =>
        rw [hcw, Walk.support_cons, List.mem_cons] at hv
        rw [Walk.support_cons, List.tail_cons]
        rcases hv with rfl | hr
        · exact Walk.end_mem_support r
        · exact hr
  exact ⟨C, hC_supp, hC_edge, by convert hC_len⟩

/-- **Exact Vertex-Disjoint Cycle Decomposition of Every 2-Regular Graph (`two_regular_cycle_decomp`):**
Every finite 2-regular simple graph `F` decomposes into a finite list `cs` of pairwise
vertex-disjoint (hence pairwise edge-disjoint) simple cycles covering ALL edges and ALL vertices
of `F`, with `∑_{C ∈ cs} C.walk.length = Fintype.card V` and `∀ C ∈ cs, 3 ≤ C.walk.length`. -/
theorem two_regular_cycle_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (h2reg : ∀ v : V, F.degree v = 2) :
    ∃ cs : List (CyclePiece F),
      (∀ i j : Fin cs.length, i ≠ j →
        Disjoint cs[i.val].walk.support.toFinset cs[j.val].walk.support.toFinset) ∧
      (∀ i j : Fin cs.length, i ≠ j →
        Disjoint cs[i.val].walk.toSubgraph.edgeSet cs[j.val].walk.toSubgraph.edgeSet) ∧
      (cs.map (fun C => C.walk.toSubgraph.edgeSet)).foldr (· ∪ ·) ∅ = F.edgeSet ∧
      (∀ v : V, ∃ C ∈ cs, v ∈ C.walk.support) ∧
      (cs.map (fun C => C.walk.length)).sum = Fintype.card V ∧
      (∀ C ∈ cs, 3 ≤ C.walk.length) := by
  classical
  have hcomp := fun c => component_cycle_of_two_regular F h2reg c
  choose cyc hcyc_supp hcyc_edge hcyc_len using hcomp
  let comps : List F.ConnectedComponent := (Finset.univ : Finset F.ConnectedComponent).toList
  have hcomps_nd : comps.Nodup := Finset.nodup_toList _
  let cs : List (CyclePiece F) := comps.map cyc
  have hcs_len : cs.length = comps.length := List.length_map _
  refine ⟨cs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hget_i : cs[i.val] = cyc (comps[i.val]'(by omega)) := List.getElem_map _
    have hget_j : cs[j.val] = cyc (comps[j.val]'(by omega)) := List.getElem_map _
    rw [hget_i, List.mem_toFinset] at hvi
    rw [hget_j, List.mem_toFinset] at hvj
    have hi := (hcyc_supp (comps[i.val]'(by omega)) v).mp hvi
    have hj := (hcyc_supp (comps[j.val]'(by omega)) v).mp hvj
    have hidx : i.val = j.val :=
      (List.Nodup.getElem_inj_iff hcomps_nd).mp (hi.symm.trans hj)
    exact hij (Fin.ext hidx)
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    have hget_i : cs[i.val] = cyc (comps[i.val]'(by omega)) := List.getElem_map _
    have hget_j : cs[j.val] = cyc (comps[j.val]'(by omega)) := List.getElem_map _
    rw [hget_i] at hei
    rw [hget_j] at hej
    induction e using Sym2.ind with | _ a b =>
    have hi := ((hcyc_edge (comps[i.val]'(by omega)) s(a, b)).mp hei).2 a (Sym2.mem_mk_left a b)
    have hj := ((hcyc_edge (comps[j.val]'(by omega)) s(a, b)).mp hej).2 a (Sym2.mem_mk_left a b)
    have hidx : i.val = j.val :=
      (List.Nodup.getElem_inj_iff hcomps_nd).mp (hi.symm.trans hj)
    exact hij (Fin.ext hidx)
  · ext e
    have hfold : ∀ (l : List (Set (Sym2 V))), e ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, e ∈ s := by
      intro l
      induction l with
      | nil => simp
      | cons s t ih => simp [ih]
    rw [hfold]
    simp only [cs, List.mem_map, exists_exists_and_eq_and]
    induction e using Sym2.ind with | _ a b =>
    constructor
    · rintro ⟨c, _, hec⟩
      exact ((hcyc_edge c s(a, b)).mp hec).1
    · intro hab
      refine ⟨F.connectedComponentMk a, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      rw [hcyc_edge]
      refine ⟨hab, fun u hu => ?_⟩
      rw [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · rfl
      · exact (ConnectedComponent.sound (Adj.reachable hab)).symm
  · intro v
    refine ⟨cyc (F.connectedComponentMk v),
      List.mem_map.mpr ⟨F.connectedComponentMk v, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
      (hcyc_supp _ v).mpr rfl⟩
  · let g : F.ConnectedComponent → ℕ :=
      fun c => (Finset.univ.filter (fun v : V => F.connectedComponentMk v = c)).card
    have hmap : cs.map (fun C => C.walk.length) = comps.map g := by
      simp only [cs, List.map_map]
      congr 1; funext c; simp only [Function.comp_def]; convert hcyc_len c
    rw [hmap]
    have hsum_eq : (comps.map g).sum = ∑ c : F.ConnectedComponent, g c := by
      change ((Finset.univ : Finset F.ConnectedComponent).toList.map g).sum = _
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum_eq, ← Finset.card_eq_sum_card_fiberwise (f := F.connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.card_univ
  · intro C _
    exact C.isCycle.three_le_length

/-! ## 4. Complete 4-Regular `n = 6` Closure (`K_{2,2,2}`) -/

/-- **Two-Hamiltonian-Cycle Decomposition of Every 4-Regular Graph on 6 Vertices (`K_{2,2,2}`):**
Every 4-regular simple graph on 6 vertices is the edge-disjoint union of two explicit
Hamiltonian 6-cycles! -/
theorem two_ham_cycles_of_four_regular_card_six {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hcard : Fintype.card V = 6)
    (h4reg : ∀ v : V, B.degree v = 4) :
    ∃ (v₀ : V) (c₁ c₂ : B.Walk v₀ v₀),
      c₁.IsCycle ∧ (∀ x : V, x ∈ c₁.support) ∧
      c₂.IsCycle ∧ (∀ x : V, x ∈ c₂.support) ∧
      Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet ∧
      c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet = B.edgeSet := by
  classical
  have hex_mate : ∀ v : V, ∃! u : V, u ≠ v ∧ ¬B.Adj v u := by
    intro v
    let M : Finset V := (Finset.univ.erase v) \ B.neighborFinset v
    have hsub : B.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨((mem_neighborFinset B v w).mp hw).ne.symm, Finset.mem_univ w⟩
    have hM_card : M.card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, card_neighborFinset_eq_degree, h4reg v, hcard]
    obtain ⟨u, huM⟩ := Finset.card_eq_one.mp hM_card
    refine ⟨u, ?_, ?_⟩
    · have : u ∈ M := by rw [huM]; exact Finset.mem_singleton_self u
      simp only [M, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_neighborFinset] at this
      exact this
    · intro w hw
      have hwM : w ∈ M := by
        simp only [M, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          mem_neighborFinset]
        exact hw
      rw [huM, Finset.mem_singleton] at hwM
      exact hwM
  choose f hf_spec hf_uniq using hex_mate
  have hf_ne : ∀ v : V, f v ≠ v := fun v => (hf_spec v).1
  have hf_nadj : ∀ v : V, ¬B.Adj v (f v) := fun v => (hf_spec v).2
  have hf_inv : ∀ v : V, f (f v) = v := fun v =>
    (hf_uniq (f v) v ⟨(hf_ne v).symm, fun h => hf_nadj v h.symm⟩).symm
  have hadj_iff : ∀ x y : V, B.Adj x y ↔ x ≠ y ∧ y ≠ f x := by
    intro x y
    constructor
    · intro hxy
      exact ⟨hxy.ne, fun h => hf_nadj x (h ▸ hxy)⟩
    · rintro ⟨hxy, hyfx⟩
      by_contra hna
      exact hyfx (hf_uniq x y ⟨hxy.symm, hna⟩)
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hneV
  let u₀ : V := f v₀
  have h00 : v₀ ≠ u₀ := (hf_ne v₀).symm
  have hS1_lt : ({v₀, u₀} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair h00, Finset.card_univ, hcard]; omega
  obtain ⟨v₁, _, hv₁_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS1_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₁_not
  have hv₁_v₀ : v₁ ≠ v₀ := hv₁_not.1
  have hv₁_u₀ : v₁ ≠ u₀ := hv₁_not.2
  let u₁ : V := f v₁
  have h11 : v₁ ≠ u₁ := (hf_ne v₁).symm
  have hu₁_v₀ : u₁ ≠ v₀ := fun h => hv₁_u₀ (by
    have := congrArg f h; simpa [u₁, u₀, hf_inv] using this)
  have hu₁_u₀ : u₁ ≠ u₀ := fun h => hv₁_v₀ (by
    have := congrArg f h; simpa [u₁, u₀, hf_inv] using this)
  have hS2_card : ({v₀, u₀, v₁, u₁} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h11]
    · simp [hv₁_u₀.symm, hu₁_u₀.symm]
    · simp [h00, hv₁_v₀.symm, hu₁_v₀.symm]
  have hS2_lt : ({v₀, u₀, v₁, u₁} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [hS2_card, Finset.card_univ, hcard]; omega
  obtain ⟨v₂, _, hv₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS2_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₂_not
  have hv₂_v₀ : v₂ ≠ v₀ := hv₂_not.1
  have hv₂_u₀ : v₂ ≠ u₀ := hv₂_not.2.1
  have hv₂_v₁ : v₂ ≠ v₁ := hv₂_not.2.2.1
  have hv₂_u₁ : v₂ ≠ u₁ := hv₂_not.2.2.2
  let u₂ : V := f v₂
  have h22 : v₂ ≠ u₂ := (hf_ne v₂).symm
  have hu₂_v₀ : u₂ ≠ v₀ := fun h => hv₂_u₀ (by
    have := congrArg f h; simpa [u₂, u₀, hf_inv] using this)
  have hu₂_u₀ : u₂ ≠ u₀ := fun h => hv₂_v₀ (by
    have := congrArg f h; simpa [u₂, u₀, hf_inv] using this)
  have hu₂_v₁ : u₂ ≠ v₁ := fun h => hv₂_u₁ (by
    have := congrArg f h; simpa [u₂, u₁, hf_inv] using this)
  have hu₂_u₁ : u₂ ≠ u₁ := fun h => hv₂_v₁ (by
    have := congrArg f h; simpa [u₂, u₁, hf_inv] using this)
  have hall : ∀ x : V, x = v₀ ∨ x = u₀ ∨ x = v₁ ∨ x = u₁ ∨ x = v₂ ∨ x = u₂ := by
    have hS3_card : ({v₀, u₀, v₁, u₁, v₂, u₂} : Finset V).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h22]
      · simp [hv₂_u₁.symm, hu₂_u₁.symm]
      · simp [h11, hv₂_v₁.symm, hu₂_v₁.symm]
      · simp [hv₁_u₀.symm, hu₁_u₀.symm, hv₂_u₀.symm, hu₂_u₀.symm]
      · simp [h00, hv₁_v₀.symm, hu₁_v₀.symm, hv₂_v₀.symm, hu₂_v₀.symm]
    have hEq : ({v₀, u₀, v₁, u₁, v₂, u₂} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hS3_card, hcard])
    intro x
    have hx : x ∈ ({v₀, u₀, v₁, u₁, v₂, u₂} : Finset V) := hEq ▸ Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have h_v0_v1 : B.Adj v₀ v₁ := (hadj_iff _ _).mpr ⟨hv₁_v₀.symm, hv₁_u₀⟩
  have h_v1_u0 : B.Adj v₁ u₀ := (hadj_iff _ _).mpr ⟨hv₁_u₀, hu₁_u₀.symm⟩
  have h_u0_v2 : B.Adj u₀ v₂ := (hadj_iff _ _).mpr ⟨hv₂_u₀.symm, by rw [show f u₀ = v₀ from hf_inv v₀]; exact hv₂_v₀⟩
  have h_v2_u1 : B.Adj v₂ u₁ := (hadj_iff _ _).mpr ⟨hv₂_u₁, hu₂_u₁.symm⟩
  have h_u1_u2 : B.Adj u₁ u₂ := (hadj_iff _ _).mpr ⟨hu₂_u₁.symm, by rw [show f u₁ = v₁ from hf_inv v₁]; exact hu₂_v₁⟩
  have h_u2_v0 : B.Adj u₂ v₀ := (hadj_iff _ _).mpr ⟨hu₂_v₀, by rw [show f u₂ = v₂ from hf_inv v₂]; exact hv₂_v₀.symm⟩
  have h_v0_v2 : B.Adj v₀ v₂ := (hadj_iff _ _).mpr ⟨hv₂_v₀.symm, hv₂_u₀⟩
  have h_v2_v1 : B.Adj v₂ v₁ := (hadj_iff _ _).mpr ⟨hv₂_v₁, hu₂_v₁.symm⟩
  have h_v1_u2 : B.Adj v₁ u₂ := (hadj_iff _ _).mpr ⟨hu₂_v₁.symm, hu₂_u₁⟩
  have h_u2_u0 : B.Adj u₂ u₀ := (hadj_iff _ _).mpr ⟨hu₂_u₀, by rw [show f u₂ = v₂ from hf_inv v₂]; exact hv₂_u₀.symm⟩
  have h_u0_u1 : B.Adj u₀ u₁ := (hadj_iff _ _).mpr ⟨hu₁_u₀.symm, by rw [show f u₀ = v₀ from hf_inv v₀]; exact hu₁_v₀⟩
  have h_u1_v0 : B.Adj u₁ v₀ := (hadj_iff _ _).mpr ⟨hu₁_v₀, by rw [show f u₁ = v₁ from hf_inv v₁]; exact hv₁_v₀.symm⟩
  let c₁ : B.Walk v₀ v₀ :=
    Walk.cons h_v0_v1 (Walk.cons h_v1_u0 (Walk.cons h_u0_v2
      (Walk.cons h_v2_u1 (Walk.cons h_u1_u2 (Walk.cons h_u2_v0 Walk.nil)))))
  let c₂ : B.Walk v₀ v₀ :=
    Walk.cons h_v0_v2 (Walk.cons h_v2_v1 (Walk.cons h_v1_u2
      (Walk.cons h_u2_u0 (Walk.cons h_u0_u1 (Walk.cons h_u1_v0 Walk.nil)))))
  have hsym2 : ∀ {a b c d : V}, s(a, b) = s(c, d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
    fun h => Sym2.eq_iff.mp h
  have hc₁_cyc : c₁.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp [hv₁_v₀, hv₁_u₀, hv₂_v₀, hv₂_u₁, h11, hu₁_v₀, h22,
        hu₂_v₀, h00.symm, hv₂_u₀.symm, hu₁_u₀.symm, hu₂_u₀.symm,
        hu₂_u₁.symm, hv₂_v₁.symm, hu₂_v₁.symm]
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h)
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv₁_v₀ h1.symm
        · exact h00 h1
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h00 h1
        · exact hv₂_v₀ h1.symm
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv₂_v₀ h1.symm
        · exact hu₁_v₀ h1.symm
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hu₁_v₀ h1.symm
        · exact hu₂_v₀ h1.symm
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu₂_v₀ h1.symm
        · exact hu₂_v₁ h2.symm
  have hc₂_cyc : c₂.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp [hv₁_v₀, hv₁_u₀, hv₂_v₀, hv₂_u₀, hv₂_v₁, hv₂_u₁, h11, hu₁_v₀, h22,
        hu₂_v₀, hu₂_u₀, hu₂_u₁, h00.symm, hu₁_u₀.symm, hu₂_v₁.symm]
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h)
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv₂_v₀ h1.symm
        · exact hv₁_v₀ h1.symm
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv₁_v₀ h1.symm
        · exact hu₂_v₀ h1.symm
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hu₂_v₀ h1.symm
        · exact h00 h1
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h00 h1
        · exact hu₁_v₀ h1.symm
      · rcases hsym2 h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu₁_v₀ h1.symm
        · exact hv₂_u₁ h2
  have hham₁ : ∀ x : V, x ∈ c₁.support := by
    intro x
    simp only [c₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hham₂ : ∀ x : V, x ∈ c₂.support := by
    intro x
    simp only [c₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    simp only [c₁, c₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he1 he2
    rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he2 with h | h | h | h | h | h <;>
    rcases hsym2 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first
      | exact hv₁_v₀ h1.symm | exact hv₁_v₀ h2.symm | exact hv₁_v₀ h1 | exact hv₁_v₀ h2
      | exact hv₁_u₀ h1.symm | exact hv₁_u₀ h2.symm | exact hv₁_u₀ h1 | exact hv₁_u₀ h2
      | exact h00 h1 | exact h00 h2 | exact h00 h1.symm | exact h00 h2.symm
      | exact hv₂_v₀ h1 | exact hv₂_v₀ h2 | exact hv₂_v₀ h1.symm | exact hv₂_v₀ h2.symm
      | exact hv₂_u₀ h1 | exact hv₂_u₀ h2 | exact hv₂_u₀ h1.symm | exact hv₂_u₀ h2.symm
      | exact hv₂_v₁ h1 | exact hv₂_v₁ h2 | exact hv₂_v₁ h1.symm | exact hv₂_v₁ h2.symm
      | exact hv₂_u₁ h1 | exact hv₂_u₁ h2 | exact hv₂_u₁ h1.symm | exact hv₂_u₁ h2.symm
      | exact h11 h1 | exact h11 h2 | exact h11 h1.symm | exact h11 h2.symm
      | exact hu₁_v₀ h1 | exact hu₁_v₀ h2 | exact hu₁_v₀ h1.symm | exact hu₁_v₀ h2.symm
      | exact hu₁_u₀ h1 | exact hu₁_u₀ h2 | exact hu₁_u₀ h1.symm | exact hu₁_u₀ h2.symm
      | exact h22 h1 | exact h22 h2 | exact h22 h1.symm | exact h22 h2.symm
      | exact hu₂_v₀ h1 | exact hu₂_v₀ h2 | exact hu₂_v₀ h1.symm | exact hu₂_v₀ h2.symm
      | exact hu₂_u₀ h1 | exact hu₂_u₀ h2 | exact hu₂_u₀ h1.symm | exact hu₂_u₀ h2.symm
      | exact hu₂_v₁ h1 | exact hu₂_v₁ h2 | exact hu₂_v₁ h1.symm | exact hu₂_v₁ h2.symm
      | exact hu₂_u₁ h1
  have hunion : c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet = B.edgeSet := by
    ext e
    constructor
    · rintro (he | he)
      · exact c₁.toSubgraph.edgeSet_subset he
      · exact c₂.toSubgraph.edgeSet_subset he
    · induction e using Sym2.ind with | _ a b =>
      intro hab
      have hne : a ≠ b := hab.ne
      have hna : b ≠ f a := fun h => hf_nadj a (h ▸ hab)
      simp only [Set.mem_union, c₁, c₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      rcases hall a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hall b with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd rfl hne
        | exact absurd rfl hna
        | (exfalso; apply hna; simp [u₀, u₁, u₂, hf_inv]; done)
        | (left; simp; done)
        | (right; simp)
  exact ⟨v₀, c₁, c₂, hc₁_cyc, hham₁, hc₂_cyc, hham₂, hdisj, hunion⟩

/-- Every 4-regular graph on 6 vertices (`K_{2,2,2}`) satisfies `HasCleanPair`. -/
theorem hasCleanPair_four_regular_card_six {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hcard : Fintype.card V = 6)
    (h4reg : ∀ v : V, B.degree v = 4) :
    HasCleanPair B := by
  obtain ⟨v₀, c₁, c₂, hc₁, hham₁, hc₂, hham₂, hdisj, hunion⟩ :=
    two_ham_cycles_of_four_regular_card_six B hcard h4reg
  exact hasCleanPair_of_two_ham_cycles B (by omega) c₁ hc₁ hham₁ c₂ hc₂ hham₂ hdisj hunion

/-- Every 4-regular graph on 6 vertices (`K_{2,2,2}`) satisfies `PTreeStrong`. -/
theorem pTreeStrong_four_regular_card_six {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hcard : Fintype.card V = 6)
    (h4reg : ∀ v : V, B.degree v = 4) :
    PTreeStrong B := by
  obtain ⟨v₀, c₁, c₂, hc₁, hham₁, hc₂, hham₂, hdisj, hunion⟩ :=
    two_ham_cycles_of_four_regular_card_six B hcard h4reg
  exact pTreeStrong_of_two_ham_cycles B (by omega) c₁ hc₁ hham₁ c₂ hc₂ hham₂ hdisj hunion

/-- Every 4-regular graph on 6 vertices (`K_{2,2,2}`) has a 3-path decomposition (`3 = 6/2`). -/
theorem hasPathListDecomp_four_regular_card_six {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hcard : Fintype.card V = 6)
    (h4reg : ∀ v : V, B.degree v = 4) :
    ∃ L : List (PathPiece B), IsPathListDecomp B L ∧ L.length ≤ 3 := by
  obtain ⟨v₀, c₁, c₂, hc₁, hham₁, hc₂, hham₂, hdisj, hunion⟩ :=
    two_ham_cycles_of_four_regular_card_six B hcard h4reg
  have h1 : ∃ y, s(v₀, y) ∈ c₁.edges := by
    cases h : c₁ with
    | nil => exact absurd h hc₁.ne_nil
    | @cons _ y _ hadj _ => exact ⟨y, by simp⟩
  have h2 : ∃ w, s(v₀, w) ∈ c₂.edges := by
    cases h : c₂ with
    | nil => exact absurd h hc₂.ne_nil
    | @cons _ w _ hadj _ => exact ⟨w, by simp⟩
  obtain ⟨y, hy⟩ := h1
  obtain ⟨w, hw⟩ := h2
  obtain ⟨P₁, P₂, P₃, hpd, hu, _⟩ := two_cycle_triangle_support c₁ hc₁ c₂ hc₂ hdisj hy hw
  exact ⟨[P₁, P₂, P₃], ⟨hpd, hu.trans hunion⟩, by simp⟩

/-! ## 5. Unconditional `Erdos583` for EVERY Hamiltonian 4-Regular Graph (`n ≥ 5`)! -/

/-- Local characterization of membership in `edgeUnion L`. -/
private lemma mem_edgeUnion_iff {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (e : Sym2 V) :
    e ∈ edgeUnion L ↔ ∃ P ∈ L, e ∈ P.walk.toSubgraph.edgeSet := by
  simp [edgeUnion]

/-- Helper: a walk between distinct vertices is not nil. -/
private lemma not_nil_of_ne_endpoints {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hne : a ≠ b) : ¬p.Nil := by
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => intro h; cases h

/-- Helper: a cycle walk is not nil. -/
private lemma not_nil_of_isCycle {V : Type*} {G : SimpleGraph V}
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) : ¬c.Nil := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons _ _ => intro h; cases h

/-- Helper: every vertex on a non-nil walk `p` is incident to some edge of `p`. -/
private lemma exists_edge_at_mem_support_of_not_nil {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hne : ¬p.Nil) {v : V} (hv : v ∈ p.support) :
    ∃ w : V, s(v, w) ∈ p.edges := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons a r b har q ih =>
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hq
    · exact ⟨r, by simp⟩
    · cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hq
        subst hq
        exact ⟨a, by simp [Sym2.eq_swap]⟩
      | cons hrt q' =>
        obtain ⟨w, hw⟩ := ih (by intro h; cases h) hq
        exact ⟨w, List.mem_cons_of_mem _ hw⟩

/-- Helper: replacing one piece `P` in `L = L₁ ++ P :: L₂` by two edge-disjoint pieces `P₁, P₂`
covering `P ∪ E` (with `E` disjoint from `edgeUnion L`) preserves `PairwiseEdgeDisj` and updates
`edgeUnion` and `length`. -/
private lemma replace_one_path_with_two_add_set {V : Type*} {G : SimpleGraph V}
    (L₁ L₂ : List (PathPiece G)) (P P₁ P₂ : PathPiece G) (E : Set (Sym2 V))
    (hL : PairwiseEdgeDisj (L₁ ++ P :: L₂))
    (hE_disj : Disjoint (edgeUnion (L₁ ++ P :: L₂)) E)
    (h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet)
    (hcov : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ E) :
    PairwiseEdgeDisj (L₁ ++ P₁ :: P₂ :: L₂) ∧
    edgeUnion (L₁ ++ P₁ :: P₂ :: L₂) = edgeUnion (L₁ ++ P :: L₂) ∪ E ∧
    (L₁ ++ P₁ :: P₂ :: L₂).length = (L₁ ++ P :: L₂).length + 1 := by
  have hmem_union : ∀ Q ∈ L₁ ++ P :: L₂, Q.walk.toSubgraph.edgeSet ⊆ edgeUnion (L₁ ++ P :: L₂) := by
    intro Q hQ e he
    rw [mem_edgeUnion_iff]
    exact ⟨Q, hQ, he⟩
  have h1_sub : P₁.walk.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet ∪ E :=
    hcov ▸ Set.subset_union_left
  have h2_sub : P₂.walk.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet ∪ E :=
    hcov ▸ Set.subset_union_right
  have hL_split := List.pairwise_append.mp hL
  have hP_L₂ : ∀ Q ∈ L₂, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet :=
    (List.pairwise_cons.mp hL_split.2.1).1
  have hL₂_pd : PairwiseEdgeDisj L₂ := (List.pairwise_cons.mp hL_split.2.1).2
  have hL₁_P : ∀ Q ∈ L₁, Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet :=
    fun Q hQ => hL_split.2.2 Q hQ P (List.mem_cons_self ..)
  have hL₁_L₂ : ∀ Q₁ ∈ L₁, ∀ Q₂ ∈ L₂, Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet :=
    fun Q₁ hQ₁ Q₂ hQ₂ => hL_split.2.2 Q₁ hQ₁ Q₂ (List.mem_cons_of_mem _ hQ₂)
  have hQ_disj_E : ∀ Q ∈ L₁ ++ P :: L₂, Disjoint Q.walk.toSubgraph.edgeSet E :=
    fun Q hQ => Disjoint.mono_left (hmem_union Q hQ) hE_disj
  have hpd : PairwiseEdgeDisj (L₁ ++ P₁ :: P₂ :: L₂) := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    refine ⟨hL_split.1, ?_, ?_⟩
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, hL₂_pd⟩
      · intro Q hQ
        rw [List.mem_cons] at hQ
        rcases hQ with rfl | hQ₂
        · exact h12
        · refine Disjoint.mono_left h1_sub ?_
          rw [Set.disjoint_union_left]
          exact ⟨hP_L₂ Q hQ₂, (hQ_disj_E Q (List.mem_append_right _ (List.mem_cons_of_mem _ hQ₂))).symm⟩
      · intro Q hQ₂
        refine Disjoint.mono_left h2_sub ?_
        rw [Set.disjoint_union_left]
        exact ⟨hP_L₂ Q hQ₂, (hQ_disj_E Q (List.mem_append_right _ (List.mem_cons_of_mem _ hQ₂))).symm⟩
    · intro Q₁ hQ₁ Q₂ hQ₂
      simp only [List.mem_cons] at hQ₂
      rcases hQ₂ with rfl | rfl | hQ₂
      · refine Disjoint.mono_right h1_sub ?_
        rw [Set.disjoint_union_right]
        exact ⟨hL₁_P Q₁ hQ₁, hQ_disj_E Q₁ (List.mem_append_left _ hQ₁)⟩
      · refine Disjoint.mono_right h2_sub ?_
        rw [Set.disjoint_union_right]
        exact ⟨hL₁_P Q₁ hQ₁, hQ_disj_E Q₁ (List.mem_append_left _ hQ₁)⟩
      · exact hL₁_L₂ Q₁ hQ₁ Q₂ hQ₂
  have hunion : edgeUnion (L₁ ++ P₁ :: P₂ :: L₂) = edgeUnion (L₁ ++ P :: L₂) ∪ E := by
    ext e
    simp only [Set.mem_union, mem_edgeUnion_iff, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨Q, hQ1 | rfl | rfl | hQ2, heQ⟩
      · exact Or.inl ⟨Q, Or.inl hQ1, heQ⟩
      · rcases h1_sub heQ with hP | hE
        · exact Or.inl ⟨P, Or.inr (Or.inl rfl), hP⟩
        · exact Or.inr hE
      · rcases h2_sub heQ with hP | hE
        · exact Or.inl ⟨P, Or.inr (Or.inl rfl), hP⟩
        · exact Or.inr hE
      · exact Or.inl ⟨Q, Or.inr (Or.inr hQ2), heQ⟩
    · rintro (⟨Q, hQ1 | rfl | hQ2, heQ⟩ | hE)
      · exact ⟨Q, Or.inl hQ1, heQ⟩
      · have h12m : e ∈ P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet := by
          rw [hcov]; exact Or.inl heQ
        rcases h12m with h1 | h2
        · exact ⟨P₁, Or.inr (Or.inl rfl), h1⟩
        · exact ⟨P₂, Or.inr (Or.inr (Or.inl rfl)), h2⟩
      · exact ⟨Q, Or.inr (Or.inr (Or.inr hQ2)), heQ⟩
      · have h12m : e ∈ P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet := by
          rw [hcov]; exact Or.inr hE
        rcases h12m with h1 | h2
        · exact ⟨P₁, Or.inr (Or.inl rfl), h1⟩
        · exact ⟨P₂, Or.inr (Or.inr (Or.inl rfl)), h2⟩
  refine ⟨hpd, hunion, by simp; omega⟩

/-- Helper: absorb a list `ds` of pairwise edge-disjoint cycles into a vertex-spanning path list `L`,
at cost `+1` per cycle of length `≤ 4` (`C₃` / `C₄`) and `+2` per cycle of length `≥ 5`. -/
private lemma absorb_cycle_list_into_spanning_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (ds : List (CyclePiece G)) :
    ∀ (L : List (PathPiece G)),
      PairwiseEdgeDisj L →
      (∀ v : V, ∃ P ∈ L, v ∈ P.walk.support) →
      ds.Pairwise (fun C₁ C₂ => Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet) →
      (∀ D ∈ ds, Disjoint (edgeUnion L) D.walk.toSubgraph.edgeSet) →
      ∃ L' : List (PathPiece G),
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = edgeUnion L ∪ (ds.map (fun D => D.walk.toSubgraph.edgeSet)).foldr (· ∪ ·) ∅ ∧
        (∀ v : V, ∃ P ∈ L', v ∈ P.walk.support) ∧
        L'.length ≤ L.length + (ds.map (fun D => if D.walk.length ≤ 4 then 1 else 2)).sum := by
  induction ds with
  | nil =>
    intro L hL hspan _ _
    exact ⟨L, hL, by simp, hspan, by simp⟩
  | cons D rest ih =>
    intro L hL hspan hds_pd hds_disj
    rw [List.pairwise_cons] at hds_pd
    have hD_disj : Disjoint (edgeUnion L) D.walk.toSubgraph.edgeSet :=
      hds_disj D (List.mem_cons_self ..)
    by_cases hle4 : D.walk.length ≤ 4
    · -- Absorb `D` (`C₃` or `C₄`) into a path `P ∈ L` hitting `D.base` at cost `+1`!
      obtain ⟨P, hPL, hbaseP⟩ := hspan D.base
      obtain ⟨L₁, L₂, hL_eq⟩ := List.append_of_mem hPL
      have hPD_disj : Disjoint P.walk.toSubgraph.edgeSet D.walk.toSubgraph.edgeSet := by
        refine Disjoint.mono_left (fun e he => (mem_edgeUnion_iff L e).mpr ⟨P, hPL, he⟩) hD_disj
      have hhit : ∃ u ∈ P.walk.support, u ∈ D.walk.support :=
        ⟨D.base, hbaseP, Walk.start_mem_support D.walk⟩
      have h3le : 3 ≤ D.walk.length := D.isCycle.three_le_length
      have habs : ∃ (P₁ P₂ : PathPiece G),
          Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
          P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
            P.walk.toSubgraph.edgeSet ∪ D.walk.toSubgraph.edgeSet := by
        by_cases h3 : D.walk.length = 3
        · obtain ⟨_, P₁, P₂, h12, hcov, _⟩ :=
            triangle_absorb_any_path_of_length_three P D.walk h3 hPD_disj hhit
          exact ⟨P₁, P₂, h12, hcov⟩
        · have h4 : D.walk.length = 4 := by omega
          obtain ⟨_, P₁, P₂, h12, hcov, _⟩ :=
            c4_absorb_any_path P D.walk D.isCycle h4 hPD_disj hhit
          exact ⟨P₁, P₂, h12, hcov⟩
      obtain ⟨P₁, P₂, h12, hcov⟩ := habs
      let L_mid := L₁ ++ P₁ :: P₂ :: L₂
      have hL_pd' : PairwiseEdgeDisj (L₁ ++ P :: L₂) := hL_eq ▸ hL
      have hD_disj' : Disjoint (edgeUnion (L₁ ++ P :: L₂)) D.walk.toSubgraph.edgeSet :=
        hL_eq ▸ hD_disj
      obtain ⟨hmid_pd, hmid_union, hmid_len⟩ :=
        replace_one_path_with_two_add_set L₁ L₂ P P₁ P₂ D.walk.toSubgraph.edgeSet
          hL_pd' hD_disj' h12 hcov
      rw [← hL_eq] at hmid_union hmid_len
      have hmid_len' : L_mid.length = L.length + 1 := hmid_len
      have hmid_span : ∀ v : V, ∃ Q ∈ L_mid, v ∈ Q.walk.support := by
        intro v
        obtain ⟨Q, hQL, hvQ⟩ := hspan v
        rw [hL_eq, List.mem_append, List.mem_cons] at hQL
        rcases hQL with hQ1 | rfl | hQ2
        · exact ⟨Q, List.mem_append_left _ hQ1, hvQ⟩
        · have hQ_not_nil : ¬Q.walk.Nil := not_nil_of_ne_endpoints Q.walk Q.ne_ends
          obtain ⟨w, hw⟩ := exists_edge_at_mem_support_of_not_nil Q.walk hQ_not_nil hvQ
          have hmem : s(v, w) ∈ P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet := by
            rw [hcov]
            exact Or.inl ((Walk.mem_edges_toSubgraph Q.walk).mpr hw)
          rcases hmem with h1 | h2
          · exact ⟨P₁, List.mem_append_right _ (List.mem_cons_self ..),
              Walk.fst_mem_support_of_mem_edges P₁.walk ((Walk.mem_edges_toSubgraph P₁.walk).mp h1)⟩
          · exact ⟨P₂, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
              Walk.fst_mem_support_of_mem_edges P₂.walk ((Walk.mem_edges_toSubgraph P₂.walk).mp h2)⟩
        · exact ⟨Q, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ2)), hvQ⟩
      have hrest_disj : ∀ D' ∈ rest, Disjoint (edgeUnion L_mid) D'.walk.toSubgraph.edgeSet := by
        intro D' hD'
        rw [hmid_union, Set.disjoint_union_left]
        exact ⟨hds_disj D' (List.mem_cons_of_mem _ hD'), hds_pd.1 D' hD'⟩
      obtain ⟨L', hL'_pd, hL'_union, hL'_span, hL'_len⟩ :=
        ih L_mid hmid_pd hmid_span hds_pd.2 hrest_disj
      refine ⟨L', hL'_pd, ?_, hL'_span, ?_⟩
      · rw [hL'_union, hmid_union, Set.union_assoc]
        rfl
      · simp only [List.map_cons, List.sum_cons, if_pos hle4]
        omega
    · -- Split `D` (`|D| ≥ 5`) into 2 paths at cost `+2`!
      obtain ⟨P₁, P₂, h12, hcov⟩ := split_cycle_into_two_paths D
      let L_mid := P₁ :: P₂ :: L
      have h1_sub : P₁.walk.toSubgraph.edgeSet ⊆ D.walk.toSubgraph.edgeSet :=
        hcov ▸ Set.subset_union_left
      have h2_sub : P₂.walk.toSubgraph.edgeSet ⊆ D.walk.toSubgraph.edgeSet :=
        hcov ▸ Set.subset_union_right
      have hmid_pd : PairwiseEdgeDisj L_mid := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hL⟩
        · intro Q hQ
          rw [List.mem_cons] at hQ
          rcases hQ with rfl | hQL
          · exact h12
          · exact (Disjoint.mono_left (fun e he => (mem_edgeUnion_iff L e).mpr ⟨Q, hQL, he⟩)
              (Disjoint.mono_right h1_sub hD_disj)).symm
        · intro Q hQL
          exact (Disjoint.mono_left (fun e he => (mem_edgeUnion_iff L e).mpr ⟨Q, hQL, he⟩)
            (Disjoint.mono_right h2_sub hD_disj)).symm
      have hmid_union : edgeUnion L_mid = edgeUnion L ∪ D.walk.toSubgraph.edgeSet := by
        ext e
        simp only [L_mid, Set.mem_union, mem_edgeUnion_iff, List.mem_cons]
        constructor
        · rintro ⟨Q, rfl | rfl | hQL, heQ⟩
          · exact Or.inr (h1_sub heQ)
          · exact Or.inr (h2_sub heQ)
          · exact Or.inl ⟨Q, hQL, heQ⟩
        · rintro (⟨Q, hQL, heQ⟩ | heD)
          · exact ⟨Q, Or.inr (Or.inr hQL), heQ⟩
          · rw [← hcov] at heD
            rcases heD with h1 | h2
            · exact ⟨P₁, Or.inl rfl, h1⟩
            · exact ⟨P₂, Or.inr (Or.inl rfl), h2⟩
      have hmid_span : ∀ v : V, ∃ Q ∈ L_mid, v ∈ Q.walk.support := by
        intro v
        obtain ⟨Q, hQL, hvQ⟩ := hspan v
        exact ⟨Q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQL), hvQ⟩
      have hrest_disj : ∀ D' ∈ rest, Disjoint (edgeUnion L_mid) D'.walk.toSubgraph.edgeSet := by
        intro D' hD'
        rw [hmid_union, Set.disjoint_union_left]
        exact ⟨hds_disj D' (List.mem_cons_of_mem _ hD'), hds_pd.1 D' hD'⟩
      obtain ⟨L', hL'_pd, hL'_union, hL'_span, hL'_len⟩ :=
        ih L_mid hmid_pd hmid_span hds_pd.2 hrest_disj
      refine ⟨L', hL'_pd, ?_, hL'_span, ?_⟩
      · rw [hL'_union, hmid_union, Set.union_assoc]
        rfl
      · simp only [L_mid, List.length_cons, List.map_cons, List.sum_cons, if_neg hle4] at hL'_len ⊢
        omega

/-- Helper: key linear inequality `2 * cost(D) + 1 ≤ D.walk.length` summed over any cycle list. -/
private lemma two_mul_cost_sum_add_len_le {V : Type*} {G : SimpleGraph V}
    (ds : List (CyclePiece G)) :
    2 * (ds.map (fun D => if D.walk.length ≤ 4 then 1 else 2)).sum + ds.length ≤
      (ds.map (fun D => D.walk.length)).sum := by
  induction ds with
  | nil => simp
  | cons D rest ih =>
    have h3 : 3 ≤ D.walk.length := D.isCycle.three_le_length
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> omega

/-- **Unconditional Path Decomposition of `Hamiltonian Cycle ⊔ 2-Factor` (`n = 5` or `n ≥ 7`):**
Every graph `B` on `n` vertices (`n = 5` or `7 ≤ n`) that is the edge-disjoint union of a
Hamiltonian cycle `C` and a 2-regular spanning subgraph `F₂` admits an `IsPathListDecomp` of
length `≤ (n + 1) / 2`! -/
theorem hasPathListDecomp_of_ham_cycle_plus_two_factor {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V)
    (hn : Fintype.card V = 5 ∨ 7 ≤ Fintype.card V)
    {v₀ : V} (C : B.Walk v₀ v₀) (hC : C.IsCycle) (hham : ∀ v : V, v ∈ C.support)
    (F₂ : SimpleGraph V) [DecidableRel F₂.Adj]
    (hle : F₂ ≤ B) (h2reg : ∀ v : V, F₂.degree v = 2)
    (hdisj : Disjoint C.toSubgraph.edgeSet F₂.edgeSet)
    (hunion : C.toSubgraph.edgeSet ∪ F₂.edgeSet = B.edgeSet) :
    ∃ L : List (PathPiece B), IsPathListDecomp B L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  obtain ⟨csF, _, hcsF_edisj, hcsF_ecov, _, hcsF_lsum, _⟩ := two_regular_cycle_decomp F₂ h2reg
  let cs : List (CyclePiece B) := csF.map (mapCyclePieceLe hle)
  have hcs_len : cs.length = csF.length := List.length_map _
  have hcs_pd : cs.Pairwise (fun D₁ D₂ => Disjoint D₁.walk.toSubgraph.edgeSet D₂.walk.toSubgraph.edgeSet) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hgi : cs[i] = mapCyclePieceLe hle (csF[i]'(by omega)) := List.getElem_map _
    have hgj : cs[j] = mapCyclePieceLe hle (csF[j]'(by omega)) := List.getElem_map _
    rw [hgi, hgj, mapCyclePieceLe_edgeSet, mapCyclePieceLe_edgeSet]
    exact hcsF_edisj ⟨i, by omega⟩ ⟨j, by omega⟩ (fun h => by
      have := congrArg Fin.val h; dsimp at this; omega)
  have hcs_ecov : (cs.map (fun D => D.walk.toSubgraph.edgeSet)).foldr (· ∪ ·) ∅ = F₂.edgeSet := by
    rw [← hcsF_ecov]
    congr 1
    simp only [cs, List.map_map]
    congr 1; funext D; exact mapCyclePieceLe_edgeSet hle D
  have hcs_lsum : (cs.map (fun D => D.walk.length)).sum = Fintype.card V := by
    rw [← hcsF_lsum]
    congr 1
    simp only [cs, List.map_map]
    congr 1; funext D; exact mapCyclePieceLe_length hle D
  have hcs_ne : cs ≠ [] := by
    intro hnil
    rw [hnil] at hcs_lsum
    simp at hcs_lsum
    omega
  -- Choose `D₁ ∈ cs`: pick a cycle of length `≥ 5` if one exists, else the head of `cs`!
  have hex_D₁ : ∃ D₁ ∈ cs, (∃ D ∈ cs, 5 ≤ D.walk.length) → 5 ≤ D₁.walk.length := by
    by_cases h5 : ∃ D ∈ cs, 5 ≤ D.walk.length
    · rcases h5 with ⟨D, hD, hD5⟩
      exact ⟨D, hD, fun _ => hD5⟩
    · cases hcs_eq : cs with
      | nil => exact absurd hcs_eq hcs_ne
      | cons D _ =>
        exact ⟨D, List.mem_cons_self .., fun h => absurd (hcs_eq ▸ h) h5⟩
  obtain ⟨D₁, hD₁_mem, hD₁_pref⟩ := hex_D₁
  obtain ⟨cs₁, cs₂, hcs_split⟩ := List.append_of_mem hD₁_mem
  let rest : List (CyclePiece B) := cs₁ ++ cs₂
  have hperm : cs.Perm (D₁ :: rest) := by
    rw [hcs_split]
    exact List.perm_middle
  have hD₁_disj_C : Disjoint C.toSubgraph.edgeSet D₁.walk.toSubgraph.edgeSet := by
    refine Disjoint.mono_right ?_ hdisj
    rw [← hcs_ecov]
    intro e he
    have hfold : ∀ (l : List (Set (Sym2 V))), e ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, e ∈ s := by
      intro l; induction l with | nil => simp | cons s t ih => simp [ih]
    rw [hfold]
    exact ⟨D₁.walk.toSubgraph.edgeSet, List.mem_map.mpr ⟨D₁, hD₁_mem, rfl⟩, he⟩
  have hrest_pd : rest.Pairwise (fun A₁ A₂ => Disjoint A₁.walk.toSubgraph.edgeSet A₂.walk.toSubgraph.edgeSet) := by
    have h1 := hcs_split ▸ hcs_pd
    rw [List.pairwise_append] at h1
    rw [List.pairwise_append]
    refine ⟨h1.1, (List.pairwise_cons.mp h1.2.1).2, fun a ha b hb =>
      h1.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
  have hD₁_disj_rest : ∀ D ∈ rest, Disjoint D₁.walk.toSubgraph.edgeSet D.walk.toSubgraph.edgeSet := by
    have h1 := hcs_split ▸ hcs_pd
    rw [List.pairwise_append] at h1
    intro D hD
    rw [List.mem_append] at hD
    rcases hD with hD1 | hD2
    · exact (h1.2.2 D hD1 D₁ (List.mem_cons_self ..)).symm
    · exact (List.pairwise_cons.mp h1.2.1).1 D hD2
  -- Step 1: Merge `C` and `D₁` into 3 spanning paths `[P₁, P₂, P₃]`!
  have hC_not_nil : ¬C.Nil := not_nil_of_isCycle C hC
  have hD₁_not_nil : ¬D₁.walk.Nil := not_nil_of_isCycle D₁.walk D₁.isCycle
  obtain ⟨vC, hvC⟩ := exists_edge_at_mem_support_of_not_nil C hC_not_nil (hham D₁.base)
  obtain ⟨wD, hwD⟩ := exists_edge_at_mem_support_of_not_nil D₁.walk hD₁_not_nil
    (Walk.start_mem_support D₁.walk)
  obtain ⟨P₁, P₂, P₃, h123_pd, h123_union, _⟩ :=
    two_cycle_triangle_support C hC D₁.walk D₁.isCycle hD₁_disj_C hvC hwD
  have h123_span : ∀ v : V, ∃ P ∈ ([P₁, P₂, P₃] : List (PathPiece B)), v ∈ P.walk.support := by
    intro v
    obtain ⟨w, hw⟩ := exists_edge_at_mem_support_of_not_nil C hC_not_nil (hham v)
    have hmem : s(v, w) ∈ edgeUnion [P₁, P₂, P₃] := by
      rw [h123_union]; exact Or.inl ((Walk.mem_edges_toSubgraph C).mpr hw)
    obtain ⟨P, hPL, heP⟩ := (mem_edgeUnion_iff _ _).mp hmem
    exact ⟨P, hPL, Walk.fst_mem_support_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph P.walk).mp heP)⟩
  have hrest_disj_123 : ∀ D ∈ rest, Disjoint (edgeUnion [P₁, P₂, P₃]) D.walk.toSubgraph.edgeSet := by
    intro D hD
    rw [h123_union, Set.disjoint_union_left]
    refine ⟨?_, hD₁_disj_rest D hD⟩
    refine Disjoint.mono_right ?_ hdisj
    rw [← hcs_ecov]
    intro e he
    have hfold : ∀ (l : List (Set (Sym2 V))), e ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, e ∈ s := by
      intro l; induction l with | nil => simp | cons s t ih => simp [ih]
    rw [hfold]
    have hD_cs : D ∈ cs := hperm.symm.subset (List.mem_cons_of_mem _ hD)
    exact ⟨D.walk.toSubgraph.edgeSet, List.mem_map.mpr ⟨D, hD_cs, rfl⟩, he⟩
  -- Step 2: Absorb all remaining cycles `rest` into `[P₁, P₂, P₃]`!
  obtain ⟨L_final, hL_pd, hL_union, _, hL_len⟩ :=
    absorb_cycle_list_into_spanning_paths rest [P₁, P₂, P₃] h123_pd h123_span hrest_pd hrest_disj_123
  have hL_ecov : edgeUnion L_final = B.edgeSet := by
    rw [hL_union, h123_union, Set.union_assoc, ← hunion]
    congr 1
    rw [← hcs_ecov]
    ext e
    have hfold : ∀ (l : List (Set (Sym2 V))), e ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, e ∈ s := by
      intro l; induction l with | nil => simp | cons s t ih => simp [ih]
    simp only [Set.mem_union, hfold, List.mem_map]
    constructor
    · rintro (he1 | ⟨_, ⟨D, hD, rfl⟩, heD⟩)
      · exact ⟨D₁.walk.toSubgraph.edgeSet, ⟨D₁, hD₁_mem, rfl⟩, he1⟩
      · exact ⟨D.walk.toSubgraph.edgeSet, ⟨D, hperm.symm.subset (List.mem_cons_of_mem _ hD), rfl⟩, heD⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, heD⟩
      have hD' : D ∈ D₁ :: rest := hperm.subset hD
      rw [List.mem_cons] at hD'
      rcases hD' with rfl | hDr
      · exact Or.inl heD
      · exact Or.inr ⟨D.walk.toSubgraph.edgeSet, ⟨D, hDr, rfl⟩, heD⟩
  -- Step 3: Arithmetic length bound `L_final.length ≤ (Fintype.card V + 1) / 2`!
  have hsum_split : D₁.walk.length + (rest.map (fun D => D.walk.length)).sum = Fintype.card V := by
    have h1 := (hperm.map (fun D : CyclePiece B => D.walk.length)).sum_eq
    simpa only [List.map_cons, List.sum_cons, hcs_lsum] using h1.symm
  have hD₁_ge3 : 3 ≤ D₁.walk.length := D₁.isCycle.three_le_length
  have hcost := two_mul_cost_sum_add_len_le rest
  simp only [List.length_cons, List.length_nil] at hL_len
  refine ⟨L_final, ⟨hL_pd, hL_ecov⟩, ?_⟩
  by_cases hrest0 : rest.length = 0
  · have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero hrest0
    rw [hrest_nil] at hL_len
    simp at hL_len
    omega
  · by_cases h5 : ∃ D ∈ cs, 5 ≤ D.walk.length
    · have hD₁_ge5 : 5 ≤ D₁.walk.length := hD₁_pref h5
      omega
    · push Not at h5
      by_cases hrest1 : rest.length = 1
      · cases hrest_eq : rest with
        | nil => rw [hrest_eq] at hrest1; simp at hrest1
        | cons D₂ rest' =>
          cases rest' with
          | cons _ _ => rw [hrest_eq] at hrest1; simp at hrest1
          | nil =>
            have hD₂_mem : D₂ ∈ cs := hperm.symm.subset (by rw [hrest_eq]; simp)
            have hD₂_le4 : D₂.walk.length ≤ 4 := by
              have hlt := h5 D₂ hD₂_mem
              omega
            rw [hrest_eq] at hL_len hsum_split
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              if_pos hD₂_le4, add_zero] at hL_len
            have hD₂_ge3 : 3 ≤ D₂.walk.length := D₂.isCycle.three_le_length
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero] at hsum_split
            omega
      · omega

/-- Helper: every vertex on a cycle `C` has exactly 2 incident edges in `C.toSubgraph`. -/
private lemma cycle_inc_card_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {v₀ : V} (C : B.Walk v₀ v₀) (hC : C.IsCycle)
    {x : V} (hx : x ∈ C.support) :
    (C.edges.toFinset.filter (fun e => x ∈ e)).card = 2 := by
  let c' := C.rotate x hx
  have hc' : c'.IsCycle := hC.rotate hx
  have hedge_eq : C.edges.toFinset = c'.edges.toFinset := by
    ext e
    simp only [List.mem_toFinset]
    rw [← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph,
      congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate C hx)]
  rw [hedge_eq]
  cases hc'_eq : c' with
  | nil => exact absurd hc'_eq hc'.ne_nil
  | @cons _ y _ hxy p =>
    have hc'_cons : (Walk.cons hxy p).IsCycle := hc'_eq ▸ hc'
    have hp_path : p.IsPath := ((Walk.cons_isCycle_iff p hxy).mp hc'_cons).1
    have hxy_not_p : s(x, y) ∉ p.edges := ((Walk.cons_isCycle_iff p hxy).mp hc'_cons).2
    -- Split `p` at its last step `z → x`
    have hex_last : ∃ (z : V) (q : B.Walk y z) (hzx : B.Adj z x),
        p = q.append (Walk.cons hzx Walk.nil) ∧ x ∉ q.support := by
      cases hpr : p.reverse with
      | nil => exact absurd rfl hxy.ne
      | @cons _ z _ hxz qrev =>
        have h1 : p = qrev.reverse.append (Walk.cons hxz.symm Walk.nil) := by
          have h := congrArg Walk.reverse hpr
          simpa [Walk.reverse_cons] using h
        refine ⟨z, qrev.reverse, hxz.symm, h1, ?_⟩
        intro hx_q
        have hnd := hp_path.support_nodup
        rw [h1, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons] at hnd
        exact List.disjoint_of_nodup_append hnd hx_q (List.mem_singleton_self x)
    obtain ⟨z, q, hzx, hp_eq, hx_not_q⟩ := hex_last
    have hyz : y ≠ z := by
      intro h; subst h
      have he_mem : s(x, y) ∈ p.edges := by
        rw [hp_eq, Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append]
        exact Or.inr (by simp [Sym2.eq_swap])
      exact hxy_not_p he_mem
    have hfilt : (Walk.cons hxy p).edges.toFinset.filter (fun e => x ∈ e) = {s(x, y), s(z, x)} := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
        Walk.edges_cons, List.mem_cons, hp_eq, Walk.edges_append, Walk.edges_nil,
        List.mem_append, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨rfl | hq | rfl, hxe⟩
        · exact Or.inl rfl
        · exact absurd (Walk.mem_support_of_mem_edges hq hxe) hx_not_q
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Sym2.mem_mk_left x y⟩
        · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_right z x⟩
    rw [hfilt, Finset.card_pair]
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact hzx.ne h1.symm
    · exact hyz h2

/-- **Unconditional `Erdos583` for EVERY Hamiltonian 4-Regular Graph (`n ≥ 5`)!**
Every finite 4-regular simple graph `B` admitting a Hamiltonian cycle `C` satisfies
`Erdos583.erdos_583` (`D.card ≤ ⌈|V| / 2⌉₊`)! -/
theorem erdos_583_of_hamiltonian_four_regular {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (h4reg : ∀ v : V, B.degree v = 4)
    {v₀ : V} (C : B.Walk v₀ v₀) (hC : C.IsCycle) (hham : ∀ v : V, v ∈ C.support) :
    ∃ D : Finset B.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition B D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  have hcard5 : 5 ≤ Fintype.card V := by
    have hlt := B.degree_lt_card_verts v₀
    rw [h4reg v₀] at hlt
    omega
  by_cases hcard6 : Fintype.card V = 6
  · obtain ⟨L, hLdec, hLlen⟩ := hasPathListDecomp_four_regular_card_six B hcard6 h4reg
    obtain ⟨D, hDP, hDdec, hDcard⟩ := hLdec.toFinset_decomp
    refine ⟨D, hDP, hDdec, ?_⟩
    rw [ceil_div_two_eq]
    omega
  · let F₂ : SimpleGraph V := B.deleteEdges C.toSubgraph.edgeSet
    have hle : F₂ ≤ B := deleteEdges_le _
    have hdisj : Disjoint C.toSubgraph.edgeSet F₂.edgeSet := by
      rw [Set.disjoint_left]
      intro e heC heF
      rw [edgeSet_deleteEdges] at heF
      exact heF.2 heC
    have hunion : C.toSubgraph.edgeSet ∪ F₂.edgeSet = B.edgeSet := by
      rw [edgeSet_deleteEdges, Set.union_sdiff_cancel C.toSubgraph.edgeSet_subset]
    have h2reg : ∀ v : V, F₂.degree v = 2 := by
      intro v
      have hinc_eq : B.incidenceFinset v =
          (C.edges.toFinset.filter (fun e => v ∈ e)) ∪ F₂.incidenceFinset v := by
        ext e
        rw [mem_incidenceFinset, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
          mem_incidenceFinset]
        change (e ∈ B.edgeSet ∧ v ∈ e) ↔ (e ∈ C.edges ∧ v ∈ e) ∨ (e ∈ F₂.edgeSet ∧ v ∈ e)
        have hF2_e : e ∈ F₂.edgeSet ↔ e ∈ B.edgeSet ∧ e ∉ C.edges := by
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Walk.mem_edges_toSubgraph]
        rw [hF2_e]
        constructor
        · rintro ⟨heB, hve⟩
          by_cases heC : e ∈ C.edges
          · exact Or.inl ⟨heC, hve⟩
          · exact Or.inr ⟨⟨heB, heC⟩, hve⟩
        · rintro (⟨heC, hve⟩ | ⟨⟨heB, _⟩, hve⟩)
          · exact ⟨C.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph C).mpr heC), hve⟩
          · exact ⟨heB, hve⟩
      have hinc_disj : Disjoint (C.edges.toFinset.filter (fun e => v ∈ e)) (F₂.incidenceFinset v) := by
        rw [Finset.disjoint_left]
        intro e heC heF
        simp only [Finset.mem_filter, List.mem_toFinset] at heC
        rw [mem_incidenceFinset] at heF
        have hF2_m : e ∈ F₂.edgeSet := heF.1
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Walk.mem_edges_toSubgraph] at hF2_m
        exact hF2_m.2 heC.1
      have hcard_eq : B.degree v = 2 + F₂.degree v := by
        rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hinc_eq,
          Finset.card_union_of_disjoint hinc_disj, cycle_inc_card_eq_two C hC (hham v)]
      have hv4 := h4reg v
      omega
    obtain ⟨L, hLdec, hLlen⟩ := hasPathListDecomp_of_ham_cycle_plus_two_factor B
      (by omega) C hC hham F₂ hle h2reg hdisj hunion
    obtain ⟨D, hDP, hDdec, hDcard⟩ := hLdec.toFinset_decomp
    refine ⟨D, hDP, hDdec, ?_⟩
    rw [ceil_div_two_eq]
    omega

/-! ## 6. Arbitrary-`Δ` Minimal-Cycle `S4_internal` Chord Lock & All-Even `Δ ≤ 4` No-Endpoint Lock -/

/-- **Switch `S4_internal` Forbidden in Minimal-Cycle Decompositions (`minimal_no_S4_internal`, Arbitrary `Δ`!):**
Direct bridge of `C2FourRegTri244.cycle_path_internal_posa` onto `IsMinCycleDecomp G B D`! -/
theorem minimal_no_S4_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {x w y : V}
    (p₀ : G.Walk P.fst x) (p₁ : G.Walk x w) (hwy : G.Adj w y) (p₂ : G.Walk y P.snd)
    (hP_eq : P.walk = p₀.append (p₁.append (Walk.cons hwy p₂)))
    (hfirst : ∀ u ∈ p₀.support, u ∈ C.walk.support → u = x)
    (he : s(x, y) ∈ C.walk.edges) (hw_not : w ∉ C.walk.support) :
    False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
    cycle_path_internal_posa P p₀ p₁ hwy p₂ hP_eq C.walk C.isCycle hdisj hfirst he hw_not
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path P₁) (Piece.path P₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- **First-Hit Cycle-Neighbor Predecessor Chord Lock (Arbitrary `Δ`!):**
In ANY `IsMinCycleDecomp G B D`, whenever a path `P ∈ D` first hits a cycle `C ∈ D` at `x`,
for EVERY `C`-neighbor `y` of `x` (`s(x, y) ∈ C.walk.edges`):
1. `y` lies on the suffix `q = P.walk.dropUntil x hx`, AND
2. Splitting `q` at `y` gives an immediate predecessor `w` of `y` on `q` (`q = q₁ ++ (w → y) ++ q₂`
   with `y ∉ q₁.support`) such that `w ∈ C.walk.support`, `w ≠ x`, `w ≠ y`, `s(w, y) ∈ P.walk.edges`,
   and `s(w, y) ∉ C.walk.edges` — i.e., `s(w, y)` is a **CHORD** of `C` inside `P`! -/
theorem minimal_first_hit_cycle_nbr_pred_in_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {x y : V} (hx : x ∈ P.walk.support)
    (hfirst : ∀ u ∈ (P.walk.takeUntil x hx).support, u ∈ C.walk.support → u = x)
    (he : s(x, y) ∈ C.walk.edges) :
    ∃ (w : V) (q₁ : G.Walk x w) (hwy : G.Adj w y) (q₂ : G.Walk y P.snd),
      P.walk.dropUntil x hx = q₁.append (Walk.cons hwy q₂) ∧
      y ∉ q₁.support ∧
      w ∈ C.walk.support ∧
      w ≠ x ∧ w ≠ y ∧
      s(w, y) ∈ P.walk.edges ∧
      s(w, y) ∉ C.walk.edges := by
  have hy_drop : y ∈ (P.walk.dropUntil x hx).support := by
    by_contra hnot
    exact minimal_no_S1 hmin hij hi hj hx hfirst he hnot
  have hxy_ne : x ≠ y := (Walk.adj_of_mem_edges C.walk he).ne
  have hx_not_y : x ∉ ({y} : Finset V) := by simp [hxy_ne]
  obtain ⟨w, y', q₁, hwy', q₂, hy'S, hq₁_avoid, hq_eq⟩ :=
    split_first_hit_avoid_start (P.walk.dropUntil x hx) {y} hx_not_y ⟨y, hy_drop, by simp⟩
  have hy'_eq : y' = y := Finset.mem_singleton.mp hy'S
  subst y'
  have hP_eq : P.walk = (P.walk.takeUntil x hx).append (q₁.append (Walk.cons hwy' q₂)) := by
    rw [← hq_eq, Walk.take_spec]
  have hwC : w ∈ C.walk.support := by
    by_contra hw_not
    exact minimal_no_S4_internal hmin hij hi hj (P.walk.takeUntil x hx) q₁ hwy' q₂ hP_eq hfirst he hw_not
  have hwy_edge : s(w, y) ∈ P.walk.edges := by
    rw [hP_eq, Walk.edges_append, Walk.edges_append, Walk.edges_cons]
    simp
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  have hwy_not_C : s(w, y) ∉ C.walk.edges := fun hC =>
    Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph P.walk).mpr hwy_edge)
      ((Walk.mem_edges_toSubgraph C.walk).mpr hC)
  have hwx : w ≠ x := fun h => hwy_not_C (h ▸ he)
  exact ⟨w, q₁, hwy', q₂, hq_eq, fun hy1 => hq₁_avoid y hy1 (by simp), hwC, hwx, hwy'.ne,
    hwy_edge, hwy_not_C⟩

/-- Helper: in any simple walk `q = q₁.append (Walk.cons hwy q₂)`, `q.support.idxOf w < q.support.idxOf y`. -/
private lemma idxOf_pred_lt_of_isPath_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a w y b : V} {q : G.Walk a b} (hq : q.IsPath)
    (q₁ : G.Walk a w) (hwy : G.Adj w y) (q₂ : G.Walk y b)
    (hsplit : q = q₁.append (Walk.cons hwy q₂)) :
    q.support.idxOf w < q.support.idxOf y := by
  subst hsplit
  have hsupp : (q₁.append (Walk.cons hwy q₂)).support = q₁.support ++ q₂.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hnd : (q₁.support ++ q₂.support).Nodup := hsupp ▸ hq.support_nodup
  have hw1 : w ∈ q₁.support := Walk.end_mem_support q₁
  have hy2 : y ∈ q₂.support := Walk.start_mem_support q₂
  have hy1 : y ∉ q₁.support := fun h => List.disjoint_of_nodup_append hnd h hy2
  rw [hsupp, List.idxOf_append_of_mem hw1, List.idxOf_append_of_notMem hy1]
  have hlt : q₁.support.idxOf w < q₁.support.length := List.idxOf_lt_length_of_mem hw1
  omega

/-- **Two-Distinct-Chords Theorem (`minimal_path_touching_cycle_two_chords`, Arbitrary `Δ`!):**
In ANY `IsMinCycleDecomp G B D` (arbitrary `Δ`!), whenever ANY path `P ∈ D` touches ANY
cycle `C ∈ D`, `P` MUST contain **at least TWO distinct chords `e₁ ≠ e₂` of `C`**
(both endpoints of `e₁` and `e₂` lie in `C.walk.support`, `e₁, e₂ ∈ P.walk.edges`, and
`e₁, e₂ ∉ C.walk.edges`)! -/
theorem minimal_path_touching_cycle_two_chords {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hhit : ∃ u ∈ P.walk.support, u ∈ C.walk.support) :
    ∃ (w₁ y₁ w₂ y₂ : V),
      w₁ ∈ C.walk.support ∧ y₁ ∈ C.walk.support ∧
      w₂ ∈ C.walk.support ∧ y₂ ∈ C.walk.support ∧
      s(w₁, y₁) ∈ P.walk.edges ∧ s(w₁, y₁) ∉ C.walk.edges ∧
      s(w₂, y₂) ∈ P.walk.edges ∧ s(w₂, y₂) ∉ C.walk.edges ∧
      s(w₁, y₁) ≠ s(w₂, y₂) := by
  obtain ⟨x, hxP, hxC, hfirst⟩ := exists_first_hit P.walk {u | u ∈ C.walk.support} hhit
  -- Extract two distinct `C`-neighbors `y₁ ≠ y₂` of `x`
  let c' := C.walk.rotate x hxC
  have hc' : c'.IsCycle := C.isCycle.rotate hxC
  have hc'_edges : ∀ e, e ∈ c'.edges ↔ e ∈ C.walk.edges := fun e => by
    rw [← Walk.mem_edges_toSubgraph, congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate C.walk hxC),
      Walk.mem_edges_toSubgraph]
  have hex_two_nbrs : ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ s(x, y₁) ∈ C.walk.edges ∧ s(x, y₂) ∈ C.walk.edges := by
    cases hc'_eq : c' with
    | nil => exact absurd hc'_eq hc'.ne_nil
    | @cons _ y₁ _ hxy₁ p =>
      cases hpr : p.reverse with
      | nil => exact absurd rfl hxy₁.ne
      | @cons _ y₂ _ hxy₂ qrev =>
        have hp_eq : p = qrev.reverse.append (Walk.cons hxy₂.symm Walk.nil) := by
          have h1 := congrArg Walk.reverse hpr
          simpa [Walk.reverse_cons] using h1
        have hy12 : y₁ ≠ y₂ := by
          intro h; subst h
          have hmem : s(x, y₁) ∈ p.edges := by
            rw [hp_eq, Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append]
            exact Or.inr (by simp [Sym2.eq_swap])
          exact ((Walk.cons_isCycle_iff p hxy₁).mp (hc'_eq ▸ hc')).2 hmem
        refine ⟨y₁, y₂, hy12, (hc'_edges _).mp (by rw [hc'_eq]; simp),
          (hc'_edges _).mp (by rw [hc'_eq, hp_eq, Walk.edges_cons, Walk.edges_append,
            Walk.edges_cons, Walk.edges_nil]; simp [Sym2.eq_swap])⟩
  obtain ⟨y₁, y₂, hy12, he₁, he₂⟩ := hex_two_nbrs
  obtain ⟨w₁, q₁, hw₁y₁, q₂, hq_eq1, _, hw₁C, _, _, heP₁, hnotC₁⟩ :=
    minimal_first_hit_cycle_nbr_pred_in_cycle hmin hij hi hj hxP hfirst he₁
  obtain ⟨w₂, r₁, hw₂y₂, r₂, hq_eq2, _, hw₂C, _, _, heP₂, hnotC₂⟩ :=
    minimal_first_hit_cycle_nbr_pred_in_cycle hmin hij hi hj hxP hfirst he₂
  have hq_path : (P.walk.dropUntil x hxP).IsPath :=
    ((Walk.take_spec P.walk hxP).symm ▸ P.isPath).of_append_right
  have hlt1 := idxOf_pred_lt_of_isPath_split hq_path q₁ hw₁y₁ q₂ hq_eq1
  have hlt2 := idxOf_pred_lt_of_isPath_split hq_path r₁ hw₂y₂ r₂ hq_eq2
  have hne_chords : s(w₁, y₁) ≠ s(w₂, y₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact hy12 h2
    · rw [h1, h2] at hlt1
      omega
  exact ⟨w₁, y₁, w₂, y₂, hw₁C, Walk.snd_mem_support_of_mem_edges C.walk he₁,
    hw₂C, Walk.snd_mem_support_of_mem_edges C.walk he₂, heP₁, hnotC₁, heP₂, hnotC₂, hne_chords⟩

/-- **All-Even `Δ ≤ 4` No-Path-Endpoint-On-Cycle Lock (`no_path_endpoint_on_cycle_of_all_even`):**
In ANY `IsMinCycleDecomp G B D` of an Eulerian `Δ ≤ 4` (in particular, 4-regular) graph `G`,
NO path endpoint can lie on ANY cycle `C ∈ D`! -/
theorem no_path_endpoint_on_cycle_of_all_even {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    (heven : ∀ v : V, Even (G.degree v))
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hk : D[k.val] = Piece.cycle C)
    {x : V} (hxC : x ∈ C.walk.support) :
    x ≠ P.fst ∧ x ≠ P.snd := by
  have hnot_odd : ¬Odd (G.degree x) := Nat.not_odd_iff_even.mpr (heven x)
  constructor
  · intro hxf
    have hodd : Odd (G.degree x) :=
      (cycle_vertex_odd_iff_unique_path_endpoint hdeg4 hmin hk hxC).1.mpr
        ⟨i, P, hi, Or.inl hxf,
          (endpoint_on_cycle_deg_three_unique hdeg4 hmin hi hk (Or.inl hxf) hxC).2.1⟩
    exact hnot_odd hodd
  · intro hxs
    have hodd : Odd (G.degree x) :=
      (cycle_vertex_odd_iff_unique_path_endpoint hdeg4 hmin hk hxC).1.mpr
        ⟨i, P, hi, Or.inr hxs,
          (endpoint_on_cycle_deg_three_unique hdeg4 hmin hi hk (Or.inr hxs) hxC).2.1⟩
    exact hnot_odd hodd

end Erdos583.C2FourRegClose
