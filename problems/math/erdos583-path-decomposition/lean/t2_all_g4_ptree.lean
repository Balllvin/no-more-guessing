import T2EvenG4PTree

/-!
# Extended H2/Small-Block Reduction (`T2AllG4PTree`): Unconditional `PTree B` for ALL `n`, ALL `Δ`, `|V_E(B)| ≤ 4`

Proves **with ZERO hypotheses** (`[propext, Classical.choice, Quot.sound]`):
1. `clean_even_g4_at_v_of_connected`: For EVERY connected even-order graph `G` with
   `evenVerts G = {v, x, y, z}` (ALL `n`, ALL `Δ`!), `G` admits a clean decomposition `L` of length
   `≤ n / 2` with `endCount L v = 2` (by strong induction on `dist_G(v, {x, y, z})` via
   single-edge deletion + zero-surplus absorption `absorb_uncovered_edge_of_nb_surplus`!).
2. `halfClean_of_evenVerts_card_four` & `pTree_of_evenVerts_card_four`: EVERY 2-connected
   graph `B` with `|V_E(B)| = 4` (ALL `n`, ALL `Δ`) satisfies `HalfClean B` and `PTree B`!
3. `pTree_of_evenVerts_card_three`: EVERY 2-connected graph `B` with `|V_E(B)| = 3` (ALL `n`, ALL `Δ`)
   satisfies `PTree B` (via `IsEvenForest` for non-`K₃`, single-edge `K₃` deletion when `y ∈ V_E` or
   `∃ v ∈ V_E, t v ≠ 0` or `∃ w ∈ V_O \ {y}, t w = 1`, and 1-vertex pendant augmentation on `Option W`
   invoking Theorem 1 when `y ∈ V_O` and `t|_{V_E} = 0`!).
4. **`pTree_of_evenVerts_card_le_four`**: EVERY 2-connected finite simple graph `B` of **ANY order `n`**
   and **ANY maximum degree `Δ`** with `|V_E(B)| ≤ 4` satisfies **FULL `PTree B`**!
-/

namespace Erdos583.T2AllG4PTree

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1OrderedEvenMatching
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6UncondG6
open Erdos583.T2EvenG4PTree

/- ## 1. Distance-Induction Absorption: Unconditional `|V_E| = 4` (`ALL n`, `ALL Δ`) -/

/-- Lift a walk in `G` whose support avoids `v` to a walk of the same length in `delEdges G {s(v, o)}`. -/
private def walkTransferAvoidVert {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {v o : W} :
    ∀ {a b : W} (p : G.Walk a b), v ∉ p.support →
      { q : (delEdges G {s(v, o)}).Walk a b // q.length = p.length }
  | _, _, Walk.nil, _ => ⟨Walk.nil, rfl⟩
  | a, _, @Walk.cons _ _ _ u _ hadj rest, hnot =>
    have ha_ne : a ≠ v := fun h => hnot (by simp [h])
    have hnot_rest : v ∉ rest.support := fun h => hnot (by simp [h])
    have hu_ne : u ≠ v := fun h => hnot_rest (h ▸ rest.start_mem_support)
    have hadj' : (delEdges G {s(v, o)}).Adj a u := ⟨hadj, fun hm => by
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hm
      rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ha_ne h1
      · exact hu_ne h2⟩
    let ⟨q, hq⟩ := walkTransferAvoidVert rest hnot_rest
    ⟨Walk.cons hadj' q, by simp [hq]⟩

/-- **Distance-Induction Engine (`clean_even_g4_at_v_of_walk`):**
For EVERY even-order graph `G` with `evenVerts G = {v, x, y, z}` (4 distinct vertices) and
ANY walk from `v` to `{x, y, z}` of length `≤ d`, `G` admits a clean decomposition `L` of length
`≤ n / 2` with `endCount L v = 2`! -/
private theorem clean_even_g4_at_v_of_walk {W : Type*} [Fintype W] [DecidableEq W]
    (heven : Even (Fintype.card W)) :
    ∀ (d : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
      {v x y z : W}
      (_hvx : v ≠ x) (_hvy : v ≠ y) (_hvz : v ≠ z)
      (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z)
      (_hVE : C1OrderedEvenMatching.evenVerts G = {v, x, y, z})
      (_hwalk : ∃ t ∈ ({x, y, z} : Finset W), ∃ p : G.Walk v t, p.length ≤ d),
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧ L.length ≤ Fintype.card W / 2 ∧ endCount L v = 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G _ v x y z hvx hvy hvz hxy hxz hyz hVE hwalk
    classical
    by_cases hadj_v : G.Adj v x ∨ G.Adj v y ∨ G.Adj v z
    · -- Base / shortcut: `v` is adjacent to `{x, y, z}`, so `G[V_E] ≠ K₃ ⊔ {v}`!
      have hv_pos : 0 < G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        rcases hadj_v with h | h | h
        · exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G v x).mpr h⟩
        · exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G v y).mpr h⟩
        · exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset G v z).mpr h⟩
      have hnot_k3 : ¬(G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ ¬G.Adj v x ∧ ¬G.Adj v y ∧ ¬G.Adj v z) := by
        intro h; rcases hadj_v with h1 | h1 | h1
        · exact h.2.2.2.1 h1
        · exact h.2.2.2.2.1 h1
        · exact h.2.2.2.2.2 h1
      exact clean_even_g_four_choose_two G heven hvx hvy hvz hxy hxz hyz hVE hv_pos hnot_k3
    · -- Inductive step: `¬G.Adj v x ∧ ¬G.Adj v y ∧ ¬G.Adj v z`, peel first edge `s(v, o)` of `p.bypass`!
      push Not at hadj_v
      rcases hadj_v with ⟨hnvx, hnvy, hnvz⟩
      obtain ⟨t, ht_mem, p, hp_len⟩ := hwalk
      have hvt : v ≠ t := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
        rcases ht_mem with rfl | rfl | rfl; exact hvx; exact hvy; exact hvz
      let q := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      have hq_len : q.length ≤ d := le_trans p.length_bypass_le_length hp_len
      cases hq_eq : q with
      | nil => exact absurd rfl hvt
      | @cons _ o _ hvo q' =>
        rw [hq_eq] at hq_path hq_len
        have hq'_lt : q'.length < d := by simp only [Walk.length_cons] at hq_len; omega
        have hv_not_q' : v ∉ q'.support := by
          have hnd := hq_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hov : o ≠ v := hvo.ne.symm
        have hox : o ≠ x := fun h => hnvx (h ▸ hvo)
        have hoy : o ≠ y := fun h => hnvy (h ▸ hvo)
        have hoz : o ≠ z := fun h => hnvz (h ▸ hvo)
        have hv_ev : Even (G.degree v) :=
          (Finset.mem_filter.mp (show v ∈ C1OrderedEvenMatching.evenVerts G by rw [hVE]; simp)).2
        have ho_odd : Odd (G.degree o) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          have hm : o ∈ ({v, x, y, z} : Finset W) :=
            hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ o, hev⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact hov rfl
          · exact hox rfl
          · exact hoy rfl
          · exact hoz rfl
        set H := delEdges G {s(v, o)}
        obtain ⟨hdv, hdo_deg, hdu⟩ := degree_delSingle G hvo
        change H.degree v + 1 = G.degree v at hdv
        change H.degree o + 1 = G.degree o at hdo_deg
        change ∀ u : W, u ≠ v → u ≠ o → H.degree u = G.degree u at hdu
        have hv_oddH : Odd (H.degree v) := by rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        have ho_evH : Even (H.degree o) := by rcases ho_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hVE_H : C1OrderedEvenMatching.evenVerts H = {o, x, y, z} := by
          ext u
          simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases huv : u = v
          · subst u
            have hne : ¬ Even (H.degree v) := Nat.not_even_iff_odd.mpr hv_oddH
            simp [hne, hov.symm, hvx, hvy, hvz]
          · by_cases huo : u = o
            · subst u; simp [ho_evH]
            · rw [hdu u huv huo]
              have hmem : Even (G.degree u) ↔ u ∈ ({v, x, y, z} : Finset W) := by
                have hEv : Even (G.degree u) ↔ u ∈ C1OrderedEvenMatching.evenVerts G := by
                  simp [C1OrderedEvenMatching.evenVerts]
                rw [hEv, hVE]
              rw [hmem]; simp [huv, huo]
        obtain ⟨qH, hqH_len⟩ := walkTransferAvoidVert (o := o) q' hv_not_q'
        obtain ⟨L₀, hclean₀, hlen₀, hec₀_o⟩ :=
          ih q'.length hq'_lt H hox hoy hoz hxy hxz hyz hVE_H ⟨t, ht_mem, qH, le_of_eq hqH_len⟩
        -- Lift `L₀` to `G` and absorb `s(v, o)` with ZERO new paths (`Z_v = ∅ < 2 = endCount L₁ o`)!
        have hle : H ≤ G := delEdges_le G {s(v, o)}
        let L₁ : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
        have hL₁_len : L₁.length = L₀.length := List.length_map _
        have hL₁_disj : PairwiseEdgeDisj L₁ := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
        have hL₁_u : edgeUnion L₁ = G.edgeSet \ {s(v, o)} := by
          rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
          ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
          constructor
          · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
          · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
        have hL₁_ec : ∀ u : W, endCount L₁ u = endCount L₀ u := fun u =>
          endCount_map_apply (homLe hle) (homLe_injective hle) L₀ u
        have hnot_vo : s(v, o) ∉ edgeUnion L₁ := by rw [hL₁_u]; simp
        have hZ_empty : Finset.univ.filter (fun u : W => G.Adj v u ∧ endCount L₁ u = 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨hvu, hec0⟩
          rw [hL₁_ec] at hec0
          by_cases huo : u = o
          · subst u; omega
          · have huv : u ≠ v := hvu.ne.symm
            have hu_oddG : Odd (G.degree u) := by
              rw [← Nat.not_even_iff_odd]; intro hev
              have hm : u ∈ ({v, x, y, z} : Finset W) :=
                hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hev⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact huv rfl
              · exact hnvx hvu
              · exact hnvy hvu
              · exact hnvz hvu
            have hu_oddH : Odd (H.degree u) := by rwa [hdu u huv huo]
            have := hclean₀.2.1 u hu_oddH; omega
        have hsurp : (Finset.univ.filter (fun u : W => G.Adj v u ∧ endCount L₁ u = 0)).card <
            endCount L₁ o := by
          rw [hZ_empty, Finset.card_empty, hL₁_ec, hec₀_o]; omega
        obtain ⟨L, hL_len, hL_disj, hL_u, hL_ecv, hL_eco, hL_ecO⟩ :=
          absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj v o hvo hnot_vo hsurp
        have hL₁_ecv : endCount L₁ v = 1 := by rw [hL₁_ec]; exact hclean₀.2.1 v hv_oddH
        have hL₁_eco : endCount L₁ o = 2 := by rw [hL₁_ec]; exact hec₀_o
        refine ⟨L, ⟨⟨hL_disj, ?_⟩, ?_, ?_⟩, by omega, by omega⟩
        · rw [hL_u, hL₁_u]; ext e
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | ⟨he, _⟩); exact hvo; exact he
          · intro he; by_cases h : e = s(v, o); exact Or.inl h; exact Or.inr ⟨he, h⟩
        · intro u hu_odd
          by_cases huo : u = o
          · subst u; omega
          · have huv : u ≠ v := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hv_ev)
            rw [hL_ecO u huv huo, hL₁_ec]
            exact hclean₀.2.1 u (by rwa [hdu u huv huo])
        · intro u hu_ev
          by_cases huv : u = v
          · subst u; exact Or.inr (by omega)
          · have huo : u ≠ o := fun h => (Nat.not_even_iff_odd.mpr ho_odd) (h ▸ hu_ev)
            rw [hL_ecO u huv huo, hL₁_ec]
            exact hclean₀.2.2 u (by rwa [hdu u huv huo])

/-- **UNCONDITIONAL CONNECTED `|V_E| = 4` CHOOSE-TWO THEOREM (`clean_even_g4_at_v_of_connected`):**
For EVERY connected even-order graph `G` (ALL `n`, ALL `Δ`) with `evenVerts G = {v, x, y, z}`,
`G` admits a clean decomposition `L` of length `≤ n / 2` with `endCount L v = 2`! -/
theorem clean_even_g4_at_v_of_connected {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (heven : Even (Fintype.card W)) (hconn : G.Connected)
    {v x y z : W}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hVE : C1OrderedEvenMatching.evenVerts G = {v, x, y, z}) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length ≤ Fintype.card W / 2 ∧ endCount L v = 2 := by
  obtain ⟨p⟩ := hconn v x
  exact clean_even_g4_at_v_of_walk heven p.length G hvx hvy hvz hxy hxz hyz hVE ⟨x, by simp, p, le_rfl⟩

/-- Handshaking parity: on a graph with an odd number of vertices, `|V_E(B)|` is odd. -/
private lemma odd_card_evenVerts_of_odd_card {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (hodd : Odd (Fintype.card W)) :
    Odd (C1OrderedEvenMatching.evenVerts B).card := by
  classical
  have hsum : Even (∑ v : W, B.degree v) := by
    rw [B.sum_degrees_eq_twice_card_edges]; exact ⟨B.edgeFinset.card, by omega⟩
  have hodd_card : Even (Finset.univ.filter (fun v : W => Odd (B.degree v))).card := by
    have hmod : (∑ v : W, B.degree v) % 2 =
        (Finset.univ.filter (fun v : W => Odd (B.degree v))).card % 2 := by
      have h1 : ∀ S : Finset W, (∑ v ∈ S, B.degree v) % 2 =
          (S.filter (fun v => Odd (B.degree v))).card % 2 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.filter_insert]
          by_cases hxo : Odd (B.degree x)
          · rw [if_pos hxo, Finset.card_insert_of_notMem (by simp [hx])]
            rcases hxo with ⟨k, hk⟩; omega
          · rw [if_neg hxo]
            have hxe : Even (B.degree x) := Nat.not_odd_iff_even.mp hxo
            rcases hxe with ⟨k, hk⟩; omega
      exact h1 Finset.univ
    rcases hsum with ⟨k, hk⟩
    exact Nat.even_iff.mpr (by omega)
  have hpart : (C1OrderedEvenMatching.evenVerts B).card +
      (Finset.univ.filter (fun v : W => Odd (B.degree v))).card = Fintype.card W := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun v : W => Even (B.degree v))
    rw [Finset.card_univ] at h1
    have heq_f : Finset.univ.filter (fun v : W => ¬Even (B.degree v)) =
        Finset.univ.filter (fun v : W => Odd (B.degree v)) := by
      ext v; simp [Nat.not_even_iff_odd]
    rw [heq_f] at h1; exact h1
  rcases hodd with ⟨a, ha⟩
  rcases hodd_card with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

/-- **UNCONDITIONAL ALL-`n`, ALL-`Δ` `|V_E(B)| = 4` HALF-CLEAN THEOREM (`halfClean_of_evenVerts_card_four`):**
EVERY 2-connected graph `B` (ALL `n`, ALL `Δ`) with `|V_E(B)| = 4` satisfies `HalfClean B`! -/
theorem halfClean_of_evenVerts_card_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg4 : (C1OrderedEvenMatching.evenVerts B).card = 4) :
    HalfClean B := by
  classical
  have heven : Even (Fintype.card W) := by
    rcases Nat.even_or_odd (Fintype.card W) with h | hodd
    · exact h
    · exfalso
      have := odd_card_evenVerts_of_odd_card B hodd
      rw [hg4] at this; rcases this with ⟨k, hk⟩; omega
  intro B₀ hB₀_ev
  have hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hB₀_ev u hu⟩
  by_cases hnot_exc : ∀ v x y z : W,
      C1OrderedEvenMatching.evenVerts B = {v, x, y, z} →
      v ≠ x → v ≠ y → v ≠ z → x ≠ y → x ≠ z → y ≠ z →
      B₀ = {x, y, z} →
      ¬(B.Adj x y ∧ B.Adj y z ∧ B.Adj x z ∧ ¬B.Adj v x ∧ ¬B.Adj v y ∧ ¬B.Adj v z)
  · exact halfCleanAt_even_g4_not_K3K1 heven h2c hg4 hB₀_sub hnot_exc
  · push Not at hnot_exc
    obtain ⟨v, x, y, z, hVE_eq, hvx, hvy, hvz, hxy, hxz, hyz, hB₀_eq, _⟩ := hnot_exc
    obtain ⟨L, hclean, hlen, hecv⟩ :=
      clean_even_g4_at_v_of_connected B heven h2c.2.1 hvx hvy hvz hxy hxz hyz hVE_eq
    have hS_le2 : 2 * (evenSupport B L).card ≤ 4 :=
      hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
    have hv_ev : Even (B.degree v) :=
      (Finset.mem_filter.mp (show v ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE_eq]; simp)).2
    have hvS : v ∈ evenSupport B L := mem_evenSupport.mpr ⟨hv_ev, hecv⟩
    have hv_notB : v ∉ B₀ := by rw [hB₀_eq]; simp [hvx, hvy, hvz]
    have hsub : B₀ ∩ evenSupport B L ⊆ (evenSupport B L).erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hv_notB (h ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    have hcard_le : (B₀ ∩ evenSupport B L).card ≤ (evenSupport B L).card - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvS] at h1; exact h1
    have hB₀_card : B₀.card = 3 := by
      rw [hB₀_eq, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    exact ⟨L, hclean, by omega⟩

/-- **UNCONDITIONAL ALL-`n`, ALL-`Δ` `|V_E(B)| = 4` `PTree` THEOREM (`pTree_of_evenVerts_card_four`):**
EVERY 2-connected graph `B` of ANY order `n` and ANY `Δ` with `|V_E(B)| = 4` satisfies `PTree B`! -/
theorem pTree_of_evenVerts_card_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg4 : (C1OrderedEvenMatching.evenVerts B).card = 4) :
    PTree B :=
  pTree_of_halfClean_twoConnected B h2c (halfClean_of_evenVerts_card_four B h2c hg4)

/- ## 2. `|V_E(B)| = 3`: Non-`K₃` (`IsEvenForest`) and Single-Edge `K₃` Peeling -/

/-- If `|V_E(B)| = 3` and `B[V_E]` is NOT a `K₃`, then `B[V_E]` is a forest (`IsEvenForest B`). -/
private lemma isEvenForest_of_card3_nonK3 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hVE : C1OrderedEvenMatching.evenVerts B = {a, b, c})
    (hnon : ¬ B.Adj b c) :
    IsEvenForest B := by
  have hedge_a : ∀ u v : W, (evenSubgraph B).Adj u v → u = a ∨ v = a := by
    intro u v huv
    have hu : u ∈ ({a, b, c} : Finset W) := hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩
    have hv : v ∈ ({a, b, c} : Finset W) := hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hv with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd huv.1 (B.loopless.irrefl _)
      · exact absurd huv.1 hnon
    · rcases hv with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd huv.1.symm hnon
      · exact absurd huv.1 (B.loopless.irrefl _)
  intro v p hp
  have hge3 : 3 ≤ p.length := hp.three_le_length
  have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
  have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
  have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
  have hnd := hp.support_nodup
  have htail_get : ∀ i : ℕ, (hi : i < p.length) →
      p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
    intro i hi; rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
  have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j → p.getVert (i + 1) ≠ p.getVert (j + 1) := by
    intro i j hi hj hij heqv
    have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    exact hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
      (by simpa only [htail_get i hi, htail_get j hj] using heqv)))
  have hget0 : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
  rcases hedge_a _ _ hadj01 with h0 | h1
  · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0.trans h.symm)
    rcases hedge_a _ _ hadj12 with h1' | h2'
    · exact h1ne h1'
    · exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
        (by simpa [show p.length - 1 + 1 = p.length by omega] using h2'.trans (h0.symm.trans hget0))
  · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1.trans h.symm)
    rcases hedge_a _ _ hadj23 with h2' | h3
    · exact h2ne h2'
    · by_cases hlen3 : p.length = 3
      · exact hadj01.1.ne ((hlen3 ▸ hget0).trans (h1.trans h3.symm).symm)
      · exact hne_get 0 2 (by omega) (by omega) (by omega) (h1.trans h3.symm)

/-- When `evenVerts B = {a, b, c}` and `B.Adj b c`, `B` admits a clean decomposition `L` with
`endCount L a = 0`, `endCount L b = 2`, `endCount L c = 2`! -/
private lemma clean_card3_K3_avoid_one {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hVE : C1OrderedEvenMatching.evenVerts B = {a, b, c})
    (hbc_adj : B.Adj b c) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ endCount L a = 0 ∧ endCount L b = 2 ∧ endCount L c = 2 := by
  classical
  have ha_ev : Even (B.degree a) :=
    (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  have hb_ev : Even (B.degree b) :=
    (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  have hc_ev : Even (B.degree c) :=
    (Finset.mem_filter.mp (show c ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  set H := delEdges B {s(b, c)}
  obtain ⟨hdb, hdc, hdo⟩ := degree_delSingle B hbc_adj
  change H.degree b + 1 = B.degree b at hdb
  change H.degree c + 1 = B.degree c at hdc
  change ∀ u : W, u ≠ b → u ≠ c → H.degree u = B.degree u at hdo
  have hb_oddH : Odd (H.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hc_oddH : Odd (H.degree c) := by rcases hc_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hVE_H : C1OrderedEvenMatching.evenVerts H = {a} := by
    ext u
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    by_cases hub : u = b
    · subst u; simp [Nat.not_even_iff_odd.mpr hb_oddH, hab.symm]
    · by_cases huc : u = c
      · subst u; simp [Nat.not_even_iff_odd.mpr hc_oddH, hac.symm]
      · rw [hdo u hub huc]
        have hEv : Even (B.degree u) ↔ u ∈ C1OrderedEvenMatching.evenVerts B := by
          simp [C1OrderedEvenMatching.evenVerts]
        rw [hEv, hVE]; simp [hub, huc]
  have hle2 : (C1OrderedEvenMatching.evenVerts H).card ≤ 2 := by rw [hVE_H]; simp
  obtain ⟨L_H, hclean_H, hhalf_H⟩ :=
    halfClean_of_evenVerts_card_le_two H hle2 {a} (fun u hu => by
      rw [Finset.mem_singleton] at hu; subst u; rw [hdo a hab hac]; exact ha_ev)
  have ha_evH : Even (H.degree a) := by rw [hdo a hab hac]; exact ha_ev
  have heca : endCount L_H a = 0 := by
    rcases hclean_H.2.2 a ha_evH with h0 | h2
    · exact h0
    · exfalso
      have haS : a ∈ evenSupport H L_H := mem_evenSupport.mpr ⟨ha_evH, h2⟩
      have heq1 : ({a} ∩ evenSupport H L_H) = {a} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ haS⟩⟩
      rw [heq1, Finset.card_singleton] at hhalf_H; omega
  -- Prepend the 1-edge path `[b, c]`!
  have hle : H ≤ B := delEdges_le B {s(b, c)}
  let L₁ : List (PathPiece B) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  let Pbc : PathPiece B :=
    { fst := b, snd := c, walk := Walk.cons hbc_adj Walk.nil
      isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hbc]), ne_ends := hbc }
  have hL₁_disj : PairwiseEdgeDisj L₁ := hclean_H.1.1.map (homLe hle) (homLe_injective hle)
  have hL₁_u : edgeUnion L₁ = B.edgeSet \ {s(b, c)} := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean_H.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u w => exact he'
    · intro he; induction e using Sym2.ind with | _ u w => exact ⟨s(u, w), he, by simp [homLe]⟩
  have hL₁_ec : ∀ v : W, endCount L₁ v = endCount L_H v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L_H v
  have hP_edges : Pbc.walk.toSubgraph.edgeSet = {s(b, c)} := by ext e; simp [Pbc]
  have hpd : PairwiseEdgeDisj (Pbc :: L₁) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e heP heQ => ?_), hL₁_disj⟩
    rw [hP_edges, Set.mem_singleton_iff] at heP
    have heU : e ∈ edgeUnion L₁ := Set.mem_biUnion hQ heQ
    rw [hL₁_u, Set.mem_sdiff, Set.mem_singleton_iff] at heU; exact heU.2 heP
  have hu : edgeUnion (Pbc :: L₁) = B.edgeSet := by
    rw [edgeUnion_cons, hP_edges, hL₁_u]; ext e
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro (rfl | ⟨he, _⟩); exact hbc_adj; exact he
    · intro he; by_cases h : e = s(b, c); exact Or.inl h; exact Or.inr ⟨he, h⟩
  have hec : ∀ v : W, endCount (Pbc :: L₁) v = (if v = b ∨ v = c then 1 else 0) + endCount L_H v := fun v => by
    rw [endCount_cons, hL₁_ec]
  refine ⟨Pbc :: L₁, ⟨⟨hpd, hu⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv_odd
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
    have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev)
    rw [hec v, if_neg (not_or.mpr ⟨hvb, hvc⟩), zero_add]
    exact hclean_H.2.1 v (by rwa [hdo v hvb hvc])
  · intro v hv_ev
    rw [hec v]
    by_cases hvb : v = b
    · subst v; rw [if_pos (Or.inl rfl), hclean_H.2.1 b hb_oddH]; exact Or.inr rfl
    · by_cases hvc : v = c
      · subst v; rw [if_pos (Or.inr rfl), hclean_H.2.1 c hc_oddH]; exact Or.inr rfl
      · rw [if_neg (not_or.mpr ⟨hvb, hvc⟩), zero_add]
        exact hclean_H.2.2 v (by rwa [hdo v hvb hvc])
  · rw [hec a, if_neg (not_or.mpr ⟨hab, hac⟩), zero_add, heca]
  · rw [hec b, if_pos (Or.inl rfl), hclean_H.2.1 b hb_oddH]
  · rw [hec c, if_pos (Or.inr rfl), hclean_H.2.1 c hc_oddH]

/- ## 3. 1-Vertex Pendant Augmentation on `Option W`: Closing `|V_E| = 3`, `y ∈ V_O` -/

/-- The 1-vertex pendant augmentation `B'` of `B` on `Option W`: attaches a single degree-1
pendant vertex `none` to `some y`. -/
private def pendantGraph {W : Type*} (B : SimpleGraph W) (y : W) : SimpleGraph (Option W) where
  Adj u v := match u, v with
    | some a, some b => B.Adj a b
    | none, some b => b = y
    | some a, none => a = y
    | none, none => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

private instance pendantGraphDecidableRel {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    DecidableRel (pendantGraph B y).Adj := fun u v => by
  cases u <;> cases v <;> unfold pendantGraph <;> dsimp only <;> infer_instance

private lemma pendantGraph_degree_none {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    (pendantGraph B y).degree none = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset none = {some y} := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph]
  rw [heq, Finset.card_singleton]

private lemma pendantGraph_degree_some_y {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    (pendantGraph B y).degree (some y) = B.degree y + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset (some y) =
      insert none ((B.neighborFinset y).image Option.some) := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph, SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective W)]

private lemma pendantGraph_degree_some_ne {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] {y v : W} (hvy : v ≠ y) :
    (pendantGraph B y).degree (some v) = B.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset (some v) =
      (B.neighborFinset v).image Option.some := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph, SimpleGraph.mem_neighborFinset, hvy]
  rw [heq, Finset.card_image_of_injective _ (Option.some_injective W)]

private lemma pendantGraph_connected {W : Type*} {B : SimpleGraph W} (hconn : B.Connected) (y : W) :
    (pendantGraph B y).Connected := by
  have hlift : ∀ {a b : W}, B.Walk a b → (pendantGraph B y).Walk (some a) (some b) := by
    intro a b p; induction p with
    | nil => exact Walk.nil
    | cons h _ ih => exact Walk.cons (show (pendantGraph B y).Adj (some _) (some _) from h) ih
  have hreach_some : ∀ v : W, (pendantGraph B y).Reachable (some y) (some v) := fun v => by
    obtain ⟨p⟩ := hconn y v; exact ⟨hlift p⟩
  have hny : (pendantGraph B y).Adj none (some y) := rfl
  refine ⟨fun u v => ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact Reachable.refl _
    | some b => exact (Adj.reachable hny).trans (hreach_some b)
  | some a =>
    cases v with
    | none => exact (hreach_some a).symm.trans (Adj.reachable hny.symm)
    | some b => exact (hreach_some a).symm.trans (hreach_some b)

/-- Project a walk in `pendantGraph B y` whose support avoids `none` down to a walk in `B`. -/
private def projectWalk {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)), none ∉ p.support → B.Walk a b
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot =>
    Walk.cons (show B.Adj _ _ from hadj) (projectWalk rest (fun h => hnot (by simp [h])))

private lemma projectWalk_support {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support),
      (projectWalk p hnot).support.map Option.some = p.support
  | _, _, Walk.nil, _ => by simp [projectWalk]
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot => by
    simp only [projectWalk, Walk.support_cons, List.map_cons,
      projectWalk_support rest (fun h => hnot (by simp [h]))]

private lemma projectWalk_isPath {W : Type*} {B : SimpleGraph W} {y : W}
    {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support)
    (hp : p.IsPath) : (projectWalk p hnot).IsPath := by
  rw [Walk.isPath_def]
  have hnd : ((projectWalk p hnot).support.map Option.some).Nodup := by
    rw [projectWalk_support p hnot]; exact hp.support_nodup
  exact List.Nodup.of_map Option.some hnd

private lemma projectWalk_edges {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support),
      (projectWalk p hnot).edges.map (Sym2.map Option.some) = p.edges
  | _, _, Walk.nil, _ => by simp [projectWalk]
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot => by
    simp only [projectWalk, Walk.edges_cons, List.map_cons, Sym2.map_mk,
      projectWalk_edges rest (fun h => hnot (by simp [h]))]

private lemma projectWalk_edgeSet {W : Type*} {B : SimpleGraph W} {y : W}
    {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support)
    (e : Sym2 W) :
    e ∈ (projectWalk p hnot).toSubgraph.edgeSet ↔
      Sym2.map Option.some e ∈ p.toSubgraph.edgeSet := by
  simp only [Walk.mem_edges_toSubgraph, ← projectWalk_edges p hnot, List.mem_map]
  constructor
  · intro he; exact ⟨e, he, rfl⟩
  · rintro ⟨e', he', hmap⟩
    have hinj : Function.Injective (Sym2.map (Option.some : W → Option W)) :=
      Sym2.map.injective (Option.some_injective W)
    rwa [← hinj hmap]

/-- If `P` is a path piece in `pendantGraph B y` whose edge set avoids `s(none, some y)`, then
`none ∉ P.walk.support` (because `s(none, some y)` is the ONLY edge incident to `none`!). -/
private lemma none_not_mem_support_of_edge_not_mem {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) :
    none ∉ P.walk.support := by
  rcases P with ⟨pf, ps, pw, php, phne⟩
  dsimp only at hnot ⊢
  intro hmem
  have hlen : 0 < pw.length := by
    cases pw with
    | nil => exact absurd rfl phne
    | cons _ _ => simp
  have hex : ∃ u, s(none, u) ∈ pw.edges := by
    have haux : ∀ {a b : Option W} (p : (pendantGraph B y).Walk a b),
        0 < p.length → none ∈ p.support → ∃ u, s(none, u) ∈ p.edges := by
      intro a b p; induction p with
      | nil => intro h; simp at h
      | @cons a u b hadj rest ih =>
        intro _ hmem'
        simp only [Walk.support_cons, List.mem_cons] at hmem'
        rcases hmem' with rfl | hrest
        · exact ⟨u, by simp⟩
        · cases rest with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hrest
            subst hrest; exact ⟨a, by simp [Sym2.eq_swap]⟩
          | cons _ _ =>
            obtain ⟨w, hw⟩ := ih (by simp) hrest
            exact ⟨w, List.mem_cons_of_mem _ hw⟩
    exact haux pw hlen hmem
  obtain ⟨u, hu⟩ := hex
  have hadj : (pendantGraph B y).Adj none u := pw.adj_of_mem_edges hu
  cases u with
  | none => exact hadj
  | some b =>
    have hby : b = y := hadj
    subst hby
    exact hnot (by rw [Walk.mem_edges_toSubgraph]; exact hu)

/-- Project a `PathPiece (pendantGraph B y)` avoiding `s(none, some y)` to a `PathPiece B`. -/
private def projectPiece {W : Type*} {B : SimpleGraph W} {y : W} :
    (P : PathPiece (pendantGraph B y)) →
    (s(none, some y) ∉ P.walk.toSubgraph.edgeSet) →
    PathPiece B
  | ⟨none, _, w, _, _⟩, hnot =>
    False.elim (none_not_mem_support_of_edge_not_mem ⟨none, _, w, ‹_›, ‹_›⟩ hnot w.start_mem_support)
  | ⟨_, none, w, _, _⟩, hnot =>
    False.elim (none_not_mem_support_of_edge_not_mem ⟨_, none, w, ‹_›, ‹_›⟩ hnot w.end_mem_support)
  | ⟨some a, some b, w, hp, hne⟩, hnot =>
    have hns : none ∉ w.support :=
      none_not_mem_support_of_edge_not_mem ⟨some a, some b, w, hp, hne⟩ hnot
    { fst := a, snd := b
      walk := projectWalk w hns
      isPath := projectWalk_isPath w hns hp
      ne_ends := fun h => hne (congrArg Option.some h) }

private lemma projectPiece_ends {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) :
    some (projectPiece P hnot).fst = P.fst ∧ some (projectPiece P hnot).snd = P.snd := by
  have hns : none ∉ P.walk.support := none_not_mem_support_of_edge_not_mem P hnot
  rcases P with ⟨u, v, w, hp, hne⟩
  dsimp only at hnot hns ⊢
  cases u with
  | none => exact absurd w.start_mem_support hns
  | some a =>
    cases v with
    | none => exact absurd w.end_mem_support hns
    | some b => exact ⟨rfl, rfl⟩

private lemma projectPiece_edgeSet {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) (e : Sym2 W) :
    e ∈ (projectPiece P hnot).walk.toSubgraph.edgeSet ↔
      Sym2.map Option.some e ∈ P.walk.toSubgraph.edgeSet := by
  have hns : none ∉ P.walk.support := none_not_mem_support_of_edge_not_mem P hnot
  rcases P with ⟨u, v, w, hp, hne⟩
  dsimp only at hnot hns ⊢
  cases u with
  | none => exact absurd w.start_mem_support hns
  | some a =>
    cases v with
    | none => exact absurd w.end_mem_support hns
    | some b => exact projectWalk_edgeSet w hns e

/-- **1-Vertex Pendant Augmentation Decomposition (`decomp_card3_K3_odd_root`):**
For EVERY connected odd-order graph `B` with `evenVerts B = {x, y₀, z}` and ANY odd vertex `y`,
`B` admits a path decomposition `L` with:
- `endCount L y ≤ 3`
- `∀ w, Odd (B.degree w) → w ≠ y → endCount L w = 1`
- `endCount L x + endCount L y₀ + endCount L z ≤ 2`! -/
private theorem decomp_card3_K3_odd_root {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : Odd (Fintype.card W)) (hconn : B.Connected)
    {x y₀ z y : W} (hxy0 : x ≠ y₀) (hxz : x ≠ z) (hy0z : y₀ ≠ z)
    (hVE : C1OrderedEvenMatching.evenVerts B = {x, y₀, z})
    (hy_odd : Odd (B.degree y)) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L y ≤ 3 ∧
      (∀ w : W, Odd (B.degree w) → w ≠ y → endCount L w = 1) ∧
      endCount L x + endCount L y₀ + endCount L z ≤ 2 := by
  classical
  let B' := pendantGraph B y
  have hcard' : Fintype.card (Option W) = Fintype.card W + 1 := Fintype.card_option
  have heven' : Even (Fintype.card (Option W)) := by
    rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hconn' : B'.Connected := pendantGraph_connected hconn y
  have hy_notE : y ∉ C1OrderedEvenMatching.evenVerts B := by
    simp [C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hy_odd]
  have hyx : y ≠ x := fun h => hy_notE (by rw [hVE, h]; simp)
  have hyy0 : y ≠ y₀ := fun h => hy_notE (by rw [hVE, h]; simp)
  have hyz : y ≠ z := fun h => hy_notE (by rw [hVE, h]; simp)
  have hVE' : C1OrderedEvenMatching.evenVerts B' = {some y, some x, some y₀, some z} := by
    ext u
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    cases u with
    | none =>
      have h1 : B'.degree none = 1 := pendantGraph_degree_none B y
      simp [h1]
    | some v =>
      by_cases hvy : v = y
      · subst v
        have hdy : Even (B'.degree (some y)) := by
          rw [pendantGraph_degree_some_y B y]; rcases hy_odd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        simp [hdy]
      · rw [pendantGraph_degree_some_ne B hvy]
        have hEv : Even (B.degree v) ↔ v ∈ C1OrderedEvenMatching.evenVerts B := by
          simp [C1OrderedEvenMatching.evenVerts]
        rw [hEv, hVE]; simp [hvy]
  obtain ⟨L', hclean', hlen', hec'_y⟩ :=
    clean_even_g4_at_v_of_connected B' heven' hconn'
      (by simp [hyx]) (by simp [hyy0]) (by simp [hyz])
      (by simp [hxy0]) (by simp [hxz]) (by simp [hy0z]) hVE'
  -- Bound `endCount L' (some x) + endCount L' (some y₀) + endCount L' (some z) ≤ 2`!
  have hS'_le2 : 2 * (evenSupport B' L').card ≤ 4 := by
    have h4 : (C1OrderedEvenMatching.evenVerts B').card = 4 := by
      rw [hVE', Finset.card_insert_of_notMem (by simp [hyx, hyy0, hyz]),
        Finset.card_insert_of_notMem (by simp [hxy0, hxz]), Finset.card_pair (by simp [hy0z])]
    exact h4 ▸ two_mul_evenSupport_le_of_clean_len heven' hclean' hlen'
  have hy_ev' : Even (B'.degree (some y)) := by
    rw [pendantGraph_degree_some_y B y]; rcases hy_odd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hyS' : some y ∈ evenSupport B' L' := mem_evenSupport.mpr ⟨hy_ev', hec'_y⟩
  have hsum3_le2 : endCount L' (some x) + endCount L' (some y₀) + endCount L' (some z) ≤ 2 := by
    have hx_ev' : Even (B'.degree (some x)) :=
      (Finset.mem_filter.mp (show some x ∈ C1OrderedEvenMatching.evenVerts B' by rw [hVE']; simp)).2
    have hy0_ev' : Even (B'.degree (some y₀)) :=
      (Finset.mem_filter.mp (show some y₀ ∈ C1OrderedEvenMatching.evenVerts B' by rw [hVE']; simp)).2
    have hz_ev' : Even (B'.degree (some z)) :=
      (Finset.mem_filter.mp (show some z ∈ C1OrderedEvenMatching.evenVerts B' by rw [hVE']; simp)).2
    rcases hclean'.2.2 (some x) hx_ev' with hx0 | hx2 <;>
      rcases hclean'.2.2 (some y₀) hy0_ev' with hy00 | hy02 <;>
      rcases hclean'.2.2 (some z) hz_ev' with hz0 | hz2
    · omega
    · omega
    · omega
    · exfalso
      have hsub : ({some y, some y₀, some z} : Finset (Option W)) ⊆ evenSupport B' L' := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hyS'
        · exact mem_evenSupport.mpr ⟨hy0_ev', hy02⟩
        · exact mem_evenSupport.mpr ⟨hz_ev', hz2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyy0, hyz]), Finset.card_pair (by simp [hy0z])] at hc
      omega
    · omega
    · exfalso
      have hsub : ({some y, some x, some z} : Finset (Option W)) ⊆ evenSupport B' L' := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hyS'
        · exact mem_evenSupport.mpr ⟨hx_ev', hx2⟩
        · exact mem_evenSupport.mpr ⟨hz_ev', hz2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyx, hyz]), Finset.card_pair (by simp [hxz])] at hc
      omega
    · exfalso
      have hsub : ({some y, some x, some y₀} : Finset (Option W)) ⊆ evenSupport B' L' := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hyS'
        · exact mem_evenSupport.mpr ⟨hx_ev', hx2⟩
        · exact mem_evenSupport.mpr ⟨hy0_ev', hy02⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyx, hyy0]), Finset.card_pair (by simp [hxy0])] at hc
      omega
    · exfalso
      have hsub : ({some y, some x, some y₀} : Finset (Option W)) ⊆ evenSupport B' L' := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hyS'
        · exact mem_evenSupport.mpr ⟨hx_ev', hx2⟩
        · exact mem_evenSupport.mpr ⟨hy0_ev', hy02⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyx, hyy0]), Finset.card_pair (by simp [hxy0])] at hc
      omega
  -- Find the unique path `P ∈ L'` covering the pendant edge `s(none, some y)`!
  have hpend_mem : s(none, some y) ∈ edgeUnion L' := by
    rw [hclean'.1.2]; exact rfl
  rcases Set.mem_iUnion₂.mp hpend_mem with ⟨P, hPL', hP_pend⟩
  obtain ⟨L1, L2, hL'_eq⟩ := List.append_of_mem hPL'
  let rest' : List (PathPiece B') := L1 ++ L2
  have hrest'_disj : PairwiseEdgeDisj rest' := by
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd ⊢
    refine ⟨hpd.1, (List.pairwise_cons.mp hpd.2.1).2, fun a ha b hb => hpd.2.2 a ha b (List.mem_cons_of_mem P hb)⟩
  have hrest'_no_pend : ∀ Q ∈ rest', s(none, some y) ∉ Q.walk.toSubgraph.edgeSet := by
    intro Q hQ hQp
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd
    rcases List.mem_append.mp hQ with h1 | h2
    · exact Set.disjoint_left.mp (hpd.2.2 Q h1 P (List.mem_cons_self)) hQp hP_pend
    · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hpd.2.1).1 Q h2) hP_pend hQp
  have hrest'_disj_P : ∀ Q ∈ rest', Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro Q hQ
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd
    rcases List.mem_append.mp hQ with h1 | h2
    · exact hpd.2.2 Q h1 P (List.mem_cons_self)
    · exact ((List.pairwise_cons.mp hpd.2.1).1 Q h2).symm
  -- Project `rest'` down to `rest : List (PathPiece B)`!
  let rest : List (PathPiece B) := rest'.pmap projectPiece hrest'_no_pend
  have hrest_ec : ∀ v : W, endCount rest v = endCount rest' (some v) := by
    intro v
    have haux : ∀ (l : List (PathPiece B'))
        (hl : ∀ Q ∈ l, s(none, some y) ∉ Q.walk.toSubgraph.edgeSet),
        endCount (l.pmap projectPiece hl) v = endCount l (some v) := by
      intro l; induction l with
      | nil => intro _; simp [endCount]
      | cons Q tl ih =>
        intro hl
        simp only [List.pmap, endCount_cons]
        have he := projectPiece_ends Q (hl Q List.mem_cons_self)
        have hiff : (v = (projectPiece Q (hl Q List.mem_cons_self)).fst ∨
            v = (projectPiece Q (hl Q List.mem_cons_self)).snd) ↔
            (some v = Q.fst ∨ some v = Q.snd) := by
          rw [← he.1, ← he.2]; simp
        rw [if_congr hiff rfl rfl, ih (fun R hR => hl R (List.mem_cons_of_mem Q hR))]
    exact haux rest' hrest'_no_pend
  have hrest_disj : PairwiseEdgeDisj rest := by
    have haux : ∀ (l : List (PathPiece B'))
        (hl : ∀ Q ∈ l, s(none, some y) ∉ Q.walk.toSubgraph.edgeSet),
        PairwiseEdgeDisj l →
        PairwiseEdgeDisj (l.pmap projectPiece hl) := by
      intro l; induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons Q tl ih =>
        intro hl hpd
        simp only [List.pmap]
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd ⊢
        refine ⟨fun R hR => ?_, ih (fun A hA => hl A (List.mem_cons_of_mem Q hA)) hpd.2⟩
        rcases List.mem_pmap.mp hR with ⟨A, hA, rfl⟩
        rw [Set.disjoint_left]; intro e he1 he2
        rw [projectPiece_edgeSet] at he1 he2
        exact Set.disjoint_left.mp (hpd.1 A hA) he1 he2
    exact haux rest' hrest'_no_pend hrest'_disj
  have hrest_edge : ∀ e : Sym2 W,
      e ∈ edgeUnion rest ↔ Sym2.map Option.some e ∈ edgeUnion rest' := by
    intro e
    simp only [edgeUnion, Set.mem_iUnion, rest, List.mem_pmap]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, he⟩
      exact ⟨Q, hQ, (projectPiece_edgeSet Q (hrest'_no_pend Q hQ) e).mp he⟩
    · rintro ⟨Q, hQ, he⟩
      exact ⟨projectPiece Q (hrest'_no_pend Q hQ), ⟨Q, hQ, rfl⟩,
        (projectPiece_edgeSet Q (hrest'_no_pend Q hQ) e).mpr he⟩
  have hL'_ec_split : ∀ u : Option W,
      endCount L' u = (if u = P.fst ∨ u = P.snd then 1 else 0) + endCount rest' u := fun u => by
    have h1 : ∀ (a b : List (PathPiece B')), endCount (a ++ b) u = endCount a u + endCount b u := fun a b => by
      simp [endCount, List.countP_append]
    rw [hL'_eq, h1, endCount_cons, h1]; omega
  have hL'_u_split : ∀ e : Sym2 (Option W),
      e ∈ B'.edgeSet ↔ e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ edgeUnion rest' := fun e => by
    rw [← hclean'.1.2, hL'_eq]
    simp only [edgeUnion, Set.mem_iUnion, List.mem_append, List.mem_cons, rest']
    constructor
    · rintro ⟨Q, hQ1 | rfl | hQ2, he⟩
      · exact Or.inr ⟨Q, Or.inl hQ1, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨Q, Or.inr hQ2, he⟩
    · rintro (he | ⟨Q, hQ1 | hQ2, he⟩)
      · exact ⟨P, Or.inr (Or.inl rfl), he⟩
      · exact ⟨Q, Or.inl hQ1, he⟩
      · exact ⟨Q, Or.inr (Or.inr hQ2), he⟩
  -- Orient `P` so `none` is its start (`wP : B'.Walk none b_end`), since `deg_{B'}(none) = 1`!
  have hnone_end : P.fst = none ∨ P.snd = none := by
    by_contra hnot_end; push Not at hnot_end
    have hmem_s : none ∈ P.walk.support := by
      have hed : s(none, some y) ∈ P.walk.edges := by rwa [← Walk.mem_edges_toSubgraph]
      exact Walk.fst_mem_support_of_mem_edges P.walk hed
    have htwo : ∀ {a b : Option W} (p : B'.Walk a b),
        p.IsPath → none ∈ p.support → a ≠ none → b ≠ none → False := by
      intro a b p; induction p with
      | nil => intro _ hm ha _; simp at hm; exact ha hm.symm
      | @cons a u b hadj rest ih =>
        intro hp hm ha hb
        simp only [Walk.support_cons, List.mem_cons] at hm
        rcases hm with rfl | hrest
        · exact ha rfl
        · by_cases hu : u = none
          · subst hu
            cases rest with
            | nil => exact hb rfl
            | @cons _ w _ hadj2 _ =>
              have hnd := hp.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              have haw : a = w := by
                cases a with
                | none => exact absurd hadj (by simp [B', pendantGraph])
                | some a' =>
                  cases w with
                  | none => exact absurd hadj2 (by simp [B', pendantGraph])
                  | some w' =>
                    have h1 : a' = y := hadj
                    have h2 : w' = y := hadj2
                    rw [h1, h2]
              exact hnd.1 (by simp [haw])
          · exact ih hp.of_cons hrest hu hb
    exact htwo P.walk P.isPath hmem_s hnot_end.1 hnot_end.2
  -- Build oriented path `wP : B'.Walk none b_end` with `wP.IsPath` and same edgeSet & endpoints as `P`!
  obtain ⟨b_end, wP, hwP_path, hwP_ne, hwP_edges, hwP_ends⟩ :
      ∃ (b_end : Option W) (wP : B'.Walk none b_end),
        wP.IsPath ∧ none ≠ b_end ∧
        wP.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
        (∀ u : Option W, (u = none ∨ u = b_end) ↔ (u = P.fst ∨ u = P.snd)) := by
    have haux : ∀ (P0 : PathPiece B'), P0.fst = none ∨ P0.snd = none →
        ∃ (b_end : Option W) (wP : B'.Walk none b_end),
          wP.IsPath ∧ none ≠ b_end ∧
          wP.toSubgraph.edgeSet = P0.walk.toSubgraph.edgeSet ∧
          (∀ u : Option W, (u = none ∨ u = b_end) ↔ (u = P0.fst ∨ u = P0.snd)) := by
      rintro ⟨pf, ps, pw, php, phne⟩ hne0
      dsimp only at hne0 ⊢
      rcases hne0 with rfl | rfl
      · exact ⟨ps, pw, php, phne, rfl, fun _ => Iff.rfl⟩
      · refine ⟨pf, pw.reverse, php.reverse, phne.symm, ?_, fun u => by rw [or_comm]⟩
        ext e; simp
    exact haux P hnone_end
  -- Peel the first edge of `wP` (which MUST be `none - some y`)!
  cases hwP_eq : wP with
  | nil => exact absurd rfl hwP_ne
  | @cons _ mid _ hmid tail =>
    rw [hwP_eq] at hwP_path hwP_edges
    have hmid_eq : mid = some y := by
      cases mid with
      | none => exact absurd hmid (by simp [B', pendantGraph])
      | some m => exact congrArg Option.some hmid
    subst hmid_eq
    have hnone_not_tail : none ∉ tail.support := by
      have hnd := hwP_path.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    cases hb_eq : b_end with
    | none => exact absurd hb_eq.symm hwP_ne
    | some t_end =>
      subst hb_eq
      -- Split on whether `tail = Walk.nil` (`t_end = y`) or `tail` has length `≥ 1` (`t_end ≠ y`)!
      by_cases hty : t_end = y
      · -- **Subcase 5A (`P = [none, some y]`):** drop `P`, return `L = rest`!
        have htail_nil : tail.edges = [] := by
          subst hty
          cases tail with
          | nil => rfl
          | cons _ _ =>
            exfalso
            have hnd := hwP_path.of_cons.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Walk.end_mem_support _)
        have hP_only : ∀ e : Sym2 W, Sym2.map Option.some e ∉ P.walk.toSubgraph.edgeSet := by
          intro e he
          rw [← hwP_edges, Walk.mem_edges_toSubgraph, Walk.edges_cons, htail_nil,
            List.mem_singleton] at he
          induction e using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
          · cases h1
          · cases h2
        have hrest_u : edgeUnion rest = B.edgeSet := by
          ext e; rw [hrest_edge e]
          have hBe : e ∈ B.edgeSet ↔ Sym2.map Option.some e ∈ B'.edgeSet := by
            induction e using Sym2.ind with | _ a b => rfl
          rw [hBe, hL'_u_split]; exact ⟨Or.inr, fun h => h.resolve_left (hP_only e)⟩
        have hec_y : endCount rest y = 1 := by
          rw [hrest_ec y]
          have h1 := hL'_ec_split (some y)
          have hcond : some y = P.fst ∨ some y = P.snd :=
            (hwP_ends (some y)).mp (Or.inr (congrArg Option.some hty.symm))
          rw [if_pos hcond, hec'_y] at h1; omega
        have hec_ne : ∀ v : W, v ≠ y → endCount rest v = endCount L' (some v) := fun v hvy => by
          rw [hrest_ec v]
          have h1 := hL'_ec_split (some v)
          have hcond : ¬(some v = P.fst ∨ some v = P.snd) := by
            rw [← hwP_ends (some v)]; simp [hty, hvy]
          rw [if_neg hcond, zero_add] at h1; exact h1.symm
        refine ⟨rest, ⟨hrest_disj, hrest_u⟩, by omega, ?_, ?_⟩
        · intro w hw_odd hwy
          rw [hec_ne w hwy]
          exact hclean'.2.1 (some w) (by rw [pendantGraph_degree_some_ne B hwy]; exact hw_odd)
        · rw [hec_ne x hyx.symm, hec_ne y₀ hyy0.symm, hec_ne z hyz.symm]; exact hsum3_le2
      · -- **Subcase 5B (`t_end ≠ y`):** project `tail` to `P_trim : PathPiece B` (`y` to `t_end`), return `P_trim :: rest`!
        let P_trim : PathPiece B :=
          { fst := y, snd := t_end
            walk := projectWalk tail hnone_not_tail
            isPath := projectWalk_isPath tail hnone_not_tail hwP_path.of_cons
            ne_ends := fun h => hty h.symm }
        have hP_trim_e : ∀ e : Sym2 W,
            e ∈ P_trim.walk.toSubgraph.edgeSet ↔ Sym2.map Option.some e ∈ P.walk.toSubgraph.edgeSet := fun e => by
          rw [projectWalk_edgeSet tail hnone_not_tail e, ← hwP_edges]
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
          constructor
          · exact Or.inr
          · rintro (heq | hmem)
            · exfalso; induction e using Sym2.ind with | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
            · exact hmem
        have hpd : PairwiseEdgeDisj (P_trim :: rest) := by
          rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e he1 he2 => ?_), hrest_disj⟩
          rcases List.mem_pmap.mp hQ with ⟨Q', hQ', rfl⟩
          rw [hP_trim_e] at he1
          rw [projectPiece_edgeSet] at he2
          exact Set.disjoint_left.mp (hrest'_disj_P Q' hQ') he2 he1
        have hu : edgeUnion (P_trim :: rest) = B.edgeSet := by
          ext e; rw [edgeUnion_cons, Set.mem_union, hP_trim_e e, hrest_edge e]
          have hBe : e ∈ B.edgeSet ↔ Sym2.map Option.some e ∈ B'.edgeSet := by
            induction e using Sym2.ind with | _ a b => rfl
          rw [hBe, hL'_u_split]
        have hec_y : endCount (P_trim :: rest) y = 3 := by
          rw [endCount_cons, if_pos (Or.inl rfl), hrest_ec y]
          have h1 := hL'_ec_split (some y)
          have hcond : ¬(some y = P.fst ∨ some y = P.snd) := by
            rw [← hwP_ends (some y)]; simp [Ne.symm hty]
          rw [if_neg hcond, zero_add, hec'_y] at h1; omega
        have hec_ne : ∀ v : W, v ≠ y → endCount (P_trim :: rest) v = endCount L' (some v) := fun v hvy => by
          rw [endCount_cons, hrest_ec v]
          have h1 := hL'_ec_split (some v)
          have hiff : (v = y ∨ v = t_end) ↔ (some v = P.fst ∨ some v = P.snd) := by
            rw [← hwP_ends (some v)]; simp [hvy]
          rw [if_congr hiff rfl rfl]; exact h1.symm
        refine ⟨P_trim :: rest, ⟨hpd, hu⟩, by omega, ?_, ?_⟩
        · intro w hw_odd hwy
          rw [hec_ne w hwy]
          exact hclean'.2.1 (some w) (by rw [pendantGraph_degree_some_ne B hwy]; exact hw_odd)
        · rw [hec_ne x hyx.symm, hec_ne y₀ hyy0.symm, hec_ne z hyz.symm]; exact hsum3_le2

/- ## 4. Main Assembly: Unconditional `|V_E(B)| = 3` and `|V_E(B)| ≤ 4` (`ALL n`, `ALL Δ`) -/

/-- Helper: verify `PTree` bounds for a clean decomposition `L` on `|V_E| = 3` (`{x, y₀, z}`)
from `∑_{v ∈ {x, y₀, z} \ {y}} Nat.dist (endCount L v) (t v) ≤ ...`! -/
private lemma pTree_of_clean_card3_step {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {x y₀ z : W} (hVE : C1OrderedEvenMatching.evenVerts B = {x, y₀, z})
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (L : List (PathPiece B)) (hclean : IsCleanDecomp B L)
    (hbound : ∑ v ∈ ({x, y₀, z} : Finset W).erase y, Nat.dist (endCount L v) (t v) ≤
      (({x, y₀, z} : Finset W).erase y).card) :
    IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  have hsub : ({x, y₀, z} : Finset W).erase y ⊆ Finset.univ.erase y :=
    Finset.erase_subset_erase y (Finset.subset_univ _)
  have hsplit : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
      (∑ v ∈ ({x, y₀, z} : Finset W).erase y, Nat.dist (endCount L v) (t v)) +
      (∑ v ∈ (Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y), Nat.dist (endCount L v) (t v)) := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hodd_sum : ∑ v ∈ (Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y),
      Nat.dist (endCount L v) (t v) ≤
      ((Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y)).card := by
    calc ∑ v ∈ (Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y), Nat.dist (endCount L v) (t v)
      _ ≤ ∑ _v ∈ (Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y), 1 := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvNot⟩
          have hv_not3 : v ∉ ({x, y₀, z} : Finset W) := fun hm =>
            hvNot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hvU).1, hm⟩)
          have hv_odd : Odd (B.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hev
            exact hv_not3 (hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩)
          rw [hclean.2.1 v hv_odd]
          have htv := ht v (Finset.mem_erase.mp hvU).1
          rw [Nat.dist]; omega
      _ = ((Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y)).card := by simp
  have hcard_sum : (({x, y₀, z} : Finset W).erase y).card +
      ((Finset.univ.erase y) \ (({x, y₀, z} : Finset W).erase y)).card = Fintype.card W - 1 := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
  have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  have hS_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W - 1 := by omega
  have hey_le2 : endCount L y ≤ 2 := by
    rcases Nat.even_or_odd (B.degree y) with hy_ev | hy_odd
    · rcases hclean.2.2 y hy_ev with h | h <;> omega
    · rw [hclean.2.1 y hy_odd]; omega
  exact ⟨hclean.1, by omega, by omega⟩

/-- **UNCONDITIONAL ALL-`n`, ALL-`Δ` `|V_E(B)| = 3` `PTree` THEOREM (`pTree_of_evenVerts_card_three`):**
EVERY 2-connected graph `B` of ANY order `n` and ANY `Δ` with `|V_E(B)| = 3` satisfies `PTree B`! -/
theorem pTree_of_evenVerts_card_three {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg3 : (C1OrderedEvenMatching.evenVerts B).card = 3) :
    PTree B := by
  classical
  obtain ⟨x, y₀, z, hxy0, hxz, hy0z, hVE⟩ := Finset.card_eq_three.mp hg3
  by_cases hK3 : B.Adj x y₀ ∧ B.Adj x z ∧ B.Adj y₀ z
  · -- `B[{x, y₀, z}] = K₃`!
    have hodd : Odd (Fintype.card W) := by
      rcases Nat.even_or_odd (Fintype.card W) with hev | hodd
      · exfalso
        have hsum : Even (∑ v : W, B.degree v) := by
          rw [B.sum_degrees_eq_twice_card_edges]; exact ⟨B.edgeFinset.card, by omega⟩
        have hodd_c : Even (Finset.univ.filter (fun v : W => Odd (B.degree v))).card := by
          have hmod : (∑ v : W, B.degree v) % 2 =
              (Finset.univ.filter (fun v : W => Odd (B.degree v))).card % 2 := by
            have h1 : ∀ S : Finset W, (∑ v ∈ S, B.degree v) % 2 =
                (S.filter (fun v => Odd (B.degree v))).card % 2 := by
              intro S; induction S using Finset.induction_on with
              | empty => simp
              | @insert u s hu ih =>
                rw [Finset.sum_insert hu, Finset.filter_insert]
                by_cases huo : Odd (B.degree u)
                · rw [if_pos huo, Finset.card_insert_of_notMem (by simp [hu])]
                  rcases huo with ⟨k, hk⟩; omega
                · rw [if_neg huo]
                  have hue : Even (B.degree u) := Nat.not_odd_iff_even.mp huo
                  rcases hue with ⟨k, hk⟩; omega
            exact h1 Finset.univ
          rcases hsum with ⟨k, hk⟩; exact Nat.even_iff.mpr (by omega)
        have hpart : (C1OrderedEvenMatching.evenVerts B).card +
            (Finset.univ.filter (fun v : W => Odd (B.degree v))).card = Fintype.card W := by
          have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
            (p := fun v : W => Even (B.degree v))
          rw [Finset.card_univ] at h1
          have heq_f : Finset.univ.filter (fun v : W => ¬Even (B.degree v)) =
              Finset.univ.filter (fun v : W => Odd (B.degree v)) := by
            ext v; simp [Nat.not_even_iff_odd]
          rw [heq_f] at h1; exact h1
        rcases hev with ⟨a, ha⟩; rcases hodd_c with ⟨b, hb⟩; omega
      · exact hodd
    -- Helper: for any permutation `(a, b, c)` of `{x, y₀, z}`, we have clean `L` with `e(a)=0, e(b)=2, e(c)=2`!
    have hL_x := clean_card3_K3_avoid_one B hxy0 hxz hy0z hVE hK3.2.2
    have hL_y0 := clean_card3_K3_avoid_one B hxy0.symm hy0z hxz
      (by rw [hVE]; ext u; simp [or_left_comm]) hK3.2.1
    have hL_z := clean_card3_K3_avoid_one B hxz.symm hy0z.symm hxy0
      (by rw [hVE]; ext u; simp [or_comm, or_left_comm]) hK3.1
    intro y t ht
    by_cases hy3 : y ∈ ({x, y₀, z} : Finset W)
    · -- **Case 1: `y ∈ {x, y₀, z}`!** `({x, y₀, z}.erase y)` has size 2 — always solved by one of `hL_x, hL_y0, hL_z`!
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
      rcases hy3 with h | h | h
      · subst y
        have her : ({x, y₀, z} : Finset W).erase x = {y₀, z} := by
          ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩; exact absurd rfl hne; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨hxy0.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hxz.symm, Or.inr (Or.inr rfl)⟩
        have hty0 := ht y₀ hxy0.symm
        have htz := ht z hxz.symm
        by_cases h0 : t y₀ = 0
        · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
          refine ⟨L, pTree_of_clean_card3_step B hVE x t ht L hc ?_⟩
          rw [her, Finset.sum_pair hy0z, Finset.card_pair hy0z, he0, he2b, h0]
          simp only [Nat.dist]; omega
        · by_cases h0' : t z = 0
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
            refine ⟨L, pTree_of_clean_card3_step B hVE x t ht L hc ?_⟩
            rw [her, Finset.sum_pair hy0z, Finset.card_pair hy0z, he2b, he0, h0']
            simp only [Nat.dist]; omega
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
            refine ⟨L, pTree_of_clean_card3_step B hVE x t ht L hc ?_⟩
            rw [her, Finset.sum_pair hy0z, Finset.card_pair hy0z, he2a, he2b]
            simp only [Nat.dist]; omega
      · subst y
        have her : ({x, y₀, z} : Finset W).erase y₀ = {x, z} := by
          ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl rfl; exact absurd rfl hne; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨hxy0, Or.inl rfl⟩; exact ⟨hy0z.symm, Or.inr (Or.inr rfl)⟩
        have htx := ht x hxy0
        have htz := ht z hy0z.symm
        by_cases h0 : t x = 0
        · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
          refine ⟨L, pTree_of_clean_card3_step B hVE y₀ t ht L hc ?_⟩
          rw [her, Finset.sum_pair hxz, Finset.card_pair hxz, he0, he2b, h0]
          simp only [Nat.dist]; omega
        · by_cases h0' : t z = 0
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
            refine ⟨L, pTree_of_clean_card3_step B hVE y₀ t ht L hc ?_⟩
            rw [her, Finset.sum_pair hxz, Finset.card_pair hxz, he2a, he0, h0']
            simp only [Nat.dist]; omega
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
            refine ⟨L, pTree_of_clean_card3_step B hVE y₀ t ht L hc ?_⟩
            rw [her, Finset.sum_pair hxz, Finset.card_pair hxz, he2a, he2b]
            simp only [Nat.dist]; omega
      · subst y
        have her : ({x, y₀, z} : Finset W).erase z = {x, y₀} := by
          ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hne
          · rintro (rfl | rfl); exact ⟨hxz, Or.inl rfl⟩; exact ⟨hy0z, Or.inr (Or.inl rfl)⟩
        have htx := ht x hxz
        have hty0 := ht y₀ hy0z
        by_cases h0 : t x = 0
        · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
          refine ⟨L, pTree_of_clean_card3_step B hVE z t ht L hc ?_⟩
          rw [her, Finset.sum_pair hxy0, Finset.card_pair hxy0, he0, he2a, h0]
          simp only [Nat.dist]; omega
        · by_cases h0' : t y₀ = 0
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
            refine ⟨L, pTree_of_clean_card3_step B hVE z t ht L hc ?_⟩
            rw [her, Finset.sum_pair hxy0, Finset.card_pair hxy0, he2a, he0, h0']
            simp only [Nat.dist]; omega
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
            refine ⟨L, pTree_of_clean_card3_step B hVE z t ht L hc ?_⟩
            rw [her, Finset.sum_pair hxy0, Finset.card_pair hxy0, he2a, he2b]
            simp only [Nat.dist]; omega
    · -- **Case 2: `y ∉ {x, y₀, z}` (`Odd (B.degree y)`)!**
      have hy_odd : Odd (B.degree y) := by
        rw [← Nat.not_even_iff_odd]; intro hev
        exact hy3 (hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hev⟩)
      have her : ({x, y₀, z} : Finset W).erase y = {x, y₀, z} := Finset.erase_eq_of_notMem hy3
      have hne_y : x ≠ y ∧ y₀ ≠ y ∧ z ≠ y := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy3
        exact ⟨Ne.symm hy3.1, Ne.symm hy3.2.1, Ne.symm hy3.2.2⟩
      have htx := ht x hne_y.1
      have hty0 := ht y₀ hne_y.2.1
      have htz := ht z hne_y.2.2
      have hsum3 : ∀ f : W → ℕ, ∑ v ∈ ({x, y₀, z} : Finset W), f v = f x + f y₀ + f z := fun f => by
        rw [Finset.sum_insert (by simp [hxy0, hxz]), Finset.sum_pair hy0z, add_assoc]
      have hcard3 : ({x, y₀, z} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy0, hxz]), Finset.card_pair hy0z]
      by_cases hall0 : t x = 0 ∧ t y₀ = 0 ∧ t z = 0
      · -- **Subcase 2A (`t x = t y₀ = t z = 0`):** 1-vertex pendant augmentation (`decomp_card3_K3_odd_root`)!!
        obtain ⟨L, hpd, hey_le3, hodd_ec, hsum_le2⟩ :=
          decomp_card3_K3_odd_root B hodd h2c.2.1 hxy0 hxz hy0z hVE hy_odd
        have hsub : ({x, y₀, z} : Finset W) ⊆ Finset.univ.erase y := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => hy3 (h ▸ hu), Finset.mem_univ u⟩
        have hsplit : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
            (∑ v ∈ ({x, y₀, z} : Finset W), Nat.dist (endCount L v) (t v)) +
            (∑ v ∈ (Finset.univ.erase y) \ ({x, y₀, z} : Finset W), Nat.dist (endCount L v) (t v)) := by
          rw [← Finset.sum_sdiff hsub, add_comm]
        have h3_le2 : ∑ v ∈ ({x, y₀, z} : Finset W), Nat.dist (endCount L v) (t v) ≤ 2 := by
          rw [hsum3, hall0.1, hall0.2.1, hall0.2.2]
          simp only [Nat.dist]; omega
        have hodd_le : ∑ v ∈ (Finset.univ.erase y) \ ({x, y₀, z} : Finset W),
            Nat.dist (endCount L v) (t v) ≤
            ((Finset.univ.erase y) \ ({x, y₀, z} : Finset W)).card := by
          calc ∑ v ∈ (Finset.univ.erase y) \ ({x, y₀, z} : Finset W), Nat.dist (endCount L v) (t v)
            _ ≤ ∑ _v ∈ (Finset.univ.erase y) \ ({x, y₀, z} : Finset W), 1 := by
                refine Finset.sum_le_sum (fun v hv => ?_)
                rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvNot⟩
                have hv_odd : Odd (B.degree v) := by
                  rw [← Nat.not_even_iff_odd]; intro hev
                  exact hvNot (hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩)
                rw [hodd_ec v hv_odd (Finset.mem_erase.mp hvU).1]
                have htv := ht v (Finset.mem_erase.mp hvU).1; rw [Nat.dist]; omega
            _ = ((Finset.univ.erase y) \ ({x, y₀, z} : Finset W)).card := by simp
        have hcard_diff : ((Finset.univ.erase y) \ ({x, y₀, z} : Finset W)).card = Fintype.card W - 4 := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ y),
            Finset.card_univ, hcard3]; omega
        have hcard_ge4 : 4 ≤ Fintype.card W := by
          have h4 : (insert y ({x, y₀, z} : Finset W)).card ≤ Fintype.card W := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem hy3, hcard3] at h4; exact h4
        exact ⟨L, hpd, by omega, by omega⟩
      · -- **Subcase 2B (`¬(t x = 0 ∧ t y₀ = 0 ∧ t z = 0)`):** at least one of `hL_x, hL_y0, hL_z` satisfies `∑ ≤ 3`!
        by_cases hx0 : t x = 0
        · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
          refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
          rw [her, hsum3, hcard3, he0, he2a, he2b, hx0]
          simp only [Nat.dist]; omega
        · by_cases hy00 : t y₀ = 0
          · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
            refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
            rw [her, hsum3, hcard3, he0, he2a, he2b, hy00]
            simp only [Nat.dist]; omega
          · by_cases hz0 : t z = 0
            · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
              refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
              rw [her, hsum3, hcard3, he0, he2a, he2b, hz0]
              simp only [Nat.dist]; omega
            · -- All three `t x, t y₀, t z ∈ {1, 2}`! Pick `a` with `t a = 1` if any, else all are `2` (`hL_x` gives `2+0+0=2`)!
              by_cases hx1 : t x = 1
              · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_x
                refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
                rw [her, hsum3, hcard3, he0, he2a, he2b, hx1]
                simp only [Nat.dist]; omega
              · by_cases hy01 : t y₀ = 1
                · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_y0
                  refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
                  rw [her, hsum3, hcard3, he0, he2a, he2b, hy01]
                  simp only [Nat.dist]; omega
                · obtain ⟨L, hc, he0, he2a, he2b⟩ := hL_z
                  refine ⟨L, pTree_of_clean_card3_step B hVE y t ht L hc ?_⟩
                  rw [her, hsum3, hcard3, he0, he2a, he2b]
                  simp only [Nat.dist]; omega
  · -- `B[{x, y₀, z}] ≠ K₃` ⇒ `IsEvenForest B` ⇒ `HalfClean B` ⇒ `PTree B`!
    push Not at hK3
    have hfor : IsEvenForest B := by
      by_cases h1 : ¬ B.Adj y₀ z
      · exact isEvenForest_of_card3_nonK3 B hxy0 hxz hy0z hVE h1
      · by_cases h2 : ¬ B.Adj x z
        · exact isEvenForest_of_card3_nonK3 B hxy0.symm hy0z hxz
            (by rw [hVE]; ext u; simp [or_left_comm]) h2
        · have h3 : ¬ B.Adj x y₀ := fun h => h1 (hK3 h (by tauto))
          exact isEvenForest_of_card3_nonK3 B hxz.symm hy0z.symm hxy0
            (by rw [hVE]; ext u; simp [or_comm, or_left_comm]) h3
    exact pTree_of_halfClean_twoConnected B h2c (halfClean_of_evenForest B hfor)

/-- **MAIN MILESTONE 4A THEOREM (`pTree_of_evenVerts_card_le_four`):**
EVERY 2-connected finite simple graph `B` of **ANY order `n`** and **ANY maximum degree `Δ`**
with `|V_E(B)| ≤ 4` (ZERO hypotheses, strictly `[propext, Classical.choice, Quot.sound]`!)
satisfies **FULL `PTree B`**! -/
theorem pTree_of_evenVerts_card_le_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hle4 : (C1OrderedEvenMatching.evenVerts B).card ≤ 4) :
    PTree B := by
  have hcases : (C1OrderedEvenMatching.evenVerts B).card ≤ 2 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 3 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 4 := by omega
  rcases hcases with hle2 | h3 | h4
  · exact pTree_of_evenVerts_card_le_two B h2c hle2
  · exact pTree_of_evenVerts_card_three B h2c h3
  · exact pTree_of_evenVerts_card_four B h2c h4

end Erdos583.T2AllG4PTree
