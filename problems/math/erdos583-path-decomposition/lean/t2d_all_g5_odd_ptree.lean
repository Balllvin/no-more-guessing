import T2DAllG5OddBase
import T2Card7PTree
import C1TriFreeUncond

/-!
# Extended H2/Small-Block Reduction (`T2DAllG5OddPTree`): ALL-`n`, ALL-`Δ` `PTree B` for `|V_E(B)| = 5` (28 / 34 Topologies + Exact Reduction)

Builds on `T2DAllG5OddBase` (`|B₀| ≤ 4`, `∃ w ∈ V_O \ {y}, t w = 1`, `|N_E(y)| ≥ 1`,
`∃ w ∈ V_O \ {y}, t w = 2 ∧ |N_E(w)| ≥ 1`, and ALL 8 leaf-in-`B[V_E]` topologies including
`K₃ ⊔ K₂`), `T2AllG4PTree` (`|V_E| ≤ 4`), `T2Card7PTree` (`|V| ≤ 7`), `C1TriFreeUncond`,
and `C6UncondG6` to prove **with ZERO `sorry`, ZERO warnings, strictly
`[propext, Classical.choice, Quot.sound]`**:

1. **`clean_odd_g5_of_deg3_exc1`**: For EVERY odd-order graph `B` (`|V_E(B)| = 5`, ALL `n`, ALL `Δ`)
   having a vertex `a ∈ V_E(B)` of degree `3` in `B[V_E(B)]` whose 3 even neighbors contain at most
   ONE vertex adjacent to all remaining vertices of `V_E(B)` (covering `Diamond ⊔ K₁`, `K₄ ⊔ K₁`,
   `K_{2,3}`, `Domino`, `Diamond + ear`, `F₄`, `W₄`, etc.), `B` admits a clean pure path decomposition
   of length `≤ Fintype.card W / 2` (`= (n - 1) / 2`)!
2. **`pTree_at_card5_except_N0`**: For EVERY 2-connected graph `B` (ALL `n`, ALL `Δ`, **ALL 34/34
   topologies** of `B[V_E(B)]`), `PTree B` holds at EVERY `(y, t)` outside the exact narrow corner
   `9 ≤ |V| ∧ y ∈ V_O ∧ N_E(y) = ∅ ∧ t|_{V_E} = 0 ∧ (∀ w ∈ V_O \ {y}, t w = 0 ∨ (t w = 2 ∧ N_E(w) = ∅))`.
3. **`pTree_of_evenVerts_card_five_of_good_VE`**: Full unconditional **`PTree B`** across **ALL `n`**
   and **ALL `Δ`** for **28 / 34** topologies of `B[V_E(B)]` (`IsGoodG5EvenSubgraph B`), leaving only
   the 6 dense/exceptional topologies `{K₃ ⊔ 2K₁, Bowtie, K₅ - K₃, K₅ - P₃, K₅ - e, K₅}` (at `n ≥ 9`
   with `N_E(y) = ∅`)!
4. **`pTree_of_evenVerts_card_five_of_maxDeg_le_three_not_K3_2K1`** &
   **`pTree_of_evenVerts_card_five_of_triangleFree_VE`**: Clean structural corollaries — 100%
   unconditional `PTree B` for every `|V_E(B)| = 5` block whose `B[V_E(B)]` is triangle-free OR
   has `Δ(B[V_E(B)]) ≤ 3` and is not `K₃ ⊔ 2K₁` (in particular every connected `B[V_E(B)]` with
   `Δ(B[V_E(B)]) ≤ 3`)!
5. **`pTree_of_evenVerts_card_le_five_of_good_VE`**: Master snap theorem combining `|V_E(B)| ≤ 4`
   (`T2AllG4PTree`) and `|V_E(B)| = 5` (`IsGoodG5EvenSubgraph B` or `|V(B)| ≤ 7`).
-/

namespace Erdos583.T2DAllG5OddPTree

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1OrderedEvenMatching
open Erdos583.C5PyberClean
open Erdos583.C1TriFreeUncond
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6OddStarAndG7
open Erdos583.C6UncondG6
open Erdos583.T2EvenG4PTree
open Erdos583.T2AllG4PTree
open Erdos583.T2Card7PTree
open Erdos583.T2DAllG5OddBase

/- ## Section 1: Odd-Order `g = 5` Forced-Exception `K_{1,3}` Star Absorption -/

/-- **Forced-Exception `K_{1,3}` Star Absorption on Odd-Order `g = 5` (`clean_odd_g5_of_deg3_exc1`):**
Given `evenVerts B = {a, b, c, d, e}` (5 distinct vertices) with `B.Adj a b`, `B.Adj a c`,
`B.Adj a d`, `¬ B.Adj a e`, and `b_exc ∈ {b, c, d}` such that every `x ∈ {b, c, d} \ {b_exc}` has
a non-neighbor in `({b, c, d}.erase x) ∪ {e}`:
deletes `starEdges a {b, c, d}` (`evenVerts H = {e}`, so `L₀.length = (n - 1) / 2` and `endCount L₀ e = 0`),
forces `s(a, b_exc)` into `A` at Step 1 (`|Z_a| = 0 < 1`), absorbs a 2nd neighbor `x₂ ∈ {b, c, d} \ {b_exc}`
at Step 2 (`|Z_a| = 1 < 2`), and absorbs the 3rd edge `s(x₃, a)` at Step 3 (`|Z_{x₃}| ≤ 2 < 3`),
yielding a **CLEAN** decomposition `L` of `B` of length `≤ Fintype.card W / 2` (`= (n - 1) / 2`)! -/
theorem clean_odd_g5_of_deg3_exc1 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {a b c d e b_exc : W}
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hVE : C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e})
    (hab : B.Adj a b) (hac : B.Adj a c) (had : B.Adj a d)
    (hnot_ae : ¬ B.Adj a e)
    (hbexc_mem : b_exc ∈ ({b, c, d} : Finset W))
    (hgood : ∀ x ∈ ({b, c, d} : Finset W), x ≠ b_exc →
      ∃ w ∈ (({b, c, d} : Finset W).erase x ∪ {e}), ¬ B.Adj x w) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ L.length ≤ Fintype.card W / 2 := by
  classical
  have hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5 := by
    rw [hVE, Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde]
  have hodd : Odd (Fintype.card W) := odd_card_of_evenVerts_card_five B hg5
  have ha_ev : Even (B.degree a) :=
    (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  have hb_ev : Even (B.degree b) :=
    (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  have hc_ev : Even (B.degree c) :=
    (Finset.mem_filter.mp (show c ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  have hd_ev : Even (B.degree d) :=
    (Finset.mem_filter.mp (show d ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  have he_ev : Even (B.degree e) :=
    (Finset.mem_filter.mp (show e ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  let D : Finset W := {b, c, d}
  have hD_card : D.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hD_adj : ∀ x ∈ D, B.Adj a x := by
    intro x hx; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact hab; exact hac; exact had
  have ha_notD : a ∉ D := fun hm => (hD_adj a hm).ne rfl
  have he_notD : e ∉ D := by simp [D, hbe.symm, hce.symm, hde.symm]
  let S := starEdges a D
  let H := delEdges B S
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset B a D hD_adj
  change H.degree a + D.card = B.degree a at hda
  change ∀ x ∈ D, H.degree x + 1 = B.degree x at hdb
  change ∀ v : W, v ≠ a → v ∉ D → H.degree v = B.degree v at hdo
  have hVE_H : C1OrderedEvenMatching.evenVerts H = {e} := by
    ext v
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    by_cases hva : v = a
    · subst v; simp only [hae, iff_false]
      rw [Nat.not_even_iff_odd]; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    · by_cases hvD : v ∈ D
      · have h1 := hdb v hvD
        have hv_ne_e : v ≠ e := fun h => he_notD (h ▸ hvD)
        simp only [hv_ne_e, iff_false]
        have hv_ev : Even (B.degree v) := by
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl | rfl; exact hb_ev; exact hc_ev; exact hd_ev
        rw [Nat.not_even_iff_odd]; rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rw [hdo v hva hvD]
        constructor
        · intro hv_ev
          have hm : v ∈ ({a, b, c, d, e} : Finset W) :=
            hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact (hva rfl).elim
          · exact (hvD (by simp [D])).elim
          · exact (hvD (by simp [D])).elim
          · exact (hvD (by simp [D])).elim
          · rfl
        · rintro rfl; exact he_ev
  -- `H` has only 1 even vertex `{e}`, so `IsEvenForest H` and `pyber_1996_clean` gives `L₀`!
  have hforH : IsEvenForest H := by
    intro u p hp
    have hlen := hp.three_le_length
    cases p with
    | nil => simp at hlen
    | @cons _ w _ huw _ =>
      have hu_eq : u = e := Finset.mem_singleton.mp (hVE_H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw.2.1⟩)
      have hw_eq : w = e := Finset.mem_singleton.mp (hVE_H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw.2.2⟩)
      exact huw.1.ne (hu_eq.trans hw_eq.symm)
  obtain ⟨L₀, hcl₀, hlen₀⟩ := pyber_1996_clean H hforH
  -- Since `|V_E(H)| = 1` and `n` is odd, `L₀.length ≤ (n - 1) / 2` forces `endCount L₀ e = 0`!
  have hL₀_ece0 : endCount L₀ e = 0 := by
    have hhs := two_mul_evenSupport_add_odd_eq hcl₀
    have hcard_e : (C1OrderedEvenMatching.evenVerts H).card = 1 := by rw [hVE_H, Finset.card_singleton]
    have hcard_ge1 : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨e⟩
    have hsup0 : (evenSupport H L₀).card = 0 := by
      rcases hodd with ⟨m, hm⟩; omega
    have he_evH : Even (H.degree e) := by rw [hdo e hae.symm he_notD]; exact he_ev
    rcases hcl₀.2.2 e he_evH with h0 | h2
    · exact h0
    · exfalso
      have hm : e ∈ evenSupport H L₀ := mem_evenSupport.mpr ⟨he_evH, h2⟩
      have hpos : 0 < (evenSupport H L₀).card := Finset.card_pos.mpr ⟨e, hm⟩
      omega
  -- Map `L₀` into `B` via `H ≤ B`.
  let hle : H ≤ B := delEdges_le B S
  let L : List (PathPiece B) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hcl₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = B.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hcl₀.1.2]
    ext x; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff, S]
    constructor
    · rintro ⟨x', hx', rfl⟩; induction x' using Sym2.ind with | _ u v => exact hx'
    · intro hx; induction x using Sym2.ind with | _ u v => exact ⟨s(u, v), hx, by simp [homLe]⟩
  have hL_ec : ∀ v : W, endCount L v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  have hL_ec_one : ∀ v : W, v ≠ e → endCount L v = 1 := by
    intro v hve
    rw [hL_ec v]
    apply hcl₀.2.1 v
    rw [← Nat.not_even_iff_odd]; intro hev
    have hm : v ∈ ({e} : Finset W) := hVE_H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩
    exact hve (Finset.mem_singleton.mp hm)
  have hD_not : ∀ x ∈ D, s(a, x) ∉ edgeUnion L := by
    intro x hx hm; rw [hL_u] at hm; exact hm.2 ⟨x, hx, rfl⟩
  -- **Step 1:** Force `s(a, b_exc)` into `A` (`|Z_a| = 0 < 1 = endCount L b_exc`)!
  have hZa0 : (Finset.univ.filter (fun v : W => B.Adj a v ∧ endCount L v = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ ⟨hav, hv0⟩
    by_cases hve : v = e
    · subst v; exact hnot_ae hav
    · have := hL_ec_one v hve; omega
  have hbexc_ne_e : b_exc ≠ e := fun h => he_notD (h ▸ hbexc_mem)
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ec1, hL₁_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L hL_disj a b_exc (hD_adj b_exc hbexc_mem)
      (hD_not b_exc hbexc_mem) (by rw [hZa0, hL_ec_one b_exc hbexc_ne_e]; omega)
  have hL₁_eca2 : endCount L₁ a = 2 := by rw [hL₁_eca, hL_ec_one a hae]
  have hL₁_ec1_0 : endCount L₁ b_exc = 0 := by have := hL_ec_one b_exc hbexc_ne_e; omega
  -- **Step 2:** Absorb a 2nd neighbor `x₂ ∈ D.erase b_exc` via `absorb_one_of_set_of_nb_surplus`!
  let T := D.erase b_exc
  have hT_card : T.card = 2 := by rw [Finset.card_erase_of_mem hbexc_mem, hD_card]
  have hZa1_sub : Finset.univ.filter (fun v : W => B.Adj a v ∧ endCount L₁ v = 0) ⊆ {b_exc} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
    by_contra hvb
    by_cases hva : v = a
    · subst v; exact hv.1.ne rfl
    · rw [hL₁_ecO v hva hvb] at hv
      by_cases hve : v = e
      · subst v; exact hnot_ae hv.1
      · have := hL_ec_one v hve; omega
  have hT_not : ∀ x ∈ T, s(a, x) ∉ edgeUnion L₁ := by
    intro x hx hm
    have hxD : x ∈ D := Finset.mem_of_mem_erase hx
    have hxb : x ≠ b_exc := (Finset.mem_erase.mp hx).1
    rw [hL₁_u, Set.mem_insert_iff] at hm
    rcases hm with heq | hmL
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hxb h2
      · exact (hD_adj b_exc hbexc_mem).ne h1
    · exact hD_not x hxD hmL
  have hT_sum : ∑ x ∈ T, endCount L₁ x = 2 := by
    calc ∑ x ∈ T, endCount L₁ x
      _ = ∑ _x ∈ T, 1 := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hxD : x ∈ D := Finset.mem_of_mem_erase hx
          have hxb : x ≠ b_exc := (Finset.mem_erase.mp hx).1
          rw [hL₁_ecO x (hD_adj x hxD).ne.symm hxb, hL_ec_one x (fun h => he_notD (h ▸ hxD))]
      _ = 2 := by simp [hT_card]
  have hsurp2 : (Finset.univ.filter (fun v : W => B.Adj a v ∧ endCount L₁ v = 0)).card <
      ∑ x ∈ T, endCount L₁ x := by
    have hle1 := Finset.card_le_card hZa1_sub
    rw [Finset.card_singleton] at hle1; omega
  obtain ⟨x₂, hx2_T, L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_ec2, hL₂_ecO⟩ :=
    absorb_one_of_set_of_nb_surplus L₁ hL₁_disj a T (fun x hx => hD_adj x (Finset.mem_of_mem_erase hx))
      hT_not hsurp2
  have hx2_D : x₂ ∈ D := Finset.mem_of_mem_erase hx2_T
  have hx2_neb : x₂ ≠ b_exc := (Finset.mem_erase.mp hx2_T).1
  have hx2_nea : x₂ ≠ a := (hD_adj x₂ hx2_D).ne.symm
  have hx2_nee : x₂ ≠ e := fun h => he_notD (h ▸ hx2_D)
  have hL₂_eca3 : endCount L₂ a = 3 := by rw [hL₂_eca, hL₁_eca2]
  have hL₂_ec2_0 : endCount L₂ x₂ = 0 := by
    have h1 := hL₁_ecO x₂ hx2_nea hx2_neb
    have h2 := hL_ec_one x₂ hx2_nee
    omega
  -- **Step 3:** Absorb the unique remaining edge `s(x₃, a)` (`x₃ ∈ T.erase x₂`, `x₃ ≠ b_exc`)!
  have hT2_card : (T.erase x₂).card = 1 := by rw [Finset.card_erase_of_mem hx2_T, hT_card]
  obtain ⟨x₃, hx3_eq⟩ := Finset.card_eq_one.mp hT2_card
  have hx3_m : x₃ ∈ T.erase x₂ := by rw [hx3_eq]; simp
  have hx3_ne2 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx3_m).1
  have hx3_T : x₃ ∈ T := Finset.mem_of_mem_erase hx3_m
  have hx3_neb : x₃ ≠ b_exc := (Finset.mem_erase.mp hx3_T).1
  have hx3_D : x₃ ∈ D := Finset.mem_of_mem_erase hx3_T
  have hx3_nea : x₃ ≠ a := (hD_adj x₃ hx3_D).ne.symm
  have hx3_nee : x₃ ≠ e := fun h => he_notD (h ▸ hx3_D)
  have hD_eq3 : D = {b_exc, x₂, x₃} := by
    have hb_D : b_exc ∈ D := hbexc_mem
    rw [← Finset.insert_erase hb_D]; change insert b_exc T = {b_exc, x₂, x₃}
    rw [← Finset.insert_erase hx2_T, hx3_eq]
  have hnot3 : s(x₃, a) ∉ edgeUnion L₂ := by
    rw [Sym2.eq_swap]; intro hm
    rw [hL₂_u, Set.mem_insert_iff] at hm
    rcases hm with heq | hm₁
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hx3_ne2 h2
      · exact (hD_adj x₂ hx2_D).ne h1
    · exact hT_not x₃ hx3_T hm₁
  obtain ⟨w_non, hw_mem, hnot_x3w⟩ := hgood x₃ hx3_D hx3_neb
  have hw_in3 : w_non ∈ ({b_exc, x₂, e} : Finset W) := by
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_insert] at hw_mem ⊢
    rcases hw_mem with ⟨hwn3, hwD⟩ | rfl
    · have hwD' : w_non ∈ ({b_exc, x₂, x₃} : Finset W) := by
        have : w_non ∈ D := by
          simp only [D, Finset.mem_insert, Finset.mem_singleton]; exact hwD
        rwa [hD_eq3] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwD'
      rcases hwD' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hwn3 rfl).elim
    · exact Or.inr (Or.inr rfl)
  have hZx3_sub : Finset.univ.filter (fun v : W => B.Adj x₃ v ∧ endCount L₂ v = 0) ⊆
      ({b_exc, x₂, e} : Finset W).erase w_non := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine Finset.mem_erase.mpr ⟨fun h => hnot_x3w (h ▸ hv.1), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hvb, hv2, hve⟩
    by_cases hva : v = a
    · subst v; omega
    · rw [hL₂_ecO v hva hv2, hL₁_ecO v hva hvb, hL_ec_one v hve] at hv
      omega
  have hcard_3 : ({b_exc, x₂, e} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx2_neb.symm, hbexc_ne_e]), Finset.card_pair hx2_nee]
  have hsurp3 : (Finset.univ.filter (fun v : W => B.Adj x₃ v ∧ endCount L₂ v = 0)).card < endCount L₂ a := by
    have hle := Finset.card_le_card hZx3_sub
    rw [Finset.card_erase_of_mem hw_in3, hcard_3] at hle
    omega
  obtain ⟨L₃, hL₃_len, hL₃_disj, hL₃_u, hL₃_ec3, hL₃_eca, hL₃_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₂ hL₂_disj x₃ a (hD_adj x₃ hx3_D).symm hnot3 hsurp3
  have hL₃_edge : edgeUnion L₃ = B.edgeSet := by
    rw [hL₃_u, hL₂_u, hL₁_u, hL_u]
    ext z; simp only [Set.mem_insert_iff, Set.mem_sdiff, S, starEdges, Set.mem_ofPred_eq, hD_eq3,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | ⟨hzB, _⟩)
      · exact (hD_adj x₃ hx3_D).symm
      · exact hD_adj x₂ hx2_D
      · exact hD_adj b_exc hbexc_mem
      · exact hzB
    · intro hzB
      by_cases h1 : z = s(x₃, a); exact Or.inl h1
      by_cases h2 : z = s(a, x₂); exact Or.inr (Or.inl h2)
      by_cases h3 : z = s(a, b_exc); exact Or.inr (Or.inr (Or.inl h3))
      refine Or.inr (Or.inr (Or.inr ⟨hzB, ?_⟩))
      rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · exact h3 rfl
      · exact h2 rfl
      · exact h1 Sym2.eq_swap
  refine ⟨L₃, ⟨⟨hL₃_disj, hL₃_edge⟩, ?_, ?_⟩, by omega⟩
  · intro v hv_odd
    have hv_notVE : v ∉ ({a, b, c, d, e} : Finset W) := by
      rw [← hVE]; simp [C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hv_odd]
    have hva : v ≠ a := fun h => hv_notVE (by simp [h])
    have hve : v ≠ e := fun h => hv_notVE (by simp [h])
    have hv_notD : v ∉ D := fun h => by
      have : v ∈ ({a, b, c, d, e} : Finset W) := by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl | rfl <;> tauto
      exact hv_notVE this
    have hv3 : v ≠ x₃ := fun h => hv_notD (h ▸ hx3_D)
    have hv2 : v ≠ x₂ := fun h => hv_notD (h ▸ hx2_D)
    have hvb : v ≠ b_exc := fun h => hv_notD (h ▸ hbexc_mem)
    rw [hL₃_ecO v hv3 hva, hL₂_ecO v hva hv2, hL₁_ecO v hva hvb, hL_ec_one v hve]
  · intro v hv_ev
    have hv_mem : v ∈ ({a, b, c, d, e} : Finset W) := hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    by_cases hva : v = a
    · subst v; right; omega
    · by_cases hv3 : v = x₃
      · subst v; right
        rw [hL₃_ec3, hL₂_ecO x₃ hx3_nea hx3_ne2, hL₁_ecO x₃ hx3_nea hx3_neb, hL_ec_one x₃ hx3_nee]
      · by_cases hv2 : v = x₂
        · subst v; left; rw [hL₃_ecO x₂ hx3_ne2.symm hx2_nea, hL₂_ec2_0]
        · by_cases hvb : v = b_exc
          · subst v; left
            rw [hL₃_ecO b_exc hx3_neb.symm (hD_adj b_exc hbexc_mem).ne.symm,
              hL₂_ecO b_exc (hD_adj b_exc hbexc_mem).ne.symm hx2_neb.symm, hL₁_ec1_0]
          · have hve : v = e := by
              have hv_notD : v ∉ D := by
                rw [hD_eq3]; simp [hvb, hv2, hv3]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
              rcases hv_mem with rfl | rfl | rfl | rfl | rfl
              · exact (hva rfl).elim
              · exact (hv_notD (by simp [D])).elim
              · exact (hv_notD (by simp [D])).elim
              · exact (hv_notD (by simp [D])).elim
              · rfl
            subst v; left
            rw [hL₃_ecO e hx3_nee.symm hae.symm, hL₂_ecO e hae.symm hx2_nee.symm,
              hL₁_ecO e hae.symm hbexc_ne_e.symm, hL_ec e, hL₀_ece0]

/- ## Section 2: `IsGoodG5EvenSubgraph` (28 / 34 Topologies) & Structural Criteria -/

/-- The 28 / 34 unconditionally closed 5-vertex `B[V_E(B)]` topologies:
1. `IsEvenForest B` (all 10 forests),
2. `IsDeg2Reducible (evenSubgraph B)` (`C₄ ⊔ K₁`, `C₅`, all triangle-free cacti),
3. A leaf in `B[V_E(B)]` (all 8 leaf topologies, including `K₃ ⊔ K₂` and all 4 universal-with-leaf),
4. A degree-3 vertex `a ∈ V_E(B)` whose 3 even neighbors contain at most one universal-in-`V_E` vertex
   (covering `Diamond ⊔ K₁`, `K₄ ⊔ K₁`, `K_{2,3}`, `Domino`, `Diamond + ear`, `F₄`, `W₄`, etc.). -/
def IsGoodG5EvenSubgraph {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] : Prop :=
  IsEvenForest B ∨
  IsDeg2Reducible (evenSubgraph B) ∨
  (∃ v ∈ C1OrderedEvenMatching.evenVerts B,
    ((C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj v w)).card = 1) ∨
  (∃ a ∈ C1OrderedEvenMatching.evenVerts B,
    ((C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj a w)).card = 3 ∧
    ∃ b_exc ∈ (C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj a w),
      ∀ x ∈ (C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj a w),
        x ≠ b_exc →
        ∃ w ∈ (((C1OrderedEvenMatching.evenVerts B).erase a).erase x), ¬ B.Adj x w)

/-- Every 5-vertex even subgraph with `Δ(B[V_E(B)]) ≤ 3` that is NOT `K₃ ⊔ 2K₁` satisfies
`IsGoodG5EvenSubgraph B`! (Covers 22 / 23 `Δ ≤ 3` topologies, including ALL connected `Δ ≤ 3`
and ALL triangle-free 5-vertex graphs!) -/
theorem isGoodG5EvenSubgraph_of_maxDeg_le_three_not_K3_2K1 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (hmax3 : ∀ v ∈ C1OrderedEvenMatching.evenVerts B,
      ((C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj v w)).card ≤ 3)
    (hnot_K3_2K1 : ¬ (∃ a b c d e : W,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e} ∧
      B.Adj a b ∧ B.Adj b c ∧ B.Adj a c ∧
      (∀ u ∈ ({a, b, c, d, e} : Finset W), ¬ B.Adj d u) ∧
      (∀ u ∈ ({a, b, c, d, e} : Finset W), ¬ B.Adj e u))) :
    IsGoodG5EvenSubgraph B := by
  classical
  let VE := C1OrderedEvenMatching.evenVerts B
  have hVE_card : VE.card = 5 := hg5
  -- Branch 1: leaf in `B[V_E]`
  by_cases hleaf : ∃ v ∈ VE, (VE.filter (fun w => B.Adj v w)).card = 1
  · exact Or.inr (Or.inr (Or.inl hleaf))
  -- Branch 2: degree-3 vertex in `B[V_E]` (since `Δ ≤ 3`, EVERY neighbor `x` has `≤ 3` neighbors in `VE`,
  -- including `a`, so `≤ 2` neighbors in `(VE.erase a).erase x` (size 3) → has a non-neighbor!)
  by_cases hdeg3 : ∃ a ∈ VE, (VE.filter (fun w => B.Adj a w)).card = 3
  · rcases hdeg3 with ⟨a, haVE, ha3⟩
    obtain ⟨b_exc, hbexc⟩ := Finset.card_pos.mp (by omega : 0 < (VE.filter (fun w => B.Adj a w)).card)
    refine Or.inr (Or.inr (Or.inr ⟨a, haVE, ha3, b_exc, hbexc, fun x hx _ => ?_⟩))
    have hxVE : x ∈ VE := (Finset.mem_filter.mp hx).1
    have hax : B.Adj a x := (Finset.mem_filter.mp hx).2
    let R := (VE.erase a).erase x
    have hR_card : R.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hax.ne.symm, hxVE⟩),
        Finset.card_erase_of_mem haVE, hVE_card]
    by_contra hall; push Not at hall
    have hsub : insert a R ⊆ VE.filter (fun w => B.Adj x w) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_filter] at hw ⊢
      rcases hw with rfl | hwR
      · exact ⟨haVE, hax.symm⟩
      · exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwR), hall w hwR⟩
    have ha_notR : a ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have h4 : 4 ≤ (VE.filter (fun w => B.Adj x w)).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha_notR, hR_card] at hle; exact hle
    have hle3 : (VE.filter (fun w => B.Adj x w)).card ≤ 3 := hmax3 x hxVE
    omega
  -- Branch 3: every vertex of `VE` has degree `0` or `2` in `B[V_E]`!
  push Not at hleaf hdeg3
  have h02 : ∀ v ∈ VE, (VE.filter (fun w => B.Adj v w)).card = 0 ∨
      (VE.filter (fun w => B.Adj v w)).card = 2 := fun v hv => by
    have h1 := hleaf v hv; have h3 := hdeg3 v hv
    have hm : (VE.filter (fun w => B.Adj v w)).card ≤ 3 := hmax3 v hv
    omega
  -- If all vertices have degree `0`: `IsEvenForest B`!
  by_cases hempty : ∀ v ∈ VE, (VE.filter (fun w => B.Adj v w)).card = 0
  · left
    intro u p hp
    have hlen := hp.three_le_length
    cases p with
    | nil => simp at hlen
    | @cons _ w _ huw _ =>
      have huVE : u ∈ VE := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw.2.1⟩
      have hwVE : w ∈ VE := Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw.2.2⟩
      have hm : w ∈ VE.filter (fun z => B.Adj u z) := Finset.mem_filter.mpr ⟨hwVE, huw.1⟩
      rw [Finset.card_eq_zero.mp (hempty u huVE)] at hm
      exact Finset.notMem_empty w hm
  -- Otherwise, some vertex `v` has degree `2`, and `B[V_E]` is a disjoint union of cycles + isolated vertices!
  -- On 5 vertices, the ONLY possibilities are `K₃ ⊔ 2K₁` (excluded!), `C₄ ⊔ K₁`, and `C₅`!
  -- Both `C₄ ⊔ K₁` and `C₅` are triangle-free with every vertex of degree `0` or `2` → `IsDeg2Reducible`!
  have htf : ∀ a b c : W, a ∈ VE → b ∈ VE → c ∈ VE → B.Adj a b → B.Adj b c → B.Adj a c → False := by
    intro a b c haVE hbVE hcVE hab hbc hac
    -- Every vertex of `{a, b, c}` has degree `2` in `VE`, so `{a, b, c}` has NO edges to `VE \ {a, b, c}`!
    have hfa : VE.filter (fun w => B.Adj a w) = {b, c} := by
      have hsub : ({b, c} : Finset W) ⊆ VE.filter (fun w => B.Adj a w) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hbVE, hab⟩
        · exact Finset.mem_filter.mpr ⟨hcVE, hac⟩
      have hcard2 : (VE.filter (fun w => B.Adj a w)).card = 2 := by
        rcases h02 a haVE with h0 | h2
        · exfalso; have := Finset.card_le_card hsub; rw [Finset.card_pair hbc.ne, h0] at this; omega
        · exact h2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hbc.ne, hcard2])).symm
    have hfb : VE.filter (fun w => B.Adj b w) = {a, c} := by
      have hsub : ({a, c} : Finset W) ⊆ VE.filter (fun w => B.Adj b w) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨haVE, hab.symm⟩
        · exact Finset.mem_filter.mpr ⟨hcVE, hbc⟩
      have hcard2 : (VE.filter (fun w => B.Adj b w)).card = 2 := by
        rcases h02 b hbVE with h0 | h2
        · exfalso; have := Finset.card_le_card hsub; rw [Finset.card_pair hac.ne, h0] at this; omega
        · exact h2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hac.ne, hcard2])).symm
    have hfc : VE.filter (fun w => B.Adj c w) = {a, b} := by
      have hsub : ({a, b} : Finset W) ⊆ VE.filter (fun w => B.Adj c w) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨haVE, hac.symm⟩
        · exact Finset.mem_filter.mpr ⟨hbVE, hbc.symm⟩
      have hcard2 : (VE.filter (fun w => B.Adj c w)).card = 2 := by
        rcases h02 c hcVE with h0 | h2
        · exfalso; have := Finset.card_le_card hsub; rw [Finset.card_pair hab.ne, h0] at this; omega
        · exact h2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab.ne, hcard2])).symm
    let R := ((VE.erase a).erase b).erase c
    have hR2 : R.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.ne.symm, Finset.mem_erase.mpr ⟨hac.ne.symm, hcVE⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hbVE⟩),
        Finset.card_erase_of_mem haVE, hVE_card]
    obtain ⟨d, e, hde, hR_eq⟩ := Finset.card_eq_two.mp hR2
    have hdR : d ∈ R := by rw [hR_eq]; simp
    have heR : e ∈ R := by rw [hR_eq]; simp
    have hdc : d ≠ c := (Finset.mem_erase.mp hdR).1
    have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hdR).2).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hdR).2).2).1
    have hdVE : d ∈ VE := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hdR).2).2).2
    have hec : e ≠ c := (Finset.mem_erase.mp heR).1
    have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp heR).2).1
    have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heR).2).2).1
    have heVE : e ∈ VE := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heR).2).2).2
    have hVE_eq : VE = {a, b, c, d, e} := by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        by_cases h1 : u = a; exact Or.inl h1
        by_cases h2 : u = b; exact Or.inr (Or.inl h2)
        by_cases h3 : u = c; exact Or.inr (Or.inr (Or.inl h3))
        have huR : u ∈ R := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩⟩
        rw [hR_eq] at huR; simp only [Finset.mem_insert, Finset.mem_singleton] at huR
        rcases huR with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rintro (rfl | rfl | rfl | rfl | rfl); exact haVE; exact hbVE; exact hcVE; exact hdVE; exact heVE
    have hno_d : ∀ u ∈ ({a, b, c} : Finset W), ¬ B.Adj d u := by
      intro u hu hdu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · rw [hu] at hdu
        have hm : d ∈ VE.filter (fun w => B.Adj a w) := Finset.mem_filter.mpr ⟨hdVE, hdu.symm⟩
        rw [hfa] at hm; simp [hdb, hdc] at hm
      · rw [hu] at hdu
        have hm : d ∈ VE.filter (fun w => B.Adj b w) := Finset.mem_filter.mpr ⟨hdVE, hdu.symm⟩
        rw [hfb] at hm; simp [hda, hdc] at hm
      · rw [hu] at hdu
        have hm : d ∈ VE.filter (fun w => B.Adj c w) := Finset.mem_filter.mpr ⟨hdVE, hdu.symm⟩
        rw [hfc] at hm; simp [hda, hdb] at hm
    have hno_e : ∀ u ∈ ({a, b, c} : Finset W), ¬ B.Adj e u := by
      intro u hu heu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · rw [hu] at heu
        have hm : e ∈ VE.filter (fun w => B.Adj a w) := Finset.mem_filter.mpr ⟨heVE, heu.symm⟩
        rw [hfa] at hm; simp [heb, hec] at hm
      · rw [hu] at heu
        have hm : e ∈ VE.filter (fun w => B.Adj b w) := Finset.mem_filter.mpr ⟨heVE, heu.symm⟩
        rw [hfb] at hm; simp [hea, hec] at hm
      · rw [hu] at heu
        have hm : e ∈ VE.filter (fun w => B.Adj c w) := Finset.mem_filter.mpr ⟨heVE, heu.symm⟩
        rw [hfc] at hm; simp [hea, heb] at hm
    have hnot_de : ¬ B.Adj d e := by
      intro hde_adj
      have hfd : VE.filter (fun w => B.Adj d w) = {e} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huVE, hdu⟩
          rw [hVE_eq] at huVE; simp only [Finset.mem_insert, Finset.mem_singleton] at huVE
          rcases huVE with hu | hu | hu | hu | hu
          · rw [hu] at hdu; exact (hno_d a (by simp) hdu).elim
          · rw [hu] at hdu; exact (hno_d b (by simp) hdu).elim
          · rw [hu] at hdu; exact (hno_d c (by simp) hdu).elim
          · rw [hu] at hdu; exact (hdu.ne rfl).elim
          · exact hu
        · rintro rfl; exact ⟨heVE, hde_adj⟩
      exact hleaf d hdVE (by rw [hfd, Finset.card_singleton])
    exact hnot_K3_2K1 ⟨a, b, c, d, e, hab.ne, hac.ne, hda.symm, hea.symm, hbc.ne, hdb.symm, heb.symm,
      hdc.symm, hec.symm, hde, hVE_eq, hab, hbc, hac,
      fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hu | hu | hu | hu | hu
        · rw [hu]; exact hno_d a (by simp)
        · rw [hu]; exact hno_d b (by simp)
        · rw [hu]; exact hno_d c (by simp)
        · rw [hu]; exact B.loopless.irrefl d
        · rw [hu]; exact hnot_de,
      fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hu | hu | hu | hu | hu
        · rw [hu]; exact hno_e a (by simp)
        · rw [hu]; exact hno_e b (by simp)
        · rw [hu]; exact hno_e c (by simp)
        · rw [hu]; exact fun h => hnot_de h.symm
        · rw [hu]; exact B.loopless.irrefl e⟩
  -- Now prove `IsDeg2Reducible (evenSubgraph B)`!
  refine Or.inr (Or.inl ?_)
  intro S ⟨a, haS, b, hbS, hab⟩
  have hdeg_le2 : ∀ x ∈ S, (S.filter (fun z => (evenSubgraph B).Adj x z)).card ≤ 2 := by
    intro x _
    by_cases hxVE : x ∈ VE
    · have hsub : S.filter (fun z => (evenSubgraph B).Adj x z) ⊆ VE.filter (fun z => B.Adj x z) := by
        intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.2.2.2⟩, hz.2.1⟩
      have hle := Finset.card_le_card hsub
      rcases h02 x hxVE with h0 | h2 <;> omega
    · have hemp : S.filter (fun z => (evenSubgraph B).Adj x z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _ hxz
        exact hxVE (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxz.2.1⟩)
      rw [hemp]; simp
  by_cases hSleaf : ∃ x ∈ S, (S.filter (fun z => (evenSubgraph B).Adj x z)).card = 1
  · left
    rcases hSleaf with ⟨x, hxS, hx1⟩
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hx1
    have hy_m : y ∈ S.filter (fun z => (evenSubgraph B).Adj x z) := by rw [hy_eq]; simp
    exact ⟨x, hxS, y, (Finset.mem_filter.mp hy_m).1, (Finset.mem_filter.mp hy_m).2, fun z hz hxz => by
      have hm : z ∈ S.filter (fun w => (evenSubgraph B).Adj x w) := Finset.mem_filter.mpr ⟨hz, hxz⟩
      rw [hy_eq, Finset.mem_singleton] at hm; exact hm⟩
  · right
    push Not at hSleaf
    have ha_pos : 0 < (S.filter (fun z => (evenSubgraph B).Adj a z)).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbS, hab⟩⟩
    have hb_pos : 0 < (S.filter (fun z => (evenSubgraph B).Adj b z)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, hab.symm⟩⟩
    have ha2 : (S.filter (fun z => (evenSubgraph B).Adj a z)).card = 2 := by
      have := hdeg_le2 a haS; have := hSleaf a haS; omega
    have hb2 : (S.filter (fun z => (evenSubgraph B).Adj b z)).card = 2 := by
      have := hdeg_le2 b hbS; have := hSleaf b hbS; omega
    have ha_er1 : ((S.filter (fun z => (evenSubgraph B).Adj a z)).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hbS, hab⟩), ha2]
    have hb_er1 : ((S.filter (fun z => (evenSubgraph B).Adj b z)).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨haS, hab.symm⟩), hb2]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp ha_er1
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hb_er1
    have hu_m : u ∈ (S.filter (fun z => (evenSubgraph B).Adj a z)).erase b := by rw [hu_eq]; simp
    have hw_m : w ∈ (S.filter (fun z => (evenSubgraph B).Adj b z)).erase a := by rw [hw_eq]; simp
    have hub : u ≠ b := (Finset.mem_erase.mp hu_m).1
    have hwa : w ≠ a := (Finset.mem_erase.mp hw_m).1
    have huS : u ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu_m)).1
    have hau : (evenSubgraph B).Adj a u := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu_m)).2
    have hwS : w ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw_m)).1
    have hbw : (evenSubgraph B).Adj b w := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw_m)).2
    have huw : u ≠ w := by
      intro h; subst h
      exact htf a b u
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.2.1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.2.2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hau.2.2⟩)
        hab.1 hbw.1 hau.1
    refine ⟨a, haS, b, hbS, u, huS, w, hwS, hab, hau, hbw, hub, hwa, huw, ?_, ?_⟩
    · intro z hz haz
      by_cases hzb : z = b
      · exact Or.inl hzb
      · right
        have hm : z ∈ (S.filter (fun x => (evenSubgraph B).Adj a x)).erase b :=
          Finset.mem_erase.mpr ⟨hzb, Finset.mem_filter.mpr ⟨hz, haz⟩⟩
        rw [hu_eq, Finset.mem_singleton] at hm; exact hm
    · intro z hz hbz
      by_cases hza : z = a
      · exact Or.inl hza
      · right
        have hm : z ∈ (S.filter (fun x => (evenSubgraph B).Adj b x)).erase a :=
          Finset.mem_erase.mpr ⟨hza, Finset.mem_filter.mpr ⟨hz, hbz⟩⟩
        rw [hw_eq, Finset.mem_singleton] at hm; exact hm

/-- Every triangle-free `B[V_E(B)]` with `|V_E(B)| = 5` satisfies `IsGoodG5EvenSubgraph B`! -/
theorem isGoodG5EvenSubgraph_of_triangleFree {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (htf : IsTriangleFree (evenSubgraph B)) :
    IsGoodG5EvenSubgraph B := by
  classical
  let VE := C1OrderedEvenMatching.evenVerts B
  by_cases hmax3 : ∀ v ∈ VE, (VE.filter (fun w => B.Adj v w)).card ≤ 3
  · refine isGoodG5EvenSubgraph_of_maxDeg_le_three_not_K3_2K1 B hg5 hmax3 ?_
    rintro ⟨a, b, c, d, e, _, _, _, _, _, _, _, _, _, _, hVE, hab, hbc, hac, _, _⟩
    have ha_ev : Even (B.degree a) := (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
    have hb_ev : Even (B.degree b) := (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
    have hc_ev : Even (B.degree c) := (Finset.mem_filter.mp (show c ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
    exact htf a b c ⟨hab, ha_ev, hb_ev⟩ ⟨hbc, hb_ev, hc_ev⟩ ⟨hac.symm, hc_ev, ha_ev⟩
  · -- A universal vertex `a` in a triangle-free 5-vertex graph forces `B[V_E(B)] = K_{1, 4}` (a star/forest!)!
    push Not at hmax3
    rcases hmax3 with ⟨a, haVE, ha4⟩
    have hsub_all : VE.erase a ⊆ VE.filter (fun w => B.Adj a w) := by
      have hsub2 : VE.filter (fun w => B.Adj a w) ⊆ VE.erase a := fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢; exact ⟨hw.2.ne.symm, hw.1⟩
      have hcard_er : (VE.erase a).card = 4 := by rw [Finset.card_erase_of_mem haVE, hg5]
      exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm.subset
    -- Every other vertex `b ∈ VE.erase a` has `B.Adj a b` and NO edges to any other `c ∈ VE.erase a`!
    obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haVE, hg5]; omega : 0 < (VE.erase a).card)
    have hbVE : b ∈ VE := Finset.mem_of_mem_erase hb_er
    have hab : B.Adj a b := (Finset.mem_filter.mp (hsub_all hb_er)).2
    refine Or.inr (Or.inr (Or.inl ⟨b, hbVE, ?_⟩))
    have hfb : VE.filter (fun w => B.Adj b w) = {a} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hwVE, hbw⟩
        by_contra hwa
        have haw : B.Adj a w := (Finset.mem_filter.mp (hsub_all (Finset.mem_erase.mpr ⟨hwa, hwVE⟩))).2
        exact htf a b w
          ⟨hab, (Finset.mem_filter.mp haVE).2, (Finset.mem_filter.mp hbVE).2⟩
          ⟨hbw, (Finset.mem_filter.mp hbVE).2, (Finset.mem_filter.mp hwVE).2⟩
          ⟨haw.symm, (Finset.mem_filter.mp hwVE).2, (Finset.mem_filter.mp haVE).2⟩
      · rintro rfl; exact ⟨haVE, hab.symm⟩
    rw [hfb, Finset.card_singleton]

/- ## Section 3: Master `|V_E(B)| = 5` `PTree` Theorems (`ALL n`, `ALL Δ`) -/

/-- **Universal Reduction Theorem (`pTree_at_card5_except_N0` — ALL 34/34 Topologies, ALL `n`, ALL `Δ`):**
For EVERY 2-connected finite simple graph `B` with `|V_E(B)| = 5` and EVERY `(y, t)` with
`∀ v ≠ y, t v ≤ 2`, `PTree` holds at `(y, t)` UNLESS we are in the single narrow corner:
`9 ≤ Fintype.card W`, `Odd (B.degree y)`, `N_E(y) = ∅`, `t|_{V_E} = 0`, and every `w ∈ V_O(B) \ {y}`
has `t w = 0 ∨ (t w = 2 ∧ N_E(w) = ∅)`! -/
theorem pTree_at_card5_except_N0 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (hnot_corner : ¬ (9 ≤ Fintype.card W ∧
      Odd (B.degree y) ∧
      (∀ v : W, Even (B.degree v) → ¬ B.Adj y v) ∧
      (∀ v : W, Even (B.degree v) → t v = 0) ∧
      (∀ w : W, Odd (B.degree w) → w ≠ y → t w = 0 ∨ (t w = 2 ∧ ∀ v : W, Even (B.degree v) → ¬ B.Adj w v)))) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  have hodd : Odd (Fintype.card W) := odd_card_of_evenVerts_card_five B hg5
  -- Case 0: `Fintype.card W ≤ 7` → `T2Card7PTree.pTree_of_card_le_seven`!
  by_cases hle7 : Fintype.card W ≤ 7
  · exact pTree_of_card_le_seven B h2c hle7 y t ht
  -- Since `|W|` is odd and `¬ |W| ≤ 7`, `9 ≤ Fintype.card W`!
  have hge9 : 9 ≤ Fintype.card W := by rcases hodd with ⟨k, hk⟩; omega
  -- Case 1: `|B₀| ≤ 4` (covers ALL `y ∈ V_E(B)` AND ALL `∃ v ∈ V_E(B), t v ≠ 0`)!
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  by_cases hB0_le4 : B₀.card ≤ 4
  · exact pTree_at_card5_of_B0_le_four B h2c hg5 y t ht hB0_le4
  -- Otherwise `B₀.card = 5`, so `y ∈ V_O(B)` AND `t v = 0` for all `v ∈ V_E(B)`!
  have hB0_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
  have hB0_eq : B₀ = C1OrderedEvenMatching.evenVerts B :=
    Finset.eq_of_subset_of_card_le hB0_sub (by omega)
  have hy_odd : Odd (B.degree y) := by
    rw [← Nat.not_even_iff_odd]; intro hev
    have hm : y ∈ B₀ := hB0_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hev⟩
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
  have ht_ev0 : ∀ v : W, Even (B.degree v) → t v = 0 := by
    intro v hv
    have hm : v ∈ B₀ := hB0_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    exact (Finset.mem_filter.mp hm).2.2
  -- Case 2: `∃ w₀ ∈ V_O(B) \ {y}, t w₀ = 1`!
  by_cases hex1 : ∃ w₀ : W, w₀ ≠ y ∧ Odd (B.degree w₀) ∧ t w₀ = 1
  · rcases hex1 with ⟨w₀, hw0_ne, hw0_odd, hw0_t1⟩
    exact pTree_at_card5_of_exists_odd_t_eq_one B h2c.2.1 hg5 y hy_odd t ht ht_ev0 hw0_ne hw0_odd hw0_t1
  -- Case 3: `|N_E(y)| ≥ 1`!
  by_cases hyE : ∃ v : W, Even (B.degree v) ∧ B.Adj y v
  · rcases hyE with ⟨v, hv_ev, hyv⟩
    have hNE_pos : 1 ≤ ((B.neighborFinset y).filter (fun z => Even (B.degree z))).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨(mem_neighborFinset B y v).mpr hyv, hv_ev⟩⟩
    obtain ⟨L, hdec, hey, hodd_ec, hVE_sum⟩ := decomp_card5_at_odd_with_even_nbr B h2c hg5 hy_odd hNE_pos
    exact ⟨L, pTree_at_card5_of_odd_decomp B hg5 y hy_odd t ht ht_ev0 hy_odd (Or.inl rfl)
      hdec hey hodd_ec hVE_sum⟩
  -- Case 4: `∃ w₀ ∈ V_O(B) \ {y}, t w₀ = 2 ∧ |N_E(w₀)| ≥ 1`!
  by_cases hwE : ∃ w₀ : W, Odd (B.degree w₀) ∧ w₀ ≠ y ∧ t w₀ = 2 ∧ ∃ v : W, Even (B.degree v) ∧ B.Adj w₀ v
  · rcases hwE with ⟨w₀, hw0_odd, _, hw0_t2, v, hv_ev, hw0v⟩
    have hNE_pos : 1 ≤ ((B.neighborFinset w₀).filter (fun z => Even (B.degree z))).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨(mem_neighborFinset B w₀ v).mpr hw0v, hv_ev⟩⟩
    obtain ⟨L, hdec, hew, hodd_ec, hVE_sum⟩ := decomp_card5_at_odd_with_even_nbr B h2c hg5 hw0_odd hNE_pos
    exact ⟨L, pTree_at_card5_of_odd_decomp B hg5 y hy_odd t ht ht_ev0 hw0_odd (Or.inr hw0_t2)
      hdec hew hodd_ec hVE_sum⟩
  -- Otherwise we are in the exact excluded corner → contradiction!
  exfalso; apply hnot_corner
  push Not at hex1 hyE hwE
  refine ⟨hge9, hy_odd, hyE, ht_ev0, fun w hw_odd hwy => ?_⟩
  have htw := ht w hwy
  have hne1 : t w ≠ 1 := hex1 w hwy hw_odd
  by_cases h0 : t w = 0
  · exact Or.inl h0
  · have h2 : t w = 2 := by omega
    exact Or.inr ⟨h2, hwE w hw_odd hwy h2⟩

/-- **Main Theorem (`pTree_of_evenVerts_card_five_of_good_VE` — 28 / 34 Topologies, ALL `n`, ALL `Δ`):**
For EVERY 2-connected finite simple graph `B` (ALL orders `n`, ALL maximum degrees `Δ`) with
`|V_E(B)| = 5` and `IsGoodG5EvenSubgraph B` (covering 28 / 34 five-vertex topologies, including ALL
10 forests, ALL 8 leaf topologies incl. `K₃ ⊔ K₂`, ALL triangle-free `B[V_E(B)]`, ALL connected
`Δ(B[V_E(B)]) ≤ 3` graphs, `Diamond ⊔ K₁`, `K₄ ⊔ K₁`, `K_{2,3}`, `F₄`, and `W₄`), **`PTree B`** holds
100% unconditionally! -/
theorem pTree_of_evenVerts_card_five_of_good_VE {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (hgood : IsGoodG5EvenSubgraph B) :
    PTree B := by
  classical
  have hodd : Odd (Fintype.card W) := odd_card_of_evenVerts_card_five B hg5
  intro y t ht
  by_cases hcorner : 9 ≤ Fintype.card W ∧
      Odd (B.degree y) ∧
      (∀ v : W, Even (B.degree v) → ¬ B.Adj y v) ∧
      (∀ v : W, Even (B.degree v) → t v = 0) ∧
      (∀ w : W, Odd (B.degree w) → w ≠ y → t w = 0 ∨ (t w = 2 ∧ ∀ v : W, Even (B.degree v) → ¬ B.Adj w v))
  · rcases hcorner with ⟨_, hy_odd, hy_noE, ht_ev0, _⟩
    have hlen_close : ∀ L : List (PathPiece B),
        IsPathListDecomp B L → L.length ≤ Fintype.card W / 2 →
        ∃ L' : List (PathPiece B),
          IsPathListDecomp B L' ∧
          (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v)) + 1 ≤ Fintype.card W ∧
          endCount L' y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v) ≤ Fintype.card W + 1 := by
      intro L hdec hlen
      have h2le : 2 * L.length ≤ Fintype.card W - 1 := by rcases hodd with ⟨k, hk⟩; omega
      exact ⟨L, pTree_at_card5_of_len_le_half B y hy_odd t ht ht_ev0 hdec h2le⟩
    rcases hgood with hfor | hred | hleaf | hdeg3
    · -- 1. `IsEvenForest B`: `pyber_1996_clean`!
      obtain ⟨L, hcl, hlen⟩ := pyber_1996_clean B hfor
      exact hlen_close L hcl.1 hlen
    · -- 2. `IsDeg2Reducible (evenSubgraph B)`: `C1TriFreeUncond.uncond_clean_gallai_of_reducible_GE`!
      obtain ⟨L, hcl, hlen⟩ := uncond_clean_gallai_of_reducible_GE B hred
      exact hlen_close L hcl.1 hlen
    · -- 3. Leaf in `B[V_E(B)]`: `T2DAllG5OddBase.decomp_card5_at_odd_of_leaf_in_VE`!
      rcases hleaf with ⟨v₄, hv4VE, hv4_deg1⟩
      obtain ⟨v₅, hv5_eq⟩ := Finset.card_eq_one.mp hv4_deg1
      have hv5_m : v₅ ∈ (C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj v₄ w) := by rw [hv5_eq]; simp
      have hv4_ev : Even (B.degree v₄) := (Finset.mem_filter.mp hv4VE).2
      have hv5_ev : Even (B.degree v₅) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv5_m).1).2
      have h45 : B.Adj v₄ v₅ := (Finset.mem_filter.mp hv5_m).2
      have hleaf_u : ∀ z : W, Even (B.degree z) → B.Adj v₄ z → z = v₅ := fun z hz h4z => by
        have hm : z ∈ (C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj v₄ w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, h4z⟩
        rw [hv5_eq, Finset.mem_singleton] at hm; exact hm
      obtain ⟨L, hdec, hey, hodd_ec, hVE_sum⟩ :=
        decomp_card5_at_odd_of_leaf_in_VE B h2c hg5 hy_odd hy_noE hv4_ev hv5_ev h45 hleaf_u
      exact ⟨L, pTree_at_card5_of_odd_decomp B hg5 y hy_odd t ht ht_ev0 hy_odd (Or.inl rfl)
        hdec hey hodd_ec hVE_sum⟩
    · -- 4. Degree-3 vertex in `B[V_E(B)]` with `≤ 1` exception: `clean_odd_g5_of_deg3_exc1`!
      rcases hdeg3 with ⟨a, haVE, ha3, b_exc, hbexc_m, hgood3⟩
      let N := (C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj a w)
      obtain ⟨b, c, d, hbc, hbd, hcd, hN_eq⟩ := Finset.card_eq_three.mp ha3
      change N = {b, c, d} at hN_eq
      have hbN : b ∈ N := by rw [hN_eq]; simp
      have hcN : c ∈ N := by rw [hN_eq]; simp
      have hdN : d ∈ N := by rw [hN_eq]; simp
      have hab : B.Adj a b := (Finset.mem_filter.mp hbN).2
      have hac : B.Adj a c := (Finset.mem_filter.mp hcN).2
      have had : B.Adj a d := (Finset.mem_filter.mp hdN).2
      have hbVE : b ∈ C1OrderedEvenMatching.evenVerts B := (Finset.mem_filter.mp hbN).1
      have hcVE : c ∈ C1OrderedEvenMatching.evenVerts B := (Finset.mem_filter.mp hcN).1
      have hdVE : d ∈ C1OrderedEvenMatching.evenVerts B := (Finset.mem_filter.mp hdN).1
      let Eset := ((((C1OrderedEvenMatching.evenVerts B).erase a).erase b).erase c).erase d
      have hE1 : Eset.card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.ne.symm, hdVE⟩⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.ne.symm, hcVE⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hbVE⟩),
          Finset.card_erase_of_mem haVE, hg5]
      obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hE1
      have heE : e ∈ Eset := by rw [he_eq]; simp
      have hed : e ≠ d := (Finset.mem_erase.mp heE).1
      have hec : e ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).1
      have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).1
      have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).2).1
      have heVE : e ∈ C1OrderedEvenMatching.evenVerts B :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp heE).2).2).2).2
      have hVE_eq : C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e} := by
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          by_cases h1 : u = a; exact Or.inl h1
          by_cases h2 : u = b; exact Or.inr (Or.inl h2)
          by_cases h3 : u = c; exact Or.inr (Or.inr (Or.inl h3))
          by_cases h4 : u = d; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          have huE : u ∈ Eset := Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩⟩⟩
          rw [he_eq, Finset.mem_singleton] at huE; exact Or.inr (Or.inr (Or.inr (Or.inr huE)))
        · rintro (rfl | rfl | rfl | rfl | rfl); exact haVE; exact hbVE; exact hcVE; exact hdVE; exact heVE
      have hnot_ae : ¬ B.Adj a e := by
        intro hae_adj
        have hm : e ∈ N := Finset.mem_filter.mpr ⟨heVE, hae_adj⟩
        rw [hN_eq] at hm; simp [heb, hec, hed] at hm
      have hbexc_mem' : b_exc ∈ ({b, c, d} : Finset W) := by rw [← hN_eq]; exact hbexc_m
      have hgood' : ∀ x ∈ ({b, c, d} : Finset W), x ≠ b_exc →
          ∃ w ∈ (({b, c, d} : Finset W).erase x ∪ {e}), ¬ B.Adj x w := by
        intro x hx hxb
        have hxN : x ∈ N := by rw [hN_eq]; exact hx
        obtain ⟨w, hw, hnot⟩ := hgood3 x hxN hxb
        refine ⟨w, ?_, hnot⟩
        simp only [Finset.mem_erase] at hw
        have hwVE : w ∈ ({a, b, c, d, e} : Finset W) := hVE_eq ▸ hw.2.2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase] at hwVE ⊢
        rcases hwVE with rfl | rfl | rfl | rfl | rfl
        · exact (hw.2.1 rfl).elim
        · exact Or.inl ⟨hw.1, Or.inl rfl⟩
        · exact Or.inl ⟨hw.1, Or.inr (Or.inl rfl)⟩
        · exact Or.inl ⟨hw.1, Or.inr (Or.inr rfl)⟩
        · exact Or.inr rfl
      obtain ⟨L, hcl, hlen⟩ := clean_odd_g5_of_deg3_exc1 B hea.symm hbc hbd heb.symm hcd hec.symm hed.symm
        hVE_eq hab hac had hnot_ae hbexc_mem' hgood'
      exact hlen_close L hcl.1 hlen
  · exact pTree_at_card5_except_N0 B h2c hg5 y t ht hcorner

/-- **Corollary 1 (`pTree_of_evenVerts_card_five_of_maxDeg_le_three_not_K3_2K1`):**
Unconditional `PTree B` (ALL `n`, ALL `Δ`) for every 2-connected `|V_E(B)| = 5` block with
`Δ(B[V_E(B)]) ≤ 3` whose induced even subgraph is not `K₃ ⊔ 2K₁`! -/
theorem pTree_of_evenVerts_card_five_of_maxDeg_le_three_not_K3_2K1 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (hmax3 : ∀ v ∈ C1OrderedEvenMatching.evenVerts B,
      ((C1OrderedEvenMatching.evenVerts B).filter (fun w => B.Adj v w)).card ≤ 3)
    (hnot_K3_2K1 : ¬ (∃ a b c d e : W,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e} ∧
      B.Adj a b ∧ B.Adj b c ∧ B.Adj a c ∧
      (∀ u ∈ ({a, b, c, d, e} : Finset W), ¬ B.Adj d u) ∧
      (∀ u ∈ ({a, b, c, d, e} : Finset W), ¬ B.Adj e u))) :
    PTree B :=
  pTree_of_evenVerts_card_five_of_good_VE B h2c hg5
    (isGoodG5EvenSubgraph_of_maxDeg_le_three_not_K3_2K1 B hg5 hmax3 hnot_K3_2K1)

/-- **Corollary 2 (`pTree_of_evenVerts_card_five_of_triangleFree_VE`):**
Unconditional `PTree B` (ALL `n`, ALL `Δ`) for every 2-connected `|V_E(B)| = 5` block whose
induced even subgraph `B[V_E(B)]` is triangle-free! -/
theorem pTree_of_evenVerts_card_five_of_triangleFree_VE {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (htf : IsTriangleFree (evenSubgraph B)) :
    PTree B :=
  pTree_of_evenVerts_card_five_of_good_VE B h2c hg5
    (isGoodG5EvenSubgraph_of_triangleFree B hg5 htf)

/-- **Master Snap Theorem (`pTree_of_evenVerts_card_le_five_of_good_VE` — ALL `n`, ALL `Δ`):**
Combines `T2AllG4PTree.pTree_of_evenVerts_card_le_four` (`|V_E(B)| ≤ 4`),
`T2Card7PTree.pTree_of_card_le_seven` (`|V(B)| ≤ 7`), and
`pTree_of_evenVerts_card_five_of_good_VE` (`|V_E(B)| = 5`, 28 / 34 topologies)! -/
theorem pTree_of_evenVerts_card_le_five_of_good_VE {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hle5 : (C1OrderedEvenMatching.evenVerts B).card ≤ 5)
    (hgood : (C1OrderedEvenMatching.evenVerts B).card = 5 → Fintype.card W ≤ 7 ∨ IsGoodG5EvenSubgraph B) :
    PTree B := by
  by_cases hle4 : (C1OrderedEvenMatching.evenVerts B).card ≤ 4
  · exact pTree_of_evenVerts_card_le_four B h2c hle4
  · have hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5 := by omega
    rcases hgood hg5 with h7 | hg
    · exact pTree_of_card_le_seven B h2c h7
    · exact pTree_of_evenVerts_card_five_of_good_VE B h2c hg5 hg

end Erdos583.T2DAllG5OddPTree
