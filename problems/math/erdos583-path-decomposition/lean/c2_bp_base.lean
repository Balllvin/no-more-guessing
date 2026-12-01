/-
`c2_bp_exceptions_and_c5.lean` — Coworker 2:
Complementary half to `C3BPReductions.olean` for FULL Bonamy–Perrett (2019) (`ALL Δ ≤ 5`!):
1. Arbitrary-`Δ` bonus: `no_path_touches_C5_of_triangleFree` (from `minimal_path_touching_cycle_two_chords`).
2. Exception definitions (`IsK3`, `IsK5`, `IsK5MinusE`, `IsBPException`), explicit decompositions
   for `K₃, K₅, K₅ - e, K₅ - P₃, K₅ - 2K₂, K₅ - K₃, bowtie`, `k5_minus_e_three_ends`,
   book-proof `End_Avoid` theorems (`k3_end_avoid`, `k5_end_avoid`, `k5_minus_e_end_avoid`,
   `exception_end_avoid`), and `k5_minus_e_subdiv_two_paths`.
3. Complete base case `hasPathListDecomp_card_le_five_of_not_exc` (`∀ G, |V| ≤ 5, connected, ¬exc → ≤ ⌊|V|/2⌋`).
4. `C5a` (`{2, 2, 4}` triangle) lift (`bp_C5a_lift`).
5. `C5b` (`{2, 4, 4}` triangle contraction) lift (`bp_C5b_exception_lift`, `bp_C5b_lift`).
6. `C5c` (`{4, 4, 4}` `K₅ - e` & `K₅` block) lifts (`bp_C5c_k5me_deg3_lift`, `bp_C5c_k5me_deg5_lift`,
   `bp_C5c_k5_one_exit_lift`, `bp_C5c_k5_shared_exit_lift`, `bp_C5c_k5_two_exits_nonadj_lift`,
   `bp_C5c_k5_two_exits_adj_lift`).
-/

import C2FourRegClose
import C5PyberClean

set_option linter.style.moduleDocstring false
set_option maxHeartbeats 400000

namespace Erdos583.C2BPExceptionsAndC5

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C3CycleKill
open Erdos583.C1LocalPivot
open Erdos583.C2FourRegTri244
open Erdos583.C2FourRegClose
open Erdos583.C3Deg2Inline
open Erdos583.C6LovaszFull
open Erdos583.C6LovaszExtremal
open Erdos583.C5PyberClean

/-! ## 1. Arbitrary-`Δ` Bonus: No Path Touches a 5-Cycle in Any Triangle-Free Graph -/

/-- **No Path Touches a 5-Cycle in Any Triangle-Free Graph (Arbitrary `Δ`!):**
In ANY triangle-free simple graph `G` and ANY `IsMinCycleDecomp G B D`, NO path `P ∈ D` can
share a vertex with ANY 5-cycle `C ∈ D` (`C.walk.length = 5`)!
(Immediate corollary of `C2FourRegClose.minimal_path_touching_cycle_two_chords`: every chord of
a 5-cycle forms a triangle with two consecutive cycle edges!) -/
theorem no_path_touches_C5_of_triangleFree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬G.Adj a c)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hC5 : C.walk.length = 5)
    (hhit : ∃ u ∈ P.walk.support, u ∈ C.walk.support) :
    False := by
  obtain ⟨w, y, _, _, hwC, hyC, _, _, heP, hnotC, _, _, _⟩ :=
    minimal_path_touching_cycle_two_chords hmin hij hi hj hhit
  have hwy : G.Adj w y := Walk.adj_of_mem_edges P.walk heP
  -- Destructure `C.walk` of length 5 into `[a, b, c, d, e, a]`
  cases hCw : C.walk with
  | nil => rw [hCw] at hC5; simp at hC5
  | @cons _ b _ hab w1 =>
    cases w1 with
    | nil => rw [hCw] at hC5; simp at hC5
    | @cons _ c _ hbc w2 =>
      cases w2 with
      | nil => rw [hCw] at hC5; simp at hC5
      | @cons _ d _ hcd w3 =>
        cases w3 with
        | nil => rw [hCw] at hC5; simp at hC5
        | @cons _ e _ hde w4 =>
          cases w4 with
          | nil => rw [hCw] at hC5; simp at hC5
          | @cons _ a' _ hea w5 =>
            cases w5 with
            | cons _ _ => rw [hCw] at hC5; simp at hC5
            | nil =>
              rw [hCw] at hwC hyC hnotC
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hwC hyC
              simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                List.not_mem_nil, or_false, not_or] at hnotC
              rcases hnotC with ⟨hn1, hn2, hn3, hn4, hn5⟩
              -- Every non-cycle pair `{w, y}` on the 5-cycle is at distance 2, creating a triangle!
              rcases hwC with rfl | rfl | rfl | rfl | rfl | rfl <;>
              rcases hyC with rfl | rfl | rfl | rfl | rfl | rfl
              all_goals
                first
                | exact hwy.ne rfl
                | exact hn1 rfl | exact hn1 Sym2.eq_swap
                | exact hn2 rfl | exact hn2 Sym2.eq_swap
                | exact hn3 rfl | exact hn3 Sym2.eq_swap
                | exact hn4 rfl | exact hn4 Sym2.eq_swap
                | exact hn5 rfl | exact hn5 Sym2.eq_swap
                | exact htf _ _ _ hab hbc hwy | exact htf _ _ _ hab hbc hwy.symm
                | exact htf _ _ _ hbc hcd hwy | exact htf _ _ _ hbc hcd hwy.symm
                | exact htf _ _ _ hcd hde hwy | exact htf _ _ _ hcd hde hwy.symm
                | exact htf _ _ _ hde hea hwy | exact htf _ _ _ hde hea hwy.symm
                | exact htf _ _ _ hea hab hwy | exact htf _ _ _ hea hab hwy.symm

/-! ## 2. Exception Predicates, Base Decompositions, `End_Avoid`, and Subdivided `K₅ - e` -/

/-- `G` is the complete graph `K₃`. -/
def IsK3 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 3 ∧ ∀ u v : V, u ≠ v → G.Adj u v

/-- `G` is the complete graph `K₅`. -/
def IsK5 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 5 ∧ ∀ u v : V, u ≠ v → G.Adj u v

/-- `G` is `K₅ - e` (5 vertices, missing exactly one edge `s(x, y)`). -/
def IsK5MinusE {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 5 ∧ ∃ x y : V, x ≠ y ∧ ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(x, y)

/-- The three Bonamy–Perrett (2019) strong-floor exceptions `{K₃, K₅, K₅ - e}`. -/
def IsBPException {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsK3 G ∨ IsK5 G ∨ IsK5MinusE G

/-- Helper: extract 3 pairwise distinct vertices exhausting a 3-element `Fintype`, starting from `a`. -/
private lemma exists_three_verts_from {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 3) (a : V) :
    ∃ b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x : V, x = a ∨ x = b ∨ x = c := by
  have h1 : ({a} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_singleton, Finset.card_univ, hcard]; omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  have hab : a ≠ b := fun h => hb (Finset.mem_singleton.mpr h.symm)
  have h2 : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair hab, Finset.card_univ, hcard]; omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hac : a ≠ c := fun h => hc.1 h.symm
  have hbc : b ≠ c := fun h => hc.2 h.symm
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have huniv : ({a, b, c} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard3, hcard])
  refine ⟨b, c, hab, hac, hbc, fun x => ?_⟩
  have hx : x ∈ ({a, b, c} : Finset V) := huniv ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

/-- Helper: extract 3 remaining distinct vertices from a 5-element `Fintype` given 2 distinct `x, y`. -/
private lemma exists_five_verts_from_two {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 5) {x y : V} (hxy : x ≠ y) :
    ∃ u v w : V,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ w ≠ x ∧ w ≠ y ∧
      ∀ z : V, z = x ∨ z = y ∨ z = u ∨ z = v ∨ z = w := by
  have h1 : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair hxy, Finset.card_univ, hcard]; omega
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  have hux : u ≠ x := hu.1
  have huy : u ≠ y := hu.2
  have h2 : ({x, y, u} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
      Finset.card_univ, hcard]
    · omega
    · simp [huy.symm]
    · simp [hxy, hux.symm]
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  have hvx : v ≠ x := hv.1
  have hvy : v ≠ y := hv.2.1
  have hvu : v ≠ u := hv.2.2
  have h3 : ({x, y, u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hvu.symm,
      Finset.card_univ, hcard]
    · omega
    · simp [huy.symm, hvy.symm]
    · simp [hxy, hux.symm, hvx.symm]
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  have hwx : w ≠ x := hw.1
  have hwy : w ≠ y := hw.2.1
  have hwu : w ≠ u := hw.2.2.1
  have hwv : w ≠ v := hw.2.2.2
  have hcard5 : ({x, y, u, v, w} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
    · simp [hvu.symm, hwu.symm]
    · simp [huy.symm, hvy.symm, hwy.symm]
    · simp [hxy, hux.symm, hvx.symm, hwx.symm]
  have huniv : ({x, y, u, v, w} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard5, hcard])
  refine ⟨u, v, w, hvu.symm, hwu.symm, hwv.symm, hux, huy, hvx, hvy, hwx, hwy, fun z => ?_⟩
  have hz : z ∈ ({x, y, u, v, w} : Finset V) := huniv ▸ Finset.mem_univ z
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hz

/-- Fast helper for `Sym2` inequality without `simp` bloat. -/
private lemma sym2_ne {V : Type*} {a b c d : V}
    (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
  · rcases h1 with h1 | h1; exact h1 l; exact h1 r
  · rcases h2 with h2 | h2; exact h2 l; exact h2 r

/-- **Universal 2-Path Decomposition of `K₅ - P₃`:**
Given 5 pairwise distinct vertices `a, c, d, u, v` covering `V` such that `G.edgeSet` consists of
all pairs except `{s(a, c), s(c, d)}`, `G` decomposes into TWO explicit 4-edge simple paths
`P₁ = [a, d, u, v, c]` and `P₂ = [c, u, a, v, d]`! -/
theorem hasPathListDecomp_k5_minus_P3 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {a c d u v : V}
    (hac : a ≠ c) (had : a ≠ d) (hau : a ≠ u) (hav : a ≠ v)
    (hcd : c ≠ d) (hcu : c ≠ u) (hcv : c ≠ v)
    (hdu : d ≠ u) (hdv : d ≠ v) (huv : u ≠ v)
    (hall : ∀ z : V, z = a ∨ z = c ∨ z = d ∨ z = u ∨ z = v)
    (hadj : ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s(a, c) ∧ s(x, y) ≠ s(c, d)) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  have h_ad : G.Adj a d := (hadj _ _).mpr ⟨had, sym2_ne (Or.inr hcd.symm) (Or.inl hac), sym2_ne (Or.inl hac) (Or.inl had)⟩
  have h_du : G.Adj d u := (hadj _ _).mpr ⟨hdu, sym2_ne (Or.inl had.symm) (Or.inl hcd.symm), sym2_ne (Or.inl hcd.symm) (Or.inr hcu.symm)⟩
  have h_uv : G.Adj u v := (hadj _ _).mpr ⟨huv, sym2_ne (Or.inl hau.symm) (Or.inl hcu.symm), sym2_ne (Or.inl hcu.symm) (Or.inl hdu.symm)⟩
  have h_vc : G.Adj v c := (hadj _ _).mpr ⟨hcv.symm, sym2_ne (Or.inl hav.symm) (Or.inl hcv.symm), sym2_ne (Or.inl hcv.symm) (Or.inl hdv.symm)⟩
  have h_cu : G.Adj c u := (hadj _ _).mpr ⟨hcu, sym2_ne (Or.inl hac.symm) (Or.inr hau.symm), sym2_ne (Or.inr hdu.symm) (Or.inl hcd)⟩
  have h_ua : G.Adj u a := (hadj _ _).mpr ⟨hau.symm, sym2_ne (Or.inl hau.symm) (Or.inl hcu.symm), sym2_ne (Or.inl hcu.symm) (Or.inl hdu.symm)⟩
  have h_av : G.Adj a v := (hadj _ _).mpr ⟨hav, sym2_ne (Or.inr hcv.symm) (Or.inl hac), sym2_ne (Or.inl hac) (Or.inl had)⟩
  have h_vd : G.Adj v d := (hadj _ _).mpr ⟨hdv.symm, sym2_ne (Or.inl hav.symm) (Or.inl hcv.symm), sym2_ne (Or.inl hcv.symm) (Or.inl hdv.symm)⟩
  let P₁ : PathPiece G := ⟨a, c,
    Walk.cons h_ad (Walk.cons h_du (Walk.cons h_uv (Walk.cons h_vc Walk.nil))),
    by rw [Walk.isPath_def]; simp [had, hau, hav, hac, hdu, hdv, hcd.symm, huv, hcu.symm, hcv.symm], hac⟩
  let P₂ : PathPiece G := ⟨c, d,
    Walk.cons h_cu (Walk.cons h_ua (Walk.cons h_av (Walk.cons h_vd Walk.nil))),
    by rw [Walk.isPath_def]; simp [hcu, hac.symm, hcv, hcd, hau.symm, huv, hdu.symm, hav, had, hdv.symm], hcd⟩
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h <;>
    simp only [Sym2.eq_iff] at h <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first
      | exact hac h1 | exact hac h2 | exact hac h1.symm | exact hac h2.symm
      | exact had h1 | exact had h2 | exact had h1.symm | exact had h2.symm
      | exact hau h1 | exact hau h2 | exact hau h1.symm | exact hau h2.symm
      | exact hav h1 | exact hav h2 | exact hav h1.symm | exact hav h2.symm
      | exact hcd h1 | exact hcd h2 | exact hcd h1.symm | exact hcd h2.symm
      | exact hcu h1 | exact hcu h2 | exact hcu h1.symm | exact hcu h2.symm
      | exact hcv h1 | exact hcv h2 | exact hcv h1.symm | exact hcv h2.symm
      | exact hdu h1 | exact hdu h2 | exact hdu h1.symm | exact hdu h2.symm
      | exact hdv h1 | exact hdv h2 | exact hdv h1.symm | exact hdv h2.symm
      | exact huv h1 | exact huv h2 | exact huv h1.symm
  have hcov : edgeUnion [P₁, P₂] = G.edgeSet := by
    ext e
    constructor
    · intro he
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨Q, rfl | rfl, hQ⟩
      · exact P₁.walk.toSubgraph.edgeSet_subset hQ
      · exact P₂.walk.toSubgraph.edgeSet_subset hQ
    · induction e using Sym2.ind with | _ x y =>
      intro hxy
      obtain ⟨hne, h1, h2⟩ := (hadj x y).mp hxy
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(x, y) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(x, y) ∈ P₂.walk.toSubgraph.edgeSet := by
        simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall x with rfl | rfl | rfl | rfl | rfl <;>
        rcases hall y with rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl hne
          | exact absurd rfl h1 | exact absurd Sym2.eq_swap h1
          | exact absurd rfl h2 | exact absurd Sym2.eq_swap h2
          | (left; simp; done)
          | (right; simp)
      rcases hor with hP1 | hP2
      · exact ⟨P₁, Or.inl rfl, hP1⟩
      · exact ⟨P₂, Or.inr rfl, hP2⟩
  refine ⟨[P₁, P₂], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hdisj, List.pairwise_singleton _ _⟩

/-- **Universal 2-Path Decomposition of `K₅ - 2K₂`:**
Given 5 pairwise distinct vertices `a, b, c, x, y` covering `V` such that `G.edgeSet` consists of
all pairs except `{s(a, b), s(x, y)}`, `G` decomposes into TWO explicit 4-edge simple paths
`P₁ = [a, c, x, b, y]` and `P₂ = [b, c, y, a, x]`! -/
theorem hasPathListDecomp_k5_minus_2K2 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {a b c x y : V}
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hay : a ≠ y)
    (hbc : b ≠ c) (hbx : b ≠ x) (hby : b ≠ y)
    (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y)
    (hall : ∀ z : V, z = a ∨ z = b ∨ z = c ∨ z = x ∨ z = y)
    (hadj : ∀ p q : V, G.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(a, b) ∧ s(p, q) ≠ s(x, y)) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  have h_ac : G.Adj a c := (hadj _ _).mpr ⟨hac, sym2_ne (Or.inr hbc.symm) (Or.inl hab), sym2_ne (Or.inl hax) (Or.inl hay)⟩
  have h_cx : G.Adj c x := (hadj _ _).mpr ⟨hcx, sym2_ne (Or.inl hac.symm) (Or.inl hbc.symm), sym2_ne (Or.inl hcx) (Or.inl hcy)⟩
  have h_xb : G.Adj x b := (hadj _ _).mpr ⟨hbx.symm, sym2_ne (Or.inl hax.symm) (Or.inl hbx.symm), sym2_ne (Or.inr hby) (Or.inl hxy)⟩
  have h_by : G.Adj b y := (hadj _ _).mpr ⟨hby, sym2_ne (Or.inl hab.symm) (Or.inr hay.symm), sym2_ne (Or.inl hbx) (Or.inl hby)⟩
  have h_bc : G.Adj b c := (hadj _ _).mpr ⟨hbc, sym2_ne (Or.inl hab.symm) (Or.inr hac.symm), sym2_ne (Or.inl hbx) (Or.inl hby)⟩
  have h_cy : G.Adj c y := (hadj _ _).mpr ⟨hcy, sym2_ne (Or.inl hac.symm) (Or.inl hbc.symm), sym2_ne (Or.inl hcx) (Or.inl hcy)⟩
  have h_ya : G.Adj y a := (hadj _ _).mpr ⟨hay.symm, sym2_ne (Or.inl hay.symm) (Or.inl hby.symm), sym2_ne (Or.inl hxy.symm) (Or.inr hax)⟩
  have h_ax : G.Adj a x := (hadj _ _).mpr ⟨hax, sym2_ne (Or.inr hbx.symm) (Or.inl hab), sym2_ne (Or.inl hax) (Or.inl hay)⟩
  let P₁ : PathPiece G := ⟨a, y,
    Walk.cons h_ac (Walk.cons h_cx (Walk.cons h_xb (Walk.cons h_by Walk.nil))),
    by rw [Walk.isPath_def]; simp [hac, hax, hab, hay, hcx, hbc.symm, hcy, hbx.symm, hxy, hby], hay⟩
  let P₂ : PathPiece G := ⟨b, x,
    Walk.cons h_bc (Walk.cons h_cy (Walk.cons h_ya (Walk.cons h_ax Walk.nil))),
    by rw [Walk.isPath_def]; simp [hbc, hby, hab.symm, hbx, hcy, hac.symm, hcx, hay.symm, hxy.symm, hax], hbx⟩
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h <;>
    simp only [Sym2.eq_iff] at h <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first
      | exact hab h1 | exact hab h2 | exact hab h1.symm | exact hab h2.symm
      | exact hac h1 | exact hac h2 | exact hac h1.symm | exact hac h2.symm
      | exact hax h1 | exact hax h2 | exact hax h1.symm | exact hax h2.symm
      | exact hay h1 | exact hay h2 | exact hay h1.symm | exact hay h2.symm
      | exact hbc h1 | exact hbc h2 | exact hbc h1.symm | exact hbc h2.symm
      | exact hbx h1 | exact hbx h2 | exact hbx h1.symm | exact hbx h2.symm
      | exact hby h1 | exact hby h2 | exact hby h1.symm | exact hby h2.symm
      | exact hcx h1 | exact hcx h2 | exact hcx h1.symm | exact hcx h2.symm
      | exact hcy h1 | exact hcy h2 | exact hcy h1.symm | exact hcy h2.symm
      | exact hxy h1 | exact hxy h2
  have hcov : edgeUnion [P₁, P₂] = G.edgeSet := by
    ext e
    constructor
    · intro he
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨Q, rfl | rfl, hQ⟩
      · exact P₁.walk.toSubgraph.edgeSet_subset hQ
      · exact P₂.walk.toSubgraph.edgeSet_subset hQ
    · induction e using Sym2.ind with | _ p q =>
      intro hpq
      obtain ⟨hne, h1, h2⟩ := (hadj p q).mp hpq
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(p, q) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(p, q) ∈ P₂.walk.toSubgraph.edgeSet := by
        simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall p with rfl | rfl | rfl | rfl | rfl <;>
        rcases hall q with rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl hne
          | exact absurd rfl h1 | exact absurd Sym2.eq_swap h1
          | exact absurd rfl h2 | exact absurd Sym2.eq_swap h2
          | (left; simp; done)
          | (right; simp)
      rcases hor with hP1 | hP2
      · exact ⟨P₁, Or.inl rfl, hP1⟩
      · exact ⟨P₂, Or.inr rfl, hP2⟩
  refine ⟨[P₁, P₂], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hdisj, List.pairwise_singleton _ _⟩

/-- **Book-Proof `End_Avoid` on `K₃`:**
For any `a : V`, any `av_v` (`|av_v| ≤ 1`, `a ∉ av_v`), and any `av_e` not incident to `a`,
`K₃` decomposes into 2 paths `[P, Q]` with `P.fst = a`, `P` avoiding `av_v` and `av_e`! -/
theorem k3_end_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hK3 : IsK3 G)
    (a : V) (av_v : Finset V) (hav_v_card : av_v.card ≤ 1) (ha_not : a ∉ av_v)
    (av_e : Finset (Sym2 V)) (hav_e_not : ∀ e ∈ av_e, a ∉ e) :
    ∃ (P : PathPiece G) (L : List (PathPiece G)),
      IsPathListDecomp G (P :: L) ∧ L.length ≤ 1 ∧
      P.fst = a ∧
      (∀ b ∈ av_v, b ∉ P.walk.support) ∧
      (∀ e ∈ av_e, e ∉ P.walk.edges) := by
  obtain ⟨b, c, hab, hac, hbc, hall⟩ := exists_three_verts_from hK3.1 a
  -- Pick `c' ∈ {b, c}` outside `av_v` (possible since `|{b, c}| = 2 > 1 ≥ av_v.card`)
  have hlt : av_v.card < ({b, c} : Finset V).card := by rw [Finset.card_pair hbc]; omega
  obtain ⟨c', hc'_mem, hc'_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  -- Let `b'` be the other vertex of `{b, c}`
  have hswap : ∃ b' : V, a ≠ b' ∧ a ≠ c' ∧ b' ≠ c' ∧ ∀ x : V, x = a ∨ x = b' ∨ x = c' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'_mem
    rcases hc'_mem with rfl | rfl
    · exact ⟨c, hac, hab, hbc.symm, fun x => by rcases hall x with rfl | rfl | rfl <;> tauto⟩
    · exact ⟨b, hab, hac, hbc, hall⟩
  obtain ⟨b', hab', hac', hb'c', hall'⟩ := hswap
  have h_ac' : G.Adj a c' := hK3.2 a c' hac'
  have h_ab' : G.Adj a b' := hK3.2 a b' hab'
  have h_b'c' : G.Adj b' c' := hK3.2 b' c' hb'c'
  let P : PathPiece G := ⟨a, c', Walk.cons h_ac' Walk.nil,
    by rw [Walk.isPath_def]; simp [hac'], hac'⟩
  let Q : PathPiece G := ⟨a, c', Walk.cons h_ab' (Walk.cons h_b'c' Walk.nil),
    by rw [Walk.isPath_def]; simp [hab', hac', hb'c'], hac'⟩
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e h1 h2
    simp only [P, Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rw [h1] at h2
    rcases h2 with h | h <;> simp only [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hb'c' h2.symm
    · exact hab' h1
    · exact hab' h1
    · exact hac' h1
  have hcov : edgeUnion [P, Q] = G.edgeSet := by
    ext e
    constructor
    · intro he
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨R, rfl | rfl, hR⟩
      · exact P.walk.toSubgraph.edgeSet_subset hR
      · exact Q.walk.toSubgraph.edgeSet_subset hR
    · induction e using Sym2.ind with | _ x y =>
      intro hxy
      have hne : x ≠ y := hxy.ne
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(x, y) ∈ P.walk.toSubgraph.edgeSet ∨ s(x, y) ∈ Q.walk.toSubgraph.edgeSet := by
        simp only [P, Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall' x with rfl | rfl | rfl <;> rcases hall' y with rfl | rfl | rfl
        all_goals first | exact absurd rfl hne | (left; simp; done) | (right; simp)
      rcases hor with hP | hQ
      · exact ⟨P, Or.inl rfl, hP⟩
      · exact ⟨Q, Or.inr rfl, hQ⟩
  refine ⟨P, [Q], ⟨?_, hcov⟩, by simp, rfl, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    exact ⟨fun R hR => by rw [List.mem_singleton.mp hR]; exact hdisj, List.pairwise_singleton _ _⟩
  · intro z hz hzP
    simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzP
    rcases hzP with rfl | rfl
    · exact ha_not hz
    · exact hc'_not hz
  · intro e he heP
    simp only [P, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at heP
    exact hav_e_not e he (by rw [heP]; exact Sym2.mem_mk_left a c')

/-- **Book-Proof `End_Avoid` on `K₅` (3-Disjoint-2-Edge-Path Pigeonhole!):**
Works EVEN IF edges in `av_e` are incident to `a` (for ANY `|av_v| ≤ 1`, `a ∉ av_v`, `|av_e| ≤ 2`)! -/
theorem k5_end_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hK5 : IsK5 G)
    (a : V) (av_v : Finset V) (hav_v_card : av_v.card ≤ 1) (ha_not : a ∉ av_v)
    (av_e : Finset (Sym2 V)) (hav_e_card : av_e.card ≤ 2) :
    ∃ (P : PathPiece G) (L : List (PathPiece G)),
      IsPathListDecomp G (P :: L) ∧ L.length ≤ 2 ∧
      P.fst = a ∧
      (∀ b ∈ av_v, b ∉ P.walk.support) ∧
      (∀ e ∈ av_e, e ∉ P.walk.edges) := by
  classical
  -- Pick `b_out ≠ a` covering `av_v` (if `av_v = {b}`, take `b`; else any vertex `≠ a`)
  have hex_bout : ∃ b_out : V, b_out ≠ a ∧ ∀ z ∈ av_v, z = b_out := by
    by_cases hempty : av_v = ∅
    · have hlt : ({a} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_singleton, Finset.card_univ, hK5.1]; omega
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨b, fun h => hb (Finset.mem_singleton.mpr h), fun z hz => by simp [hempty] at hz⟩
    · have hcard1 : av_v.card = 1 := by
        have hpos : 0 < av_v.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
        omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
      exact ⟨b, fun h => ha_not (by rw [hb, h]; exact Finset.mem_singleton_self _),
        fun z hz => by rw [hb, Finset.mem_singleton] at hz; exact hz⟩
  obtain ⟨b_out, hb_ne_a, hav_sub⟩ := hex_bout
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, h1a, h1b, h2a, h2b, h3a, h3b, hall⟩ :=
    exists_five_verts_from_two hK5.1 hb_ne_a.symm
  -- Three PAIRWISE EDGE-DISJOINT 2-edge paths starting at `a` inside `{a, x₁, x₂, x₃}`:
  -- `A₁ = {s(a, x₁), s(x₁, x₂)}`, `A₂ = {s(a, x₂), s(x₂, x₃)}`, `A₃ = {s(a, x₃), s(x₃, x₁)}`!
  -- Since `|av_e| ≤ 2`, by pigeonhole at least ONE of `A₁, A₂, A₃` is disjoint from `av_e`!
  have hex_good : ∃ c d u : V,
      a ≠ c ∧ a ≠ d ∧ a ≠ u ∧ c ≠ d ∧ c ≠ u ∧ d ≠ u ∧
      b_out ≠ c ∧ b_out ≠ d ∧ b_out ≠ u ∧
      (∀ z : V, z = a ∨ z = c ∨ z = d ∨ z = u ∨ z = b_out) ∧
      s(a, c) ∉ av_e ∧ s(c, d) ∉ av_e := by
    by_cases hA1 : s(a, x₁) ∉ av_e ∧ s(x₁, x₂) ∉ av_e
    · exact ⟨x₁, x₂, x₃, h1a.symm, h2a.symm, h3a.symm, h12, h13, h23, h1b.symm, h2b.symm, h3b.symm,
        fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto, hA1.1, hA1.2⟩
    · by_cases hA2 : s(a, x₂) ∉ av_e ∧ s(x₂, x₃) ∉ av_e
      · exact ⟨x₂, x₃, x₁, h2a.symm, h3a.symm, h1a.symm, h23, h12.symm, h13.symm, h2b.symm, h3b.symm, h1b.symm,
          fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto, hA2.1, hA2.2⟩
      · by_cases hA3 : s(a, x₃) ∉ av_e ∧ s(x₃, x₁) ∉ av_e
        · exact ⟨x₃, x₁, x₂, h3a.symm, h1a.symm, h2a.symm, h13.symm, h23.symm, h12, h3b.symm, h1b.symm, h2b.symm,
            fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto, hA3.1, hA3.2⟩
        · -- Contradiction: `av_e` must pick one element from each of 3 pairwise disjoint 2-element sets!
          exfalso
          have hp1 : ∃ e₁ ∈ av_e, e₁ = s(a, x₁) ∨ e₁ = s(x₁, x₂) := by
            by_cases h : s(a, x₁) ∈ av_e
            · exact ⟨s(a, x₁), h, Or.inl rfl⟩
            · exact ⟨s(x₁, x₂), by by_contra h'; exact hA1 ⟨h, h'⟩, Or.inr rfl⟩
          have hp2 : ∃ e₂ ∈ av_e, e₂ = s(a, x₂) ∨ e₂ = s(x₂, x₃) := by
            by_cases h : s(a, x₂) ∈ av_e
            · exact ⟨s(a, x₂), h, Or.inl rfl⟩
            · exact ⟨s(x₂, x₃), by by_contra h'; exact hA2 ⟨h, h'⟩, Or.inr rfl⟩
          have hp3 : ∃ e₃ ∈ av_e, e₃ = s(a, x₃) ∨ e₃ = s(x₃, x₁) := by
            by_cases h : s(a, x₃) ∈ av_e
            · exact ⟨s(a, x₃), h, Or.inl rfl⟩
            · exact ⟨s(x₃, x₁), by by_contra h'; exact hA3 ⟨h, h'⟩, Or.inr rfl⟩
          obtain ⟨e₁, he₁, h1o⟩ := hp1
          obtain ⟨e₂, he₂, h2o⟩ := hp2
          obtain ⟨e₃, he₃, h3o⟩ := hp3
          have h12e : e₁ ≠ e₂ := by
            intro heq; rw [heq] at h1o
            rcases h1o with h1 | h1 <;> rcases h2o with h2 | h2 <;>
            have h := h1.symm.trans h2 <;> simp only [Sym2.eq_iff] at h <;>
            rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
            first | exact h12 l | exact h12 r | exact h12 l.symm | exact h12 r.symm
                  | exact h13 l | exact h13 r | exact h13 l.symm | exact h13 r.symm
                  | exact h23 l | exact h23 r | exact h23 l.symm | exact h23 r.symm
                  | exact h1a l | exact h1a r
          have h13e : e₁ ≠ e₃ := by
            intro heq; rw [heq] at h1o
            rcases h1o with h1 | h1 <;> rcases h3o with h3 | h3 <;>
            have h := h1.symm.trans h3 <;> simp only [Sym2.eq_iff] at h <;>
            rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
            first | exact h12 l | exact h12 r | exact h12 l.symm | exact h12 r.symm
                  | exact h13 l | exact h13 r | exact h13 l.symm | exact h13 r.symm
                  | exact h23 l | exact h23 r | exact h23 l.symm | exact h23 r.symm
                  | exact h1a l | exact h1a r | exact h1a l.symm | exact h1a r.symm
                  | exact h2a l | exact h2a r | exact h2a l.symm | exact h2a r.symm
                  | exact h3a l | exact h3a r | exact h3a l.symm
          have h23e : e₂ ≠ e₃ := by
            intro heq; rw [heq] at h2o
            rcases h2o with h2 | h2 <;> rcases h3o with h3 | h3 <;>
            have h := h2.symm.trans h3 <;> simp only [Sym2.eq_iff] at h <;>
            rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
            first | exact h12 l | exact h12 r | exact h12 l.symm | exact h12 r.symm
                  | exact h13 l | exact h13 r | exact h13 l.symm | exact h13 r.symm
                  | exact h23 l | exact h23 r | exact h23 l.symm | exact h23 r.symm
                  | exact h1a l | exact h1a r | exact h1a l.symm | exact h1a r.symm
                  | exact h2a l | exact h2a r
          have hsub : ({e₁, e₂, e₃} : Finset (Sym2 V)) ⊆ av_e := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
          have hcard3 : ({e₁, e₂, e₃} : Finset (Sym2 V)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair h23e]; simp [h12e, h13e]
          have := Finset.card_le_card hsub
          omega
  obtain ⟨c, d, u, hac, had, hau, hcd, hcu, hdu, hbc, hbd, hbu, hall5, h_ac_av, h_cd_av⟩ := hex_good
  -- Take `P* = [a, c, d]` and decompose the remaining `K₅ - P₃` into 2 paths via `hasPathListDecomp_k5_minus_P3`!
  let P : PathPiece G := ⟨a, d, Walk.cons (hK5.2 a c hac) (Walk.cons (hK5.2 c d hcd) Walk.nil),
    by rw [Walk.isPath_def]; simp [hac, had, hcd], had⟩
  let H : SimpleGraph V := G.deleteEdges {s(a, c), s(c, d)}
  have hle : H ≤ G := deleteEdges_le _
  have hH_adj : ∀ p q : V, H.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(a, c) ∧ s(p, q) ≠ s(c, d) := by
    intro p q
    simp only [H, deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨hpq, h1, h2⟩; exact ⟨hpq.ne, h1, h2⟩
    · rintro ⟨hne, h1, h2⟩; exact ⟨hK5.2 p q hne, h1, h2⟩
  obtain ⟨L_H, ⟨hL_pd, hL_u⟩, hL_len⟩ :=
    hasPathListDecomp_k5_minus_P3 H hac had hau hb_ne_a.symm hcd hcu hbc.symm hdu hbd.symm
      hbu.symm hall5 hH_adj
  let L : List (PathPiece G) := L_H.map (mapPathPieceLe hle)
  have hL_pdG : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < L_H.length := by simpa [L] using hi
    have hj' : j < L_H.length := by simpa [L] using hj
    have hgi : L[i] = mapPathPieceLe hle L_H[i] := List.getElem_map _
    have hgj : L[j] = mapPathPieceLe hle L_H[j] := List.getElem_map _
    rw [hgi, hgj, mapPathPieceLe_edgeSet, mapPathPieceLe_edgeSet]
    exact (List.pairwise_iff_getElem.mp hL_pd) i j hi' hj' hij
  have hL_uG : edgeUnion L = H.edgeSet := by
    rw [← hL_u]
    ext e
    simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_map,
      exists_exists_and_eq_and, mapPathPieceLe_edgeSet]
  have hP_edges : P.walk.toSubgraph.edgeSet = {s(a, c), s(c, d)} := by
    ext e; simp [P, or_comm]
  have hpd_all : PairwiseEdgeDisj (P :: L) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => ?_, hL_pdG⟩
    have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ H.edgeSet := by
      rw [← hL_uG]; intro e he; simp only [edgeUnion, Set.mem_iUnion, exists_prop]; exact ⟨Q, hQ, he⟩
    refine Disjoint.mono_right hQ_sub ?_
    rw [hP_edges, Set.disjoint_left]
    intro e heP heH
    rw [edgeSet_deleteEdges] at heH
    exact heH.2 heP
  have hcov_all : edgeUnion (P :: L) = G.edgeSet := by
    ext e
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons]
    have hL_mem : (∃ Q, Q ∈ L ∧ e ∈ Q.walk.toSubgraph.edgeSet) ↔ e ∈ H.edgeSet := by
      rw [← hL_uG]; simp [edgeUnion]
    constructor
    · rintro ⟨Q, rfl | hQL, heQ⟩
      · exact P.walk.toSubgraph.edgeSet_subset heQ
      · exact edgeSet_mono hle (hL_mem.mp ⟨Q, hQL, heQ⟩)
    · intro heG
      by_cases heP : e ∈ P.walk.toSubgraph.edgeSet
      · exact ⟨P, Or.inl rfl, heP⟩
      · have heH : e ∈ H.edgeSet := by
          rw [edgeSet_deleteEdges, Set.mem_sdiff, ← hP_edges]; exact ⟨heG, heP⟩
        obtain ⟨Q, hQL, heQ⟩ := hL_mem.mpr heH
        exact ⟨Q, Or.inr hQL, heQ⟩
  refine ⟨P, L, ⟨hpd_all, hcov_all⟩, by simp [L, hL_len], rfl, ?_, ?_⟩
  · intro z hz hzP
    have hzb : z = b_out := hav_sub z hz
    subst hzb
    simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzP
    rcases hzP with h | h | h
    · exact hb_ne_a h
    · exact hbc h
    · exact hbd h
  · intro e he heP
    simp only [P, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at heP
    rcases heP with rfl | rfl
    · exact h_ac_av he
    · exact h_cd_av he

/-- Helper: any 5-vertex graph missing exactly 2 distinct edges (`K₅ - P₃` or `K₅ - 2K₂`)
decomposes into `≤ 2` edge-disjoint simple paths! -/
private lemma decomp_k5_minus_two_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hcard5 : Fintype.card V = 5)
    {a₁ b₁ a₂ b₂ : V} (hab1 : a₁ ≠ b₁) (hab2 : a₂ ≠ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂))
    (hadj : ∀ p q : V, H.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(a₁, b₁) ∧ s(p, q) ≠ s(a₂, b₂)) :
    ∃ L : List (PathPiece H), IsPathListDecomp H L ∧ L.length ≤ 2 := by
  -- Helper when the 2 missing edges share a vertex `c` (`s(u, c)` and `s(c, v)`):
  have hP3 : ∀ {u c v : V}, u ≠ c → c ≠ v → u ≠ v →
      (∀ p q : V, H.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(u, c) ∧ s(p, q) ≠ s(c, v)) →
      ∃ L : List (PathPiece H), IsPathListDecomp H L ∧ L.length ≤ 2 := by
    intro u c v huc hcv huv hadj'
    obtain ⟨r, s, t, hrs, hrt, hst, hru, hrc, hsu, hsc, htu, htc, hall⟩ :=
      exists_five_verts_from_two hcard5 huc
    have hv_in : v = r ∨ v = s ∨ v = t := by
      rcases hall v with h | h | h | h | h
      · exact absurd h.symm huv
      · exact absurd h.symm hcv
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases hv_in with rfl | rfl | rfl
    · exact hasPathListDecomp_k5_minus_P3 H huc huv hsu.symm htu.symm hcv hsc.symm htc.symm
        hrs hrt hst (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj'
    · exact hasPathListDecomp_k5_minus_P3 H huc huv hru.symm htu.symm hcv hrc.symm htc.symm
        hrs.symm hst hrt (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj'
    · exact hasPathListDecomp_k5_minus_P3 H huc huv hru.symm hsu.symm hcv hrc.symm hsc.symm
        hrt.symm hst.symm hrs (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj'
  by_cases h1 : a₂ = a₁
  · subst h1
    have hb12 : b₁ ≠ b₂ := fun h => hne (by rw [h])
    exact hP3 hab1.symm hab2 hb12 (fun p q => by rw [hadj, Sym2.eq_swap (a := a₂) (b := b₁)])
  · by_cases h2 : a₂ = b₁
    · subst h2
      have ha1b2 : a₁ ≠ b₂ := fun h => hne (by rw [h, Sym2.eq_swap])
      exact hP3 hab1 hab2 ha1b2 hadj
    · by_cases h3 : b₂ = a₁
      · subst h3
        have hb1a2 : b₁ ≠ a₂ := fun h => h2 h.symm
        exact hP3 hab1.symm hab2.symm hb1a2 (fun p q => by
          rw [hadj, Sym2.eq_swap (a := b₂) (b := b₁), Sym2.eq_swap (a := a₂) (b := b₂)])
      · by_cases h4 : b₂ = b₁
        · subst h4
          have ha1a2 : a₁ ≠ a₂ := fun h => h1 h.symm
          exact hP3 hab1 hab2.symm ha1a2 (fun p q => by
            rw [hadj, Sym2.eq_swap (a := a₂) (b := b₂)])
        · -- Disjoint `{a₁, b₁} ∩ {a₂, b₂} = ∅` → `K₅ - 2K₂`!
          have h4c : ({a₁, b₁, a₂, b₂} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab2]
            · simp [Ne.symm h2, Ne.symm h4]
            · simp [hab1, Ne.symm h1, Ne.symm h3]
          have hlt4 : ({a₁, b₁, a₂, b₂} : Finset V).card < (Finset.univ : Finset V).card := by
            rw [h4c, Finset.card_univ, hcard5]; omega
          obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt4
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₀
          have hza1 : z₀ ≠ a₁ := hz₀.1
          have hzb1 : z₀ ≠ b₁ := hz₀.2.1
          have hza2 : z₀ ≠ a₂ := hz₀.2.2.1
          have hzb2 : z₀ ≠ b₂ := hz₀.2.2.2
          have h5c : ({a₁, b₁, z₀, a₂, b₂} : Finset V).card = 5 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_pair hab2]
            · simp [hza2, hzb2]
            · simp [hzb1.symm, Ne.symm h2, Ne.symm h4]
            · simp [hab1, hza1.symm, Ne.symm h1, Ne.symm h3]
          have huniv : ({a₁, b₁, z₀, a₂, b₂} : Finset V) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [h5c, hcard5])
          have hall_2k2 : ∀ z : V, z = a₁ ∨ z = b₁ ∨ z = z₀ ∨ z = a₂ ∨ z = b₂ := fun z => by
            have hz : z ∈ ({a₁, b₁, z₀, a₂, b₂} : Finset V) := huniv ▸ Finset.mem_univ z
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
          exact hasPathListDecomp_k5_minus_2K2 H hab1 hza1.symm (Ne.symm h1) (Ne.symm h3)
            hzb1.symm (Ne.symm h2) (Ne.symm h4) hza2 hzb2 hab2 hall_2k2 hadj

/-- **Book-Proof `End_Avoid` on `K₅ - e` (Single-Edge `P* = [a, c]`!):**
Works WHENEVER at most 1 edge of `av_e` is incident to `a` (in particular whenever `∀ e ∈ av_e, a ∉ e`)! -/
theorem k5_minus_e_end_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hK5me : IsK5MinusE G)
    (a : V) (av_v : Finset V) (hav_v_card : av_v.card ≤ 1) (ha_not : a ∉ av_v)
    (av_e : Finset (Sym2 V)) (hav_e_inc : (av_e.filter (fun e => a ∈ e)).card ≤ 1) :
    ∃ (P : PathPiece G) (L : List (PathPiece G)),
      IsPathListDecomp G (P :: L) ∧ L.length ≤ 2 ∧
      P.fst = a ∧
      (∀ b ∈ av_v, b ∉ P.walk.support) ∧
      (∀ e ∈ av_e, e ∉ P.walk.edges) := by
  classical
  obtain ⟨hcard5, x, y, hxy, hadj⟩ := hK5me
  obtain ⟨u, v, w, huv, huw, hvw, hux, huy, hvx, hvy, hwx, hwy, hall⟩ :=
    exists_five_verts_from_two hcard5 hxy
  have hdeg_ge3 : 3 ≤ (G.neighborFinset a).card := by
    rcases hall a with rfl | rfl | rfl | rfl | rfl
    · have h3 : ({u, v, w} : Finset V) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset, hadj]
        rcases hz with rfl | rfl | rfl
        · exact ⟨hux.symm, sym2_ne (Or.inr huy) (Or.inl hxy)⟩
        · exact ⟨hvx.symm, sym2_ne (Or.inr hvy) (Or.inl hxy)⟩
        · exact ⟨hwx.symm, sym2_ne (Or.inr hwy) (Or.inl hxy)⟩
      have hc3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]; simp [huv, huw]
      exact hc3 ▸ Finset.card_le_card h3
    · have h3 : ({u, v, w} : Finset V) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset, hadj]
        rcases hz with rfl | rfl | rfl
        · exact ⟨huy.symm, sym2_ne (Or.inl hxy.symm) (Or.inr hux)⟩
        · exact ⟨hvy.symm, sym2_ne (Or.inl hxy.symm) (Or.inr hvx)⟩
        · exact ⟨hwy.symm, sym2_ne (Or.inl hxy.symm) (Or.inr hwx)⟩
      have hc3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]; simp [huv, huw]
      exact hc3 ▸ Finset.card_le_card h3
    · have h3 : ({x, y, v} : Finset V) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset, hadj]
        rcases hz with rfl | rfl | rfl
        · exact ⟨hux, sym2_ne (Or.inl hux) (Or.inl huy)⟩
        · exact ⟨huy, sym2_ne (Or.inl hux) (Or.inl huy)⟩
        · exact ⟨huv, sym2_ne (Or.inl hux) (Or.inl huy)⟩
      have hc3 : ({x, y, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hvy.symm]; simp [hxy, hvx.symm]
      exact hc3 ▸ Finset.card_le_card h3
    · have h3 : ({x, y, u} : Finset V) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset, hadj]
        rcases hz with rfl | rfl | rfl
        · exact ⟨hvx, sym2_ne (Or.inl hvx) (Or.inl hvy)⟩
        · exact ⟨hvy, sym2_ne (Or.inl hvx) (Or.inl hvy)⟩
        · exact ⟨huv.symm, sym2_ne (Or.inl hvx) (Or.inl hvy)⟩
      have hc3 : ({x, y, u} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair huy.symm]; simp [hxy, hux.symm]
      exact hc3 ▸ Finset.card_le_card h3
    · have h3 : ({x, y, u} : Finset V) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset, hadj]
        rcases hz with rfl | rfl | rfl
        · exact ⟨hwx, sym2_ne (Or.inl hwx) (Or.inl hwy)⟩
        · exact ⟨hwy, sym2_ne (Or.inl hwx) (Or.inl hwy)⟩
        · exact ⟨huw.symm, sym2_ne (Or.inl hwx) (Or.inl hwy)⟩
      have hc3 : ({x, y, u} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair huy.symm]; simp [hxy, hux.symm]
      exact hc3 ▸ Finset.card_le_card h3
  let bad_e : Finset V := (G.neighborFinset a).filter (fun z => s(a, z) ∈ av_e)
  have hbad_e_card : bad_e.card ≤ 1 := by
    have hinj : Set.InjOn (fun z : V => s(a, z)) (bad_e : Set V) := by
      intro z₁ _ z₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    have himg : bad_e.image (fun z : V => s(a, z)) ⊆ av_e.filter (fun e => a ∈ e) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hz).2, Sym2.mem_mk_left a z⟩
    have := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj] at this
    omega
  have hlt : (av_v ∪ bad_e).card < (G.neighborFinset a).card := by
    have := Finset.card_union_le av_v bad_e
    omega
  obtain ⟨c, hcN, hc_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hac_adj : G.Adj a c := (mem_neighborFinset G a c).mp hcN
  have hac_ne : a ≠ c := hac_adj.ne
  have hac_ne_xy : s(a, c) ≠ s(x, y) := ((hadj a c).mp hac_adj).2
  have hc_not_avv : c ∉ av_v := fun h => hc_good (Finset.mem_union_left _ h)
  have h_ac_not_ave : s(a, c) ∉ av_e := fun h =>
    hc_good (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcN, h⟩))
  let P : PathPiece G := ⟨a, c, Walk.cons hac_adj Walk.nil,
    by rw [Walk.isPath_def]; simp [hac_ne], hac_ne⟩
  let H : SimpleGraph V := G.deleteEdges {s(a, c)}
  have hle : H ≤ G := deleteEdges_le _
  have hH_adj : ∀ p q : V, H.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(a, c) ∧ s(p, q) ≠ s(x, y) := by
    intro p q
    simp only [H, deleteEdges_adj, Set.mem_singleton_iff, hadj]
    tauto
  obtain ⟨L_H, ⟨hL_pd, hL_u⟩, hL_len⟩ :=
    decomp_k5_minus_two_edges H hcard5 hac_ne hxy hac_ne_xy hH_adj
  let L : List (PathPiece G) := L_H.map (mapPathPieceLe hle)
  have hL_pdG : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < L_H.length := by simpa [L] using hi
    have hj' : j < L_H.length := by simpa [L] using hj
    have hgi : L[i] = mapPathPieceLe hle L_H[i] := List.getElem_map _
    have hgj : L[j] = mapPathPieceLe hle L_H[j] := List.getElem_map _
    rw [hgi, hgj, mapPathPieceLe_edgeSet, mapPathPieceLe_edgeSet]
    exact (List.pairwise_iff_getElem.mp hL_pd) i j hi' hj' hij
  have hL_uG : edgeUnion L = H.edgeSet := by
    rw [← hL_u]
    ext e
    simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_map,
      exists_exists_and_eq_and, mapPathPieceLe_edgeSet]
  have hP_edges : P.walk.toSubgraph.edgeSet = {s(a, c)} := by
    ext e; simp [P]
  have hpd_all : PairwiseEdgeDisj (P :: L) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => ?_, hL_pdG⟩
    have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ H.edgeSet := by
      rw [← hL_uG]; intro e he; simp only [edgeUnion, Set.mem_iUnion, exists_prop]; exact ⟨Q, hQ, he⟩
    refine Disjoint.mono_right hQ_sub ?_
    rw [hP_edges, Set.disjoint_left]
    intro e heP heH
    rw [edgeSet_deleteEdges] at heH
    exact heH.2 heP
  have hcov_all : edgeUnion (P :: L) = G.edgeSet := by
    ext e
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons]
    have hL_mem : (∃ Q, Q ∈ L ∧ e ∈ Q.walk.toSubgraph.edgeSet) ↔ e ∈ H.edgeSet := by
      rw [← hL_uG]; simp [edgeUnion]
    constructor
    · rintro ⟨Q, rfl | hQL, heQ⟩
      · exact P.walk.toSubgraph.edgeSet_subset heQ
      · exact edgeSet_mono hle (hL_mem.mp ⟨Q, hQL, heQ⟩)
    · intro heG
      by_cases heP : e ∈ P.walk.toSubgraph.edgeSet
      · exact ⟨P, Or.inl rfl, heP⟩
      · have heH : e ∈ H.edgeSet := by
          rw [edgeSet_deleteEdges, Set.mem_sdiff, ← hP_edges]; exact ⟨heG, heP⟩
        obtain ⟨Q, hQL, heQ⟩ := hL_mem.mpr heH
        exact ⟨Q, Or.inr hQL, heQ⟩
  refine ⟨P, L, ⟨hpd_all, hcov_all⟩, by simp [L, hL_len], rfl, ?_, ?_⟩
  · intro z hz hzP
    simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzP
    rcases hzP with rfl | rfl
    · exact ha_not hz
    · exact hc_not_avv hz
  · intro e he heP
    simp only [P, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at heP
    exact h_ac_not_ave (by rw [← heP]; exact he)

/-- **Unified `End_Avoid` on ALL Bonamy–Perrett Exceptions `{K₃, K₅, K₅ - e}`:**
For EVERY `G` with `IsBPException G`, every `a : V`, every `av_v` (`|av_v| ≤ 1`, `a ∉ av_v`), and
every `av_e` (`|av_e| ≤ 2`, `∀ e ∈ av_e, a ∉ e`), there exists a path decomposition `P :: L` of
size `≤ (Fintype.card V + 1) / 2` with `P.fst = a` avoiding `av_v` and `av_e`! -/
theorem exception_end_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hexc : IsBPException G)
    (a : V) (av_v : Finset V) (hav_v_card : av_v.card ≤ 1) (ha_not : a ∉ av_v)
    (av_e : Finset (Sym2 V)) (hav_e_card : av_e.card ≤ 2) (hav_e_not : ∀ e ∈ av_e, a ∉ e) :
    ∃ (P : PathPiece G) (L : List (PathPiece G)),
      IsPathListDecomp G (P :: L) ∧ (P :: L).length ≤ (Fintype.card V + 1) / 2 ∧
      P.fst = a ∧
      (∀ b ∈ av_v, b ∉ P.walk.support) ∧
      (∀ e ∈ av_e, e ∉ P.walk.edges) := by
  rcases hexc with hK3 | hK5 | hK5me
  · obtain ⟨P, L, hdec, hlen, hfst, hv, he⟩ := k3_end_avoid G hK3 a av_v hav_v_card ha_not av_e hav_e_not
    exact ⟨P, L, hdec, by simp [hK3.1]; omega, hfst, hv, he⟩
  · obtain ⟨P, L, hdec, hlen, hfst, hv, he⟩ := k5_end_avoid G hK5 a av_v hav_v_card ha_not av_e hav_e_card
    exact ⟨P, L, hdec, by simp [hK5.1]; omega, hfst, hv, he⟩
  · have hinc0 : (av_e.filter (fun e => a ∈ e)).card ≤ 1 := by
      have hempty : av_e.filter (fun e => a ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; exact fun e he => hav_e_not e he
      rw [hempty]; simp
    obtain ⟨P, L, hdec, hlen, hfst, hv, he⟩ :=
      k5_minus_e_end_avoid G hK5me a av_v hav_v_card ha_not av_e hinc0
    exact ⟨P, L, hdec, by simp [hK5me.1]; omega, hfst, hv, he⟩

/-- Immediate `≤ ⌈|V|/2⌉` path decompositions for all three BP exceptions `{K₃, K₅, K₅ - e}`. -/
theorem hasPathListDecomp_isBPException {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hexc : IsBPException G) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  have hpos : 0 < Fintype.card V := by
    rcases hexc with h | h | h <;> have := h.1 <;> omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨P, L, hdec, hlen, _, _, _⟩ :=
    exception_end_avoid G hexc a ∅ (by simp) (by simp) ∅ (by simp) (by simp)
  exact ⟨P :: L, hdec, hlen⟩

/-- **Three-Path Decomposition of `K₅ - e` With ALL THREE Paths Ending at `x` (and `Q₁` Avoiding `y`!):**
Used directly in `bp_C5c_k5me_deg3_lift` and `bp_C5c_k5me_deg5_lift`! -/
theorem k5_minus_e_three_ends {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {x y u v w : V}
    (hxy : x ≠ y) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hwx : w ≠ x) (hwy : w ≠ y)
    (hall : ∀ z : V, z = x ∨ z = y ∨ z = u ∨ z = v ∨ z = w)
    (hadj : ∀ p q : V, G.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(x, y)) :
    ∃ Q₁ Q₂ Q₃ : PathPiece G,
      IsPathListDecomp G [Q₁, Q₂, Q₃] ∧
      Q₁.fst = x ∧ y ∉ Q₁.walk.support ∧
      Q₂.fst = x ∧ Q₃.snd = x := by
  have h_xu : G.Adj x u := (hadj _ _).mpr ⟨hux.symm, sym2_ne (Or.inr huy) (Or.inl hxy)⟩
  have h_uv : G.Adj u v := (hadj _ _).mpr ⟨huv, sym2_ne (Or.inl hux) (Or.inl huy)⟩
  have h_vw : G.Adj v w := (hadj _ _).mpr ⟨hvw, sym2_ne (Or.inl hvx) (Or.inl hvy)⟩
  have h_xv : G.Adj x v := (hadj _ _).mpr ⟨hvx.symm, sym2_ne (Or.inr hvy) (Or.inl hxy)⟩
  have h_vy : G.Adj v y := (hadj _ _).mpr ⟨hvy, sym2_ne (Or.inl hvx) (Or.inl hvy)⟩
  have h_yu : G.Adj y u := (hadj _ _).mpr ⟨huy.symm, sym2_ne (Or.inl hxy.symm) (Or.inr hux)⟩
  have h_uw : G.Adj u w := (hadj _ _).mpr ⟨huw, sym2_ne (Or.inl hux) (Or.inl huy)⟩
  have h_yw : G.Adj y w := (hadj _ _).mpr ⟨hwy.symm, sym2_ne (Or.inl hxy.symm) (Or.inr hwx)⟩
  have h_wx : G.Adj w x := (hadj _ _).mpr ⟨hwx, sym2_ne (Or.inl hwx) (Or.inl hwy)⟩
  let Q₁ : PathPiece G := ⟨x, w,
    Walk.cons h_xu (Walk.cons h_uv (Walk.cons h_vw Walk.nil)),
    by rw [Walk.isPath_def]; simp [hux.symm, hvx.symm, hwx.symm, huv, huw, hvw], hwx.symm⟩
  let Q₂ : PathPiece G := ⟨x, w,
    Walk.cons h_xv (Walk.cons h_vy (Walk.cons h_yu (Walk.cons h_uw Walk.nil))),
    by rw [Walk.isPath_def]; simp [hvx.symm, hxy, hux.symm, hwx.symm, hvy, huv.symm, hvw, huy.symm, hwy.symm, huw], hwx.symm⟩
  let Q₃ : PathPiece G := ⟨y, x,
    Walk.cons h_yw (Walk.cons h_wx Walk.nil),
    by rw [Walk.isPath_def]; simp [hwy.symm, hxy.symm, hwx], hxy.symm⟩
  have hdisj12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₁, Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
          | exact huv l | exact huv r | exact huv l.symm | exact huv r.symm
          | exact huw l | exact huw r | exact huw l.symm | exact huw r.symm
          | exact hvw l | exact hvw r | exact hvw l.symm | exact hvw r.symm
          | exact hux l | exact hux r | exact hux l.symm | exact hux r.symm
          | exact huy l | exact huy r | exact huy l.symm | exact huy r.symm
          | exact hvx l | exact hvx r | exact hvx l.symm | exact hvx r.symm
          | exact hvy l | exact hvy r | exact hvy l.symm | exact hvy r.symm
          | exact hwx l | exact hwx r | exact hwx l.symm | exact hwx r.symm
          | exact hwy l | exact hwy r
  have hdisj13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₁, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
          | exact huv l | exact huv r | exact huv l.symm | exact huv r.symm
          | exact huw l | exact huw r | exact huw l.symm | exact huw r.symm
          | exact hvw l | exact hvw r | exact hvw l.symm | exact hvw r.symm
          | exact hux l | exact hux r | exact hux l.symm | exact hux r.symm
          | exact huy l | exact huy r | exact huy l.symm | exact huy r.symm
          | exact hvx l | exact hvx r | exact hvx l.symm | exact hvx r.symm
          | exact hvy l
  have hdisj23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₂, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
          | exact huv l | exact huv r | exact huv l.symm | exact huv r.symm
          | exact huw l | exact huw r | exact huw l.symm | exact huw r.symm
          | exact hvw l | exact hvw r | exact hvw l.symm | exact hvw r.symm
          | exact hux l | exact hux r | exact hux l.symm | exact hux r.symm
          | exact huy l | exact huy r | exact huy l.symm | exact huy r.symm
          | exact hvx l | exact hvx r | exact hvx l.symm | exact hvx r.symm
          | exact hvy l | exact hvy r
  have hcov : edgeUnion [Q₁, Q₂, Q₃] = G.edgeSet := by
    ext e
    constructor
    · intro he
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨Q, rfl | rfl | rfl, hQ⟩
      · exact Q₁.walk.toSubgraph.edgeSet_subset hQ
      · exact Q₂.walk.toSubgraph.edgeSet_subset hQ
      · exact Q₃.walk.toSubgraph.edgeSet_subset hQ
    · induction e using Sym2.ind with | _ p q =>
      intro hpq
      obtain ⟨hne, hne_xy⟩ := (hadj p q).mp hpq
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(p, q) ∈ Q₁.walk.toSubgraph.edgeSet ∨ s(p, q) ∈ Q₂.walk.toSubgraph.edgeSet ∨
          s(p, q) ∈ Q₃.walk.toSubgraph.edgeSet := by
        simp only [Q₁, Q₂, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall p with rfl | rfl | rfl | rfl | rfl <;>
        rcases hall q with rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl hne
          | exact absurd rfl hne_xy | exact absurd Sym2.eq_swap hne_xy
          | (left; simp; done)
          | (right; left; simp; done)
          | (right; right; simp)
      rcases hor with h1 | h2 | h3
      · exact ⟨Q₁, Or.inl rfl, h1⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), h3⟩
  refine ⟨Q₁, Q₂, Q₃, ⟨?_, hcov⟩, rfl, ?_, rfl, rfl⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
    · intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl; exact hdisj12; exact hdisj13
    · intro Q hQ; rw [List.mem_singleton.mp hQ]; exact hdisj23
  · simp [Q₁, hxy.symm, huy.symm, hvy.symm, hwy.symm]

/-- Helper for `k5_minus_e_subdiv_two_paths`, Orbit 1 (subdivide deg4-deg4 edge `s(a, b)`). -/
private lemma k5_minus_e_subdiv_orbit1 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {a b c d e z : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haz : a ≠ z)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbz : b ≠ z)
    (hcd : c ≠ d) (hce : c ≠ e) (hcz : c ≠ z)
    (hde : d ≠ e) (hdz : d ≠ z) (hez : e ≠ z)
    (hall' : ∀ u : V, u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e ∨ u = z)
    (hadj' : ∀ p q : V, G.Adj p q ↔
      ((p ≠ z ∧ q ≠ z ∧ p ≠ q ∧ s(p, q) ≠ s(d, e) ∧ s(p, q) ≠ s(a, b)) ∨
        s(p, q) = s(a, z) ∨ s(p, q) = s(b, z))) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  have h_db : G.Adj d b := (hadj' _ _).mpr (Or.inl ⟨hdz, hbz, hbd.symm, sym2_ne (Or.inr hbe) (Or.inl hde), sym2_ne (Or.inl had.symm) (Or.inl hbd.symm)⟩)
  have h_be : G.Adj b e := (hadj' _ _).mpr (Or.inl ⟨hbz, hez, hbe, sym2_ne (Or.inl hbd) (Or.inl hbe), sym2_ne (Or.inl hab.symm) (Or.inr hae.symm)⟩)
  have h_ec : G.Adj e c := (hadj' _ _).mpr (Or.inl ⟨hez, hcz, hce.symm, sym2_ne (Or.inl hde.symm) (Or.inr hcd), sym2_ne (Or.inl hae.symm) (Or.inl hbe.symm)⟩)
  have h_ca : G.Adj c a := (hadj' _ _).mpr (Or.inl ⟨hcz, haz, hac.symm, sym2_ne (Or.inl hcd) (Or.inl hce), sym2_ne (Or.inl hac.symm) (Or.inl hbc.symm)⟩)
  have h_az : G.Adj a z := (hadj' _ _).mpr (Or.inr (Or.inl rfl))
  have h_ea : G.Adj e a := (hadj' _ _).mpr (Or.inl ⟨hez, haz, hae.symm, sym2_ne (Or.inl hde.symm) (Or.inr had), sym2_ne (Or.inl hae.symm) (Or.inl hbe.symm)⟩)
  have h_ad : G.Adj a d := (hadj' _ _).mpr (Or.inl ⟨haz, hdz, had, sym2_ne (Or.inl had) (Or.inl hae), sym2_ne (Or.inr hbd.symm) (Or.inl hab)⟩)
  have h_dc : G.Adj d c := (hadj' _ _).mpr (Or.inl ⟨hdz, hcz, hcd.symm, sym2_ne (Or.inr hce) (Or.inl hde), sym2_ne (Or.inl had.symm) (Or.inl hbd.symm)⟩)
  have h_cb : G.Adj c b := (hadj' _ _).mpr (Or.inl ⟨hcz, hbz, hbc.symm, sym2_ne (Or.inl hcd) (Or.inl hce), sym2_ne (Or.inl hac.symm) (Or.inl hbc.symm)⟩)
  have h_bz : G.Adj b z := (hadj' _ _).mpr (Or.inr (Or.inr rfl))
  let P₁ : PathPiece G := ⟨d, z,
    Walk.cons h_db (Walk.cons h_be (Walk.cons h_ec (Walk.cons h_ca (Walk.cons h_az Walk.nil)))),
    by rw [Walk.isPath_def]; simp [hbd.symm, hde, hcd.symm, had.symm, hdz, hbe, hbc, hab.symm, hbz, hce.symm, hae.symm, hez, hac.symm, hcz, haz], hdz⟩
  let P₂ : PathPiece G := ⟨e, z,
    Walk.cons h_ea (Walk.cons h_ad (Walk.cons h_dc (Walk.cons h_cb (Walk.cons h_bz Walk.nil)))),
    by rw [Walk.isPath_def]; simp [hae.symm, hde.symm, hce.symm, hbe.symm, hez, had, hac, hab, haz, hcd.symm, hbd.symm, hdz, hbc.symm, hcz, hbz], hez⟩
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hab l | exact hab r | exact hab l.symm | exact hab r.symm
          | exact hac l | exact hac r | exact hac l.symm | exact hac r.symm
          | exact had l | exact had r | exact had l.symm | exact had r.symm
          | exact hae l | exact hae r | exact hae l.symm | exact hae r.symm
          | exact haz l | exact haz r | exact haz l.symm | exact haz r.symm
          | exact hbc l | exact hbc r | exact hbc l.symm | exact hbc r.symm
          | exact hbd l | exact hbd r | exact hbd l.symm | exact hbd r.symm
          | exact hbe l | exact hbe r | exact hbe l.symm | exact hbe r.symm
          | exact hbz l | exact hbz r | exact hbz l.symm | exact hbz r.symm
          | exact hcd l | exact hcd r | exact hcd l.symm | exact hcd r.symm
          | exact hce l | exact hce r | exact hce l.symm | exact hce r.symm
          | exact hcz l | exact hcz r | exact hcz l.symm | exact hcz r.symm
          | exact hde l | exact hde r | exact hde l.symm | exact hde r.symm
          | exact hdz l | exact hdz r | exact hdz l.symm | exact hdz r.symm
          | exact hez l | exact hez r | exact hez l.symm | exact hez r.symm
  have hcov : edgeUnion [P₁, P₂] = G.edgeSet := by
    ext s
    constructor
    · intro hs
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨Q, rfl | rfl, hQ⟩
      · exact P₁.walk.toSubgraph.edgeSet_subset hQ
      · exact P₂.walk.toSubgraph.edgeSet_subset hQ
    · induction s using Sym2.ind with | _ p q =>
      intro hpq
      have h' := (hadj' p q).mp hpq
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(p, q) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(p, q) ∈ P₂.walk.toSubgraph.edgeSet := by
        simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall' p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall' q with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | (left; simp; done)
          | (right; simp; done)
          | (exfalso; simp [hab, had, hae, haz, hbd, hbe, hbz,
              hcd, hce, hcz, hde, hdz, hez, hab.symm, hac.symm, had.symm, hae.symm, haz.symm,
              hbc.symm, hbd.symm, hbe.symm, hbz.symm, hcz.symm,
              hde.symm, hdz.symm, hez.symm] at h')
      rcases hor with h1 | h2
      · exact ⟨P₁, Or.inl rfl, h1⟩
      · exact ⟨P₂, Or.inr rfl, h2⟩
  refine ⟨[P₁, P₂], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hdisj, List.pairwise_singleton _ _⟩

/-- Helper for `k5_minus_e_subdiv_two_paths`, Orbit 2 (subdivide deg4-deg3 edge `s(a, d)`). -/
private lemma k5_minus_e_subdiv_orbit2 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {a b c d e z : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haz : a ≠ z)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbz : b ≠ z)
    (hcd : c ≠ d) (hce : c ≠ e) (hcz : c ≠ z)
    (hde : d ≠ e) (hdz : d ≠ z) (hez : e ≠ z)
    (hall' : ∀ u : V, u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e ∨ u = z)
    (hadj' : ∀ p q : V, G.Adj p q ↔
      ((p ≠ z ∧ q ≠ z ∧ p ≠ q ∧ s(p, q) ≠ s(d, e) ∧ s(p, q) ≠ s(a, d)) ∨
        s(p, q) = s(a, z) ∨ s(p, q) = s(d, z))) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  have h_db : G.Adj d b := (hadj' _ _).mpr (Or.inl ⟨hdz, hbz, hbd.symm, sym2_ne (Or.inr hbe) (Or.inl hde), sym2_ne (Or.inl had.symm) (Or.inr hab.symm)⟩)
  have h_be : G.Adj b e := (hadj' _ _).mpr (Or.inl ⟨hbz, hez, hbe, sym2_ne (Or.inl hbd) (Or.inl hbe), sym2_ne (Or.inl hab.symm) (Or.inl hbd)⟩)
  have h_ec : G.Adj e c := (hadj' _ _).mpr (Or.inl ⟨hez, hcz, hce.symm, sym2_ne (Or.inl hde.symm) (Or.inr hcd), sym2_ne (Or.inl hae.symm) (Or.inl hde.symm)⟩)
  have h_ca : G.Adj c a := (hadj' _ _).mpr (Or.inl ⟨hcz, haz, hac.symm, sym2_ne (Or.inl hcd) (Or.inl hce), sym2_ne (Or.inl hac.symm) (Or.inl hcd)⟩)
  have h_az : G.Adj a z := (hadj' _ _).mpr (Or.inr (Or.inl rfl))
  have h_ea : G.Adj e a := (hadj' _ _).mpr (Or.inl ⟨hez, haz, hae.symm, sym2_ne (Or.inl hde.symm) (Or.inr had), sym2_ne (Or.inl hae.symm) (Or.inl hde.symm)⟩)
  have h_ab : G.Adj a b := (hadj' _ _).mpr (Or.inl ⟨haz, hbz, hab, sym2_ne (Or.inl had) (Or.inl hae), sym2_ne (Or.inr hbd) (Or.inl had)⟩)
  have h_bc : G.Adj b c := (hadj' _ _).mpr (Or.inl ⟨hbz, hcz, hbc, sym2_ne (Or.inl hbd) (Or.inl hbe), sym2_ne (Or.inl hab.symm) (Or.inl hbd)⟩)
  have h_cd : G.Adj c d := (hadj' _ _).mpr (Or.inl ⟨hcz, hdz, hcd, sym2_ne (Or.inl hcd) (Or.inl hce), sym2_ne (Or.inl hac.symm) (Or.inl hcd)⟩)
  have h_dz : G.Adj d z := (hadj' _ _).mpr (Or.inr (Or.inr rfl))
  let P₁ : PathPiece G := ⟨d, z,
    Walk.cons h_db (Walk.cons h_be (Walk.cons h_ec (Walk.cons h_ca (Walk.cons h_az Walk.nil)))),
    by rw [Walk.isPath_def]; simp [hbd.symm, hde, hcd.symm, had.symm, hdz, hbe, hbc, hab.symm, hbz, hce.symm, hae.symm, hez, hac.symm, hcz, haz], hdz⟩
  let P₂ : PathPiece G := ⟨e, z,
    Walk.cons h_ea (Walk.cons h_ab (Walk.cons h_bc (Walk.cons h_cd (Walk.cons h_dz Walk.nil)))),
    by rw [Walk.isPath_def]; simp [hae.symm, hbe.symm, hce.symm, hde.symm, hez, hab, hac, had, haz, hbc, hbd, hbz, hcd, hcz, hdz], hez⟩
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hab l | exact hab r | exact hab l.symm | exact hab r.symm
          | exact hac l | exact hac r | exact hac l.symm | exact hac r.symm
          | exact had l | exact had r | exact had l.symm | exact had r.symm
          | exact hae l | exact hae r | exact hae l.symm | exact hae r.symm
          | exact haz l | exact haz r | exact haz l.symm | exact haz r.symm
          | exact hbc l | exact hbc r | exact hbc l.symm | exact hbc r.symm
          | exact hbd l | exact hbd r | exact hbd l.symm | exact hbd r.symm
          | exact hbe l | exact hbe r | exact hbe l.symm | exact hbe r.symm
          | exact hbz l | exact hbz r | exact hbz l.symm | exact hbz r.symm
          | exact hcd l | exact hcd r | exact hcd l.symm | exact hcd r.symm
          | exact hce l | exact hce r | exact hce l.symm | exact hce r.symm
          | exact hcz l | exact hcz r | exact hcz l.symm | exact hcz r.symm
          | exact hde l | exact hde r | exact hde l.symm | exact hde r.symm
          | exact hdz l | exact hdz r | exact hdz l.symm | exact hdz r.symm
          | exact hez l | exact hez r | exact hez l.symm | exact hez r.symm
  have hcov : edgeUnion [P₁, P₂] = G.edgeSet := by
    ext s
    constructor
    · intro hs
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨Q, rfl | rfl, hQ⟩
      · exact P₁.walk.toSubgraph.edgeSet_subset hQ
      · exact P₂.walk.toSubgraph.edgeSet_subset hQ
    · induction s using Sym2.ind with | _ p q =>
      intro hpq
      have h' := (hadj' p q).mp hpq
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(p, q) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(p, q) ∈ P₂.walk.toSubgraph.edgeSet := by
        simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall' p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall' q with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | (left; simp; done)
          | (right; simp; done)
          | (exfalso; simp [had, hae, haz, hbd, hbe, hbz,
              hcd, hce, hcz, hde, hdz, hez, hab.symm, hac.symm, had.symm, hae.symm, haz.symm,
              hbz.symm, hcz.symm,
              hde.symm, hdz.symm, hez.symm] at h')
      rcases hor with h1 | h2
      · exact ⟨P₁, Or.inl rfl, h1⟩
      · exact ⟨P₂, Or.inr rfl, h2⟩
  refine ⟨[P₁, P₂], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hdisj, List.pairwise_singleton _ _⟩

/-- **Subdivided `K₅ - e` Decomposes Into ONLY 2 Simple Paths (`k5_minus_e_subdiv_two_paths`):**
For ANY 6-vertex graph `G` obtained from `K₅ - e` on `{v₀, v₁, v₂, v₃, v₄}` (missing `s(v₃, v₄)`)
by subdividing ANY edge `s(t₁, t₂)` of `K₅ - e` with a 6th vertex `z`, `G` decomposes into
**2** edge-disjoint 5-edge simple paths (`2 = ⌊5/2⌋`, ZERO exception excess!)! -/
theorem k5_minus_e_subdiv_two_paths {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {v₀ v₁ v₂ v₃ v₄ z : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h0z : v₀ ≠ z)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h1z : v₁ ≠ z)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h2z : v₂ ≠ z)
    (h34 : v₃ ≠ v₄) (h3z : v₃ ≠ z) (h4z : v₄ ≠ z)
    (hall : ∀ u : V, u = v₀ ∨ u = v₁ ∨ u = v₂ ∨ u = v₃ ∨ u = v₄ ∨ u = z)
    {t₁ t₂ : V} (ht_ne : t₁ ≠ t₂) (ht1_ne_z : t₁ ≠ z) (ht2_ne_z : t₂ ≠ z)
    (ht_ne_34 : s(t₁, t₂) ≠ s(v₃, v₄))
    (hadj : ∀ a b : V, G.Adj a b ↔
      ((a ≠ z ∧ b ≠ z ∧ a ≠ b ∧ s(a, b) ≠ s(v₃, v₄) ∧ s(a, b) ≠ s(t₁, t₂)) ∨
        s(a, b) = s(t₁, z) ∨ s(a, b) = s(t₂, z))) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  have hswap_t : ∀ {x y : V}, t₁ = x → t₂ = y →
      (∀ p q : V, G.Adj p q ↔
        ((p ≠ z ∧ q ≠ z ∧ p ≠ q ∧ s(p, q) ≠ s(v₃, v₄) ∧ s(p, q) ≠ s(y, x)) ∨
          s(p, q) = s(y, z) ∨ s(p, q) = s(x, z))) := by
    intro x y hx hy p q; subst hx; subst hy
    rw [hadj, Sym2.eq_swap (a := t₁) (b := t₂)]
    exact ⟨by rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
           by rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
  rcases hall t₁ with ht1 | ht1 | ht1 | ht1 | ht1 | ht1 <;>
  rcases hall t₂ with ht2 | ht2 | ht2 | ht2 | ht2 | ht2
  · exact absurd (ht1.trans ht2.symm) ht_ne
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit1 G h01 h02 h03 h04 h0z h12 h13 h14 h1z h23 h24 h2z h34 h3z h4z hall hadj
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit1 G h02 h01 h03 h04 h0z h12.symm h23 h24 h2z h13 h14 h1z h34 h3z h4z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hadj
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h01 h02 h03 h04 h0z h12 h13 h14 h1z h23 h24 h2z h34 h3z h4z hall hadj
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h01 h02 h04 h03 h0z h12 h14 h13 h1z h24 h23 h2z h34.symm h4z h3z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun p q => by rw [hadj, Sym2.eq_swap (a := v₃) (b := v₄)])
  · exact absurd ht2 ht2_ne_z
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit1 G h01 h02 h03 h04 h0z h12 h13 h14 h1z h23 h24 h2z h34 h3z h4z hall h
  · exact absurd (ht1.trans ht2.symm) ht_ne
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit1 G h12 h01.symm h13 h14 h1z h02.symm h23 h24 h2z h03 h04 h0z h34 h3z h4z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hadj
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h01.symm h12 h13 h14 h1z h02 h03 h04 h0z h23 h24 h2z h34 h3z h4z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hadj
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h01.symm h12 h14 h13 h1z h02 h04 h03 h0z h24 h23 h2z h34.symm h4z h3z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun p q => by rw [hadj, Sym2.eq_swap (a := v₃) (b := v₄)])
  · exact absurd ht2 ht2_ne_z
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit1 G h02 h01 h03 h04 h0z h12.symm h23 h24 h2z h13 h14 h1z h34 h3z h4z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit1 G h12 h01.symm h13 h14 h1z h02.symm h23 h24 h2z h03 h04 h0z h34 h3z h4z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h
  · exact absurd (ht1.trans ht2.symm) ht_ne
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h02.symm h12.symm h23 h24 h2z h01 h03 h04 h0z h13 h14 h1z h34 h3z h4z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hadj
  · subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h02.symm h12.symm h24 h23 h2z h01 h04 h03 h0z h14 h13 h1z h34.symm h4z h3z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun p q => by rw [hadj, Sym2.eq_swap (a := v₃) (b := v₄)])
  · exact absurd ht2 ht2_ne_z
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h01 h02 h03 h04 h0z h12 h13 h14 h1z h23 h24 h2z h34 h3z h4z hall h
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h01.symm h12 h13 h14 h1z h02 h03 h04 h0z h23 h24 h2z h34 h3z h4z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h02.symm h12.symm h23 h24 h2z h01 h03 h04 h0z h13 h14 h1z h34 h3z h4z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h
  · exact absurd (ht1.trans ht2.symm) ht_ne
  · subst t₁; subst t₂; exact absurd rfl ht_ne_34
  · exact absurd ht2 ht2_ne_z
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h01 h02 h04 h03 h0z h12 h14 h13 h1z h24 h23 h2z h34.symm h4z h3z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun p q => by rw [h, Sym2.eq_swap (a := v₃) (b := v₄)])
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h01.symm h12 h14 h13 h1z h02 h04 h03 h0z h24 h23 h2z h34.symm h4z h3z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun p q => by rw [h, Sym2.eq_swap (a := v₃) (b := v₄)])
  · have h := hswap_t ht1 ht2; subst t₁; subst t₂
    exact k5_minus_e_subdiv_orbit2 G h02.symm h12.symm h24 h23 h2z h01 h04 h03 h0z h14 h13 h1z h34.symm h4z h3z
      (fun u => by rcases hall u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun p q => by rw [h, Sym2.eq_swap (a := v₃) (b := v₄)])
  · subst t₁; subst t₂; exact absurd Sym2.eq_swap ht_ne_34
  · exact absurd (ht1.trans ht2.symm) ht_ne
  · exact absurd ht2 ht2_ne_z
  · exact absurd ht1 ht1_ne_z
  · exact absurd ht1 ht1_ne_z
  · exact absurd ht1 ht1_ne_z
  · exact absurd ht1 ht1_ne_z
  · exact absurd ht1 ht1_ne_z
  · exact absurd ht1 ht1_ne_z

/-! ## 3. Complete Base Case `Fintype.card V ≤ 5` (ALL Non-Exception Connected Graphs!) -/

/-- **2-Path Decomposition of Bowtie `(2, 2, 2, 2, 4)`** (two triangles sharing vertex `u`). -/
theorem hasPathListDecomp_bowtie {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {u v₁ w₁ v₂ w₂ : V}
    (hu1 : u ≠ v₁) (huw1 : u ≠ w₁) (hu2 : u ≠ v₂) (huw2 : u ≠ w₂)
    (h1w1 : v₁ ≠ w₁) (h12 : v₁ ≠ v₂) (h1w2 : v₁ ≠ w₂)
    (hw12 : w₁ ≠ v₂) (hw1w2 : w₁ ≠ w₂) (h2w2 : v₂ ≠ w₂)
    (hEdge : G.edgeSet = {s(u, v₁), s(v₁, w₁), s(w₁, u), s(u, v₂), s(v₂, w₂), s(w₂, u)}) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  have hmem : ∀ e, e ∈ ({s(u, v₁), s(v₁, w₁), s(w₁, u), s(u, v₂), s(v₂, w₂), s(w₂, u)} : Set (Sym2 V)) →
      e ∈ G.edgeSet := fun e he => hEdge.symm ▸ he
  have h_1w1 : G.Adj v₁ w₁ := hmem s(v₁, w₁) (by simp)
  have h_w1u : G.Adj w₁ u := hmem s(w₁, u) (by simp)
  have h_u2 : G.Adj u v₂ := hmem s(u, v₂) (by simp)
  have h_2w2 : G.Adj v₂ w₂ := hmem s(v₂, w₂) (by simp)
  have h_1u : G.Adj v₁ u := hmem s(v₁, u) (by simp [Sym2.eq_swap])
  have h_uw2 : G.Adj u w₂ := hmem s(u, w₂) (by simp [Sym2.eq_swap])
  let P₁ : PathPiece G := ⟨v₁, w₂,
    Walk.cons h_1w1 (Walk.cons h_w1u (Walk.cons h_u2 (Walk.cons h_2w2 Walk.nil))),
    by rw [Walk.isPath_def]; simp [h1w1, hu1.symm, h12, h1w2, huw1.symm, hw12, hw1w2, hu2, huw2, h2w2], h1w2⟩
  let P₂ : PathPiece G := ⟨v₁, w₂,
    Walk.cons h_1u (Walk.cons h_uw2 Walk.nil),
    by rw [Walk.isPath_def]; simp [hu1.symm, h1w2, huw2], h1w2⟩
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hu1 l | exact hu1 r | exact hu1 l.symm | exact hu1 r.symm
          | exact huw1 l | exact huw1 r | exact huw1 l.symm | exact huw1 r.symm
          | exact hu2 l | exact hu2 r | exact hu2 l.symm | exact hu2 r.symm
          | exact huw2 l | exact huw2 r | exact huw2 l.symm | exact huw2 r.symm
          | exact h1w1 l | exact h1w1 r | exact h1w1 l.symm | exact h1w1 r.symm
          | exact h12 l | exact h12 r | exact h12 l.symm | exact h12 r.symm
          | exact h1w2 l | exact h1w2 r | exact h1w2 l.symm | exact h1w2 r.symm
          | exact hw12 l | exact hw12 r | exact hw12 l.symm | exact hw12 r.symm
          | exact hw1w2 l | exact hw1w2 r | exact hw1w2 l.symm | exact hw1w2 r.symm
          | exact h2w2 l | exact h2w2 r
  have hcov : edgeUnion [P₁, P₂] = G.edgeSet := by
    rw [hEdge]
    ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, rfl | rfl, hQ⟩
      · simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl <;> simp
      · simp only [P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl <;> simp [Sym2.eq_swap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨P₂, Or.inr rfl, by simp [P₂, Sym2.eq_swap]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁]⟩
      · exact ⟨P₂, Or.inr rfl, by simp [P₂, Sym2.eq_swap]⟩
  refine ⟨[P₁, P₂], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hdisj, List.pairwise_singleton _ _⟩

/-- **2-Path Decomposition of `K₅ - K₃` `(2, 2, 2, 4, 4)`** (universal `{p, q}`, independent `{r, d, e}`). -/
theorem hasPathListDecomp_k5_minus_K3 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {p q r d e : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hpd : p ≠ d) (hpe : p ≠ e)
    (hqr : q ≠ r) (hqd : q ≠ d) (hqe : q ≠ e)
    (hrd : r ≠ d) (hre : r ≠ e) (hde : d ≠ e)
    (hEdge : G.edgeSet = {s(p, q), s(p, r), s(p, d), s(p, e), s(q, r), s(q, d), s(q, e)}) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  have hmem : ∀ s, s ∈ ({s(p, q), s(p, r), s(p, d), s(p, e), s(q, r), s(q, d), s(q, e)} : Set (Sym2 V)) →
      s ∈ G.edgeSet := fun s hs => hEdge.symm ▸ hs
  have h_rp : G.Adj r p := hmem s(r, p) (by simp [Sym2.eq_swap])
  have h_pd : G.Adj p d := hmem s(p, d) (by simp)
  have h_dq : G.Adj d q := hmem s(d, q) (by simp [Sym2.eq_swap])
  have h_qe : G.Adj q e := hmem s(q, e) (by simp)
  have h_ep : G.Adj e p := hmem s(e, p) (by simp [Sym2.eq_swap])
  have h_pq : G.Adj p q := hmem s(p, q) (by simp)
  have h_qr : G.Adj q r := hmem s(q, r) (by simp)
  let P₁ : PathPiece G := ⟨r, e,
    Walk.cons h_rp (Walk.cons h_pd (Walk.cons h_dq (Walk.cons h_qe Walk.nil))),
    by rw [Walk.isPath_def]; simp [hpr.symm, hrd, hqr.symm, hre, hpd, hpq, hpe, hqd.symm, hde, hqe], hre⟩
  let P₂ : PathPiece G := ⟨e, r,
    Walk.cons h_ep (Walk.cons h_pq (Walk.cons h_qr Walk.nil)),
    by rw [Walk.isPath_def]; simp [hpe.symm, hqe.symm, hre.symm, hpq, hpr, hqr], hre.symm⟩
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨l, r'⟩ | ⟨l, r'⟩ <;>
    first | exact hpq l | exact hpq r' | exact hpq l.symm | exact hpq r'.symm
          | exact hpr l | exact hpr r' | exact hpr l.symm | exact hpr r'.symm
          | exact hpd l | exact hpd r' | exact hpd l.symm | exact hpd r'.symm
          | exact hpe l | exact hpe r' | exact hpe l.symm | exact hpe r'.symm
          | exact hqr l | exact hqr r' | exact hqr l.symm | exact hqr r'.symm
          | exact hqd l | exact hqd r' | exact hqd l.symm | exact hqd r'.symm
          | exact hqe l | exact hqe r' | exact hqe l.symm | exact hqe r'.symm
          | exact hrd l | exact hrd r' | exact hrd l.symm | exact hrd r'.symm
          | exact hre l | exact hre r' | exact hre l.symm | exact hre r'.symm
          | exact hde l | exact hde r'
  have hcov : edgeUnion [P₁, P₂] = G.edgeSet := by
    rw [hEdge]
    ext s
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, rfl | rfl, hQ⟩
      · simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      · simp only [P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨P₂, Or.inr rfl, by simp [P₂]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁, Sym2.eq_swap]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁]⟩
      · exact ⟨P₂, Or.inr rfl, by simp [P₂, Sym2.eq_swap]⟩
      · exact ⟨P₂, Or.inr rfl, by simp [P₂]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁, Sym2.eq_swap]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁]⟩
  refine ⟨[P₁, P₂], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hdisj, List.pairwise_singleton _ _⟩

/-- **2-Path Decomposition of Triangle + Two Leaves `(1, 1, 2, 2, 4)`.** -/
theorem hasPathListDecomp_tri_two_leaves {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {p q r d e : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hpd : p ≠ d) (hpe : p ≠ e)
    (hqr : q ≠ r) (hqd : q ≠ d) (hqe : q ≠ e)
    (hrd : r ≠ d) (hre : r ≠ e) (hde : d ≠ e)
    (hEdge : G.edgeSet = {s(p, q), s(q, r), s(r, p), s(p, d), s(p, e)}) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  have hmem : ∀ s, s ∈ ({s(p, q), s(q, r), s(r, p), s(p, d), s(p, e)} : Set (Sym2 V)) →
      s ∈ G.edgeSet := fun s hs => hEdge.symm ▸ hs
  have h_dp : G.Adj d p := hmem s(d, p) (by simp [Sym2.eq_swap])
  have h_pq : G.Adj p q := hmem s(p, q) (by simp)
  have h_qr : G.Adj q r := hmem s(q, r) (by simp)
  have h_rp : G.Adj r p := hmem s(r, p) (by simp)
  have h_pe : G.Adj p e := hmem s(p, e) (by simp)
  let P₁ : PathPiece G := ⟨d, r,
    Walk.cons h_dp (Walk.cons h_pq (Walk.cons h_qr Walk.nil)),
    by rw [Walk.isPath_def]; simp [hpd.symm, hqd.symm, hrd.symm, hpq, hpr, hqr], hrd.symm⟩
  let P₂ : PathPiece G := ⟨r, e,
    Walk.cons h_rp (Walk.cons h_pe Walk.nil),
    by rw [Walk.isPath_def]; simp [hpr.symm, hre, hpe], hre⟩
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨l, r'⟩ | ⟨l, r'⟩ <;>
    first | exact hpq l | exact hpq r' | exact hpq l.symm | exact hpq r'.symm
          | exact hpr l | exact hpr r' | exact hpr l.symm | exact hpr r'.symm
          | exact hpd l | exact hpd r' | exact hpd l.symm | exact hpd r'.symm
          | exact hpe l | exact hpe r' | exact hpe l.symm | exact hpe r'.symm
          | exact hqr l | exact hqr r' | exact hqr l.symm | exact hqr r'.symm
          | exact hqd l | exact hqd r' | exact hqd l.symm | exact hqd r'.symm
          | exact hqe l | exact hqe r' | exact hqe l.symm | exact hqe r'.symm
          | exact hrd l | exact hrd r' | exact hrd l.symm | exact hrd r'.symm
          | exact hre l | exact hre r' | exact hre l.symm | exact hre r'.symm
          | exact hde l
  have hcov : edgeUnion [P₁, P₂] = G.edgeSet := by
    rw [hEdge]
    ext s
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, rfl | rfl, hQ⟩
      · simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      · simp only [P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨P₁, Or.inl rfl, by simp [P₁]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁]⟩
      · exact ⟨P₂, Or.inr rfl, by simp [P₂]⟩
      · exact ⟨P₁, Or.inl rfl, by simp [P₁, Sym2.eq_swap]⟩
      · exact ⟨P₂, Or.inr rfl, by simp [P₂]⟩
  refine ⟨[P₁, P₂], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hdisj, List.pairwise_singleton _ _⟩

/-- Helper: every vertex on a non-nil walk has an incident edge in the walk's graph. -/
private lemma exists_adj_of_mem_support_of_not_nil {V : Type*} {H : SimpleGraph V}
    {a b : V} (p : H.Walk a b) (hne : ¬p.Nil) {u : V} (hu : u ∈ p.support) :
    ∃ w : V, H.Adj u w := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons x y z hxy rest ih =>
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hr
    · exact ⟨y, hxy⟩
    · cases rest with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hr
        subst hr; exact ⟨x, hxy.symm⟩
      | cons hyw rest' => exact ih (by intro h; cases h) hr

/-- Helper: in a connected graph, any vertex `a ≠ b` has at least one neighbor. -/
private lemma exists_adj_of_connected_ne {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hab : a ≠ b) : ∃ w : V, G.Adj a w := by
  obtain ⟨p⟩ := hconn a b
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Helper: 5-vertex connected graph with `≤ 7` edges and a 3-cycle of even-degree vertices
decomposes into `≤ 2` paths! -/
private lemma card_five_le_seven_of_even_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard5 : Fintype.card V = 5) (hm_le7 : G.edgeFinset.card ≤ 7)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b)) (hc_ev : Even (G.degree c)) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  classical
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hac_ne : a ≠ c := hca.ne.symm
  obtain ⟨r, s, t, hrs, hrt, hst, hra, hrb, hsa, hsb, hta, htb, hall_ab⟩ :=
    exists_five_verts_from_two hcard5 hab_ne
  have hex_de : ∃ d e : V, d ≠ e ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧
      ∀ z : V, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
    have hc_in : c = r ∨ c = s ∨ c = t := by
      rcases hall_ab c with h | h | h | h | h
      · exact absurd h.symm hac_ne
      · exact absurd h.symm hbc_ne
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases hc_in with rfl | rfl | rfl
    · exact ⟨s, t, hst, hsa, hsb, hrs.symm, hta, htb, hrt.symm,
        fun z => by rcases hall_ab z with rfl | rfl | rfl | rfl | rfl <;> tauto⟩
    · exact ⟨r, t, hrt, hra, hrb, hrs, hta, htb, hst.symm,
        fun z => by rcases hall_ab z with rfl | rfl | rfl | rfl | rfl <;> tauto⟩
    · exact ⟨r, s, hrs, hra, hrb, hrt, hsa, hsb, hst,
        fun z => by rcases hall_ab z with rfl | rfl | rfl | rfl | rfl <;> tauto⟩
  obtain ⟨d, e, hde, hda, hdb, hdc, hea, heb, hec, hall5⟩ := hex_de
  have hadj_of_deg4 : ∀ x : V, G.degree x = 4 → ∀ y : V, y ≠ x → G.Adj x y := by
    intro x hx4 y hyx
    have hnb : G.neighborFinset x = Finset.univ.erase x :=
      Finset.eq_of_subset_of_card_le
        (fun z hz => Finset.mem_erase.mpr ⟨((mem_neighborFinset G x z).mp hz).ne.symm, Finset.mem_univ _⟩)
        (by rw [card_neighborFinset_eq_degree, hx4, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hcard5])
    exact (mem_neighborFinset G x y).mp (hnb ▸ Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩)
  have hdeg_24 : ∀ z, (z = a ∨ z = b ∨ z = c) → G.degree z = 2 ∨ G.degree z = 4 := by
    intro z hz
    have hlt := G.degree_lt_card_verts z
    rcases hz with hz | hz | hz <;> subst z
    · have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl; exact hab; exact hca.symm
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hbc_ne, card_neighborFinset_eq_degree] at h2
      rcases ha_ev with ⟨k, hk⟩; omega
    · have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset b := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl; exact hab.symm; exact hbc
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hac_ne, card_neighborFinset_eq_degree] at h2
      rcases hb_ev with ⟨k, hk⟩; omega
    · have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset c := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl; exact hca; exact hbc.symm
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hab_ne, card_neighborFinset_eq_degree] at h2
      rcases hc_ev with ⟨k, hk⟩; omega
  have hone_deg4 : ∀ (p q r : V),
      p ≠ q → p ≠ r → q ≠ r → d ≠ p → d ≠ q → d ≠ r → e ≠ p → e ≠ q → e ≠ r →
      G.Adj p q → G.Adj q r → G.Adj r p →
      G.degree p = 4 → G.degree q = 2 → G.degree r = 2 →
      (∀ z : V, z = p ∨ z = q ∨ z = r ∨ z = d ∨ z = e) →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
    intro p q r hpq hpr hqr hdp hdq hdr hep heq her h_pq h_qr h_rp hp4 hq2 hr2 hall_p
    have h_pd : G.Adj p d := hadj_of_deg4 p hp4 d hdp
    have h_pe : G.Adj p e := hadj_of_deg4 p hp4 e hep
    have hq_nb : G.neighborFinset q = {p, r} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hpr, card_neighborFinset_eq_degree, hq2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact h_pq.symm; exact h_qr
    have hr_nb : G.neighborFinset r = {p, q} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hpq, card_neighborFinset_eq_degree, hr2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact h_rp; exact h_qr.symm
    have hq_nadj_d : ¬G.Adj q d := fun h => by
      have hm : d ∈ ({p, r} : Finset V) := hq_nb ▸ (mem_neighborFinset G q d).mpr h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1; exact hdp h1; exact hdr h1
    have hq_nadj_e : ¬G.Adj q e := fun h => by
      have hm : e ∈ ({p, r} : Finset V) := hq_nb ▸ (mem_neighborFinset G q e).mpr h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1; exact hep h1; exact her h1
    have hr_nadj_d : ¬G.Adj r d := fun h => by
      have hm : d ∈ ({p, q} : Finset V) := hr_nb ▸ (mem_neighborFinset G r d).mpr h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1; exact hdp h1; exact hdq h1
    have hr_nadj_e : ¬G.Adj r e := fun h => by
      have hm : e ∈ ({p, q} : Finset V) := hr_nb ▸ (mem_neighborFinset G r e).mpr h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1; exact hep h1; exact heq h1
    by_cases h_de : G.Adj d e
    · have hE : G.edgeSet = {s(p, q), s(q, r), s(r, p), s(p, d), s(d, e), s(e, p)} := by
        ext s; induction s using Sym2.ind with | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hxy
          rcases hall_p x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hall_p y with rfl | rfl | rfl | rfl | rfl
          all_goals
            first
            | exact absurd hxy (G.loopless.irrefl _)
            | exact absurd hxy hq_nadj_d | exact absurd hxy.symm hq_nadj_d
            | exact absurd hxy hq_nadj_e | exact absurd hxy.symm hq_nadj_e
            | exact absurd hxy hr_nadj_d | exact absurd hxy.symm hr_nadj_d
            | exact absurd hxy hr_nadj_e | exact absurd hxy.symm hr_nadj_e
            | simp [Sym2.eq_swap]
        · rintro (h | h | h | h | h | h) <;> change s(x, y) ∈ G.edgeSet <;> rw [h]
          · exact h_pq
          · exact h_qr
          · exact h_rp
          · exact h_pd
          · exact h_de
          · exact h_pe.symm
      exact hasPathListDecomp_bowtie G hpq hpr hdp.symm hep.symm hqr hdq.symm
        heq.symm hdr.symm her.symm hde hE
    · have hE : G.edgeSet = {s(p, q), s(q, r), s(r, p), s(p, d), s(p, e)} := by
        ext s; induction s using Sym2.ind with | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hxy
          rcases hall_p x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hall_p y with rfl | rfl | rfl | rfl | rfl
          all_goals
            first
            | exact absurd hxy (G.loopless.irrefl _)
            | exact absurd hxy hq_nadj_d | exact absurd hxy.symm hq_nadj_d
            | exact absurd hxy hq_nadj_e | exact absurd hxy.symm hq_nadj_e
            | exact absurd hxy hr_nadj_d | exact absurd hxy.symm hr_nadj_d
            | exact absurd hxy hr_nadj_e | exact absurd hxy.symm hr_nadj_e
            | exact absurd hxy h_de | exact absurd hxy.symm h_de
            | simp [Sym2.eq_swap]
        · rintro (h | h | h | h | h) <;> change s(x, y) ∈ G.edgeSet <;> rw [h]
          · exact h_pq
          · exact h_qr
          · exact h_rp
          · exact h_pd
          · exact h_pe
      exact hasPathListDecomp_tri_two_leaves G hpq hpr hdp.symm hep.symm hqr
        hdq.symm heq.symm hdr.symm her.symm hde hE
  have htwo_deg4 : ∀ (p q r : V),
      p ≠ q → p ≠ r → q ≠ r → d ≠ p → d ≠ q → d ≠ r → e ≠ p → e ≠ q → e ≠ r →
      G.degree p = 4 → G.degree q = 4 →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
    intro p q r hpq hpr hqr hdp hdq hdr hep heq her hp4 hq4
    have h_pq : G.Adj p q := hadj_of_deg4 p hp4 q hpq.symm
    have h_pr : G.Adj p r := hadj_of_deg4 p hp4 r hpr.symm
    have h_pd : G.Adj p d := hadj_of_deg4 p hp4 d hdp
    have h_pe : G.Adj p e := hadj_of_deg4 p hp4 e hep
    have h_qr : G.Adj q r := hadj_of_deg4 q hq4 r hqr.symm
    have h_qd : G.Adj q d := hadj_of_deg4 q hq4 d hdq
    have h_qe : G.Adj q e := hadj_of_deg4 q hq4 e heq
    let E7 : Finset (Sym2 V) := {s(p, q), s(p, r), s(p, d), s(p, e), s(q, r), s(q, d), s(q, e)}
    have hE7_sub : E7 ⊆ G.edgeFinset := by
      intro s hs; simp only [E7, Finset.mem_insert, Finset.mem_singleton] at hs
      rw [mem_edgeFinset]
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_pq
      · exact h_pr
      · exact h_pd
      · exact h_pe
      · exact h_qr
      · exact h_qd
      · exact h_qe
    have hE7_card : E7.card = 7 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair]
      · exact sym2_ne (Or.inr hde) (Or.inl heq.symm)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨sym2_ne (Or.inr hdr.symm) (Or.inl hdq.symm), sym2_ne (Or.inr her.symm) (Or.inl heq.symm)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨sym2_ne (Or.inl hpq) (Or.inl hpr), sym2_ne (Or.inl hpq) (Or.inl hdp.symm),
          sym2_ne (Or.inl hpq) (Or.inl hep.symm)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨sym2_ne (Or.inr hde) (Or.inl hep.symm), sym2_ne (Or.inl hpq) (Or.inl hpr),
          sym2_ne (Or.inl hpq) (Or.inl hdp.symm), sym2_ne (Or.inl hpq) (Or.inl hep.symm)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨sym2_ne (Or.inr hdr.symm) (Or.inl hdp.symm), sym2_ne (Or.inr her.symm) (Or.inl hep.symm),
          sym2_ne (Or.inl hpq) (Or.inl hpr), sym2_ne (Or.inl hpq) (Or.inl hdp.symm),
          sym2_ne (Or.inl hpq) (Or.inl hep.symm)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨sym2_ne (Or.inr hqr) (Or.inl hpr), sym2_ne (Or.inr hdq.symm) (Or.inl hdp.symm),
          sym2_ne (Or.inr heq.symm) (Or.inl hep.symm), sym2_ne (Or.inl hpq) (Or.inl hpr),
          sym2_ne (Or.inl hpq) (Or.inl hdp.symm), sym2_ne (Or.inl hpq) (Or.inl hep.symm)⟩
    have hEq : E7 = G.edgeFinset := Finset.eq_of_subset_of_card_le hE7_sub (by omega)
    have hE : G.edgeSet = {s(p, q), s(p, r), s(p, d), s(p, e), s(q, r), s(q, d), s(q, e)} := by
      ext s; rw [← mem_edgeFinset, ← hEq]; simp [E7]
    exact hasPathListDecomp_k5_minus_K3 G hpq hpr hdp.symm hep.symm hqr hdq.symm
      heq.symm hdr.symm her.symm hde hE
  rcases hdeg_24 a (Or.inl rfl) with ha2 | ha4 <;>
  rcases hdeg_24 b (Or.inr (Or.inl rfl)) with hb2 | hb4 <;>
  rcases hdeg_24 c (Or.inr (Or.inr rfl)) with hc2 | hc4
  · exfalso
    have hnb_a : G.neighborFinset a = {b, c} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hbc_ne, card_neighborFinset_eq_degree, ha2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact hab; exact hca.symm
    have hnb_b : G.neighborFinset b = {a, c} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hac_ne, card_neighborFinset_eq_degree, hb2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact hab.symm; exact hbc
    have hnb_c : G.neighborFinset c = {a, b} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab_ne, card_neighborFinset_eq_degree, hc2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact hca; exact hbc.symm
    have hclosed : ∀ x ∈ ({a, b, c} : Finset V), ∀ y : V, G.Adj x y → y ∈ ({a, b, c} : Finset V) := by
      intro x hx y hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx <;> subst x
      · have hm : y ∈ ({b, c} : Finset V) := hnb_a ▸ (mem_neighborFinset G a y).mpr hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
      · have hm : y ∈ ({a, c} : Finset V) := hnb_b ▸ (mem_neighborFinset G b y).mpr hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
      · have hm : y ∈ ({a, b} : Finset V) := hnb_c ▸ (mem_neighborFinset G c y).mpr hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
    obtain ⟨p⟩ := hconn a d
    have hd_in : d ∈ ({a, b, c} : Finset V) := by
      suffices ∀ {x y : V} (q : G.Walk x y), x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) from
        this p (by simp)
      intro x y q
      induction q with
      | nil => exact id
      | cons hxr _ ih => intro hx; exact ih (hclosed _ hx _ hxr)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with h | h | h
    · exact hda h
    · exact hdb h
    · exact hdc h
  · exact hone_deg4 c a b hac_ne.symm hbc_ne.symm hab_ne hdc hda hdb hec hea heb
      hca hab hbc hc4 ha2 hb2 (fun z => by rcases hall5 z with rfl | rfl | rfl | rfl | rfl <;> tauto)
  · exact hone_deg4 b a c hab_ne.symm hbc_ne hac_ne hdb hda hdc heb hea hec
      hab.symm hca.symm hbc.symm hb4 ha2 hc2 (fun z => by rcases hall5 z with rfl | rfl | rfl | rfl | rfl <;> tauto)
  · exact htwo_deg4 b c a hbc_ne hab_ne.symm hac_ne.symm hdb hdc hda heb hec hea hb4 hc4
  · exact hone_deg4 a b c hab_ne hac_ne hbc_ne hda hdb hdc hea heb hec hab hbc hca ha4 hb2 hc2 hall5
  · exact htwo_deg4 a c b hac_ne hab_ne hbc_ne.symm hda hdc hdb hea hec heb ha4 hc4
  · exact htwo_deg4 a b c hab_ne hac_ne hbc_ne hda hdb hdc hea heb hec ha4 hb4
  · exfalso
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hd_ge3 : 3 ≤ G.degree d := by
      have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset d := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with hz | hz | hz <;> subst z
        · exact (hadj_of_deg4 a ha4 d hda).symm
        · exact (hadj_of_deg4 b hb4 d hdb).symm
        · exact (hadj_of_deg4 c hc4 d hdc).symm
      have hc3' : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc_ne]; simp [hab_ne, hac_ne]
      have := Finset.card_le_card hsub; rw [hc3', card_neighborFinset_eq_degree] at this; exact this
    have he_ge3 : 3 ≤ G.degree e := by
      have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset e := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with hz | hz | hz <;> subst z
        · exact (hadj_of_deg4 a ha4 e hea).symm
        · exact (hadj_of_deg4 b hb4 e heb).symm
        · exact (hadj_of_deg4 c hc4 e hec).symm
      have hc3' : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc_ne]; simp [hab_ne, hac_ne]
      have := Finset.card_le_card hsub; rw [hc3', card_neighborFinset_eq_degree] at this; exact this
    have hsum_eq : ∑ z : V, G.degree z =
        G.degree a + G.degree b + G.degree c + G.degree d + G.degree e := by
      have huniv : (Finset.univ : Finset V) = {a, b, c, d, e} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hall5 z
      rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair hde]
      · ring
      · simp [hdc.symm, hec.symm]
      · simp [hbc_ne, hdb.symm, heb.symm]
      · simp [hab_ne, hac_ne, hda.symm, hea.symm]
    omega

/-- Helper: sum of even natural numbers over a Finset is even. -/
private lemma finset_sum_even {V : Type*} [DecidableEq V] (s : Finset V) (f : V → ℕ)
    (h : ∀ w ∈ s, Even (f w)) : Even (∑ w ∈ s, f w) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt]
    exact (h x (Finset.mem_insert_self _ _)).add
      (ih (fun w hw => h w (Finset.mem_insert_of_mem hw)))

/-- Helper: 5-vertex connected Eulerian graph with `≤ 7` edges (`C₅`, bowtie, or `K₅ - K₃`)
decomposes into `≤ 2` paths! -/
private lemma card_five_all_even_le_seven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard5 : Fintype.card V = 5) (hm_le7 : G.edgeFinset.card ≤ 7)
    (hall_even : ∀ z : V, Even (G.degree z)) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 2 := by
  classical
  have hall_24 : ∀ z : V, G.degree z = 2 ∨ G.degree z = 4 := by
    intro z
    have hlt := G.degree_lt_card_verts z
    have hpos : 0 < G.degree z := by
      have hlt1 : ({z} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_singleton, Finset.card_univ, hcard5]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
      obtain ⟨y, hy⟩ := exists_adj_of_connected_ne hconn (fun h => hw (Finset.mem_singleton.mpr h.symm))
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G z y).mpr hy⟩
    rcases hall_even z with ⟨k, hk⟩
    omega
  let D4 : Finset V := Finset.univ.filter (fun z : V => G.degree z = 4)
  have hsum_D4 : ∑ z : V, G.degree z = 10 + 2 * D4.card := by
    have hpt : ∀ z : V, G.degree z = 2 + if z ∈ D4 then 2 else 0 := by
      intro z
      simp only [D4, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hall_24 z with h2 | h4
      · rw [h2]; simp
      · rw [h4]; simp
    calc ∑ z : V, G.degree z = ∑ z : V, (2 + if z ∈ D4 then 2 else 0) :=
          Finset.sum_congr rfl (fun z _ => hpt z)
      _ = (∑ _z : V, 2) + ∑ z : V, (if z ∈ D4 then 2 else 0) := Finset.sum_add_distrib
      _ = 10 + 2 * D4.card := by simp [hcard5, mul_comm]
  have hsum_edges := G.sum_degrees_eq_twice_card_edges
  have hD4_le2 : D4.card ≤ 2 := by omega
  have hadj_of_deg4 : ∀ x : V, G.degree x = 4 → ∀ y : V, y ≠ x → G.Adj x y := by
    intro x hx4 y hyx
    have hnb : G.neighborFinset x = Finset.univ.erase x :=
      Finset.eq_of_subset_of_card_le
        (fun z hz => Finset.mem_erase.mpr ⟨((mem_neighborFinset G x z).mp hz).ne.symm, Finset.mem_univ _⟩)
        (by rw [card_neighborFinset_eq_degree, hx4, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hcard5])
    exact (mem_neighborFinset G x y).mp (hnb ▸ Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩)
  by_cases hD0 : D4.card = 0
  · have h2reg : ∀ z : V, G.degree z = 2 := by
      intro z
      rcases hall_24 z with h2 | h4
      · exact h2
      · exfalso
        have hzD : z ∈ D4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
        have := Finset.card_pos.mpr ⟨z, hzD⟩
        omega
    obtain ⟨v1, cyc, hcyc, hcyc_e, _⟩ := isCycleGraph_of_connected_two_regular G hconn h2reg
    obtain ⟨P₁, P₂, h12, hcov⟩ := split_cycle_into_two_paths ⟨v1, cyc, hcyc⟩
    refine ⟨[P₁, P₂], ⟨?_, ?_⟩, by simp⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact h12, List.pairwise_singleton _ _⟩
    · rw [← hcyc_e, ← hcov]; ext s; simp [edgeUnion]
  · by_cases hD1 : D4.card = 1
    · obtain ⟨p, hpD⟩ := Finset.card_eq_one.mp hD1
      have hp_mem : p ∈ D4 := by rw [hpD]; exact Finset.mem_singleton_self _
      have hp4 : G.degree p = 4 := (Finset.mem_filter.mp hp_mem).2
      have hother2 : ∀ z : V, z ≠ p → G.degree z = 2 := by
        intro z hzp
        rcases hall_24 z with h2 | h4
        · exact h2
        · exfalso
          have hzD : z ∈ D4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
          rw [hpD, Finset.mem_singleton] at hzD
          exact hzp hzD
      have hlt1 : ({p} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_singleton, Finset.card_univ, hcard5]; omega
      obtain ⟨q, _, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
      have hqp : q ≠ p := fun h => hq_not (Finset.mem_singleton.mpr h)
      have h_pq : G.Adj p q := hadj_of_deg4 p hp4 q hqp
      have hq2 : G.degree q = 2 := hother2 q hqp
      have hlt_q : ({p} : Finset V).card < (G.neighborFinset q).card := by
        rw [Finset.card_singleton, card_neighborFinset_eq_degree, hq2]; omega
      obtain ⟨r, hrN, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_q
      have h_qr : G.Adj q r := (mem_neighborFinset G q r).mp hrN
      have hrp : r ≠ p := fun h => hr_not (Finset.mem_singleton.mpr h)
      have h_rp : G.Adj r p := (hadj_of_deg4 p hp4 r hrp).symm
      exact card_five_le_seven_of_even_triangle G hconn hcard5 hm_le7 h_pq h_qr h_rp
        (hall_even p) (hall_even q) (hall_even r)
    · have hD2 : D4.card = 2 := by omega
      obtain ⟨p, q, hpq, hDpair⟩ := Finset.card_eq_two.mp hD2
      have hp_mem : p ∈ D4 := by rw [hDpair]; exact Finset.mem_insert_self _ _
      have hq_mem : q ∈ D4 := by rw [hDpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hp4 : G.degree p = 4 := (Finset.mem_filter.mp hp_mem).2
      have hq4 : G.degree q = 4 := (Finset.mem_filter.mp hq_mem).2
      obtain ⟨r, _, _, _, _, _, hrp, hrq, _, _, _, _, _⟩ := exists_five_verts_from_two hcard5 hpq
      exact card_five_le_seven_of_even_triangle G hconn hcard5 hm_le7
        (hadj_of_deg4 p hp4 q hpq.symm) (hadj_of_deg4 q hq4 r hrq) (hadj_of_deg4 p hp4 r hrp).symm
        (hall_even p) (hall_even q) (hall_even r)

/-- **Complete Base Case (`Fintype.card V ≤ 5`):**
EVERY connected finite simple graph `G` on `≤ 5` vertices with `¬IsBPException G` decomposes
into `≤ Fintype.card V / 2` edge-disjoint simple paths! -/
theorem hasPathListDecomp_card_le_five_of_not_exc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hle5 : Fintype.card V ≤ 5) (hnot : ¬IsBPException G) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  -- If `G[V_E]` is a forest, `pyber_1996_clean` immediately closes it in `≤ Fintype.card V / 2` paths!
  by_cases hfor : IsEvenForest G
  · obtain ⟨L, hclean, hlen⟩ := pyber_1996_clean G hfor
    exact ⟨L, hclean.1, hlen⟩
  · -- Otherwise `evenSubgraph G` has a simple cycle `c` (`3 ≤ c.length ≤ Fintype.card V ≤ 5`)!
    unfold IsEvenForest SimpleGraph.IsAcyclic at hfor
    push Not at hfor
    obtain ⟨v₀, c, hc_cyc⟩ := hfor
    have hle_ev : evenSubgraph G ≤ G := fun _ _ h => h.1
    let cG : G.Walk v₀ v₀ := c.mapLe hle_ev
    have hcG : cG.IsCycle := hc_cyc.mapLe hle_ev
    have hcG_len_ge3 : 3 ≤ cG.length := hcG.three_le_length
    have hcG_len_le : cG.length ≤ Fintype.card V := by
      have h1 : cG.length = cG.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
      rw [h1, ← List.toFinset_card_of_nodup hcG.support_nodup]
      exact Finset.card_le_univ _
    have hcG_even : ∀ u ∈ cG.support, Even (G.degree u) := by
      intro u hu
      have hu_c : u ∈ c.support := by simpa [cG, Walk.mapLe, Walk.support_map] using hu
      have hc_not_nil : ¬c.Nil := by cases c with | nil => exact absurd rfl hc_cyc.ne_nil | cons _ _ => intro h; cases h
      obtain ⟨w, hw⟩ := exists_adj_of_mem_support_of_not_nil c hc_not_nil hu_c
      exact hw.2.1
    -- Case split on `Fintype.card V ∈ {3, 4, 5}`!
    by_cases hcard3 : Fintype.card V = 3
    · -- `|V| = 3` and `cG` is a 3-cycle → `IsK3 G`, contradiction!
      exfalso; apply hnot; left
      refine ⟨hcard3, fun a b hab => ?_⟩
      -- Every vertex in a 3-cycle on 3 vertices has degree 2, hence adjacent to all other vertices!
      have hcG_ham : ∀ z : V, z ∈ cG.support := by
        have hcard_tail : cG.support.tail.toFinset.card = 3 := by
          rw [List.toFinset_card_of_nodup hcG.support_nodup, List.length_tail, Walk.length_support]
          omega
        have huniv : cG.support.tail.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hcard_tail, hcard3])
        intro z
        exact List.mem_of_mem_tail (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ z))
      have ha_deg : G.degree a = 2 := by
        have hlt := G.degree_lt_card_verts a
        rcases hcG_even a (hcG_ham a) with ⟨k, hk⟩
        have hpos : 0 < G.degree a := by
          obtain ⟨w, hw⟩ := exists_adj_of_connected_ne hconn hab
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset G a w).mpr hw⟩
        omega
      have hnb_eq : G.neighborFinset a = Finset.univ.erase a := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz; rw [Finset.mem_erase]; exact ⟨((mem_neighborFinset G a z).mp hz).ne.symm, Finset.mem_univ _⟩
        · rw [card_neighborFinset_eq_degree, ha_deg, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hcard3]
      exact (mem_neighborFinset G a b).mp (hnb_eq ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
    · by_cases hcard4 : Fintype.card V = 4
      · -- `|V| = 4`: every vertex on `cG` has even degree `< 4`, hence degree 2!
        -- Therefore `cG` is a connected component of `G`; by `G.Connected`, `cG` spans all 4 vertices
        -- and `G.edgeSet = cG.toSubgraph.edgeSet` (a 4-cycle `C₄`, which splits into 2 paths)!
        have hcG_deg2 : ∀ u ∈ cG.support, G.degree u = 2 := by
          intro u hu
          have hlt := G.degree_lt_card_verts u
          have h2 : 2 ≤ G.degree u := by
            -- `u` lies on `cG`, so `u` has 2 incident edges in `cG`!
            have hle_inc : (cG.edges.toFinset.filter (fun e => u ∈ e)).card ≤ (G.incidenceFinset u).card := by
              refine Finset.card_le_card (fun e he => ?_)
              simp only [Finset.mem_filter, List.mem_toFinset] at he
              rw [mem_incidenceFinset]
              exact ⟨cG.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph cG).mpr he.1), he.2⟩
            rw [card_incidenceFinset_eq_degree] at hle_inc
            -- `u` is on a cycle, so `2` incident edges on `cG`!
            have h2_c : 2 ≤ (cG.edges.toFinset.filter (fun e => u ∈ e)).card := by
              let c' := cG.rotate u hu
              have hc' : c'.IsCycle := hcG.rotate hu
              have hlen3 : 3 ≤ c'.length := hc'.three_le_length
              have hedge_eq : cG.edges.toFinset = c'.edges.toFinset := by
                ext e; simp only [List.mem_toFinset]
                rw [← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph,
                  congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate cG hu)]
              rw [hedge_eq]
              cases hc'_eq : c' with
              | nil => exact absurd hc'_eq hc'.ne_nil
              | @cons _ y₁ _ hxy₁ p =>
                cases hpr : p.reverse with
                | nil => exact absurd rfl hxy₁.ne
                | @cons _ y₂ _ hxy₂ qrev =>
                  have hp_eq : p = qrev.reverse.append (Walk.cons hxy₂.symm Walk.nil) := by
                    have h1 := congrArg Walk.reverse hpr; simpa [Walk.reverse_cons] using h1
                  have hy12 : y₁ ≠ y₂ := by
                    intro h; subst h
                    have hmem : s(u, y₁) ∈ p.edges := by
                      rw [hp_eq, Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append]
                      exact Or.inr (by simp [Sym2.eq_swap])
                    exact ((Walk.cons_isCycle_iff p hxy₁).mp (hc'_eq ▸ hc')).2 hmem
                  have hsub2 : ({s(u, y₁), s(u, y₂)} : Finset (Sym2 V)) ⊆
                      (Walk.cons hxy₁ p).edges.toFinset.filter (fun e => u ∈ e) := by
                    intro e he
                    simp only [Finset.mem_insert, Finset.mem_singleton] at he
                    simp only [Finset.mem_filter, List.mem_toFinset]
                    rcases he with rfl | rfl
                    · exact ⟨by simp, Sym2.mem_mk_left u y₁⟩
                    · exact ⟨by rw [hp_eq, Walk.edges_cons, Walk.edges_append, Walk.edges_cons,
                        Walk.edges_nil]; simp [Sym2.eq_swap], Sym2.mem_mk_left u y₂⟩
                  have hpair : ({s(u, y₁), s(u, y₂)} : Finset (Sym2 V)).card = 2 := by
                    rw [Finset.card_pair]
                    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hy12 h2
                    · exact hxy₂.ne h1
                  exact hpair ▸ Finset.card_le_card hsub2
            omega
          rcases hcG_even u hu with ⟨k, hk⟩
          omega
        -- Every edge of `G` incident to `u ∈ cG.support` is in `cG.edges` (since both have card 2)!
        have hcG_closed : ∀ u ∈ cG.support, ∀ w : V, G.Adj u w → s(u, w) ∈ cG.edges := by
          intro u hu w huw
          have hsub : cG.edges.toFinset.filter (fun e => u ∈ e) ⊆ G.incidenceFinset u := by
            intro e he; simp only [Finset.mem_filter, List.mem_toFinset] at he
            rw [mem_incidenceFinset]
            exact ⟨cG.toSubgraph.edgeSet_subset ((Walk.mem_edges_toSubgraph cG).mpr he.1), he.2⟩
          -- `cG` has ≥ 2 edges incident to `u`, and `G` has exactly 2 edges incident to `u`!
          have h2_c : 2 ≤ (cG.edges.toFinset.filter (fun e => u ∈ e)).card := by
            let c' := cG.rotate u hu
            have hc' : c'.IsCycle := hcG.rotate hu
            have hedge_eq : cG.edges.toFinset = c'.edges.toFinset := by
              ext e; simp only [List.mem_toFinset]
              rw [← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph,
                congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate cG hu)]
            rw [hedge_eq]
            cases hc'_eq : c' with
            | nil => exact absurd hc'_eq hc'.ne_nil
            | @cons _ y₁ _ hxy₁ p =>
              cases hpr : p.reverse with
              | nil => exact absurd rfl hxy₁.ne
              | @cons _ y₂ _ hxy₂ qrev =>
                have hp_eq : p = qrev.reverse.append (Walk.cons hxy₂.symm Walk.nil) := by
                  have h1 := congrArg Walk.reverse hpr; simpa [Walk.reverse_cons] using h1
                have hy12 : y₁ ≠ y₂ := by
                  intro h; subst h
                  have hmem : s(u, y₁) ∈ p.edges := by
                    rw [hp_eq, Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append]
                    exact Or.inr (by simp [Sym2.eq_swap])
                  exact ((Walk.cons_isCycle_iff p hxy₁).mp (hc'_eq ▸ hc')).2 hmem
                have hsub2 : ({s(u, y₁), s(u, y₂)} : Finset (Sym2 V)) ⊆
                    (Walk.cons hxy₁ p).edges.toFinset.filter (fun e => u ∈ e) := by
                  intro e he
                  simp only [Finset.mem_insert, Finset.mem_singleton] at he
                  simp only [Finset.mem_filter, List.mem_toFinset]
                  rcases he with rfl | rfl
                  · exact ⟨by simp, Sym2.mem_mk_left u y₁⟩
                  · exact ⟨by rw [hp_eq, Walk.edges_cons, Walk.edges_append, Walk.edges_cons,
                      Walk.edges_nil]; simp [Sym2.eq_swap], Sym2.mem_mk_left u y₂⟩
                have hpair : ({s(u, y₁), s(u, y₂)} : Finset (Sym2 V)).card = 2 := by
                  rw [Finset.card_pair]
                  intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hy12 h2
                  · exact hxy₂.ne h1
                exact hpair ▸ Finset.card_le_card hsub2
          have heq : cG.edges.toFinset.filter (fun e => u ∈ e) = G.incidenceFinset u :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_incidenceFinset_eq_degree, hcG_deg2 u hu]; exact h2_c)
          have hmem : s(u, w) ∈ G.incidenceFinset u := by
            rw [mem_incidenceFinset]; exact ⟨huw, Sym2.mem_mk_left u w⟩
          rw [← heq, Finset.mem_filter, List.mem_toFinset] at hmem
          exact hmem.1
        -- Hence `G.edgeSet = cG.toSubgraph.edgeSet` (connectedness pulls every vertex into `cG.support`!)
        have hcG_all : ∀ z : V, z ∈ cG.support := by
          intro z
          obtain ⟨p⟩ := hconn v₀ z
          suffices ∀ {a b : V} (q : G.Walk a b), a ∈ cG.support → b ∈ cG.support from
            this p (Walk.start_mem_support cG)
          intro a b q
          induction q with
          | nil => exact id
          | @cons a r b har q' ih =>
            intro ha
            exact ih (Walk.snd_mem_support_of_mem_edges cG (hcG_closed a ha r har))
        have hG_eq_cG : cG.toSubgraph.edgeSet = G.edgeSet := by
          ext e; induction e using Sym2.ind with | _ a b =>
          constructor
          · exact fun h => cG.toSubgraph.edgeSet_subset h
          · intro hab; rw [Walk.mem_edges_toSubgraph]; exact hcG_closed a (hcG_all a) b hab
        obtain ⟨P₁, P₂, h12, hcov⟩ := split_cycle_into_two_paths ⟨v₀, cG, hcG⟩
        refine ⟨[P₁, P₂], ⟨?_, ?_⟩, by simp [hcard4]⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact h12, List.pairwise_singleton _ _⟩
        · rw [← hG_eq_cG, ← hcov]
          ext e; simp [edgeUnion]
      · -- `Fintype.card V = 5`!
        have hcard5 : Fintype.card V = 5 := by omega
        -- Check `G.edgeFinset.card` (`≤ 10`, cannot be 10 (`K₅`) or 9 (`K₅ - e`), and `G` has an even cycle!)
        have hm_le10 : G.edgeFinset.card ≤ 10 := by
          have hsum := G.sum_degrees_eq_twice_card_edges
          have h4 : ∀ v : V, G.degree v ≤ 4 := fun v => by have := G.degree_lt_card_verts v; omega
          have hle20 : ∑ v : V, G.degree v ≤ 20 := by
            calc ∑ v : V, G.degree v ≤ ∑ _v : V, 4 := Finset.sum_le_sum (fun v _ => h4 v)
              _ = 4 * Fintype.card V := by simp [mul_comm]
              _ = 20 := by omega
          omega
        -- Helper: `G.edgeFinset.card = 10 → IsK5 G`
        have hm_ne10 : G.edgeFinset.card ≠ 10 := by
          intro h10
          apply hnot; right; left
          refine ⟨hcard5, fun a b hab => ?_⟩
          have hsum := G.sum_degrees_eq_twice_card_edges
          have h4 : ∀ v : V, G.degree v ≤ 4 := fun v => by have := G.degree_lt_card_verts v; omega
          have ha4 : G.degree a = 4 := by
            by_contra hlt
            have ha3 : G.degree a ≤ 3 := by have := h4 a; omega
            have hsum_le : ∑ v : V, G.degree v ≤ 19 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              have hrest : ∑ v ∈ Finset.univ.erase a, G.degree v ≤ 16 := by
                calc ∑ v ∈ Finset.univ.erase a, G.degree v
                    ≤ ∑ _v ∈ Finset.univ.erase a, 4 := Finset.sum_le_sum (fun v _ => h4 v)
                  _ = (Finset.univ.erase a).card * 4 := by simp
                  _ = 16 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
              omega
            omega
          have hnb : G.neighborFinset a = Finset.univ.erase a :=
            Finset.eq_of_subset_of_card_le
              (fun z hz => Finset.mem_erase.mpr ⟨((mem_neighborFinset G a z).mp hz).ne.symm, Finset.mem_univ _⟩)
              (by rw [card_neighborFinset_eq_degree, ha4, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, hcard5])
          exact (mem_neighborFinset G a b).mp (hnb ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
        -- Helper: `G.edgeFinset.card = 9 → IsK5MinusE G`
        have hm_ne9 : G.edgeFinset.card ≠ 9 := by
          intro h9
          apply hnot; right; right
          -- The complement `Gᶜ` has `10 - 9 = 1` edge `s(x, y)`!
          have hc_card : Gᶜ.edgeFinset.card = 1 := by
            have hsum := G.sum_degrees_eq_twice_card_edges
            have hsumc := Gᶜ.sum_degrees_eq_twice_card_edges
            have hdeg_add : ∀ v : V, G.degree v + Gᶜ.degree v = 4 := by
              intro v
              rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
              have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
                rw [Finset.disjoint_left]; intro z hz1 hz2
                exact ((mem_neighborFinset Gᶜ v z).mp hz2).2 ((mem_neighborFinset G v z).mp hz1)
              have hun : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
                ext z; simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase,
                  Finset.mem_univ, and_true, compl_adj]
                by_cases hzv : z = v
                · subst hzv; simp
                · by_cases h : G.Adj v z <;> simp [hzv, h, Ne.symm hzv]
              rw [← Finset.card_union_of_disjoint hdisj, hun,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
            have htot : ∑ v : V, G.degree v + ∑ v : V, Gᶜ.degree v = 20 := by
              rw [← Finset.sum_add_distrib]
              calc ∑ v : V, (G.degree v + Gᶜ.degree v) = ∑ _v : V, 4 := Finset.sum_congr rfl (fun v _ => hdeg_add v)
                _ = 20 := by simp [hcard5]
            omega
          obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hc_card
          induction e₀ using Sym2.ind with | _ x y =>
          have hxy_c : Gᶜ.Adj x y := by
            have : s(x, y) ∈ Gᶜ.edgeFinset := by rw [he₀]; exact Finset.mem_singleton_self _
            exact mem_edgeFinset.mp this
          refine ⟨hcard5, x, y, hxy_c.ne, fun p q => ?_⟩
          constructor
          · intro hpq
            refine ⟨hpq.ne, fun heq => ?_⟩
            have : s(p, q) ∈ Gᶜ.edgeFinset := by rw [he₀, heq]; exact Finset.mem_singleton_self _
            exact (mem_edgeFinset.mp this).2 hpq
          · rintro ⟨hne, hnes⟩
            by_contra hna
            have hmemc : s(p, q) ∈ Gᶜ.edgeFinset := mem_edgeFinset.mpr ⟨hne, hna⟩
            rw [he₀, Finset.mem_singleton] at hmemc
            exact hnes hmemc
        -- Now `G.edgeFinset.card ≤ 8`!
        -- Case A: `G.edgeFinset.card = 8` → complement `Gᶜ` has 2 edges (`P₃` or `2K₂`) → 2 paths!
        by_cases hm8 : G.edgeFinset.card = 8
        · have hc_card : Gᶜ.edgeFinset.card = 2 := by
            have hsum := G.sum_degrees_eq_twice_card_edges
            have hsumc := Gᶜ.sum_degrees_eq_twice_card_edges
            have hdeg_add : ∀ v : V, G.degree v + Gᶜ.degree v = 4 := by
              intro v
              rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
              have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
                rw [Finset.disjoint_left]; intro z hz1 hz2
                exact ((mem_neighborFinset Gᶜ v z).mp hz2).2 ((mem_neighborFinset G v z).mp hz1)
              have hun : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
                ext z; simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase,
                  Finset.mem_univ, and_true, compl_adj]
                by_cases hzv : z = v
                · subst hzv; simp
                · by_cases h : G.Adj v z <;> simp [hzv, h, Ne.symm hzv]
              rw [← Finset.card_union_of_disjoint hdisj, hun,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
            have htot : ∑ v : V, G.degree v + ∑ v : V, Gᶜ.degree v = 20 := by
              rw [← Finset.sum_add_distrib]
              calc ∑ v : V, (G.degree v + Gᶜ.degree v) = ∑ _v : V, 4 := Finset.sum_congr rfl (fun v _ => hdeg_add v)
                _ = 20 := by simp [hcard5]
            omega
          obtain ⟨e₁, e₂, he12, hpair⟩ := Finset.card_eq_two.mp hc_card
          induction e₁ using Sym2.ind with | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with | _ a₂ b₂ =>
          have hadj1 : Gᶜ.Adj a₁ b₁ := mem_edgeFinset.mp (hpair ▸ Finset.mem_insert_self _ _)
          have hadj2 : Gᶜ.Adj a₂ b₂ := mem_edgeFinset.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hab1 : a₁ ≠ b₁ := hadj1.ne
          have hab2 : a₂ ≠ b₂ := hadj2.ne
          have hG_adj : ∀ p q : V, G.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(a₁, b₁) ∧ s(p, q) ≠ s(a₂, b₂) := by
            intro p q
            constructor
            · intro hpq
              refine ⟨hpq.ne, fun h => ?_, fun h => ?_⟩
              · have hm : s(p, q) ∈ Gᶜ.edgeFinset := by rw [hpair, h]; exact Finset.mem_insert_self _ _
                exact (mem_edgeFinset.mp hm).2 hpq
              · have hm : s(p, q) ∈ Gᶜ.edgeFinset := by rw [hpair, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                exact (mem_edgeFinset.mp hm).2 hpq
            · rintro ⟨hne, h1, h2⟩
              by_contra hna
              have hm : s(p, q) ∈ Gᶜ.edgeFinset := mem_edgeFinset.mpr ⟨hne, hna⟩
              rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h; exact h1 h; exact h2 h
          obtain ⟨L, hdec, hlen⟩ := decomp_k5_minus_two_edges G hcard5 hab1 hab2 he12 hG_adj
          exact ⟨L, hdec, by omega⟩
        · -- Now `G.edgeFinset.card ≤ 7` and `cG` is an even cycle (`length ∈ {3, 4, 5}`)!
          -- Wait: if `cG.length = 5`, then all 5 vertices have even degree (`2` or `4`), sum ≤ 14!
          -- If all 5 have deg 2 → `C₅` (2 paths!). If one has deg 4 → deg seq `(2,2,2,2,4)` (bowtie, 2 paths!).
          -- If two have deg 4 → deg seq `(2,2,2,4,4)` (`K₅ - K₃`, 2 paths!).
          -- Same for `cG.length = 4` (4 even vertices + 1 vertex: sum even → 5th vertex ALSO even! Cannot be 0 since connected, so deg ≥ 2 → all 5 even, sum ∈ {10, 12, 14}!).
          -- For `cG.length = 3`: 3 even vertices `{a, b, c}` on `cG` + 2 outside vertices `{d, e}`!
          -- Every vertex of `{a, b, c}` has even degree (`2` or `4`)!
          -- Look at `G - E(cG)`: has `≤ 7 - 3 = 4` edges!
          -- Wait: if `∃ u ∈ cG` with `deg_G(u) = 4`, then `u` is adjacent to ALL 4 other vertices (both `d` and `e`!).
          -- Check how many vertices of `{a, b, c}` have `deg = 4`:
          --   * 0 vertices of deg 4 → all `{a,b,c}` have deg 2 → disconnected from `{d,e}`! Contradiction!
          --   * 1 vertex `a` of deg 4 (`b, c` have deg 2!): delete `{b, c}` → `G - {b, c}` has 3 vertices `{a, d, e}`:
          --       - if `¬G.Adj d e`: `G - {b, c}` is the single path `[d, a, e]` (1 path!), absorb triangle `{a,b,c}` → **2 paths!**
          --       - if `G.Adj d e`: `G` is the **bowtie** `{a, b, c, d, e}` → `hasPathListDecomp_bowtie` → **2 paths!**
          --   * 2 vertices `a, b` of deg 4 (`c` has deg 2!): `a, b` are adjacent to ALL vertices `{c, d, e}` (`7` edges already: `ab, ac, bc, ad, ae, bd, be`!), since `|E| ≤ 7`, NO edge `d-e` → `K₅ - K₃` (`2` paths: `[c, a, d, b, e]`, `[e, a, b, c]`!)!
          --   * 3 vertices `a, b, c` of deg 4 → `a,b,c` each have 2 edges to `{d, e}` + 3 inside = `9` edges > 7! Impossible!
          -- **WHOA!! THAT SINGLE CASE SPLIT ON `cG.length = 3` vs `4` vs `5` IS SO SHORT AND CRYSTAL CLEAR!!**
          have hm_le7 : G.edgeFinset.card ≤ 7 := by omega
          by_cases hc3 : cG.length = 3
          · cases hcG_eq : cG with
            | nil => rw [hcG_eq] at hc3; simp at hc3
            | @cons _ b _ hab w1 =>
              cases w1 with
              | nil => rw [hcG_eq] at hc3; simp at hc3
              | @cons _ c _ hbc w2 =>
                cases w2 with
                | nil => rw [hcG_eq] at hc3; simp at hc3
                | @cons _ a' _ hca w3 =>
                  cases w3 with
                  | cons _ _ => rw [hcG_eq] at hc3; simp at hc3
                  | nil =>
                    have hv0_ev : Even (G.degree v₀) := hcG_even v₀ (by rw [hcG_eq]; simp)
                    have hb_ev : Even (G.degree b) := hcG_even b (by rw [hcG_eq]; simp)
                    have hc_ev : Even (G.degree c) := hcG_even c (by rw [hcG_eq]; simp)
                    obtain ⟨L, hdec, hlen⟩ :=
                      card_five_le_seven_of_even_triangle G hconn hcard5 hm_le7 hab hbc hca hv0_ev hb_ev hc_ev
                    exact ⟨L, hdec, by omega⟩
          · -- `cG.length ∈ {4, 5}`: ≥ 4 even vertices on 5 vertices + even degree sum ⇒ ALL 5 vertices are EVEN (`2` or `4`)!
            have hall_even : ∀ z : V, Even (G.degree z) := by
              have hcard_c : 4 ≤ cG.support.tail.toFinset.card := by
                rw [List.toFinset_card_of_nodup hcG.support_nodup, List.length_tail, Walk.length_support]
                omega
              intro z
              by_cases hz : z ∈ cG.support.tail.toFinset
              · exact hcG_even z (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
              · -- `cG.support.tail.toFinset` has card 4 = `(Finset.univ.erase z).card`, so `z` is the UNIQUE vertex outside!
                have hsub : cG.support.tail.toFinset ⊆ Finset.univ.erase z :=
                  fun w hw => Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hw), Finset.mem_univ _⟩
                have heq : cG.support.tail.toFinset = Finset.univ.erase z :=
                  Finset.eq_of_subset_of_card_le hsub (by
                    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]; exact hcard_c)
                have hsum_all := G.sum_degrees_eq_twice_card_edges
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), ← heq] at hsum_all
                have hrest_even : Even (∑ w ∈ cG.support.tail.toFinset, G.degree w) :=
                  finset_sum_even _ _ (fun w hw => hcG_even w (List.mem_of_mem_tail (List.mem_toFinset.mp hw)))
                rcases hrest_even with ⟨k, hk⟩
                exact ⟨G.edgeFinset.card - k, by omega⟩
            obtain ⟨L, hdec, hlen⟩ := card_five_all_even_le_seven G hconn hcard5 hm_le7 hall_even
            exact ⟨L, hdec, by omega⟩


end Erdos583.C2BPExceptionsAndC5
