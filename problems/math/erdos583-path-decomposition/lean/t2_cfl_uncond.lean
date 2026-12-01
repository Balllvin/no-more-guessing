import T2ChuFanLiu2021

/-!
# `T2ChuFanLiu2021Uncond`: Upgraded Chu–Fan–Liu (2021) Lift Suite, Generalized Ordered-Matching Engine & Sharp Master Reduction

Built directly on top of `T2ChuFanLiu2021.olean` (which transitively imports `BonamyPerrett2019`,
`C3BPComponentAssembly`, `C3BPReductions`, `C1TriFreeUncond`, `C1OrderedEvenMatching`, `C5PyberClean`).
Zero `sorry`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats`, strictly
`[propext, Classical.choice, Quot.sound]`.

## Architecture
- **Section 1:** Zero-edge-addition two-vertex deletion lifts (`del_pair_common_even_nbrs_lift[_induce]`,
  `del_pair_adj_even_nbrs_lift[_induce]`, `del_4w4_tri_edge_lift[_induce]`, `isV6Indep_deleteEdges`) —
  eliminates `PG(2,3)+O`, `Subdiv(K₇)`, `U₄-W-U₄`, and the 39-vertex `K₄ - e` extremal graph!
- **Section 2:** Zero-exception degree-2 triangle, `C₄`, and `K₂,₂` lifts (`addOneEdgeGraph`,
  `subdivide_pathList_two`, `tri22d_lift`, `tri24d_lift_adj`, `tri24d_lift_nonadj`,
  `del_2deg2_C4_lift`, `del_2_4_K22_lift`).
- **Section 3:** Degree-4 edge super-lifts & `IsV6Indep` closures (`bpC3Graph_isV6Indep`,
  `bp_C4_cross_lift`, `twin4TwoEdgesGraph_isV6Indep`, `twin4_nonK5_lift_twoNonEdges`,
  `twin4_nonK5_lift_oneNonEdge`, `splice_C3_into_path_avoiding_one`, `bp_C4_C3_splice_lift`).
- **Section 4:** Unconditional ALL-`Δ` Generalized Ordered-Matching Engine (`IsOrderMatchReducible`,
  `isOrderMatchReducible_of_isDeg2Reducible`, `clean_gallai_of_orderMatchReducible_GE`,
  `strongBP_of_orderMatchReducible_GE`, `erdos_583_of_orderMatchReducible_GE`) & Shortest-Cycle
  Dichotomy (`shortest_cycle_chordless`, `shortest_cycle_common_outside_nbr`,
  `shortest_cycle_deg3_matching_or_K23` — kills `Heawood+O`, `Petersen+O`, `Q₃+O`, and ALL
  girth-≥5 cubic triangle-free `G[V_E]` graphs!).
- **Section 5:** Master Upgraded Chu–Fan–Liu (2021) Strong-Induction Assembly (`HasCFLFullReduction`,
  `strongBP_of_isV6Indep_full_fin_of_remaining`, `strongBP_of_isV6Indep_full_of_remaining`,
  `erdos_583_of_isV6Indep_full_of_remaining`).
-/

namespace Erdos583.T2ChuFanLiu2021Uncond

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C1SemiMatching
open Erdos583.C5PyberClean
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C3H2BookProofs7And8
open Erdos583.T2ChuFanLiu2021

/- ============================================================================
   SECTION 1: Unified Zero-Edge-Addition Two-Vertex Deletion Lifts
   ============================================================================ -/


private lemma sym2_eq_iff_s1 {V : Type*} {a b x y : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

private lemma walk_support_mapLe_s1 {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {a b : V} (w : H.Walk a b) : (w.mapLe hle).support = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, ih]

private def liftPieceLe_s1 {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (P : PathPiece H) : PathPiece G :=
  { fst := P.fst, snd := P.snd,
    walk := P.walk.mapLe hle,
    isPath := by
      refine Walk.IsPath.mk' ?_
      rw [walk_support_mapLe_s1]; exact P.isPath.support_nodup,
    ne_ends := P.ne_ends }

private lemma liftPieceLe_s1_edgeSet {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (P : PathPiece H) :
    (liftPieceLe_s1 hle P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [liftPieceLe_s1, Walk.mem_edges_toSubgraph, Walk.mapLe, Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ x y => simpa [Sym2.map_mk] using he'
  · intro he
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with | _ x y => simp [Sym2.map_mk]

private lemma odd_has_endpoint_idx {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hdec : IsPathListDecomp H L)
    {x : V} (hodd : Odd (H.degree x)) :
    ∃ i : Fin L.length, x = (L[i]).fst ∨ x = (L[i]).snd := by
  have hec_pos : 0 < endCount L x := by
    have h1 := C1LocalPivot.one_le_endCount_of_odd_degree hdec hodd
    omega
  have : ∀ (M : List (PathPiece H)), 0 < endCount M x →
      ∃ i : Fin M.length, x = (M[i]).fst ∨ x = (M[i]).snd := by
    intro M
    induction M with
    | nil => simp [endCount]
    | cons P rest ih =>
      intro hpos
      rw [endCount_cons] at hpos
      by_cases h1 : x = P.fst
      · exact ⟨⟨0, by simp⟩, Or.inl h1⟩
      · by_cases h2 : x = P.snd
        · exact ⟨⟨0, by simp⟩, Or.inr h2⟩
        · have hrest : 0 < endCount rest x := by simp [h1, h2] at hpos; omega
          obtain ⟨j, hj⟩ := ih hrest
          exact ⟨⟨j.1 + 1, by simp [j.2]⟩, hj⟩
  exact this L hec_pos

private lemma pigeonhole_three_odd {V : Type*} {H : SimpleGraph V}
    {L : List (PathPiece H)} {x₁ x₂ x₃ : V}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hx₁ : ∃ i : Fin L.length, x₁ = (L[i]).fst ∨ x₁ = (L[i]).snd)
    (hx₂ : ∃ i : Fin L.length, x₂ = (L[i]).fst ∨ x₂ = (L[i]).snd)
    (hx₃ : ∃ i : Fin L.length, x₃ = (L[i]).fst ∨ x₃ = (L[i]).snd) :
    ∃ (y₁ y₂ y₃ : V) (i₁ i₂ : Fin L.length),
      ({y₁, y₂, y₃} : Set V) = {x₁, x₂, x₃} ∧
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      i₁ ≠ i₂ ∧
      (y₁ = (L[i₁]).fst ∨ y₁ = (L[i₁]).snd) ∧
      (y₂ = (L[i₂]).fst ∨ y₂ = (L[i₂]).snd) := by
  obtain ⟨i₁, hi₁⟩ := hx₁
  obtain ⟨i₂, hi₂⟩ := hx₂
  obtain ⟨i₃, hi₃⟩ := hx₃
  by_cases h12i : i₁ = i₂
  · subst i₂
    have h13i : i₁ ≠ i₃ := by
      intro heq; subst i₃
      rcases hi₁ with h1 | h1 <;> rcases hi₂ with h2 | h2 <;> rcases hi₃ with h3 | h3
      · exact h12 (h1.trans h2.symm)
      · exact h12 (h1.trans h2.symm)
      · exact h13 (h1.trans h3.symm)
      · exact h23 (h2.trans h3.symm)
      · exact h23 (h2.trans h3.symm)
      · exact h13 (h1.trans h3.symm)
      · exact h12 (h1.trans h2.symm)
      · exact h12 (h1.trans h2.symm)
    refine ⟨x₁, x₃, x₂, i₁, i₃, ?_, h13, h12, h23.symm, h13i, hi₁, hi₃⟩
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · refine ⟨x₁, x₂, x₃, i₁, i₂, rfl, h12, h13, h23, h12i, hi₁, hi₂⟩

private lemma pigeonhole_fixed_and_two_odd {V : Type*} {H : SimpleGraph V}
    {L : List (PathPiece H)} {w b₁ b₂ : V}
    (hwb₁ : w ≠ b₁) (hwb₂ : w ≠ b₂) (hb₁₂ : b₁ ≠ b₂)
    (hw : ∃ i : Fin L.length, w = (L[i]).fst ∨ w = (L[i]).snd)
    (hb₁ : ∃ i : Fin L.length, b₁ = (L[i]).fst ∨ b₁ = (L[i]).snd)
    (hb₂ : ∃ i : Fin L.length, b₂ = (L[i]).fst ∨ b₂ = (L[i]).snd) :
    ∃ (b_cov b_rem : V) (i_w i_b : Fin L.length),
      ((b_cov = b₁ ∧ b_rem = b₂) ∨ (b_cov = b₂ ∧ b_rem = b₁)) ∧
      i_w ≠ i_b ∧
      (w = (L[i_w]).fst ∨ w = (L[i_w]).snd) ∧
      (b_cov = (L[i_b]).fst ∨ b_cov = (L[i_b]).snd) := by
  obtain ⟨i_w, hi_w⟩ := hw
  obtain ⟨i₁, hi₁⟩ := hb₁
  obtain ⟨i₂, hi₂⟩ := hb₂
  by_cases h1 : i_w = i₁
  · subst i₁
    have h2 : i_w ≠ i₂ := by
      intro heq; subst i₂
      rcases hi_w with hw' | hw' <;> rcases hi₁ with h1' | h1' <;> rcases hi₂ with h2' | h2'
      · exact hwb₁ (hw'.trans h1'.symm)
      · exact hwb₁ (hw'.trans h1'.symm)
      · exact hwb₂ (hw'.trans h2'.symm)
      · exact hb₁₂ (h1'.trans h2'.symm)
      · exact hb₁₂ (h1'.trans h2'.symm)
      · exact hwb₂ (hw'.trans h2'.symm)
      · exact hwb₁ (hw'.trans h1'.symm)
      · exact hwb₁ (hw'.trans h1'.symm)
    exact ⟨b₂, b₁, i_w, i₂, Or.inr ⟨rfl, rfl⟩, h2, hi_w, hi₂⟩
  · exact ⟨b₁, b₂, i_w, i₁, Or.inl ⟨rfl, rfl⟩, h1, hi_w, hi₁⟩

private lemma exists_assign_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj]
    {L_H : List (PathPiece H)} (hdec : IsPathListDecomp H L_H)
    (S : Finset V) (u : V) (hSle : S.card ≤ 3)
    (hS : ∀ x ∈ S, Odd (H.degree x) ∧ G.Adj x u) :
    ∃ (f : Fin L_H.length → Option V) (rem : Option V),
      (∀ i x, f i = some x → x ∈ S ∧ (x = (L_H[i]).fst ∨ x = (L_H[i]).snd) ∧ G.Adj x u) ∧
      (∀ i j x, f i = some x → f j = some x → i = j) ∧
      (∀ x, rem = some x → x ∈ S ∧ G.Adj x u ∧ ∀ i, f i ≠ some x) ∧
      (∀ x ∈ S, (∃ i, f i = some x) ∨ rem = some x) := by
  have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcard with h0 | h1 | h2 | h3
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨fun _ => none, none, by simp, by simp, by simp, fun x hx => by simp [hSe] at hx⟩
  · obtain ⟨x₁, hSe⟩ := Finset.card_eq_one.mp h1
    have hx1 : x₁ ∈ S := hSe ▸ Finset.mem_singleton_self x₁
    refine ⟨fun _ => none, some x₁, by simp, by simp, ?_, ?_⟩
    · intro x hx; cases hx; exact ⟨hx1, (hS x₁ hx1).2, fun _ => by simp⟩
    · intro x hx; rw [hSe, Finset.mem_singleton] at hx; subst x; exact Or.inr rfl
  · obtain ⟨x₁, x₂, h12, hSe⟩ := Finset.card_eq_two.mp h2
    have hx1 : x₁ ∈ S := hSe ▸ by simp
    have hx2 : x₂ ∈ S := hSe ▸ by simp
    obtain ⟨i₁, hi₁⟩ := odd_has_endpoint_idx hdec (hS x₁ hx1).1
    refine ⟨fun i => if i = i₁ then some x₁ else none, some x₂, ?_, ?_, ?_, ?_⟩
    · intro i x h
      by_cases hi : i = i₁
      · subst i; simp only [ite_true, Option.some.injEq] at h; subst x
        exact ⟨hx1, hi₁, (hS x₁ hx1).2⟩
      · simp [hi] at h
    · intro i j x hi hj
      by_cases h1' : i = i₁ <;> by_cases h2' : j = i₁
      · exact h1'.trans h2'.symm
      · simp [h2'] at hj
      · simp [h1'] at hi
      · simp [h1'] at hi
    · intro x hx; cases hx
      refine ⟨hx2, (hS x₂ hx2).2, fun i => ?_⟩
      by_cases hi : i = i₁
      · simp [hi, h12]
      · simp [hi]
    · intro x hx
      rw [hSe] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl ⟨i₁, by simp⟩
      · exact Or.inr rfl
  · obtain ⟨x₁, x₂, x₃, h12, h13, h23, hSe⟩ := Finset.card_eq_three.mp h3
    have hx1 : x₁ ∈ S := hSe ▸ by simp
    have hx2 : x₂ ∈ S := hSe ▸ by simp
    have hx3 : x₃ ∈ S := hSe ▸ by simp
    obtain ⟨y₁, y₂, y₃, i₁, i₂, hset, hy12, hy13, hy23, hi12, hyi1, hyi2⟩ :=
      pigeonhole_three_odd h12 h13 h23
        (odd_has_endpoint_idx hdec (hS x₁ hx1).1)
        (odd_has_endpoint_idx hdec (hS x₂ hx2).1)
        (odd_has_endpoint_idx hdec (hS x₃ hx3).1)
    have hmemS : ∀ z, z ∈ S ↔ z = y₁ ∨ z = y₂ ∨ z = y₃ := by
      intro z
      have h1' : z ∈ ({y₁, y₂, y₃} : Set V) ↔ z ∈ ({x₁, x₂, x₃} : Set V) := by rw [hset]
      rw [hSe]; simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h1'.symm
    have hy1S : y₁ ∈ S := (hmemS y₁).mpr (Or.inl rfl)
    have hy2S : y₂ ∈ S := (hmemS y₂).mpr (Or.inr (Or.inl rfl))
    have hy3S : y₃ ∈ S := (hmemS y₃).mpr (Or.inr (Or.inr rfl))
    refine ⟨fun i => if i = i₁ then some y₁ else if i = i₂ then some y₂ else none, some y₃,
      ?_, ?_, ?_, ?_⟩
    · intro i x h
      dsimp only at h
      by_cases h1' : i = i₁
      · subst i; simp only [ite_true, Option.some.injEq] at h; subst x
        exact ⟨hy1S, hyi1, (hS y₁ hy1S).2⟩
      · rw [if_neg h1'] at h
        by_cases h2' : i = i₂
        · subst i; simp only [ite_true, Option.some.injEq] at h; subst x
          exact ⟨hy2S, hyi2, (hS y₂ hy2S).2⟩
        · simp [h2'] at h
    · intro i j x hi hj
      dsimp only at hi hj
      by_cases h1i : i = i₁
      · subst i; simp only [ite_true, Option.some.injEq] at hi; subst x
        by_cases h1j : j = i₁
        · exact h1j.symm
        · rw [if_neg h1j] at hj
          by_cases h2j : j = i₂
          · simp only [h2j, ite_true, Option.some.injEq] at hj; exact absurd hj.symm hy12
          · simp [h2j] at hj
      · rw [if_neg h1i] at hi
        by_cases h2i : i = i₂
        · subst i; simp only [ite_true, Option.some.injEq] at hi; subst x
          by_cases h1j : j = i₁
          · simp only [h1j, ite_true, Option.some.injEq] at hj; exact absurd hj hy12
          · rw [if_neg h1j] at hj
            by_cases h2j : j = i₂
            · exact h2j.symm
            · simp [h2j] at hj
        · simp [h2i] at hi
    · intro x hx; cases hx
      refine ⟨hy3S, (hS y₃ hy3S).2, fun i => ?_⟩
      dsimp only
      by_cases h1' : i = i₁
      · simp [h1', hy13]
      · rw [if_neg h1']
        by_cases h2' : i = i₂
        · simp [h2', hy23]
        · simp [h2']
    · intro x hx
      rcases (hmemS x).mp hx with rfl | rfl | rfl
      · exact Or.inl ⟨i₁, by simp⟩
      · exact Or.inl ⟨i₂, by simp [hi12.symm]⟩
      · exact Or.inr rfl

private def extendOneEnd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {a u : V}
    (ha : a = P.fst ∨ a = P.snd) (hadj : G.Adj a u) (hu : u ∉ P.walk.support) :
    PathPiece G :=
  if h1 : a = P.fst then
    { fst := u, snd := P.snd,
      walk := Walk.cons (h1 ▸ hadj.symm) P.walk,
      isPath := Walk.IsPath.cons P.isPath hu,
      ne_ends := fun h => hu (h ▸ Walk.end_mem_support P.walk) }
  else
    have h2 : a = P.snd := ha.resolve_left h1
    { fst := u, snd := P.fst,
      walk := Walk.cons (h2 ▸ hadj.symm) P.walk.reverse,
      isPath := Walk.IsPath.cons P.isPath.reverse (by rwa [Walk.support_reverse, List.mem_reverse]),
      ne_ends := fun h => hu (h ▸ Walk.start_mem_support P.walk) }

private lemma extendOneEnd_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {a u : V}
    (ha : a = P.fst ∨ a = P.snd) (hadj : G.Adj a u) (hu : u ∉ P.walk.support) :
    (extendOneEnd P ha hadj hu).walk.toSubgraph.edgeSet =
      insert s(a, u) P.walk.toSubgraph.edgeSet := by
  by_cases h1 : a = P.fst
  · have hEq : extendOneEnd P ha hadj hu =
        { fst := u, snd := P.snd,
          walk := Walk.cons (h1 ▸ hadj.symm) P.walk,
          isPath := Walk.IsPath.cons P.isPath hu,
          ne_ends := fun h => hu (h ▸ Walk.end_mem_support P.walk) } := dif_pos h1
    rw [hEq]; ext e; simp [h1, Sym2.eq_swap]
  · have h2 : a = P.snd := ha.resolve_left h1
    have hEq : extendOneEnd P ha hadj hu =
        { fst := u, snd := P.fst,
          walk := Walk.cons (h2 ▸ hadj.symm) P.walk.reverse,
          isPath := Walk.IsPath.cons P.isPath.reverse (by rwa [Walk.support_reverse, List.mem_reverse]),
          ne_ends := fun h => hu (h ▸ Walk.start_mem_support P.walk) } := dif_neg h1
    rw [hEq]; ext e; simp [h2, Sym2.eq_swap]

private def extendBothEnds {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {a b u₁ u₂ : V}
    (ha : a = P.fst ∨ a = P.snd) (hb : b = P.fst ∨ b = P.snd) (hab : a ≠ b)
    (hu₁ : G.Adj a u₁) (hu₂ : G.Adj b u₂)
    (hu12 : u₁ ≠ u₂) (hu1_not : u₁ ∉ P.walk.support) (hu2_not : u₂ ∉ P.walk.support) :
    PathPiece G :=
  let P1 := extendOneEnd P ha hu₁ hu1_not
  have hb1 : b = P1.fst ∨ b = P1.snd := by
    by_cases h1 : a = P.fst
    · have hEq : P1 =
          { fst := u₁, snd := P.snd,
            walk := Walk.cons (h1 ▸ hu₁.symm) P.walk,
            isPath := Walk.IsPath.cons P.isPath hu1_not,
            ne_ends := fun h => hu1_not (h ▸ Walk.end_mem_support P.walk) } := dif_pos h1
      rw [hEq]; exact Or.inr (hb.resolve_left (fun h => hab (h1.trans h.symm)))
    · have h2 : a = P.snd := ha.resolve_left h1
      have hEq : P1 =
          { fst := u₁, snd := P.fst,
            walk := Walk.cons (h2 ▸ hu₁.symm) P.walk.reverse,
            isPath := Walk.IsPath.cons P.isPath.reverse (by rwa [Walk.support_reverse, List.mem_reverse]),
            ne_ends := fun h => hu1_not (h ▸ Walk.start_mem_support P.walk) } := dif_neg h1
      rw [hEq]; exact Or.inr (hb.resolve_right (fun h => hab (h2.trans h.symm)))
  have hu2_not1 : u₂ ∉ P1.walk.support := by
    by_cases h1 : a = P.fst
    · have hEq : P1 =
          { fst := u₁, snd := P.snd,
            walk := Walk.cons (h1 ▸ hu₁.symm) P.walk,
            isPath := Walk.IsPath.cons P.isPath hu1_not,
            ne_ends := fun h => hu1_not (h ▸ Walk.end_mem_support P.walk) } := dif_pos h1
      rw [hEq]; simp [hu12.symm, hu2_not]
    · have h2 : a = P.snd := ha.resolve_left h1
      have hEq : P1 =
          { fst := u₁, snd := P.fst,
            walk := Walk.cons (h2 ▸ hu₁.symm) P.walk.reverse,
            isPath := Walk.IsPath.cons P.isPath.reverse (by rwa [Walk.support_reverse, List.mem_reverse]),
            ne_ends := fun h => hu1_not (h ▸ Walk.start_mem_support P.walk) } := dif_neg h1
      rw [hEq]; simp [hu12.symm, hu2_not]
  extendOneEnd P1 hb1 hu₂ hu2_not1

private lemma extendBothEnds_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {a b u₁ u₂ : V}
    (ha : a = P.fst ∨ a = P.snd) (hb : b = P.fst ∨ b = P.snd) (hab : a ≠ b)
    (hu₁ : G.Adj a u₁) (hu₂ : G.Adj b u₂)
    (hu12 : u₁ ≠ u₂) (hu1_not : u₁ ∉ P.walk.support) (hu2_not : u₂ ∉ P.walk.support) :
    (extendBothEnds P ha hb hab hu₁ hu₂ hu12 hu1_not hu2_not).walk.toSubgraph.edgeSet =
      insert s(a, u₁) (insert s(b, u₂) P.walk.toSubgraph.edgeSet) := by
  unfold extendBothEnds
  rw [extendOneEnd_edgeSet, extendOneEnd_edgeSet]
  ext e; simp only [Set.mem_insert_iff]; tauto

private def optEdge {V : Type*} (u : V) : Option V → Set (Sym2 V)
  | none => ∅
  | some x => {s(x, u)}

private def mkExtPiece {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (hu1_not : u₁ ∉ P.walk.support) (hu2_not : u₂ ∉ P.walk.support)
    (oA oB : Option V)
    (hA : ∀ a, oA = some a → (a = P.fst ∨ a = P.snd) ∧ G.Adj a u₁)
    (hB : ∀ b, oB = some b → (b = P.fst ∨ b = P.snd) ∧ G.Adj b u₂)
    (hAB : ∀ a b, oA = some a → oB = some b → a ≠ b) : PathPiece G :=
  match oA, oB, hA, hB, hAB with
  | none, none, _, _, _ => P
  | some a, none, hA', _, _ =>
    extendOneEnd P (hA' a rfl).1 (hA' a rfl).2 hu1_not
  | none, some b, _, hB', _ =>
    extendOneEnd P (hB' b rfl).1 (hB' b rfl).2 hu2_not
  | some a, some b, hA', hB', hAB' =>
    extendBothEnds P (hA' a rfl).1 (hB' b rfl).1 (hAB' a b rfl rfl)
      (hA' a rfl).2 (hB' b rfl).2 hu12 hu1_not hu2_not

private lemma mkExtPiece_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (hu1_not : u₁ ∉ P.walk.support) (hu2_not : u₂ ∉ P.walk.support)
    (oA oB : Option V)
    (hA : ∀ a, oA = some a → (a = P.fst ∨ a = P.snd) ∧ G.Adj a u₁)
    (hB : ∀ b, oB = some b → (b = P.fst ∨ b = P.snd) ∧ G.Adj b u₂)
    (hAB : ∀ a b, oA = some a → oB = some b → a ≠ b) :
    (mkExtPiece P hu12 hu1_not hu2_not oA oB hA hB hAB).walk.toSubgraph.edgeSet =
      (optEdge u₁ oA ∪ optEdge u₂ oB) ∪ P.walk.toSubgraph.edgeSet := by
  cases oA with
  | none =>
    cases oB with
    | none => simp [mkExtPiece, optEdge]
    | some b =>
      simp only [mkExtPiece, optEdge, extendOneEnd_edgeSet, Set.empty_union, Set.singleton_union]
  | some a =>
    cases oB with
    | none =>
      simp only [mkExtPiece, optEdge, extendOneEnd_edgeSet, Set.union_empty, Set.singleton_union]
    | some b =>
      simp only [mkExtPiece, optEdge, extendBothEnds_edgeSet]
      ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; tauto

private theorem lift_of_two_endpoint_maps {V : Type*} [DecidableEq V]
    {H G : SimpleGraph V} (hle : H ≤ G)
    {u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (hu1_iso : ∀ x : V, ¬ H.Adj u₁ x) (hu2_iso : ∀ x : V, ¬ H.Adj u₂ x)
    {L_H : List (PathPiece H)} (hdec : IsPathListDecomp H L_H)
    (fA : Fin L_H.length → Option V) (fB : Fin L_H.length → Option V)
    (hfA_end : ∀ i a, fA i = some a → (a = (L_H[i]).fst ∨ a = (L_H[i]).snd) ∧ G.Adj a u₁)
    (hfB_end : ∀ i b, fB i = some b → (b = (L_H[i]).fst ∨ b = (L_H[i]).snd) ∧ G.Adj b u₂)
    (hfA_inj : ∀ i j a, fA i = some a → fA j = some a → i = j)
    (hfB_inj : ∀ i j b, fB i = some b → fB j = some b → i = j)
    (hfAB_disj : ∀ i a b, fA i = some a → fB i = some b → a ≠ b)
    (Q : PathPiece G)
    (hQ_disj_H : Disjoint Q.walk.toSubgraph.edgeSet H.edgeSet)
    (hQ_disj_A : ∀ i a, fA i = some a → s(a, u₁) ∉ Q.walk.toSubgraph.edgeSet)
    (hQ_disj_B : ∀ i b, fB i = some b → s(b, u₂) ∉ Q.walk.toSubgraph.edgeSet)
    (hAB_edge_disj : ∀ i a j b, fA i = some a → fB j = some b → s(a, u₁) ≠ s(b, u₂))
    (hcov : ∀ e ∈ G.edgeSet,
      e ∈ H.edgeSet ∨ e ∈ Q.walk.toSubgraph.edgeSet ∨
      (∃ i a, fA i = some a ∧ e = s(a, u₁)) ∨
      (∃ j b, fB j = some b ∧ e = s(b, u₂))) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length = L_H.length + 1 := by
  have hu_not_supp : ∀ (i : Fin L_H.length) (u : V), (∀ x, ¬ H.Adj u x) →
      u ∉ (liftPieceLe_s1 hle (L_H[i])).walk.support := by
    intro i u hiso hu
    rw [liftPieceLe_s1, walk_support_mapLe_s1] at hu
    rcases hL : L_H[i] with ⟨p, q, w, _, hne⟩
    rw [hL] at hu
    dsimp only at hu hne
    have : ∀ {a b : V} (w' : H.Walk a b), w'.length ≠ 0 → u ∈ w'.support → False := by
      intro a b w'
      induction w' with
      | nil => intro h _; exact h rfl
      | @cons a₁ a₂ a₃ h12 rest ih =>
        intro _ hm
        simp only [Walk.support_cons, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact hiso a₂ h12
        · cases rest with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hm'
            subst hm'; exact hiso a₁ h12.symm
          | cons h23 rest' => exact ih (by simp) hm'
    exact this w (fun h => hne (Walk.eq_of_length_eq_zero h)) hu
  let mkPiece (i : Fin L_H.length) : PathPiece G :=
    mkExtPiece (liftPieceLe_s1 hle (L_H[i])) hu12
      (hu_not_supp i u₁ hu1_iso) (hu_not_supp i u₂ hu2_iso)
      (fA i) (fB i) (hfA_end i) (hfB_end i) (hfAB_disj i)
  let addE (i : Fin L_H.length) : Set (Sym2 V) :=
    optEdge u₁ (fA i) ∪ optEdge u₂ (fB i)
  have hmk_edge : ∀ i : Fin L_H.length,
      (mkPiece i).walk.toSubgraph.edgeSet =
        addE i ∪ (L_H[i]).walk.toSubgraph.edgeSet := fun i =>
    (mkExtPiece_edgeSet (liftPieceLe_s1 hle (L_H[i])) hu12
      (hu_not_supp i u₁ hu1_iso) (hu_not_supp i u₂ hu2_iso)
      (fA i) (fB i) (hfA_end i) (hfB_end i) (hfAB_disj i)).trans
      (by rw [liftPieceLe_s1_edgeSet])
  have hadd_not_H : ∀ i : Fin L_H.length, Disjoint (addE i) H.edgeSet := by
    intro i; rw [Set.disjoint_left]; intro e he heH
    dsimp only [addE] at he
    rcases he with h1 | h2
    · cases hA : fA i with
      | none => rw [hA] at h1; exact h1
      | some a =>
        rw [hA, optEdge, Set.mem_singleton_iff] at h1; subst h1
        exact hu1_iso a heH.symm
    · cases hB : fB i with
      | none => rw [hB] at h2; exact h2
      | some b =>
        rw [hB, optEdge, Set.mem_singleton_iff] at h2; subst h2
        exact hu2_iso b heH.symm
  have hadd_disj : ∀ i j : Fin L_H.length, i ≠ j → Disjoint (addE i) (addE j) := by
    intro i j hij; rw [Set.disjoint_left]; intro e hei hej
    dsimp only [addE] at hei hej
    rcases hei with h1i | h2i <;> rcases hej with h1j | h2j
    · cases hAi : fA i with
      | none => rw [hAi] at h1i; exact h1i
      | some a =>
        cases hAj : fA j with
        | none => rw [hAj] at h1j; exact h1j
        | some a' =>
          rw [hAi, optEdge, Set.mem_singleton_iff] at h1i
          rw [hAj, optEdge, Set.mem_singleton_iff] at h1j
          rcases sym2_eq_iff_s1.mp (h1i.symm.trans h1j) with ⟨rfl, _⟩ | ⟨ha_eq, _⟩
          · exact hij (hfA_inj i j a hAi hAj)
          · exact (hfA_end i a hAi).2.ne ha_eq
    · cases hAi : fA i with
      | none => rw [hAi] at h1i; exact h1i
      | some a =>
        cases hBj : fB j with
        | none => rw [hBj] at h2j; exact h2j
        | some b =>
          rw [hAi, optEdge, Set.mem_singleton_iff] at h1i
          rw [hBj, optEdge, Set.mem_singleton_iff] at h2j
          exact hAB_edge_disj i a j b hAi hBj (h1i.symm.trans h2j)
    · cases hBi : fB i with
      | none => rw [hBi] at h2i; exact h2i
      | some b =>
        cases hAj : fA j with
        | none => rw [hAj] at h1j; exact h1j
        | some a =>
          rw [hBi, optEdge, Set.mem_singleton_iff] at h2i
          rw [hAj, optEdge, Set.mem_singleton_iff] at h1j
          exact hAB_edge_disj j a i b hAj hBi (h1j.symm.trans h2i)
    · cases hBi : fB i with
      | none => rw [hBi] at h2i; exact h2i
      | some b =>
        cases hBj : fB j with
        | none => rw [hBj] at h2j; exact h2j
        | some b' =>
          rw [hBi, optEdge, Set.mem_singleton_iff] at h2i
          rw [hBj, optEdge, Set.mem_singleton_iff] at h2j
          rcases sym2_eq_iff_s1.mp (h2i.symm.trans h2j) with ⟨rfl, _⟩ | ⟨hb_eq, _⟩
          · exact hij (hfB_inj i j b hBi hBj)
          · exact (hfB_end i b hBi).2.ne hb_eq
  let L_ext : List (PathPiece G) := List.ofFn mkPiece
  have hpw_LH : ∀ i j : Fin L_H.length, i ≠ j →
      Disjoint (L_H[i]).walk.toSubgraph.edgeSet (L_H[j]).walk.toSubgraph.edgeSet := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hdec.1 i.1 j.1 i.2 j.2 hlt
    · exact (List.pairwise_iff_getElem.mp hdec.1 j.1 i.1 j.2 i.2 hgt).symm
  have hsub_H : ∀ i : Fin L_H.length, (L_H[i]).walk.toSubgraph.edgeSet ⊆ H.edgeSet :=
    fun i => (L_H[i]).walk.toSubgraph.edgeSet_subset
  have hpw_ext : PairwiseEdgeDisj L_ext := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [L_ext, List.length_ofFn] at ha hb
    simp only [L_ext]
    rw [List.getElem_ofFn, List.getElem_ofFn]
    let ia : Fin L_H.length := ⟨a, ha⟩
    let ib : Fin L_H.length := ⟨b, hb⟩
    have hne : ia ≠ ib := fun h => by
      have : ia.1 = ib.1 := congrArg Fin.val h
      dsimp [ia, ib] at this; omega
    have hmkA := hmk_edge ia
    have hmkB := hmk_edge ib
    dsimp only [ia, ib] at hmkA hmkB
    rw [hmkA, hmkB]
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨hadd_disj ia ib hne, Disjoint.mono_right (hsub_H ib) (hadd_not_H ia)⟩,
       Set.disjoint_union_right.mpr ⟨(Disjoint.mono_right (hsub_H ia) (hadd_not_H ib)).symm, hpw_LH ia ib hne⟩⟩
  have hQ_disj_ext : ∀ P ∈ L_ext, Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro P hP
    rw [List.mem_ofFn] at hP
    rcases hP with ⟨i, rfl⟩
    rw [hmk_edge i, Set.disjoint_union_right]
    refine ⟨?_, Disjoint.mono_right (hsub_H i) hQ_disj_H⟩
    rw [Set.disjoint_left]; intro e heQ hei
    dsimp only [addE] at hei
    rcases hei with h1 | h2
    · cases hA : fA i with
      | none => rw [hA] at h1; exact h1
      | some a => rw [hA, optEdge, Set.mem_singleton_iff] at h1; subst h1; exact hQ_disj_A i a hA heQ
    · cases hB : fB i with
      | none => rw [hB] at h2; exact h2
      | some b => rw [hB, optEdge, Set.mem_singleton_iff] at h2; subst h2; exact hQ_disj_B i b hB heQ
  refine ⟨Q :: L_ext, ⟨?_, ?_⟩, by simp [L_ext]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    exact ⟨hQ_disj_ext, hpw_ext⟩
  · ext e
    rw [edgeUnion_cons]
    simp only [Set.mem_union, edgeUnion, Set.mem_iUnion, exists_prop, L_ext, List.mem_ofFn]
    constructor
    · rintro (heQ | ⟨_, ⟨i, rfl⟩, hei⟩)
      · exact Q.walk.toSubgraph.edgeSet_subset heQ
      · exact (mkPiece i).walk.toSubgraph.edgeSet_subset hei
    · intro heG
      rcases hcov e heG with heH | heQ | ⟨i, a, hAi, rfl⟩ | ⟨j, b, hBj, rfl⟩
      · have hm : e ∈ edgeUnion L_H := hdec.2.symm ▸ heH
        rcases Set.mem_iUnion₂.mp hm with ⟨P, hPL, heP⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hPL
        exact Or.inr ⟨mkPiece ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, by rw [hmk_edge]; exact Or.inr heP⟩
      · exact Or.inl heQ
      · refine Or.inr ⟨mkPiece i, ⟨i, rfl⟩, ?_⟩
        rw [hmk_edge i]; exact Or.inl (Or.inl (by simp [hAi, optEdge]))
      · refine Or.inr ⟨mkPiece j, ⟨j, rfl⟩, ?_⟩
        rw [hmk_edge j]; exact Or.inl (Or.inr (by simp [hBj, optEdge]))

/- ### Section 1.1: `del_pair_common_even_nbrs_lift` -/

theorem del_pair_common_even_nbrs_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w : V} (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hu1w : G.Adj u₁ w) (hu2w : G.Adj u₂ w)
    (hA_le : ((G.neighborFinset u₁).erase w).card ≤ 3)
    (hB_le : ((G.neighborFinset u₂).erase w).card ≤ 3)
    (hdisj : Disjoint ((G.neighborFinset u₁).erase w) ((G.neighborFinset u₂).erase w))
    (hA_ev : ∀ a ∈ (G.neighborFinset u₁).erase w, Even (G.degree a))
    (hB_ev : ∀ b ∈ (G.neighborFinset u₂).erase w, Even (G.degree b))
    {L_H : List (PathPiece (deleteVertexEdges (deleteVertexEdges G u₁) u₂))}
    (hdec : IsPathListDecomp (deleteVertexEdges (deleteVertexEdges G u₁) u₂) L_H) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length = L_H.length + 1 := by
  classical
  let H := deleteVertexEdges (deleteVertexEdges G u₁) u₂
  have hle : H ≤ G := (deleteVertexEdges_le _ _).trans (deleteVertexEdges_le _ _)
  have hu1_iso : ∀ x : V, ¬ H.Adj u₁ x := fun x h =>
    ((deleteVertexEdges_adj.mp h).1 |> deleteVertexEdges_adj.mp).2.1 rfl
  have hu2_iso : ∀ x : V, ¬ H.Adj u₂ x := fun x h =>
    (deleteVertexEdges_adj.mp h).2.1 rfl
  let A := (G.neighborFinset u₁).erase w
  let B := (G.neighborFinset u₂).erase w
  have hA_odd : ∀ a ∈ A, Odd (H.degree a) := by
    intro a ha
    have haw : a ≠ w := (Finset.mem_erase.mp ha).1
    have hau1 : G.Adj u₁ a := (mem_neighborFinset G u₁ a).mp (Finset.mem_of_mem_erase ha)
    have hau2_not : ¬ G.Adj u₂ a := fun h =>
      Finset.disjoint_left.mp hdisj ha (Finset.mem_erase.mpr ⟨haw, (mem_neighborFinset G u₂ a).mpr h⟩)
    have hau2_ne : a ≠ u₂ := fun h => hnadj12 (h ▸ hau1)
    have hd1 : (deleteVertexEdges G u₁).degree a + 1 = G.degree a :=
      deleteVertexEdges_degree_adj G hau1
    have hd2 : H.degree a = (deleteVertexEdges G u₁).degree a :=
      deleteVertexEdges_degree_not_adj (deleteVertexEdges G u₁) hau2_ne
        (fun h => hau2_not (deleteVertexEdges_adj.mp h).1)
    have hpos : 0 < G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₁, (mem_neighborFinset G a u₁).mpr hau1.symm⟩
    rcases hA_ev a ha with ⟨r, hr⟩
    exact ⟨r - 1, by omega⟩
  have hB_odd : ∀ b ∈ B, Odd (H.degree b) := by
    intro b hb
    have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
    have hbu2 : G.Adj u₂ b := (mem_neighborFinset G u₂ b).mp (Finset.mem_of_mem_erase hb)
    have hbu1_not : ¬ G.Adj u₁ b := fun h =>
      Finset.disjoint_right.mp hdisj hb (Finset.mem_erase.mpr ⟨hbw, (mem_neighborFinset G u₁ b).mpr h⟩)
    have hbu1_ne : b ≠ u₁ := fun h => hnadj12 (h ▸ hbu2).symm
    have hd1 : (deleteVertexEdges G u₁).degree b = G.degree b :=
      deleteVertexEdges_degree_not_adj G hbu1_ne (fun h => hbu1_not h)
    have hu2b_1 : (deleteVertexEdges G u₁).Adj u₂ b :=
      deleteVertexEdges_adj.mpr ⟨hbu2, hu12.symm, hbu1_ne⟩
    have hd2 : H.degree b + 1 = (deleteVertexEdges G u₁).degree b :=
      deleteVertexEdges_degree_adj (deleteVertexEdges G u₁) hu2b_1
    have hpos : 0 < G.degree b := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₂, (mem_neighborFinset G b u₂).mpr hbu2.symm⟩
    rcases hB_ev b hb with ⟨r, hr⟩
    exact ⟨r - 1, by omega⟩
  obtain ⟨fA, remA, hfA, hfA_inj, hremA, hcovA⟩ :=
    exists_assign_le_three hdec A u₁ hA_le (fun a ha => ⟨hA_odd a ha,
      ((mem_neighborFinset G u₁ a).mp (Finset.mem_of_mem_erase ha)).symm⟩)
  obtain ⟨fB, remB, hfB, hfB_inj, hremB, hcovB⟩ :=
    exists_assign_le_three hdec B u₂ hB_le (fun b hb => ⟨hB_odd b hb,
      ((mem_neighborFinset G u₂ b).mp (Finset.mem_of_mem_erase hb)).symm⟩)
  have hQ_ex : ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = {s(u₁, w), s(w, u₂)} ∪ optEdge u₁ remA ∪ optEdge u₂ remB := by
    have hwu1 : w ≠ u₁ := hu1w.ne.symm
    have hwu2 : w ≠ u₂ := hu2w.ne.symm
    rcases hA : remA with _ | a
    · rcases hB : remB with _ | b
      · let p : G.Walk u₁ u₂ := Walk.cons hu1w (Walk.cons hu2w.symm Walk.nil)
        have hp : p.IsPath := Walk.IsPath.mk' (by simp [p, hu12, hwu1.symm, hwu2])
        refine ⟨⟨u₁, u₂, p, hp, hu12⟩, ?_⟩
        ext e; simp [p, optEdge, Sym2.eq_swap]; tauto
      · obtain ⟨hbB, hbu2, _⟩ := hremB b hB
        have hbw : b ≠ w := (Finset.mem_erase.mp hbB).1
        have hbu1 : b ≠ u₁ := fun h => hnadj12 (h ▸ hbu2)
        have hbu2_ne : b ≠ u₂ := hbu2.ne
        let p : G.Walk u₁ b := Walk.cons hu1w (Walk.cons hu2w.symm (Walk.cons hbu2.symm Walk.nil))
        have hp : p.IsPath := Walk.IsPath.mk' (by
          simp [p, hu12, hwu1.symm, hwu2, hbw.symm, hbu1.symm, hbu2_ne.symm])
        refine ⟨⟨u₁, b, p, hp, hbu1.symm⟩, ?_⟩
        ext e; simp only [p, optEdge, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
        rw [show s(u₂, b) = s(b, u₂) from Sym2.eq_swap]; tauto
    · obtain ⟨haA, hau1, _⟩ := hremA a hA
      have haw : a ≠ w := (Finset.mem_erase.mp haA).1
      have hau2 : a ≠ u₂ := fun h => hnadj12 (h ▸ hau1).symm
      have hau1_ne : a ≠ u₁ := hau1.ne
      rcases hB : remB with _ | b
      · let p : G.Walk a u₂ := Walk.cons hau1 (Walk.cons hu1w (Walk.cons hu2w.symm Walk.nil))
        have hp : p.IsPath := Walk.IsPath.mk' (by
          simp [p, hu12, hwu1.symm, hwu2, haw, hau2, hau1_ne])
        refine ⟨⟨a, u₂, p, hp, hau2⟩, ?_⟩
        ext e; simp only [p, optEdge, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
        tauto
      · obtain ⟨hbB, hbu2, _⟩ := hremB b hB
        have hbw : b ≠ w := (Finset.mem_erase.mp hbB).1
        have hbu1 : b ≠ u₁ := fun h => hnadj12 (h ▸ hbu2)
        have hbu2_ne : b ≠ u₂ := hbu2.ne
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
        let p : G.Walk a b :=
          Walk.cons hau1 (Walk.cons hu1w (Walk.cons hu2w.symm (Walk.cons hbu2.symm Walk.nil)))
        have hp : p.IsPath := Walk.IsPath.mk' (by
          simp [p, hu12, hwu1.symm, hwu2, haw, hau2, hau1_ne, hbw.symm, hbu1.symm, hbu2_ne.symm, hab])
        refine ⟨⟨a, b, p, hp, hab⟩, ?_⟩
        ext e; simp only [p, optEdge, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rw [show s(u₂, b) = s(b, u₂) from Sym2.eq_swap]; tauto
  obtain ⟨Q, hQe⟩ := hQ_ex
  refine lift_of_two_endpoint_maps hle hu12 hu1_iso hu2_iso hdec fA fB
    (fun i a h => (hfA i a h).2) (fun i b h => (hfB i b h).2)
    hfA_inj hfB_inj
    (fun i a b hA hB heq => Finset.disjoint_left.mp hdisj (hfA i a hA).1 (heq ▸ (hfB i b hB).1))
    Q ?_ ?_ ?_ ?_ ?_
  · rw [hQe, Set.disjoint_left]; intro e heQ heH
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at heQ
    rcases heQ with ((rfl | rfl) | h1) | h2
    · exact hu1_iso w heH
    · exact hu2_iso w heH.symm
    · cases hA : remA with
      | none => rw [hA, optEdge] at h1; exact h1
      | some a => rw [hA, optEdge, Set.mem_singleton_iff] at h1; subst h1; exact hu1_iso a heH.symm
    · cases hB : remB with
      | none => rw [hB, optEdge] at h2; exact h2
      | some b => rw [hB, optEdge, Set.mem_singleton_iff] at h2; subst h2; exact hu2_iso b heH.symm
  · intro i a hAi heQ
    rw [hQe] at heQ
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at heQ
    have haA := (hfA i a hAi).1
    have haw : a ≠ w := (Finset.mem_erase.mp haA).1
    have hau2 : a ≠ u₂ := fun h => hnadj12 (h ▸ (hfA i a hAi).2.2).symm
    rcases heQ with ((h | h) | h1) | h2
    · rcases sym2_eq_iff_s1.mp h with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
      · exact (hfA i a hAi).2.2.ne ha_eq
      · exact haw ha_eq
    · rcases sym2_eq_iff_s1.mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hu12 h'
      · exact hau2 h'
    · cases hA : remA with
      | none => rw [hA, optEdge] at h1; exact h1
      | some a' =>
        rw [hA, optEdge, Set.mem_singleton_iff] at h1
        rcases sym2_eq_iff_s1.mp h1 with ⟨rfl, _⟩ | ⟨ha_eq, _⟩
        · exact (hremA a hA).2.2 i hAi
        · exact (hfA i a hAi).2.2.ne ha_eq
    · cases hB : remB with
      | none => rw [hB, optEdge] at h2; exact h2
      | some b' =>
        rw [hB, optEdge, Set.mem_singleton_iff] at h2
        rcases sym2_eq_iff_s1.mp h2 with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hu12 h'
        · exact hau2 h'
  · intro j b hBj heQ
    rw [hQe] at heQ
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at heQ
    have hbB := (hfB j b hBj).1
    have hbw : b ≠ w := (Finset.mem_erase.mp hbB).1
    have hbu1 : b ≠ u₁ := fun h => hnadj12 (h ▸ (hfB j b hBj).2.2)
    rcases heQ with ((h | h) | h1) | h2
    · rcases sym2_eq_iff_s1.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hbu1 h'
      · exact hu12 h'.symm
    · rcases sym2_eq_iff_s1.mp h with ⟨hb_eq, _⟩ | ⟨hb_eq, _⟩
      · exact hbw hb_eq
      · exact (hfB j b hBj).2.2.ne hb_eq
    · cases hA : remA with
      | none => rw [hA, optEdge] at h1; exact h1
      | some a' =>
        rw [hA, optEdge, Set.mem_singleton_iff] at h1
        rcases sym2_eq_iff_s1.mp h1 with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hu12 h'.symm
        · exact hbu1 h'
    · cases hB : remB with
      | none => rw [hB, optEdge] at h2; exact h2
      | some b' =>
        rw [hB, optEdge, Set.mem_singleton_iff] at h2
        rcases sym2_eq_iff_s1.mp h2 with ⟨rfl, _⟩ | ⟨hb_eq, _⟩
        · exact (hremB b hB).2.2 j hBj
        · exact (hfB j b hBj).2.2.ne hb_eq
  · intro i a j b hAi hBj heq
    rcases sym2_eq_iff_s1.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hu12 h
    · exact hnadj12 (h ▸ (hfA i a hAi).2.2).symm
  · intro e heG
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hx1 : x = u₁
      · subst x
        by_cases hyw : y = w
        · subst y; exact Or.inr (Or.inl (by rw [hQe]; simp))
        · have hyA : y ∈ A := Finset.mem_erase.mpr ⟨hyw, (mem_neighborFinset G u₁ y).mpr heG⟩
          rcases hcovA y hyA with ⟨i, hi⟩ | hrem
          · exact Or.inr (Or.inr (Or.inl ⟨i, y, hi, Sym2.eq_swap⟩))
          · exact Or.inr (Or.inl (by rw [hQe, hrem]; simp [optEdge, Sym2.eq_swap]))
      · by_cases hy1 : y = u₁
        · subst y
          by_cases hxw : x = w
          · subst x; exact Or.inr (Or.inl (by rw [hQe]; simp [Sym2.eq_swap]))
          · have hxA : x ∈ A := Finset.mem_erase.mpr ⟨hxw, (mem_neighborFinset G u₁ x).mpr heG.symm⟩
            rcases hcovA x hxA with ⟨i, hi⟩ | hrem
            · exact Or.inr (Or.inr (Or.inl ⟨i, x, hi, rfl⟩))
            · exact Or.inr (Or.inl (by rw [hQe, hrem]; simp [optEdge]))
        · by_cases hx2 : x = u₂
          · subst x
            by_cases hyw : y = w
            · subst y; exact Or.inr (Or.inl (by rw [hQe]; simp [Sym2.eq_swap]))
            · have hyB : y ∈ B := Finset.mem_erase.mpr ⟨hyw, (mem_neighborFinset G u₂ y).mpr heG⟩
              rcases hcovB y hyB with ⟨j, hj⟩ | hrem
              · exact Or.inr (Or.inr (Or.inr ⟨j, y, hj, Sym2.eq_swap⟩))
              · exact Or.inr (Or.inl (by rw [hQe, hrem]; simp [optEdge, Sym2.eq_swap]))
          · by_cases hy2 : y = u₂
            · subst y
              by_cases hxw : x = w
              · subst x; exact Or.inr (Or.inl (by rw [hQe]; simp))
              · have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxw, (mem_neighborFinset G u₂ x).mpr heG.symm⟩
                rcases hcovB x hxB with ⟨j, hj⟩ | hrem
                · exact Or.inr (Or.inr (Or.inr ⟨j, x, hj, rfl⟩))
                · exact Or.inr (Or.inl (by rw [hQe, hrem]; simp [optEdge]))
            · exact Or.inl (deleteVertexEdges_adj.mpr ⟨deleteVertexEdges_adj.mpr ⟨heG, hx1, hy1⟩, hx2, hy2⟩)

/- ### Section 1.2: `del_pair_adj_even_nbrs_lift` -/

theorem del_pair_adj_even_nbrs_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} (hu12_adj : G.Adj u₁ u₂)
    (hA_le : ((G.neighborFinset u₁).erase u₂).card ≤ 3)
    (hB_le : ((G.neighborFinset u₂).erase u₁).card ≤ 3)
    (hdisj : Disjoint ((G.neighborFinset u₁).erase u₂) ((G.neighborFinset u₂).erase u₁))
    (hA_ev : ∀ a ∈ (G.neighborFinset u₁).erase u₂, Even (G.degree a))
    (hB_ev : ∀ b ∈ (G.neighborFinset u₂).erase u₁, Even (G.degree b))
    {L_H : List (PathPiece (deleteVertexEdges (deleteVertexEdges G u₁) u₂))}
    (hdec : IsPathListDecomp (deleteVertexEdges (deleteVertexEdges G u₁) u₂) L_H) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length = L_H.length + 1 := by
  classical
  have hu12 : u₁ ≠ u₂ := hu12_adj.ne
  let H := deleteVertexEdges (deleteVertexEdges G u₁) u₂
  have hle : H ≤ G := (deleteVertexEdges_le _ _).trans (deleteVertexEdges_le _ _)
  have hu1_iso : ∀ x : V, ¬ H.Adj u₁ x := fun x h =>
    ((deleteVertexEdges_adj.mp h).1 |> deleteVertexEdges_adj.mp).2.1 rfl
  have hu2_iso : ∀ x : V, ¬ H.Adj u₂ x := fun x h =>
    (deleteVertexEdges_adj.mp h).2.1 rfl
  let A := (G.neighborFinset u₁).erase u₂
  let B := (G.neighborFinset u₂).erase u₁
  have hA_odd : ∀ a ∈ A, Odd (H.degree a) := by
    intro a ha
    have hau2_ne : a ≠ u₂ := (Finset.mem_erase.mp ha).1
    have hau1 : G.Adj u₁ a := (mem_neighborFinset G u₁ a).mp (Finset.mem_of_mem_erase ha)
    have hau1_ne : a ≠ u₁ := hau1.ne.symm
    have hau2_not : ¬ G.Adj u₂ a := fun h =>
      Finset.disjoint_left.mp hdisj ha (Finset.mem_erase.mpr ⟨hau1_ne, (mem_neighborFinset G u₂ a).mpr h⟩)
    have hd1 : (deleteVertexEdges G u₁).degree a + 1 = G.degree a :=
      deleteVertexEdges_degree_adj G hau1
    have hd2 : H.degree a = (deleteVertexEdges G u₁).degree a :=
      deleteVertexEdges_degree_not_adj (deleteVertexEdges G u₁) hau2_ne
        (fun h => hau2_not (deleteVertexEdges_adj.mp h).1)
    have hpos : 0 < G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₁, (mem_neighborFinset G a u₁).mpr hau1.symm⟩
    rcases hA_ev a ha with ⟨r, hr⟩
    exact ⟨r - 1, by omega⟩
  have hB_odd : ∀ b ∈ B, Odd (H.degree b) := by
    intro b hb
    have hbu1_ne : b ≠ u₁ := (Finset.mem_erase.mp hb).1
    have hbu2 : G.Adj u₂ b := (mem_neighborFinset G u₂ b).mp (Finset.mem_of_mem_erase hb)
    have hbu2_ne : b ≠ u₂ := hbu2.ne.symm
    have hbu1_not : ¬ G.Adj u₁ b := fun h =>
      Finset.disjoint_right.mp hdisj hb (Finset.mem_erase.mpr ⟨hbu2_ne, (mem_neighborFinset G u₁ b).mpr h⟩)
    have hd1 : (deleteVertexEdges G u₁).degree b = G.degree b :=
      deleteVertexEdges_degree_not_adj G hbu1_ne (fun h => hbu1_not h)
    have hu2b_1 : (deleteVertexEdges G u₁).Adj u₂ b :=
      deleteVertexEdges_adj.mpr ⟨hbu2, hu12.symm, hbu1_ne⟩
    have hd2 : H.degree b + 1 = (deleteVertexEdges G u₁).degree b :=
      deleteVertexEdges_degree_adj (deleteVertexEdges G u₁) hu2b_1
    have hpos : 0 < G.degree b := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₂, (mem_neighborFinset G b u₂).mpr hbu2.symm⟩
    rcases hB_ev b hb with ⟨r, hr⟩
    exact ⟨r - 1, by omega⟩
  obtain ⟨fA, remA, hfA, hfA_inj, hremA, hcovA⟩ :=
    exists_assign_le_three hdec A u₁ hA_le (fun a ha => ⟨hA_odd a ha,
      ((mem_neighborFinset G u₁ a).mp (Finset.mem_of_mem_erase ha)).symm⟩)
  obtain ⟨fB, remB, hfB, hfB_inj, hremB, hcovB⟩ :=
    exists_assign_le_three hdec B u₂ hB_le (fun b hb => ⟨hB_odd b hb,
      ((mem_neighborFinset G u₂ b).mp (Finset.mem_of_mem_erase hb)).symm⟩)
  have hQ_ex : ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = {s(u₁, u₂)} ∪ optEdge u₁ remA ∪ optEdge u₂ remB := by
    rcases hA : remA with _ | a
    · rcases hB : remB with _ | b
      · let p : G.Walk u₁ u₂ := Walk.cons hu12_adj Walk.nil
        have hp : p.IsPath := Walk.IsPath.mk' (by simp [p, hu12])
        refine ⟨⟨u₁, u₂, p, hp, hu12⟩, ?_⟩
        ext e; simp [p, optEdge]
      · obtain ⟨hbB, hbu2, _⟩ := hremB b hB
        have hbu1 : b ≠ u₁ := (Finset.mem_erase.mp hbB).1
        have hbu2_ne : b ≠ u₂ := hbu2.ne
        let p : G.Walk u₁ b := Walk.cons hu12_adj (Walk.cons hbu2.symm Walk.nil)
        have hp : p.IsPath := Walk.IsPath.mk' (by simp [p, hu12, hbu1.symm, hbu2_ne.symm])
        refine ⟨⟨u₁, b, p, hp, hbu1.symm⟩, ?_⟩
        ext e; simp only [p, optEdge, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, or_false]
        rw [show s(u₂, b) = s(b, u₂) from Sym2.eq_swap]
    · obtain ⟨haA, hau1, _⟩ := hremA a hA
      have hau2 : a ≠ u₂ := (Finset.mem_erase.mp haA).1
      have hau1_ne : a ≠ u₁ := hau1.ne
      rcases hB : remB with _ | b
      · let p : G.Walk a u₂ := Walk.cons hau1 (Walk.cons hu12_adj Walk.nil)
        have hp : p.IsPath := Walk.IsPath.mk' (by simp [p, hu12, hau2, hau1_ne])
        refine ⟨⟨a, u₂, p, hp, hau2⟩, ?_⟩
        ext e; simp only [p, optEdge, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, or_false]
        tauto
      · obtain ⟨hbB, hbu2, _⟩ := hremB b hB
        have hbu1 : b ≠ u₁ := (Finset.mem_erase.mp hbB).1
        have hbu2_ne : b ≠ u₂ := hbu2.ne
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
        let p : G.Walk a b := Walk.cons hau1 (Walk.cons hu12_adj (Walk.cons hbu2.symm Walk.nil))
        have hp : p.IsPath := Walk.IsPath.mk' (by
          simp [p, hu12, hau2, hau1_ne, hbu1.symm, hbu2_ne.symm, hab])
        refine ⟨⟨a, b, p, hp, hab⟩, ?_⟩
        ext e; simp only [p, optEdge, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_singleton_iff]
        rw [show s(u₂, b) = s(b, u₂) from Sym2.eq_swap]; tauto
  obtain ⟨Q, hQe⟩ := hQ_ex
  refine lift_of_two_endpoint_maps hle hu12 hu1_iso hu2_iso hdec fA fB
    (fun i a h => (hfA i a h).2) (fun i b h => (hfB i b h).2)
    hfA_inj hfB_inj
    (fun i a b hA hB heq => Finset.disjoint_left.mp hdisj (hfA i a hA).1 (heq ▸ (hfB i b hB).1))
    Q ?_ ?_ ?_ ?_ ?_
  · rw [hQe, Set.disjoint_left]; intro e heQ heH
    simp only [Set.mem_union, Set.mem_singleton_iff] at heQ
    rcases heQ with (rfl | h1) | h2
    · exact hu1_iso u₂ heH
    · cases hA : remA with
      | none => rw [hA, optEdge] at h1; exact h1
      | some a => rw [hA, optEdge, Set.mem_singleton_iff] at h1; subst h1; exact hu1_iso a heH.symm
    · cases hB : remB with
      | none => rw [hB, optEdge] at h2; exact h2
      | some b => rw [hB, optEdge, Set.mem_singleton_iff] at h2; subst h2; exact hu2_iso b heH.symm
  · intro i a hAi heQ
    rw [hQe] at heQ
    simp only [Set.mem_union, Set.mem_singleton_iff] at heQ
    have haA := (hfA i a hAi).1
    have hau2 : a ≠ u₂ := (Finset.mem_erase.mp haA).1
    rcases heQ with (h | h1) | h2
    · rcases sym2_eq_iff_s1.mp h with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
      · exact (hfA i a hAi).2.2.ne ha_eq
      · exact hau2 ha_eq
    · cases hA : remA with
      | none => rw [hA, optEdge] at h1; exact h1
      | some a' =>
        rw [hA, optEdge, Set.mem_singleton_iff] at h1
        rcases sym2_eq_iff_s1.mp h1 with ⟨rfl, _⟩ | ⟨ha_eq, _⟩
        · exact (hremA a hA).2.2 i hAi
        · exact (hfA i a hAi).2.2.ne ha_eq
    · cases hB : remB with
      | none => rw [hB, optEdge] at h2; exact h2
      | some b' =>
        rw [hB, optEdge, Set.mem_singleton_iff] at h2
        rcases sym2_eq_iff_s1.mp h2 with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hu12 h'
        · exact hau2 h'
  · intro j b hBj heQ
    rw [hQe] at heQ
    simp only [Set.mem_union, Set.mem_singleton_iff] at heQ
    have hbB := (hfB j b hBj).1
    have hbu1 : b ≠ u₁ := (Finset.mem_erase.mp hbB).1
    rcases heQ with (h | h1) | h2
    · rcases sym2_eq_iff_s1.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hbu1 h'
      · exact hu12 h'.symm
    · cases hA : remA with
      | none => rw [hA, optEdge] at h1; exact h1
      | some a' =>
        rw [hA, optEdge, Set.mem_singleton_iff] at h1
        rcases sym2_eq_iff_s1.mp h1 with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hu12 h'.symm
        · exact hbu1 h'
    · cases hB : remB with
      | none => rw [hB, optEdge] at h2; exact h2
      | some b' =>
        rw [hB, optEdge, Set.mem_singleton_iff] at h2
        rcases sym2_eq_iff_s1.mp h2 with ⟨rfl, _⟩ | ⟨hb_eq, _⟩
        · exact (hremB b hB).2.2 j hBj
        · exact (hfB j b hBj).2.2.ne hb_eq
  · intro i a j b hAi hBj heq
    rcases sym2_eq_iff_s1.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hu12 h
    · exact (Finset.mem_erase.mp (hfA i a hAi).1).1 h
  · intro e heG
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hx1 : x = u₁
      · subst x
        by_cases hy2 : y = u₂
        · subst y; exact Or.inr (Or.inl (by rw [hQe]; simp))
        · have hyA : y ∈ A := Finset.mem_erase.mpr ⟨hy2, (mem_neighborFinset G u₁ y).mpr heG⟩
          rcases hcovA y hyA with ⟨i, hi⟩ | hrem
          · exact Or.inr (Or.inr (Or.inl ⟨i, y, hi, Sym2.eq_swap⟩))
          · exact Or.inr (Or.inl (by rw [hQe, hrem]; simp [optEdge, Sym2.eq_swap]))
      · by_cases hy1 : y = u₁
        · subst y
          by_cases hx2 : x = u₂
          · subst x; exact Or.inr (Or.inl (by rw [hQe]; simp [Sym2.eq_swap]))
          · have hxA : x ∈ A := Finset.mem_erase.mpr ⟨hx2, (mem_neighborFinset G u₁ x).mpr heG.symm⟩
            rcases hcovA x hxA with ⟨i, hi⟩ | hrem
            · exact Or.inr (Or.inr (Or.inl ⟨i, x, hi, rfl⟩))
            · exact Or.inr (Or.inl (by rw [hQe, hrem]; simp [optEdge]))
        · by_cases hx2 : x = u₂
          · subst x
            have hyB : y ∈ B := Finset.mem_erase.mpr ⟨hy1, (mem_neighborFinset G u₂ y).mpr heG⟩
            rcases hcovB y hyB with ⟨j, hj⟩ | hrem
            · exact Or.inr (Or.inr (Or.inr ⟨j, y, hj, Sym2.eq_swap⟩))
            · exact Or.inr (Or.inl (by rw [hQe, hrem]; simp [optEdge, Sym2.eq_swap]))
          · by_cases hy2 : y = u₂
            · subst y
              have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hx1, (mem_neighborFinset G u₂ x).mpr heG.symm⟩
              rcases hcovB x hxB with ⟨j, hj⟩ | hrem
              · exact Or.inr (Or.inr (Or.inr ⟨j, x, hj, rfl⟩))
              · exact Or.inr (Or.inl (by rw [hQe, hrem]; simp [optEdge]))
            · exact Or.inl (deleteVertexEdges_adj.mpr ⟨deleteVertexEdges_adj.mpr ⟨heG, hx1, hy1⟩, hx2, hy2⟩)

/- ### Section 1.3: `del_4w4_tri_edge_lift` -/

private lemma card4_s1 {V : Type*} [DecidableEq V] {p q r s : V}
    (hc : ({p, q, r, s} : Finset V).card = 4) :
    p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
  · have : ({p, p, r, s} : Finset V) = {p, r, s} := by ext z; simp
    rw [this] at hc; have := Finset.card_insert_le p ({r, s} : Finset V)
    have := Finset.card_insert_le r ({s} : Finset V); simp at *; omega
  · have : ({p, q, p, s} : Finset V) = {p, q, s} := by ext z; simp; tauto
    rw [this] at hc; have := Finset.card_insert_le p ({q, s} : Finset V)
    have := Finset.card_insert_le q ({s} : Finset V); simp at *; omega
  · have : ({p, q, r, p} : Finset V) = {p, q, r} := by ext z; simp; tauto
    rw [this] at hc; have := Finset.card_insert_le p ({q, r} : Finset V)
    have := Finset.card_insert_le q ({r} : Finset V); simp at *; omega
  · have : ({p, q, q, s} : Finset V) = {p, q, s} := by ext z; simp
    rw [this] at hc; have := Finset.card_insert_le p ({q, s} : Finset V)
    have := Finset.card_insert_le q ({s} : Finset V); simp at *; omega
  · have : ({p, q, r, q} : Finset V) = {p, q, r} := by ext z; simp; tauto
    rw [this] at hc; have := Finset.card_insert_le p ({q, r} : Finset V)
    have := Finset.card_insert_le q ({r} : Finset V); simp at *; omega
  · have : ({p, q, r, r} : Finset V) = {p, q, r} := by ext z; simp
    rw [this] at hc; have := Finset.card_insert_le p ({q, r} : Finset V)
    have := Finset.card_insert_le q ({r} : Finset V); simp at *; omega

private lemma del_4w4_tri_edge_odd_degrees {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w a₁ a₂ a₃ b₁ b₂ o : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hdeg1 : G.degree u₁ = 4) (hdeg2 : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w, a₁, a₂, a₃})
    (hN2 : G.neighborFinset u₂ = {w, b₁, b₂, o})
    (hdisj : Disjoint ({a₁, a₂, a₃} : Finset V) ({b₁, b₂, o} : Finset V))
    (how : G.Adj o w)
    (hew : Even (G.degree w))
    (hea1 : Even (G.degree a₁)) (hea2 : Even (G.degree a₂)) (hea3 : Even (G.degree a₃))
    (heb1 : Even (G.degree b₁)) (heb2 : Even (G.degree b₂))
    [instAdj : DecidableRel (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}).Adj] :
    (∀ a ∈ ({a₁, a₂, a₃} : Finset V),
      Odd ((delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}).degree a)) ∧
    (∀ b ∈ ({b₁, b₂} : Finset V),
      Odd ((delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}).degree b)) ∧
    Odd ((delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}).degree w) := by
  classical
  obtain rfl : instAdj = Classical.decRel _ := Subsingleton.elim _ _
  let H0 := deleteVertexEdges (deleteVertexEdges G u₁) u₂
  let H := delEdges H0 {s(o, w)}
  have hN1_card : ({w, a₁, a₂, a₃} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hdeg1]
  have hN2_card : ({w, b₁, b₂, o} : Finset V).card = 4 := by
    rw [← hN2, G.card_neighborFinset_eq_degree, hdeg2]
  obtain ⟨hwa1, hwa2, hwa3, _, _, _⟩ := card4_s1 hN1_card
  obtain ⟨hwb1, hwb2, _, _, hb1o, hb2o⟩ := card4_s1 hN2_card
  have hu1_adj : ∀ z ∈ ({w, a₁, a₂, a₃} : Finset V), G.Adj u₁ z := fun z hz =>
    (mem_neighborFinset G u₁ z).mp (hN1 ▸ hz)
  have hu2_adj : ∀ z ∈ ({w, b₁, b₂, o} : Finset V), G.Adj u₂ z := fun z hz =>
    (mem_neighborFinset G u₂ z).mp (hN2 ▸ hz)
  have hu1w : G.Adj u₁ w := hu1_adj w (by simp)
  have hu2w : G.Adj u₂ w := hu2_adj w (by simp)
  have hu2o : G.Adj u₂ o := hu2_adj o (by simp)
  have ho_ne_u1 : o ≠ u₁ := fun h => hnadj12 (h ▸ hu2o).symm
  have hhow0 : H0.Adj o w :=
    deleteVertexEdges_adj.mpr
      ⟨deleteVertexEdges_adj.mpr ⟨how, ho_ne_u1, hu1w.ne.symm⟩,
       hu2o.ne.symm, hu2w.ne.symm⟩
  obtain ⟨_, hdH_w, hdH_other⟩ := degree_delEdge H0 hhow0
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have ha_ev : Even (G.degree a) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl; exact hea1; exact hea2; exact hea3
    have haw : a ≠ w := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl; exact hwa1.symm; exact hwa2.symm; exact hwa3.symm
    have hao : a ≠ o := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ by simp)
    have hau1 : G.Adj u₁ a := hu1_adj a (Finset.mem_insert_of_mem ha)
    have hau2_not : ¬ G.Adj u₂ a := fun h => by
      have hm : a ∈ ({w, b₁, b₂, o} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ a).mpr h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | h'
      · exact haw rfl
      · exact Finset.disjoint_left.mp hdisj ha (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact h')
    have hau2_ne : a ≠ u₂ := fun h => hnadj12 (h ▸ hau1)
    have hd1 : (deleteVertexEdges G u₁).degree a + 1 = G.degree a :=
      deleteVertexEdges_degree_adj G hau1
    have hd2 : H0.degree a = (deleteVertexEdges G u₁).degree a :=
      deleteVertexEdges_degree_not_adj (deleteVertexEdges G u₁) hau2_ne
        (fun h => hau2_not (deleteVertexEdges_adj.mp h).1)
    have hd3 : H.degree a = H0.degree a := hdH_other a hao haw
    have hpos : 0 < G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₁, (mem_neighborFinset G a u₁).mpr hau1.symm⟩
    rcases ha_ev with ⟨r, hr⟩
    have hEq : (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}).degree a = H.degree a := by
      convert rfl
    exact ⟨r - 1, by omega⟩
  · intro b hb
    have hb_ev : Even (G.degree b) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl; exact heb1; exact heb2
    have hbw : b ≠ w := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl; exact hwb1.symm; exact hwb2.symm
    have hbo : b ≠ o := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl; exact hb1o; exact hb2o
    have hbu2 : G.Adj u₂ b := hu2_adj b (by simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; tauto)
    have hbu1_not : ¬ G.Adj u₁ b := fun h => by
      have hm : b ∈ ({w, a₁, a₂, a₃} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ b).mpr h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | h'
      · exact hbw rfl
      · exact Finset.disjoint_right.mp hdisj (by simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; tauto)
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact h')
    have hbu1_ne : b ≠ u₁ := fun h => hnadj12 (h ▸ hbu2).symm
    have hd1 : (deleteVertexEdges G u₁).degree b = G.degree b :=
      deleteVertexEdges_degree_not_adj G hbu1_ne (fun h => hbu1_not h)
    have hu2b_1 : (deleteVertexEdges G u₁).Adj u₂ b :=
      deleteVertexEdges_adj.mpr ⟨hbu2, hu12.symm, hbu1_ne⟩
    have hd2 : H0.degree b + 1 = (deleteVertexEdges G u₁).degree b :=
      deleteVertexEdges_degree_adj (deleteVertexEdges G u₁) hu2b_1
    have hd3 : H.degree b = H0.degree b := hdH_other b hbo hbw
    have hpos : 0 < G.degree b := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₂, (mem_neighborFinset G b u₂).mpr hbu2.symm⟩
    rcases hb_ev with ⟨r, hr⟩
    have hEq : (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}).degree b = H.degree b := by
      convert rfl
    exact ⟨r - 1, by omega⟩
  · have hd1 : (deleteVertexEdges G u₁).degree w + 1 = G.degree w :=
      deleteVertexEdges_degree_adj G hu1w
    have hu2w_1 : (deleteVertexEdges G u₁).Adj u₂ w :=
      deleteVertexEdges_adj.mpr ⟨hu2w, hu12.symm, hu1w.ne.symm⟩
    have hd2 : H0.degree w + 1 = (deleteVertexEdges G u₁).degree w :=
      deleteVertexEdges_degree_adj (deleteVertexEdges G u₁) hu2w_1
    have hge3 : 3 ≤ G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : ({u₁, u₂, o} : Finset V) ⊆ G.neighborFinset w := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact (mem_neighborFinset G w u₁).mpr hu1w.symm
        · rw [hz]; exact (mem_neighborFinset G w u₂).mpr hu2w.symm
        · rw [hz]; exact (mem_neighborFinset G w o).mpr how.symm
      have hc3 : ({u₁, u₂, o} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu12, ho_ne_u1.symm]),
          Finset.card_pair hu2o.ne]
      exact hc3 ▸ Finset.card_le_card hsub
    rcases hew with ⟨r, hr⟩
    have : H.degree w + 1 = H0.degree w := hdH_w
    have hEq : (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}).degree w = H.degree w := by
      convert rfl
    exact ⟨r - 2, by omega⟩

theorem del_4w4_tri_edge_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w a₁ a₂ a₃ b₁ b₂ o : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hdeg1 : G.degree u₁ = 4) (hdeg2 : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w, a₁, a₂, a₃})
    (hN2 : G.neighborFinset u₂ = {w, b₁, b₂, o})
    (hdisj : Disjoint ({a₁, a₂, a₃} : Finset V) ({b₁, b₂, o} : Finset V))
    (how : G.Adj o w)
    (hew : Even (G.degree w))
    (hea1 : Even (G.degree a₁)) (hea2 : Even (G.degree a₂)) (hea3 : Even (G.degree a₃))
    (heb1 : Even (G.degree b₁)) (heb2 : Even (G.degree b₂))
    [DecidableRel (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}).Adj]
    {L_H : List (PathPiece (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}))}
    (hdec : IsPathListDecomp (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}) L_H) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length = L_H.length + 1 := by
  classical
  let H0 := deleteVertexEdges (deleteVertexEdges G u₁) u₂
  let H := delEdges H0 {s(o, w)}
  have hle0 : H0 ≤ G := (deleteVertexEdges_le _ _).trans (deleteVertexEdges_le _ _)
  have hleH0 : H ≤ H0 := fun _ _ h => h.1
  have hle : H ≤ G := hleH0.trans hle0
  have hN1_card : ({w, a₁, a₂, a₃} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hdeg1]
  have hN2_card : ({w, b₁, b₂, o} : Finset V).card = 4 := by
    rw [← hN2, G.card_neighborFinset_eq_degree, hdeg2]
  obtain ⟨hwa1, hwa2, hwa3, ha12, ha13, ha23⟩ := card4_s1 hN1_card
  obtain ⟨hwb1, hwb2, hwo, hb12, hb1o, hb2o⟩ := card4_s1 hN2_card
  have hu1_adj : ∀ z ∈ ({w, a₁, a₂, a₃} : Finset V), G.Adj u₁ z := fun z hz =>
    (mem_neighborFinset G u₁ z).mp (hN1 ▸ hz)
  have hu2_adj : ∀ z ∈ ({w, b₁, b₂, o} : Finset V), G.Adj u₂ z := fun z hz =>
    (mem_neighborFinset G u₂ z).mp (hN2 ▸ hz)
  have hu1w : G.Adj u₁ w := hu1_adj w (by simp)
  have hu2w : G.Adj u₂ w := hu2_adj w (by simp)
  have hu2o : G.Adj u₂ o := hu2_adj o (by simp)
  have ho_ne_u1 : o ≠ u₁ := fun h => hnadj12 (h ▸ hu2o).symm
  have hu1_iso : ∀ x : V, ¬ H.Adj u₁ x := fun x h =>
    ((deleteVertexEdges_adj.mp h.1).1 |> deleteVertexEdges_adj.mp).2.1 rfl
  have hu2_iso : ∀ x : V, ¬ H.Adj u₂ x := fun x h =>
    (deleteVertexEdges_adj.mp h.1).2.1 rfl
  obtain ⟨hodd_A, hodd_B, hodd_w⟩ :=
    del_4w4_tri_edge_odd_degrees hu12 hnadj12 hdeg1 hdeg2 hN1 hN2 hdisj how hew hea1 hea2 hea3 heb1 heb2
  obtain ⟨y₁, y₂, y₃, ia₁, ia₂, hAset, hy12, hy13, hy23, hia12, hyi1, hyi2⟩ :=
    pigeonhole_three_odd ha12 ha13 ha23
      (odd_has_endpoint_idx hdec (hodd_A a₁ (by simp)))
      (odd_has_endpoint_idx hdec (hodd_A a₂ (by simp)))
      (odd_has_endpoint_idx hdec (hodd_A a₃ (by simp)))
  obtain ⟨b_cov, b_rem, i_w, i_b, hb_case, hiwb, hi_w, hi_b⟩ :=
    pigeonhole_fixed_and_two_odd hwb1 hwb2 hb12
      (odd_has_endpoint_idx hdec hodd_w)
      (odd_has_endpoint_idx hdec (hodd_B b₁ (by simp)))
      (odd_has_endpoint_idx hdec (hodd_B b₂ (by simp)))
  have hmemA : ∀ z, z ∈ ({a₁, a₂, a₃} : Finset V) ↔ z = y₁ ∨ z = y₂ ∨ z = y₃ := by
    intro z
    have h1' : z ∈ ({y₁, y₂, y₃} : Set V) ↔ z ∈ ({a₁, a₂, a₃} : Set V) := by rw [hAset]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h1'.symm
  have hy_inA : ∀ z ∈ ({y₁, y₂, y₃} : Finset V), z ∈ ({a₁, a₂, a₃} : Finset V) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; exact (hmemA z).mpr hz
  have hy_adj1 : ∀ z, z ∈ ({a₁, a₂, a₃} : Finset V) → G.Adj z u₁ := fun z hz =>
    (hu1_adj z (Finset.mem_insert_of_mem hz)).symm
  have hb_ne : b_cov ≠ b_rem := by
    rcases hb_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb12; exact hb12.symm
  have hb_cov_adj : G.Adj b_cov u₂ :=
    (hu2_adj b_cov (by rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)).symm
  have hb_rem_adj : G.Adj b_rem u₂ :=
    (hu2_adj b_rem (by rcases hb_case with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)).symm
  have hy3A : y₃ ∈ ({a₁, a₂, a₃} : Finset V) := (hmemA y₃).mpr (Or.inr (Or.inr rfl))
  have hy3_u1 : G.Adj y₃ u₁ := hy_adj1 y₃ hy3A
  have hy3_ne_w : y₃ ≠ w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy3A
    rcases hy3A with rfl | rfl | rfl; exact hwa1.symm; exact hwa2.symm; exact hwa3.symm
  have hy3_ne_o : y₃ ≠ o := fun h => Finset.disjoint_left.mp hdisj hy3A (h ▸ by simp)
  have hy3_ne_u2 : y₃ ≠ u₂ := fun h => hnadj12 (h ▸ hy3_u1).symm
  have hy3_ne_brem : y₃ ≠ b_rem := fun h =>
    Finset.disjoint_left.mp hdisj hy3A (h ▸ by rcases hb_case with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
  have hbrem_ne_w : b_rem ≠ w := by
    rcases hb_case with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hwb2.symm; exact hwb1.symm
  have hbrem_ne_o : b_rem ≠ o := by
    rcases hb_case with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hb2o; exact hb1o
  have hbrem_ne_u1 : b_rem ≠ u₁ := fun h => hnadj12 (h ▸ hb_rem_adj)
  have hQ_ex : ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = {s(y₃, u₁), s(u₁, w), s(o, w), s(o, u₂), s(b_rem, u₂)} := by
    let pQ : G.Walk y₃ b_rem :=
      Walk.cons hy3_u1 (Walk.cons hu1w (Walk.cons how.symm (Walk.cons hu2o.symm (Walk.cons hb_rem_adj.symm Walk.nil))))
    have hpQ : pQ.IsPath := Walk.IsPath.mk' (by
      simp [pQ, hy3_u1.ne, hy3_ne_w, hy3_ne_o, hy3_ne_u2, hy3_ne_brem,
        hu1w.ne, ho_ne_u1.symm, hu12, hbrem_ne_u1.symm, hwo, hu2w.ne.symm, hbrem_ne_w.symm,
        hu2o.ne.symm, hbrem_ne_o.symm, hb_rem_adj.ne.symm])
    refine ⟨⟨y₃, b_rem, pQ, hpQ, hy3_ne_brem⟩, ?_⟩
    ext e
    simp only [pQ, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show s(w, o) = s(o, w) from Sym2.eq_swap, show s(u₂, b_rem) = s(b_rem, u₂) from Sym2.eq_swap]
  obtain ⟨Q, hQe⟩ := hQ_ex
  let fA : Fin L_H.length → Option V :=
    fun i => if i = ia₁ then some y₁ else if i = ia₂ then some y₂ else none
  let fB : Fin L_H.length → Option V :=
    fun i => if i = i_w then some w else if i = i_b then some b_cov else none
  have hfA_spec : ∀ i a, fA i = some a →
      a ∈ ({y₁, y₂} : Finset V) ∧ (a = (L_H[i]).fst ∨ a = (L_H[i]).snd) ∧ G.Adj a u₁ := by
    intro i a h; dsimp only [fA] at h
    by_cases h1 : i = ia₁
    · subst i; simp only [ite_true, Option.some.injEq] at h; subst a
      exact ⟨by simp, hyi1, hy_adj1 y₁ (hy_inA y₁ (by simp))⟩
    · rw [if_neg h1] at h
      by_cases h2 : i = ia₂
      · subst i; simp only [ite_true, Option.some.injEq] at h; subst a
        exact ⟨by simp, hyi2, hy_adj1 y₂ (hy_inA y₂ (by simp))⟩
      · simp [h2] at h
  have hfB_spec : ∀ j b, fB j = some b →
      (b = w ∨ b = b_cov) ∧ (b = (L_H[j]).fst ∨ b = (L_H[j]).snd) ∧ G.Adj b u₂ := by
    intro j b h; dsimp only [fB] at h
    by_cases h1 : j = i_w
    · subst j; simp only [ite_true, Option.some.injEq] at h; subst b
      exact ⟨Or.inl rfl, hi_w, hu2w.symm⟩
    · rw [if_neg h1] at h
      by_cases h2 : j = i_b
      · subst j; simp only [ite_true, Option.some.injEq] at h; subst b
        exact ⟨Or.inr rfl, hi_b, hb_cov_adj⟩
      · simp [h2] at h
  refine lift_of_two_endpoint_maps hle hu12 hu1_iso hu2_iso hdec fA fB
    (fun i a h => (hfA_spec i a h).2) (fun j b h => (hfB_spec j b h).2)
    ?_ ?_ ?_ Q ?_ ?_ ?_ ?_ ?_
  · intro i j a hi hj; dsimp only [fA] at hi hj
    by_cases h1i : i = ia₁
    · subst i; simp only [ite_true, Option.some.injEq] at hi; subst a
      by_cases h1j : j = ia₁
      · exact h1j.symm
      · rw [if_neg h1j] at hj
        by_cases h2j : j = ia₂
        · simp only [h2j, ite_true, Option.some.injEq] at hj; exact absurd hj.symm hy12
        · simp [h2j] at hj
    · rw [if_neg h1i] at hi
      by_cases h2i : i = ia₂
      · subst i; simp only [ite_true, Option.some.injEq] at hi; subst a
        by_cases h1j : j = ia₁
        · simp only [h1j, ite_true, Option.some.injEq] at hj; exact absurd hj hy12
        · rw [if_neg h1j] at hj
          by_cases h2j : j = ia₂
          · exact h2j.symm
          · simp [h2j] at hj
      · simp [h2i] at hi
  · have hw_bcov : w ≠ b_cov := by rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hwb1; exact hwb2
    intro i j b hi hj; dsimp only [fB] at hi hj
    by_cases h1i : i = i_w
    · subst i; simp only [ite_true, Option.some.injEq] at hi; subst b
      by_cases h1j : j = i_w
      · exact h1j.symm
      · rw [if_neg h1j] at hj
        by_cases h2j : j = i_b
        · simp only [h2j, ite_true, Option.some.injEq] at hj; exact absurd hj.symm hw_bcov
        · simp [h2j] at hj
    · rw [if_neg h1i] at hi
      by_cases h2i : i = i_b
      · subst i; simp only [ite_true, Option.some.injEq] at hi; subst b
        by_cases h1j : j = i_w
        · simp only [h1j, ite_true, Option.some.injEq] at hj; exact absurd hj hw_bcov
        · rw [if_neg h1j] at hj
          by_cases h2j : j = i_b
          · exact h2j.symm
          · simp [h2j] at hj
      · simp [h2i] at hi
  · intro i a b hAi hBi heq; subst b
    have hy12_a := (hfA_spec i a hAi).1
    have haA : a ∈ ({a₁, a₂, a₃} : Finset V) := by
      rcases Finset.mem_insert.mp hy12_a with h1 | h2
      · subst a; exact hy_inA y₁ (by simp)
      · rw [Finset.mem_singleton.mp h2]; exact hy_inA y₂ (by simp)
    rcases (hfB_spec i a hBi).1 with haw | hab
    · subst a; simp only [Finset.mem_insert, Finset.mem_singleton] at haA
      rcases haA with h | h | h; exact hwa1 h; exact hwa2 h; exact hwa3 h
    · subst a; exact Finset.disjoint_left.mp hdisj haA (by rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
  · rw [hQe, Set.disjoint_left]; intro e heQ heH
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heQ
    rcases heQ with rfl | rfl | rfl | rfl | rfl
    · exact hu1_iso y₃ heH.symm
    · exact hu1_iso w heH
    · exact heH.2 (Set.mem_singleton s(o, w))
    · exact hu2_iso o heH.symm
    · exact hu2_iso b_rem heH.symm
  · intro i a hAi heQ
    rw [hQe] at heQ
    have ha12' := (hfA_spec i a hAi).1
    have haA : a ∈ ({a₁, a₂, a₃} : Finset V) := by
      rcases Finset.mem_insert.mp ha12' with h1 | h2
      · subst a; exact hy_inA y₁ (by simp)
      · rw [Finset.mem_singleton.mp h2]; exact hy_inA y₂ (by simp)
    have ha_ne_y3 : a ≠ y₃ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha12'
      rcases ha12' with rfl | rfl; exact hy13; exact hy23
    have ha_ne_w : a ≠ w := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at haA
      rcases haA with rfl | rfl | rfl; exact hwa1.symm; exact hwa2.symm; exact hwa3.symm
    have ha_ne_u2 : a ≠ u₂ := fun h => hnadj12 (h ▸ (hfA_spec i a hAi).2.2).symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heQ
    rcases heQ with h | h | h | h | h
    · rcases sym2_eq_iff_s1.mp h with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
      · exact ha_ne_y3 ha_eq
      · exact (hfA_spec i a hAi).2.2.ne ha_eq
    · rcases sym2_eq_iff_s1.mp h with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
      · exact (hfA_spec i a hAi).2.2.ne ha_eq
      · exact ha_ne_w ha_eq
    · rcases sym2_eq_iff_s1.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hu1w.ne h'
      · exact ho_ne_u1 h'.symm
    · rcases sym2_eq_iff_s1.mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hu12 h'
      · exact ha_ne_u2 h'
    · rcases sym2_eq_iff_s1.mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hu12 h'
      · exact ha_ne_u2 h'
  · intro j b hBj heQ
    rw [hQe] at heQ
    have hb_ne_u1 : b ≠ u₁ := fun h => hnadj12 (h ▸ (hfB_spec j b hBj).2.2)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heQ
    rcases heQ with h | h | h | h | h
    · rcases sym2_eq_iff_s1.mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hu12 h'.symm
      · exact hb_ne_u1 h'
    · rcases sym2_eq_iff_s1.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hb_ne_u1 h'
      · exact hu12 h'.symm
    · rcases sym2_eq_iff_s1.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hu2w.ne h'
      · exact hu2o.ne h'
    · rcases sym2_eq_iff_s1.mp h with ⟨hb_eq, _⟩ | ⟨hb_eq, _⟩
      · subst b
        rcases (hfB_spec j o hBj).1 with hwo' | hbo'
        · exact hwo hwo'.symm
        · rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hb1o hbo'.symm; exact hb2o hbo'.symm
      · exact (hfB_spec j b hBj).2.2.ne hb_eq
    · rcases sym2_eq_iff_s1.mp h with ⟨hb_eq, _⟩ | ⟨hb_eq, _⟩
      · subst b
        rcases (hfB_spec j b_rem hBj).1 with hwb | hbb
        · exact hbrem_ne_w hwb
        · exact hb_ne hbb.symm
      · exact (hfB_spec j b hBj).2.2.ne hb_eq
  · intro i a j b hAi hBj heq
    rcases sym2_eq_iff_s1.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hu12 h
    · exact hnadj12 (h ▸ (hfA_spec i a hAi).2.2).symm
  · intro e heG
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hx1 : x = u₁
      · subst x
        have hyN : y ∈ ({w, a₁, a₂, a₃} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ y).mpr heG
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
        rcases hyN with hyw | hyA
        · subst y; exact Or.inr (Or.inl (by rw [hQe]; simp))
        · have hyA' : y ∈ ({a₁, a₂, a₃} : Finset V) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hyA
          rcases (hmemA y).mp hyA' with h1 | h2 | h3
          · subst y; exact Or.inr (Or.inr (Or.inl ⟨ia₁, y₁, by simp [fA], Sym2.eq_swap⟩))
          · subst y; exact Or.inr (Or.inr (Or.inl ⟨ia₂, y₂, by simp [fA, hia12.symm], Sym2.eq_swap⟩))
          · subst y; exact Or.inr (Or.inl (by rw [hQe]; simp [Sym2.eq_swap]))
      · by_cases hy1 : y = u₁
        · subst y
          have hxN : x ∈ ({w, a₁, a₂, a₃} : Finset V) := hN1 ▸ (mem_neighborFinset G u₁ x).mpr heG.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
          rcases hxN with hxw | hxA
          · subst x; exact Or.inr (Or.inl (by rw [hQe]; simp [Sym2.eq_swap]))
          · have hxA' : x ∈ ({a₁, a₂, a₃} : Finset V) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hxA
            rcases (hmemA x).mp hxA' with h1 | h2 | h3
            · subst x; exact Or.inr (Or.inr (Or.inl ⟨ia₁, y₁, by simp [fA], rfl⟩))
            · subst x; exact Or.inr (Or.inr (Or.inl ⟨ia₂, y₂, by simp [fA, hia12.symm], rfl⟩))
            · subst x; exact Or.inr (Or.inl (by rw [hQe]; simp))
        · by_cases hx2 : x = u₂
          · subst x
            have hyN : y ∈ ({w, b₁, b₂, o} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ y).mpr heG
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
            rcases hyN with hyw | hyb1 | hyb2 | hyo
            · subst y; exact Or.inr (Or.inr (Or.inr ⟨i_w, w, by simp [fB], Sym2.eq_swap⟩))
            · subst y
              rcases hb_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr (Or.inr ⟨i_b, b_cov, by simp [fB, hiwb.symm], Sym2.eq_swap⟩))
              · exact Or.inr (Or.inl (by rw [hQe]; simp [Sym2.eq_swap]))
            · subst y
              rcases hb_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl (by rw [hQe]; simp [Sym2.eq_swap]))
              · exact Or.inr (Or.inr (Or.inr ⟨i_b, b_cov, by simp [fB, hiwb.symm], Sym2.eq_swap⟩))
            · subst y; exact Or.inr (Or.inl (by rw [hQe]; simp [Sym2.eq_swap]))
          · by_cases hy2 : y = u₂
            · subst y
              have hxN : x ∈ ({w, b₁, b₂, o} : Finset V) := hN2 ▸ (mem_neighborFinset G u₂ x).mpr heG.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
              rcases hxN with hxw | hxb1 | hxb2 | hxo
              · subst x; exact Or.inr (Or.inr (Or.inr ⟨i_w, w, by simp [fB], rfl⟩))
              · subst x
                rcases hb_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr (Or.inr (Or.inr ⟨i_b, b_cov, by simp [fB, hiwb.symm], rfl⟩))
                · exact Or.inr (Or.inl (by rw [hQe]; simp))
              · subst x
                rcases hb_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr (Or.inl (by rw [hQe]; simp))
                · exact Or.inr (Or.inr (Or.inr ⟨i_b, b_cov, by simp [fB, hiwb.symm], rfl⟩))
              · subst x; exact Or.inr (Or.inl (by rw [hQe]; simp))
            · by_cases how_eq : s(x, y) = s(o, w)
              · exact Or.inr (Or.inl (by rw [hQe, how_eq]; simp))
              · exact Or.inl ⟨deleteVertexEdges_adj.mpr ⟨deleteVertexEdges_adj.mpr ⟨heG, hx1, hy1⟩, hx2, hy2⟩,
                  fun hm => how_eq (Set.mem_singleton_iff.mp hm)⟩

/-- Helper: lift an induced-subgraph decomposition of `G.induce {z | z ≠ u₁ ∧ z ≠ u₂}` to
`deleteVertexEdges (deleteVertexEdges G u₁) u₂`. -/
lemma decomp_delPair_of_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V}
    {L_ind : List (PathPiece (G.induce {z : V | z ≠ u₁ ∧ z ≠ u₂}))}
    (hdec : IsPathListDecomp (G.induce {z : V | z ≠ u₁ ∧ z ≠ u₂}) L_ind) :
    ∃ L_H : List (PathPiece (deleteVertexEdges (deleteVertexEdges G u₁) u₂)),
      IsPathListDecomp (deleteVertexEdges (deleteVertexEdges G u₁) u₂) L_H ∧
      L_H.length = L_ind.length := by
  let S : Set V := {z : V | z ≠ u₁ ∧ z ≠ u₂}
  let H := deleteVertexEdges (deleteVertexEdges G u₁) u₂
  let f : G.induce S →g H :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab =>
        deleteVertexEdges_adj.mpr ⟨deleteVertexEdges_adj.mpr ⟨hab, a.2.1, b.2.1⟩, a.2.2, b.2.2⟩ }
  let liftInd : PathPiece (G.induce S) → PathPiece H := fun P =>
    { fst := P.fst.1
      snd := P.snd.1
      walk := P.walk.map f
      isPath := Walk.IsPath.mk' (by
        rw [Walk.support_map]
        exact P.isPath.support_nodup.map Subtype.val_injective)
      ne_ends := fun h => P.ne_ends (Subtype.ext h) }
  have hlift_edge : ∀ (P : PathPiece (G.induce S)) (e : Sym2 V),
      e ∈ (liftInd P).walk.toSubgraph.edgeSet ↔
        ∃ e' ∈ P.walk.toSubgraph.edgeSet, Sym2.map Subtype.val e' = e := by
    intro P e
    simp only [liftInd, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
    rfl
  let L_H := L_ind.map liftInd
  have hLH_pw : PairwiseEdgeDisj L_H := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hdec.1.imp ?_
    intro P Q hd
    rw [Set.disjoint_left]
    intro e heP heQ
    obtain ⟨e1, he1P, rfl⟩ := (hlift_edge P e).mp heP
    obtain ⟨e2, he2Q, h12⟩ := (hlift_edge Q _).mp heQ
    have he12 : e2 = e1 := Sym2.map.injective Subtype.val_injective h12
    exact Set.disjoint_left.mp hd he1P (he12 ▸ he2Q)
  have hLH_u : edgeUnion L_H = H.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [L_H, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_map, SimpleGraph.mem_edgeSet,
        H, deleteVertexEdges_adj]
      constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, heP⟩
        obtain ⟨e', he'P, heq⟩ := (hlift_edge P _).mp heP
        have he'G : e' ∈ (G.induce S).edgeSet := by
          rw [← hdec.2]; exact Set.mem_iUnion₂.mpr ⟨P, hP, he'P⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he'G
          change s(a.1, b.1) = s(x, y) at heq
          rcases sym2_eq_iff_s1.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨he'G, a.2.1, b.2.1⟩, a.2.2, b.2.2⟩
          · exact ⟨⟨he'G.symm, b.2.1, a.2.1⟩, b.2.2, a.2.2⟩
      · rintro ⟨⟨hxy, hx1, hy1⟩, hx2, hy2⟩
        let a : S := ⟨x, hx1, hx2⟩
        let b : S := ⟨y, hy1, hy2⟩
        have hab : s(a, b) ∈ edgeUnion L_ind := hdec.2.symm ▸ hxy
        obtain ⟨P, hP, heP⟩ := Set.mem_iUnion₂.mp hab
        exact ⟨liftInd P, ⟨P, hP, rfl⟩, (hlift_edge P s(x, y)).mpr ⟨s(a, b), heP, rfl⟩⟩
  exact ⟨L_H, ⟨hLH_pw, hLH_u⟩, by simp [L_H]⟩

/-- Helper: lift an induced-subgraph decomposition of
`(G.deleteEdges {s(o, w)}).induce {z | z ≠ u₁ ∧ z ≠ u₂}` to
`delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}`. -/
lemma decomp_delPairEdge_of_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ o w : V}
    {L_ind : List (PathPiece ((G.deleteEdges {s(o, w)}).induce {z : V | z ≠ u₁ ∧ z ≠ u₂}))}
    (hdec : IsPathListDecomp ((G.deleteEdges {s(o, w)}).induce {z : V | z ≠ u₁ ∧ z ≠ u₂}) L_ind) :
    ∃ L_H : List (PathPiece (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)})),
      IsPathListDecomp (delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}) L_H ∧
      L_H.length = L_ind.length := by
  let S : Set V := {z : V | z ≠ u₁ ∧ z ≠ u₂}
  let G_ind := (G.deleteEdges {s(o, w)}).induce S
  let H := delEdges (deleteVertexEdges (deleteVertexEdges G u₁) u₂) {s(o, w)}
  have hGind_adj : ∀ a b : S, G_ind.Adj a b ↔ G.Adj a.1 b.1 ∧ s(a.1, b.1) ∉ ({s(o, w)} : Set (Sym2 V)) := by
    intro a b
    change (G.deleteEdges {s(o, w)}).Adj a.1 b.1 ↔ _
    exact SimpleGraph.deleteEdges_adj
  let f : G_ind →g H :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab => by
        obtain ⟨h1, h2⟩ := (hGind_adj a b).mp hab
        exact ⟨deleteVertexEdges_adj.mpr ⟨deleteVertexEdges_adj.mpr ⟨h1, a.2.1, b.2.1⟩, a.2.2, b.2.2⟩, h2⟩ }
  let liftInd : PathPiece G_ind → PathPiece H := fun P =>
    { fst := P.fst.1
      snd := P.snd.1
      walk := P.walk.map f
      isPath := Walk.IsPath.mk' (by
        rw [Walk.support_map]
        exact P.isPath.support_nodup.map Subtype.val_injective)
      ne_ends := fun h => P.ne_ends (Subtype.ext h) }
  have hlift_edge : ∀ (P : PathPiece G_ind) (e : Sym2 V),
      e ∈ (liftInd P).walk.toSubgraph.edgeSet ↔
        ∃ e' ∈ P.walk.toSubgraph.edgeSet, Sym2.map Subtype.val e' = e := by
    intro P e
    simp only [liftInd, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
    rfl
  let L_H := L_ind.map liftInd
  have hLH_pw : PairwiseEdgeDisj L_H := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hdec.1.imp ?_
    intro P Q hd
    rw [Set.disjoint_left]
    intro e heP heQ
    obtain ⟨e1, he1P, rfl⟩ := (hlift_edge P e).mp heP
    obtain ⟨e2, he2Q, h12⟩ := (hlift_edge Q _).mp heQ
    have he12 : e2 = e1 := Sym2.map.injective Subtype.val_injective h12
    exact Set.disjoint_left.mp hd he1P (he12 ▸ he2Q)
  have hLH_u : edgeUnion L_H = H.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [L_H, edgeUnion, Set.mem_iUnion, exists_prop, SimpleGraph.mem_edgeSet,
        H, delEdges, deleteVertexEdges_adj]
      constructor
      · rintro ⟨Q, hQ, heQ⟩
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
        obtain ⟨e', he'P, heq⟩ := (hlift_edge P _).mp heQ
        have he'G : e' ∈ G_ind.edgeSet := by
          rw [← hdec.2]; exact Set.mem_iUnion₂.mpr ⟨P, hP, he'P⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he'G
          obtain ⟨h1, h2⟩ := (hGind_adj a b).mp he'G
          change s(a.1, b.1) = s(x, y) at heq
          rcases sym2_eq_iff_s1.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨⟨h1, a.2.1, b.2.1⟩, a.2.2, b.2.2⟩, h2⟩
          · exact ⟨⟨⟨h1.symm, b.2.1, a.2.1⟩, b.2.2, a.2.2⟩, by simpa [Sym2.eq_swap] using h2⟩
      · rintro ⟨⟨⟨hxy, hx1, hy1⟩, hx2, hy2⟩, hne_ow⟩
        let a : S := ⟨x, hx1, hx2⟩
        let b : S := ⟨y, hy1, hy2⟩
        have hab : s(a, b) ∈ edgeUnion L_ind := hdec.2.symm ▸ (hGind_adj a b).mpr ⟨hxy, hne_ow⟩
        obtain ⟨P, hP, heP⟩ := Set.mem_iUnion₂.mp hab
        exact ⟨liftInd P, List.mem_map.mpr ⟨P, hP, rfl⟩, (hlift_edge P s(x, y)).mpr ⟨s(a, b), heP, rfl⟩⟩
  exact ⟨L_H, ⟨hLH_pw, hLH_u⟩, by simp [L_H]⟩

/-- Deleting edges preserves `IsV6Indep`! -/
theorem isV6Indep_deleteEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV6 : IsV6Indep G) (E : Set (Sym2 V)) [DecidableRel (G.deleteEdges E).Adj] :
    IsV6Indep (G.deleteEdges E) := by
  have hle : G.deleteEdges E ≤ G := SimpleGraph.deleteEdges_le E
  have hdeg : ∀ v : V, (G.deleteEdges E).degree v ≤ G.degree v :=
    fun v => SimpleGraph.degree_le_of_le hle
  refine ⟨fun v => (hdeg v).trans (hV6.1 v), fun u v huv hdu hdv => ?_⟩
  have hdu' : G.degree u = 6 := le_antisymm (hV6.1 u) (hdu ▸ hdeg u)
  have hdv' : G.degree v = 6 := le_antisymm (hV6.1 v) (hdv ▸ hdeg v)
  exact hV6.2 u v (hle huv) hdu' hdv'

/-- Induced bridge for `del_pair_common_even_nbrs_lift`. -/
theorem del_pair_common_even_nbrs_lift_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w : V} (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hu1w : G.Adj u₁ w) (hu2w : G.Adj u₂ w)
    (hA_le : ((G.neighborFinset u₁).erase w).card ≤ 3)
    (hB_le : ((G.neighborFinset u₂).erase w).card ≤ 3)
    (hdisj : Disjoint ((G.neighborFinset u₁).erase w) ((G.neighborFinset u₂).erase w))
    (hA_ev : ∀ a ∈ (G.neighborFinset u₁).erase w, Even (G.degree a))
    (hB_ev : ∀ b ∈ (G.neighborFinset u₂).erase w, Even (G.degree b))
    {L_ind : List (PathPiece (G.induce {z : V | z ≠ u₁ ∧ z ≠ u₂}))}
    (hdec : IsPathListDecomp (G.induce {z : V | z ≠ u₁ ∧ z ≠ u₂}) L_ind) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L_ind.length + 1 := by
  obtain ⟨L_H, hHdec, hHlen⟩ := decomp_delPair_of_induce hdec
  obtain ⟨L, hLdec, hLlen⟩ := del_pair_common_even_nbrs_lift hu12 hnadj12 hu1w hu2w hA_le hB_le
    hdisj hA_ev hB_ev hHdec
  exact ⟨L, hLdec, by omega⟩

/-- Induced bridge for `del_pair_adj_even_nbrs_lift`. -/
theorem del_pair_adj_even_nbrs_lift_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} (hadj12 : G.Adj u₁ u₂)
    (hA_le : ((G.neighborFinset u₁).erase u₂).card ≤ 3)
    (hB_le : ((G.neighborFinset u₂).erase u₁).card ≤ 3)
    (hdisj : Disjoint ((G.neighborFinset u₁).erase u₂) ((G.neighborFinset u₂).erase u₁))
    (hA_ev : ∀ a ∈ (G.neighborFinset u₁).erase u₂, Even (G.degree a))
    (hB_ev : ∀ b ∈ (G.neighborFinset u₂).erase u₁, Even (G.degree b))
    {L_ind : List (PathPiece (G.induce {z : V | z ≠ u₁ ∧ z ≠ u₂}))}
    (hdec : IsPathListDecomp (G.induce {z : V | z ≠ u₁ ∧ z ≠ u₂}) L_ind) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L_ind.length + 1 := by
  obtain ⟨L_H, hHdec, hHlen⟩ := decomp_delPair_of_induce hdec
  obtain ⟨L, hLdec, hLlen⟩ := del_pair_adj_even_nbrs_lift hadj12 hA_le hB_le hdisj hA_ev hB_ev hHdec
  exact ⟨L, hLdec, by omega⟩

/-- Induced bridge for `del_4w4_tri_edge_lift`. -/
theorem del_4w4_tri_edge_lift_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w a₁ a₂ a₃ b₁ b₂ o : V}
    (hu12 : u₁ ≠ u₂) (hnadj12 : ¬ G.Adj u₁ u₂)
    (hd1 : G.degree u₁ = 4) (hd2 : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {w, a₁, a₂, a₃})
    (hN2 : G.neighborFinset u₂ = {w, b₁, b₂, o})
    (hdisj : Disjoint ({a₁, a₂, a₃} : Finset V) ({b₁, b₂, o} : Finset V))
    (how : G.Adj o w)
    (hew : Even (G.degree w))
    (hea1 : Even (G.degree a₁)) (hea2 : Even (G.degree a₂)) (hea3 : Even (G.degree a₃))
    (heb1 : Even (G.degree b₁)) (heb2 : Even (G.degree b₂))
    {L_ind : List (PathPiece ((G.deleteEdges {s(o, w)}).induce {z : V | z ≠ u₁ ∧ z ≠ u₂}))}
    (hdec : IsPathListDecomp ((G.deleteEdges {s(o, w)}).induce {z : V | z ≠ u₁ ∧ z ≠ u₂}) L_ind) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L_ind.length + 1 := by
  classical
  obtain ⟨L_H, hHdec, hHlen⟩ := decomp_delPairEdge_of_induce hdec
  obtain ⟨L, hLdec, hLlen⟩ := del_4w4_tri_edge_lift hu12 hnadj12 hd1 hd2 hN1 hN2 hdisj how hew
    hea1 hea2 hea3 heb1 heb2 hHdec
  exact ⟨L, hLdec, by omega⟩


/- ============================================================================
   SECTION 2: Zero-Exception Degree-2 Triangle, C₄, and K₂,₂ Lifts
   ============================================================================ -/

private lemma sym2_eq_iff_s2 {V : Type*} {a b x y : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

private lemma card_two_distinct_s2 {V : Type*} [DecidableEq V] {a b : V}
    (h : ({a, b} : Finset V).card = 2) : a ≠ b := by
  intro hab; subst hab; simp at h

private lemma card_four_distinct_s2 {V : Type*} [DecidableEq V] {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; subst heq
    have h1 : ({a, a, c, d} : Finset V) = {a, c, d} := by ext x; simp
    have h2 : ({a, c, d} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, a, d} : Finset V) = {a, b, d} := by ext x; simp; tauto
    have h2 : ({a, b, d} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, c, a} : Finset V) = {a, b, c} := by ext x; simp; tauto
    have h2 : ({a, b, c} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, b, d} : Finset V) = {a, b, d} := by ext x; simp
    have h2 : ({a, b, d} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, c, b} : Finset V) = {a, b, c} := by ext x; simp; tauto
    have h2 : ({a, b, c} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, c, c} : Finset V) = {a, b, c} := by ext x; simp
    have h2 : ({a, b, c} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega

/- ### Part 2A: Shared `addOneEdgeGraph` & `IsV6Indep` Preservation -/

/-- Delete `{u₁, u₂}` and add the single edge `s(a, b)`. -/
def addOneEdgeGraph {V : Type*} (G : SimpleGraph V) (u₁ u₂ a b : V) (hab : a ≠ b) :
    SimpleGraph {z : V // z ≠ u₁ ∧ z ≠ u₂} where
  Adj x y := G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a, b)
  symm := ⟨by
    intro x y h
    rcases h with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr (Sym2.eq_swap.trans h2)⟩
  loopless := ⟨by
    intro x h
    rcases h with h1 | h2
    · exact G.loopless.irrefl x.1 h1
    · rcases sym2_eq_iff_s2.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hab (h1'.symm.trans h2')
      · exact hab (h2'.symm.trans h1')⟩

lemma addOneEdgeGraph_degree_le_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ a b : V} (hab : a ≠ b)
    [DecidableRel (addOneEdgeGraph G u₁ u₂ a b hab).Adj]
    (x : {z : V // z ≠ u₁ ∧ z ≠ u₂}) (hxa : x.1 ≠ a) (hxb : x.1 ≠ b) :
    (addOneEdgeGraph G u₁ u₂ a b hab).degree x ≤ G.degree x.1 := by
  let G' := addOneEdgeGraph G u₁ u₂ a b hab
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have hsub : (G'.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hadj : G'.Adj x y := (mem_neighborFinset G' x y).mp hy
    rcases hadj with h1 | h2
    · exact (mem_neighborFinset G x.1 y.1).mpr h1
    · rcases sym2_eq_iff_s2.mp h2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hxa
      · exact absurd h hxb
  calc (G'.neighborFinset x).card
      = ((G'.neighborFinset x).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset x.1).card := Finset.card_le_card hsub

lemma addOneEdgeGraph_degree_le_of_adj_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ a b : V} (hab : a ≠ b)
    [DecidableRel (addOneEdgeGraph G u₁ u₂ a b hab).Adj]
    (x : {z : V // z ≠ u₁ ∧ z ≠ u₂})
    (hdrop : G.Adj x.1 u₁ ∨ G.Adj x.1 u₂) :
    (addOneEdgeGraph G u₁ u₂ a b hab).degree x ≤ G.degree x.1 := by
  let G' := addOneEdgeGraph G u₁ u₂ a b hab
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  -- Every neighbor `y` of `x` in `G'` has `y.1 ∈ G.neighborFinset x.1 \ {u₁, u₂}` OR `y.1 ∈ {a, b}` (actually at most 1 new vertex!)
  let extra : Finset V := if x.1 = a then {b} else if x.1 = b then {a} else ∅
  have hextra_le1 : extra.card ≤ 1 := by
    dsimp only [extra]; split_ifs <;> simp
  have hsub : (G'.neighborFinset x).image Subtype.val ⊆ (G.neighborFinset x.1 \ {u₁, u₂}) ∪ extra := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hadj : G'.Adj x y := (mem_neighborFinset G' x y).mp hy
    rcases hadj with h1 | h2
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G x.1 y.1).mpr h1, ?_⟩)
      simp [y.2.1, y.2.2]
    · refine Finset.mem_union_right _ ?_
      rcases sym2_eq_iff_s2.mp h2 with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
      · simp [extra, hxa, hyb]
      · simp [extra, hxb, hya, hab.symm]
  have hloss : 1 ≤ (G.neighborFinset x.1 ∩ {u₁, u₂}).card := by
    rcases hdrop with h1 | h2
    · exact Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr ⟨(mem_neighborFinset G x.1 u₁).mpr h1, by simp⟩⟩
    · exact Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨(mem_neighborFinset G x.1 u₂).mpr h2, by simp⟩⟩
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset x.1) {u₁, u₂}
  calc (G'.neighborFinset x).card
      = ((G'.neighborFinset x).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((G.neighborFinset x.1 \ {u₁, u₂}) ∪ extra).card := Finset.card_le_card hsub
    _ ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + extra.card := Finset.card_union_le _ _
    _ ≤ (G.neighborFinset x.1).card := by omega

lemma addOneEdgeGraph_degree_lt_of_adj_both {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ a b : V} (hu12 : u₁ ≠ u₂) (hab : a ≠ b)
    [DecidableRel (addOneEdgeGraph G u₁ u₂ a b hab).Adj]
    (x : {z : V // z ≠ u₁ ∧ z ≠ u₂})
    (h1 : G.Adj x.1 u₁) (h2 : G.Adj x.1 u₂) :
    (addOneEdgeGraph G u₁ u₂ a b hab).degree x + 1 ≤ G.degree x.1 := by
  let G' := addOneEdgeGraph G u₁ u₂ a b hab
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  let extra : Finset V := if x.1 = a then {b} else if x.1 = b then {a} else ∅
  have hextra_le1 : extra.card ≤ 1 := by
    dsimp only [extra]; split_ifs <;> simp
  have hsub : (G'.neighborFinset x).image Subtype.val ⊆ (G.neighborFinset x.1 \ {u₁, u₂}) ∪ extra := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hadj : G'.Adj x y := (mem_neighborFinset G' x y).mp hy
    rcases hadj with hG | hE
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G x.1 y.1).mpr hG, ?_⟩)
      simp [y.2.1, y.2.2]
    · refine Finset.mem_union_right _ ?_
      rcases sym2_eq_iff_s2.mp hE with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
      · simp [extra, hxa, hyb]
      · simp [extra, hxb, hya, hab.symm]
  have hinter_sub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset x.1 ∩ {u₁, u₂} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    refine Finset.mem_inter.mpr ⟨?_, by simp [hz]⟩
    rcases hz with hzu1 | hzu2
    · rw [hzu1]; exact (mem_neighborFinset G x.1 u₁).mpr h1
    · rw [hzu2]; exact (mem_neighborFinset G x.1 u₂).mpr h2
  have hloss : 2 ≤ (G.neighborFinset x.1 ∩ {u₁, u₂}).card := by
    have := Finset.card_le_card hinter_sub; rwa [Finset.card_pair hu12] at this
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset x.1) {u₁, u₂}
  have hcard : (G'.neighborFinset x).card ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + extra.card :=
    calc (G'.neighborFinset x).card
        = ((G'.neighborFinset x).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((G.neighborFinset x.1 \ {u₁, u₂}) ∪ extra).card := Finset.card_le_card hsub
      _ ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + extra.card := Finset.card_union_le _ _
  omega

/-- Unconditional `IsV6Indep` preservation when `a` loses BOTH `{u₁, u₂}` and `b` loses at least one. -/
theorem addOneEdgeGraph_isV6Indep_of_adj_both_and_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV6 : IsV6Indep G)
    {u₁ u₂ a b : V} (hu12 : u₁ ≠ u₂) (hab : a ≠ b)
    (ha1 : G.Adj a u₁) (ha2 : G.Adj a u₂)
    (hb : G.Adj b u₁ ∨ G.Adj b u₂)
    [DecidableRel (addOneEdgeGraph G u₁ u₂ a b hab).Adj] :
    IsV6Indep (addOneEdgeGraph G u₁ u₂ a b hab) := by
  let G' := addOneEdgeGraph G u₁ u₂ a b hab
  have hdeg_le : ∀ x : {z : V // z ≠ u₁ ∧ z ≠ u₂}, G'.degree x ≤ G.degree x.1 := by
    intro x
    by_cases hxa : x.1 = a
    · exact addOneEdgeGraph_degree_le_of_adj_one hab x (Or.inl (hxa ▸ ha1))
    · by_cases hxb : x.1 = b
      · exact addOneEdgeGraph_degree_le_of_adj_one hab x (hxb ▸ hb)
      · exact addOneEdgeGraph_degree_le_of_ne hab x hxa hxb
  refine ⟨fun x => (hdeg_le x).trans (hV6.1 x.1), fun x y hxy hdx hdy => ?_⟩
  rcases hxy with hG | hE
  · have hdx' : G.degree x.1 = 6 := le_antisymm (hV6.1 x.1) (hdx ▸ hdeg_le x)
    have hdy' : G.degree y.1 = 6 := le_antisymm (hV6.1 y.1) (hdy ▸ hdeg_le y)
    exact hV6.2 x.1 y.1 hG hdx' hdy'
  · rcases sym2_eq_iff_s2.mp hE with ⟨hxa, _⟩ | ⟨_, hya⟩
    · have hlt := addOneEdgeGraph_degree_lt_of_adj_both hu12 hab x (hxa ▸ ha1) (hxa ▸ ha2)
      have h6 := hV6.1 x.1; omega
    · have hlt := addOneEdgeGraph_degree_lt_of_adj_both hu12 hab y (hya ▸ ha1) (hya ▸ ha2)
      have h6 := hV6.1 y.1; omega

/-- `IsV6Indep` preservation when each of `a, b` loses at least one of `{u₁, u₂}` and not both have
degree 6 in `G`. -/
theorem addOneEdgeGraph_isV6Indep_of_adj_each_not_both6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV6 : IsV6Indep G)
    {u₁ u₂ a b : V} (hab : a ≠ b)
    (ha : G.Adj a u₁ ∨ G.Adj a u₂) (hb : G.Adj b u₁ ∨ G.Adj b u₂)
    (hnot66 : ¬ (G.degree a = 6 ∧ G.degree b = 6))
    [DecidableRel (addOneEdgeGraph G u₁ u₂ a b hab).Adj] :
    IsV6Indep (addOneEdgeGraph G u₁ u₂ a b hab) := by
  let G' := addOneEdgeGraph G u₁ u₂ a b hab
  have hdeg_le : ∀ x : {z : V // z ≠ u₁ ∧ z ≠ u₂}, G'.degree x ≤ G.degree x.1 := by
    intro x
    by_cases hxa : x.1 = a
    · exact addOneEdgeGraph_degree_le_of_adj_one hab x (hxa ▸ ha)
    · by_cases hxb : x.1 = b
      · exact addOneEdgeGraph_degree_le_of_adj_one hab x (hxb ▸ hb)
      · exact addOneEdgeGraph_degree_le_of_ne hab x hxa hxb
  refine ⟨fun x => (hdeg_le x).trans (hV6.1 x.1), fun x y hxy hdx hdy => ?_⟩
  have hdx' : G.degree x.1 = 6 := le_antisymm (hV6.1 x.1) (hdx ▸ hdeg_le x)
  have hdy' : G.degree y.1 = 6 := le_antisymm (hV6.1 y.1) (hdy ▸ hdeg_le y)
  rcases hxy with hG | hE
  · exact hV6.2 x.1 y.1 hG hdx' hdy'
  · rcases sym2_eq_iff_s2.mp hE with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact hnot66 ⟨hxa ▸ hdx', hyb ▸ hdy'⟩
    · exact hnot66 ⟨hya ▸ hdy', hxb ▸ hdx'⟩

/- ### Part 2B: Two-Vertex Edge Subdivision (`s(a, b) ↦ a - u₁ - u₂ - b`) -/

/-- Replace edge `s(a, b)` in a path list `L'` of `G'` (on `{z // z ≠ u₁ ∧ z ≠ u₂}`) by the
3-edge detour `a - u₁ - u₂ - b`, via two applications of `single_subdivide_pathList`! -/
theorem subdivide_pathList_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u₁ u₂ a b : V}
    (hu12 : u₁ ≠ u₂) (hab : a ≠ b)
    (ha_ne : a ≠ u₁ ∧ a ≠ u₂) (hb_ne : b ≠ u₁ ∧ b ≠ u₂)
    (hau1 : G.Adj a u₁) (hu1u2 : G.Adj u₁ u₂) (hu2b : G.Adj u₂ b)
    (G' : SimpleGraph {z : V // z ≠ u₁ ∧ z ≠ u₂})
    (hlift : ∀ x y : {z : V // z ≠ u₁ ∧ z ≠ u₂},
      G'.Adj x y → s(x.1, y.1) ≠ s(a, b) → G.Adj x.1 y.1)
    {L' : List (PathPiece G')} (hdisj' : PairwiseEdgeDisj L')
    (hab_mem : s(a, b) ∈ Sym2.map Subtype.val '' edgeUnion L') :
    ∃ L_sub : List (PathPiece G),
      L_sub.length = L'.length ∧
      PairwiseEdgeDisj L_sub ∧
      edgeUnion L_sub =
        (Sym2.map Subtype.val '' edgeUnion L' \ {s(a, b)}) ∪ {s(a, u₁), s(u₁, u₂), s(u₂, b)} := by
  -- Intermediate graph `G_mid` on `{z // z ≠ u₂}` with virtual edge `s(u₁, b)`
  let G_mid : SimpleGraph {z : V // z ≠ u₂} :=
    { Adj := fun x y => G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u₁, b)
      symm := ⟨fun x y h => h.elim (fun h1 => Or.inl h1.symm)
        (fun h2 => Or.inr (Sym2.eq_swap.trans h2))⟩
      loopless := ⟨fun x h => h.elim (G.loopless.irrefl x.1) (fun h2 => by
        rcases sym2_eq_iff_s2.mp h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact hb_ne.1 (h2'.symm.trans h1)
        · exact hb_ne.1 (h1.symm.trans h2'))⟩ }
  let f₁ : {z : V // z ≠ u₁ ∧ z ≠ u₂} → {z : V // z ≠ u₂} := fun z => ⟨z.1, z.2.2⟩
  have hf₁_inj : Function.Injective f₁ := fun x y h =>
    Subtype.ext (congrArg (Subtype.val : {z : V // z ≠ u₂} → V) h)
  have hcomp_pt : ∀ e₀ : Sym2 {z : V // z ≠ u₁ ∧ z ≠ u₂},
      Sym2.map (Subtype.val : {z : V // z ≠ u₂} → V) (Sym2.map f₁ e₀) = Sym2.map Subtype.val e₀ := by
    intro e₀; induction e₀ using Sym2.ind with | _ x y => rfl
  let u₁' : {z : V // z ≠ u₂} := ⟨u₁, hu12⟩
  let a' : {z : V // z ≠ u₂} := ⟨a, ha_ne.2⟩
  let b' : {z : V // z ≠ u₂} := ⟨b, hb_ne.2⟩
  have hab_mem' : s(a', b') ∈ Sym2.map f₁ '' edgeUnion L' := by
    obtain ⟨e', he', heq⟩ := hab_mem
    refine ⟨e', he', ?_⟩
    apply Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : {z : V // z ≠ u₂} → V))
    rw [hcomp_pt]; exact heq
  obtain ⟨L_mid, hmid_len, hmid_disj, hmid_u, _, _⟩ :=
    single_subdivide_pathList (G := G_mid) (G' := G') f₁ hf₁_inj u₁' a' b'
      (fun w h => w.2.1 (congrArg (Subtype.val : {z : V // z ≠ u₂} → V) h))
      (Or.inl hau1.symm) (Or.inr rfl)
      (fun x y hxy hne => Or.inl (hlift x y hxy (fun heq => hne (by
        apply Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : {z : V // z ≠ u₂} → V))
        exact heq))))
      hdisj' hab_mem'
  have hu1b_mem : s(u₁, b) ∈ Sym2.map Subtype.val '' edgeUnion L_mid := by
    refine ⟨s(u₁', b'), ?_, rfl⟩
    rw [hmid_u]
    exact Or.inr (Or.inr rfl)
  obtain ⟨L_sub, hsub_len, hsub_disj, hsub_u, _, _⟩ :=
    single_subdivide_pathList (G := G) (G' := G_mid) Subtype.val Subtype.val_injective u₂ u₁ b
      (fun w => w.2) hu1u2.symm hu2b
      (fun x y hxy hne => hxy.resolve_right hne)
      hmid_disj hu1b_mem
  refine ⟨L_sub, hsub_len.trans hmid_len, hsub_disj, ?_⟩
  rw [hsub_u, hmid_u]
  have hu1_not_img : ∀ w : V, s(u₁, w) ∉ Sym2.map Subtype.val '' edgeUnion L' := by
    rintro w ⟨e, _, he⟩
    have hu1_in : u₁ ∈ s(u₁, w) := by simp
    rw [← he, Sym2.mem_map] at hu1_in
    obtain ⟨x, _, hx⟩ := hu1_in
    exact x.2.1 hx
  ext e
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨⟨e', he', rfl⟩, hne_u1b⟩ | rfl | rfl)
    · rcases he' with ⟨⟨e₀, he₀, rfl⟩, hne_ab⟩ | rfl | rfl
      · refine Or.inl ⟨⟨e₀, he₀, (hcomp_pt e₀).symm⟩, fun heq => hne_ab ?_⟩
        apply Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : {z : V // z ≠ u₂} → V))
        exact heq
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne_u1b
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (⟨⟨e₀, he₀, rfl⟩, hne_ab⟩ | rfl | rfl | rfl)
    · refine Or.inl ⟨⟨Sym2.map f₁ e₀, Or.inl ⟨⟨e₀, he₀, rfl⟩, fun heq => hne_ab ?_⟩,
        hcomp_pt e₀⟩, fun heq => hu1_not_img b ⟨e₀, he₀, heq⟩⟩
      have := congrArg (Sym2.map (Subtype.val : {z : V // z ≠ u₂} → V)) heq
      rwa [hcomp_pt] at this
    · refine Or.inl ⟨⟨s(a', u₁'), Or.inr (Or.inl rfl), rfl⟩, fun heq => ?_⟩
      rcases sym2_eq_iff_s2.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha_ne.1 h1
      · exact hab h1
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/- ### Part 2C: `tri22d_lift` (Triangle `z(2) - x(2) - v - z(2)`, `deg_G(v) ≥ 3`, ZERO Added Edges!) -/

/-- Helper: split a `PathPiece G` at an internal vertex `v` into two edge-disjoint `PathPiece G`s
both ending at `v` and avoiding any vertex not in `P.walk.support`. -/
lemma split_pathPiece_at_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {v : V} (hv : v ∈ P.walk.support) (hvf : v ≠ P.fst) (hvs : v ≠ P.snd) :
    ∃ (PL PR : PathPiece G),
      PL.fst = P.fst ∧ PL.snd = v ∧
      PR.fst = v ∧ PR.snd = P.snd ∧
      PL.walk.support ⊆ P.walk.support ∧
      PR.walk.support ⊆ P.walk.support ∧
      Disjoint PL.walk.toSubgraph.edgeSet PR.walk.toSubgraph.edgeSet ∧
      PL.walk.toSubgraph.edgeSet ∪ PR.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  let wL := P.walk.takeUntil v hv
  let wR := P.walk.dropUntil v hv
  have happend : wL.append wR = P.walk := Walk.take_spec P.walk hv
  have hL_path : wL.IsPath := P.isPath.takeUntil hv
  have hR_path : wR.IsPath := P.isPath.dropUntil hv
  have hL_sub : wL.support ⊆ P.walk.support := by
    intro x hx; rw [← happend, Walk.mem_support_append_iff]; exact Or.inl hx
  have hR_sub : wR.support ⊆ P.walk.support := by
    intro x hx; rw [← happend, Walk.mem_support_append_iff]; exact Or.inr hx
  have hdisj : Disjoint wL.toSubgraph.edgeSet wR.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e heL heR
    rw [Walk.mem_edges_toSubgraph] at heL heR
    have hnd : P.walk.edges.Nodup := P.isPath.edges_nodup
    rw [← happend, Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 e heL e heR rfl
  have hunion : wL.toSubgraph.edgeSet ∪ wR.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e; simp only [Set.mem_union, Walk.mem_edges_toSubgraph]
    rw [← happend, Walk.edges_append, List.mem_append]
  exact ⟨⟨P.fst, v, wL, hL_path, hvf.symm⟩, ⟨v, P.snd, wR, hR_path, hvs⟩,
    rfl, rfl, rfl, rfl, hL_sub, hR_sub, hdisj, hunion⟩

/-- **Zero-Exception `(2, 2, d)` Triangle Lift (`tri22d_lift`):**
If `z - x - v - z` is a triangle with `N(z) = {x, v}`, `N(x) = {z, v}`, and `v` has at least one
neighbor outside `{z, x}`, then ANY path decomposition `L_ind` of `G - {z, x}` lifts to `G`
with `L.length = L_ind.length + 1` (ZERO added edges, ALL `Δ`!). -/
theorem tri22d_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {z x v : V}
    (hNz : G.neighborFinset z = {x, v}) (hNx : G.neighborFinset x = {z, v})
    (hdz : G.degree z = 2)
    (hv_out : ∃ w : V, G.Adj v w ∧ w ≠ z ∧ w ≠ x)
    {L_ind : List (PathPiece (G.induce {w : V | w ≠ z ∧ w ≠ x}))}
    (hdec : IsPathListDecomp (G.induce {w : V | w ≠ z ∧ w ≠ x}) L_ind) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L_ind.length + 1 := by
  classical
  have hxz_card : ({x, v} : Finset V).card = 2 := by
    rw [← hNz, G.card_neighborFinset_eq_degree, hdz]
  have hxv : x ≠ v := card_two_distinct_s2 hxz_card
  have hzx : G.Adj z x := (mem_neighborFinset G z x).mp (hNz ▸ by simp)
  have hzv : G.Adj z v := (mem_neighborFinset G z v).mp (hNz ▸ by simp)
  have hxv_adj : G.Adj x v := (mem_neighborFinset G x v).mp (hNx ▸ by simp)
  -- Lift `L_ind` directly into `G`
  let S : Set V := {w : V | w ≠ z ∧ w ≠ x}
  let emb : G.induce S →g G := { toFun := Subtype.val, map_rel' := fun hab => hab }
  let liftP : PathPiece (G.induce S) → PathPiece G := fun P =>
    ⟨P.fst.1, P.snd.1, P.walk.map emb,
      Walk.IsPath.mk' (by rw [Walk.support_map]; exact P.isPath.support_nodup.map Subtype.val_injective),
      fun h => P.ne_ends (Subtype.ext h)⟩
  let L_H := L_ind.map liftP
  have hlift_not_zx : ∀ P : PathPiece (G.induce S), z ∉ (liftP P).walk.support ∧ x ∉ (liftP P).walk.support := by
    intro P; constructor <;> intro hm
    · rw [show (liftP P).walk.support = P.walk.support.map Subtype.val from Walk.support_map emb P.walk] at hm
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hm; exact y.2.1 hy
    · rw [show (liftP P).walk.support = P.walk.support.map Subtype.val from Walk.support_map emb P.walk] at hm
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hm; exact y.2.2 hy
  have hlift_edge : ∀ (P : PathPiece (G.induce S)) (e : Sym2 V),
      e ∈ (liftP P).walk.toSubgraph.edgeSet ↔ ∃ e' ∈ P.walk.toSubgraph.edgeSet, Sym2.map Subtype.val e' = e := by
    intro P e; simp only [liftP, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]; rfl
  have hLH_pw : PairwiseEdgeDisj L_H := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hdec.1.imp fun {P Q} hd => Set.disjoint_left.mpr fun e heP heQ => ?_
    obtain ⟨e1, he1, rfl⟩ := (hlift_edge P e).mp heP
    obtain ⟨e2, he2, h12⟩ := (hlift_edge Q _).mp heQ
    exact Set.disjoint_left.mp hd he1 (Sym2.map.injective Subtype.val_injective h12 ▸ he2)
  have hLH_u : edgeUnion L_H = G.edgeSet \ {s(z, x), s(z, v), s(x, v)} := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [L_H, edgeUnion, Set.mem_iUnion, exists_prop, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨Q, hQ, heQ⟩
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
        obtain ⟨e', he'P, heq⟩ := (hlift_edge P _).mp heQ
        have he'G : e' ∈ (G.induce S).edgeSet := hdec.2 ▸ Set.mem_iUnion₂.mpr ⟨P, hP, he'P⟩
        induction e' using Sym2.ind with
        | _ p q =>
          rw [SimpleGraph.mem_edgeSet] at he'G
          change s(p.1, q.1) = s(a, b) at heq
          have habG : G.Adj a b := by
            rcases sym2_eq_iff_s2.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'G
            · exact he'G.symm
          refine ⟨habG, ?_⟩
          rintro (h | h | h) <;>
            (rw [← heq] at h; rcases sym2_eq_iff_s2.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact p.2.1 h1
          · exact q.2.1 h2
          · exact p.2.1 h1
          · exact q.2.1 h2
          · exact p.2.2 h1
          · exact q.2.2 h2
      · rintro ⟨habG, hnotT⟩
        have ha_ne : a ≠ z ∧ a ≠ x := by
          constructor <;> intro ha <;> subst a
          · have hb := hNz ▸ (mem_neighborFinset G z b).mpr habG
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl; exact hnotT (Or.inl rfl); exact hnotT (Or.inr (Or.inl rfl))
          · have hb := hNx ▸ (mem_neighborFinset G x b).mpr habG
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl; exact hnotT (Or.inl Sym2.eq_swap); exact hnotT (Or.inr (Or.inr rfl))
        have hb_ne : b ≠ z ∧ b ≠ x := by
          constructor <;> intro hb <;> subst b
          · have ha := hNz ▸ (mem_neighborFinset G z a).mpr habG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl; exact hnotT (Or.inl Sym2.eq_swap); exact hnotT (Or.inr (Or.inl Sym2.eq_swap))
          · have ha := hNx ▸ (mem_neighborFinset G x a).mpr habG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl; exact hnotT (Or.inl rfl); exact hnotT (Or.inr (Or.inr Sym2.eq_swap))
        have hmem : s((⟨a, ha_ne⟩ : S), ⟨b, hb_ne⟩) ∈ edgeUnion L_ind := hdec.2.symm ▸ habG
        obtain ⟨P, hP, heP⟩ := Set.mem_iUnion₂.mp hmem
        exact ⟨liftP P, List.mem_map.mpr ⟨P, hP, rfl⟩, (hlift_edge P s(a, b)).mpr ⟨_, heP, rfl⟩⟩
  -- Pick some `P ∈ L_H` containing `v`
  obtain ⟨w, hvw, hwz, hwx⟩ := hv_out
  have hvw_mem : s(v, w) ∈ edgeUnion L_H := by
    rw [hLH_u]; refine ⟨hvw, ?_⟩
    rintro (h | h | h) <;> rcases sym2_eq_iff_s2.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hzv.ne.symm h1
    · exact hwz h2
    · exact hzv.ne.symm h1
    · exact hwz h2
    · exact hxv.symm h1
    · exact hwx h2
  obtain ⟨P, hP_mem, hvwP⟩ := Set.mem_iUnion₂.mp hvw_mem
  have hvP : v ∈ P.walk.support :=
    Walk.mem_support_of_mem_edges (by simpa [Walk.mem_edges_toSubgraph] using hvwP) (by simp)
  obtain ⟨P_ind, _, rfl⟩ := List.mem_map.mp hP_mem
  have ⟨hzP, hxP⟩ := hlift_not_zx P_ind
  obtain ⟨A, B, hLH_eq⟩ := List.append_of_mem hP_mem
  -- Replace `liftP P_ind` by two edge-disjoint pieces `Q₁, Q₂` covering `(liftP P_ind) ∪ {s(z, x), s(z, v), s(x, v)}`
  have hex_Q12 : ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        (liftP P_ind).walk.toSubgraph.edgeSet ∪ {s(z, x), s(z, v), s(x, v)} := by
    let P0 := liftP P_ind
    have hzP0 : z ∉ P0.walk.support := hzP
    have hxP0 : x ∉ P0.walk.support := hxP
    by_cases hvf : v = P0.fst
    · let Q₁ : PathPiece G :=
        ⟨x, P0.snd, Walk.cons hzx.symm (Walk.cons (hvf ▸ hzv) P0.walk),
          (Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P0.isPath, hzP0⟩,
            by simp [hzx.ne.symm, hxP0]⟩,
          fun h => hxP0 (by rw [h]; exact Walk.end_mem_support P0.walk)⟩
      let Q₂ : PathPiece G :=
        ⟨x, v, Walk.cons hxv_adj Walk.nil, by simp [Walk.cons_isPath_iff, hxv], hxv⟩
      refine ⟨Q₁, Q₂, ?_, ?_⟩
      · rw [Set.disjoint_left]; intro e he1 he2
        have he2' : e = s(x, v) := by simpa [Q₂] using he2
        subst he2'
        simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he1
        rcases he1 with h1 | h2 | h3
        · rcases sym2_eq_iff_s2.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact hzv.ne.symm h
          · exact hzx.ne.symm h
        · rcases sym2_eq_iff_s2.mp h2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact hzx.ne.symm h
          · exact hzv.ne h.symm
        · exact hxP0 (Walk.mem_support_of_mem_edges h3 (by simp))
      · ext e; simp only [Q₁, Q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
          Set.mem_singleton_iff, hvf.symm, Sym2.eq_swap]
        tauto
    · by_cases hvs : v = P0.snd
      · let Q₁ : PathPiece G :=
          ⟨x, P0.fst, Walk.cons hzx.symm (Walk.cons (hvs ▸ hzv) P0.walk.reverse),
            (Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr
              ⟨P0.isPath.reverse, by simpa using hzP0⟩, by simp [hzx.ne.symm, hxP0]⟩,
            fun h => hxP0 (by rw [h]; exact Walk.start_mem_support P0.walk)⟩
        let Q₂ : PathPiece G :=
          ⟨x, v, Walk.cons hxv_adj Walk.nil, by simp [Walk.cons_isPath_iff, hxv], hxv⟩
        refine ⟨Q₁, Q₂, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro e he1 he2
          have he2' : e = s(x, v) := by simpa [Q₂] using he2
          subst he2'
          simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he1
          rcases he1 with h1 | h2 | h3
          · rcases sym2_eq_iff_s2.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact hzv.ne.symm h
            · exact hzx.ne.symm h
          · rcases sym2_eq_iff_s2.mp h2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact hzx.ne.symm h
            · exact hzv.ne h.symm
          · rw [Walk.edges_reverse, List.mem_reverse] at h3
            exact hxP0 (Walk.mem_support_of_mem_edges h3 (by simp))
        · ext e; simp only [Q₁, Q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
            Walk.edges_nil, Walk.edges_reverse, List.mem_cons, List.mem_reverse, List.not_mem_nil,
            or_false, Set.mem_insert_iff, Set.mem_singleton_iff, hvs.symm, Sym2.eq_swap]
          tauto
      · obtain ⟨PL, PR, hPLf, hPLs, hPRf, hPRs, hPLsub, hPRsub, hLR_disj, hLR_u⟩ :=
          split_pathPiece_at_internal P0 hvP hvf hvs
        have hzL : z ∉ PL.walk.support := fun h => hzP0 (hPLsub h)
        have hxL : x ∉ PL.walk.support := fun h => hxP0 (hPLsub h)
        have hxR : x ∉ PR.walk.support := fun h => hxP0 (hPRsub h)
        let Q₁ : PathPiece G :=
          ⟨x, PL.fst, Walk.cons hzx.symm (Walk.cons (hPLs ▸ hzv) PL.walk.reverse),
            (Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr
              ⟨PL.isPath.reverse, by simpa using hzL⟩, by simp [hzx.ne.symm, hxL]⟩,
            fun h => hxL (by rw [h]; exact Walk.start_mem_support PL.walk)⟩
        let Q₂ : PathPiece G :=
          ⟨x, PR.snd, Walk.cons (hPRf ▸ hxv_adj) PR.walk,
            (Walk.cons_isPath_iff _ _).mpr ⟨PR.isPath, hxR⟩,
            fun h => hxR (by rw [h]; exact Walk.end_mem_support PR.walk)⟩
        refine ⟨Q₁, Q₂, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro e he1 he2
          simp only [Q₁, Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_reverse,
            List.mem_cons, List.mem_reverse] at he1 he2
          rcases he1 with rfl | rfl | he1
          · rcases he2 with h | he2
            · rcases sym2_eq_iff_s2.mp h with ⟨_, h'⟩ | ⟨h', _⟩
              · exact hzv.ne (h'.trans hPRf)
              · exact hxv (h'.trans hPRf)
            · exact hxR (Walk.mem_support_of_mem_edges he2 (by simp))
          · rcases he2 with h | he2
            · rcases sym2_eq_iff_s2.mp h with ⟨h', _⟩ | ⟨_, h'⟩
              · exact hzx.ne h'
              · exact hxv (h'.symm.trans hPLs)
            · exact hzP0 (hPRsub (Walk.mem_support_of_mem_edges he2 (by simp)))
          · rcases he2 with rfl | he2
            · exact hxL (Walk.mem_support_of_mem_edges he1 (by simp))
            · exact Set.disjoint_left.mp hLR_disj
                (by simpa [Walk.mem_edges_toSubgraph] using he1)
                (by simpa [Walk.mem_edges_toSubgraph] using he2)
        · rw [← hLR_u]; ext e
          simp only [Q₁, Q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
            Walk.edges_reverse, List.mem_cons, List.mem_reverse, Set.mem_insert_iff,
            Set.mem_singleton_iff, hPLs, hPRf, Sym2.eq_swap]
          tauto
  obtain ⟨Q₁, Q₂, hQ12_disj, hQ12_u⟩ := hex_Q12
  let L_rest := A ++ B
  have hL_rest_pw : PairwiseEdgeDisj L_rest := by
    rw [hLH_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hLH_pw
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hLH_pw.1, hLH_pw.2.1.2, fun X hX Y hY => hLH_pw.2.2 X hX Y (List.mem_cons_of_mem _ hY)⟩
  have hQ_disj_rest : ∀ X ∈ L_rest,
      Disjoint Q₁.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet ∧
      Disjoint Q₂.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
    intro X hX
    have hX_disj_P : Disjoint (liftP P_ind).walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
      rw [hLH_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hLH_pw
      rcases List.mem_append.mp hX with hXA | hXB
      · exact (hLH_pw.2.2 X hXA (liftP P_ind) (List.mem_cons_self ..)).symm
      · exact hLH_pw.2.1.1 X hXB
    have hX_disj_T : Disjoint ({s(z, x), s(z, v), s(x, v)} : Set (Sym2 V)) X.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e heT heX
      have hmem : e ∈ edgeUnion L_H := by
        refine Set.mem_iUnion₂.mpr ⟨X, ?_, heX⟩
        rw [hLH_eq]
        rcases List.mem_append.mp hX with hXA | hXB
        · exact List.mem_append_left _ hXA
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hXB)
      rw [hLH_u] at hmem; exact hmem.2 heT
    have hunion_disj : Disjoint (Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet)
        X.walk.toSubgraph.edgeSet := by
      rw [hQ12_u, Set.disjoint_union_left]; exact ⟨hX_disj_P, hX_disj_T⟩
    exact Set.disjoint_union_left.mp hunion_disj
  refine ⟨Q₁ :: Q₂ :: L_rest, ⟨?_, ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun X hX => ?_, fun X hX => (hQ_disj_rest X hX).2, hL_rest_pw⟩
    rcases List.mem_cons.mp hX with rfl | hXr
    · exact hQ12_disj
    · exact (hQ_disj_rest X hXr).1
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hQ12_u]
    have hLH_split : edgeUnion L_H = (liftP P_ind).walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
      rw [hLH_eq, C5BlockReduction.edgeUnion_append, edgeUnion_cons, C5BlockReduction.edgeUnion_append]
      ext e; simp only [Set.mem_union]; tauto
    have h1 : (liftP P_ind).walk.toSubgraph.edgeSet ∪ {s(z, x), s(z, v), s(x, v)} ∪ edgeUnion L_rest =
        edgeUnion L_H ∪ {s(z, x), s(z, v), s(x, v)} := by
      rw [hLH_split]; ext e; simp only [Set.mem_union]; tauto
    rw [h1, hLH_u]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, _⟩ | rfl | rfl | rfl)
      · exact h
      · exact hzx
      · exact hzv
      · exact hxv_adj
    · intro hG
      by_cases hT : e = s(z, x) ∨ e = s(z, v) ∨ e = s(x, v)
      · exact Or.inr hT
      · exact Or.inl ⟨hG, hT⟩
  · have hlen := congrArg List.length hLH_eq
    simp only [List.length_map, List.length_append, List.length_cons, L_H, L_rest] at hlen ⊢
    omega

/- ### Part 2D: `tri24d_lift_adj` & `tri24d_lift_nonadj` (Triangle `z(2) - u(4) - v - z(2)`) -/

/-- **Zero-Added-Edge `(2, 4, d)` Triangle Lift (`G.Adj v a₁`):**
When `N(z) = {u, v}`, `N(u) = {z, v, a₁, a₂}`, and `G.Adj v a₁`, ANY path decomposition of
`G - {z, u}` lifts to `G` with `L.length = L_ind.length + 1`! -/
theorem tri24d_lift_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u v a₁ a₂ : V}
    (hdz : G.degree z = 2) (hdu : G.degree u = 4)
    (hNz : G.neighborFinset z = {u, v}) (hNu : G.neighborFinset u = {z, v, a₁, a₂})
    (hva1 : G.Adj v a₁)
    {L_ind : List (PathPiece (G.induce {w : V | w ≠ z ∧ w ≠ u}))}
    (hdec : IsPathListDecomp (G.induce {w : V | w ≠ z ∧ w ≠ u}) L_ind) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L_ind.length + 1 := by
  classical
  have hNu_card : ({z, v, a₁, a₂} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu]
  have ⟨hzv_ne, hza1_ne, hza2_ne, hva1_ne, hva2_ne, ha12_ne⟩ := card_four_distinct_s2 hNu_card
  have hzu : G.Adj z u := (mem_neighborFinset G z u).mp (hNz ▸ by simp)
  have hzv : G.Adj z v := (mem_neighborFinset G z v).mp (hNz ▸ by simp)
  have huv : G.Adj u v := (mem_neighborFinset G u v).mp (hNu ▸ by simp)
  have hua1 : G.Adj u a₁ := (mem_neighborFinset G u a₁).mp (hNu ▸ by simp)
  have hua2 : G.Adj u a₂ := (mem_neighborFinset G u a₂).mp (hNu ▸ by simp)
  have hv_ne : v ≠ z ∧ v ≠ u := ⟨hzv_ne.symm, huv.ne.symm⟩
  have ha1_ne : a₁ ≠ z ∧ a₁ ≠ u := ⟨hza1_ne.symm, hua1.ne.symm⟩
  -- Cast `L_ind` to `{w : V // w ≠ z ∧ w ≠ u}`
  let G_ind := G.induce {w : V | w ≠ z ∧ w ≠ u}
  have hva1_mem : s(v, a₁) ∈ Sym2.map Subtype.val '' edgeUnion L_ind := by
    refine ⟨s(⟨v, hv_ne⟩, ⟨a₁, ha1_ne⟩), ?_, rfl⟩
    rw [hdec.2]; exact hva1
  obtain ⟨L_sub, hsub_len, hsub_disj, hsub_u⟩ :=
    subdivide_pathList_two hzu.ne hva1_ne hv_ne ha1_ne hzv.symm hzu hua1 G_ind
      (fun x y hxy _ => hxy) hdec.1 hva1_mem
  -- Remaining uncovered edges = `{s(a₁, v), s(v, u), s(u, a₂)}` = path `Q = a₁ - v - u - a₂`!
  let Q : PathPiece G :=
    ⟨a₁, a₂, Walk.cons hva1.symm (Walk.cons huv.symm (Walk.cons hua2 Walk.nil)),
      Walk.IsPath.mk' (by
        change ([a₁, v, u, a₂] : List V).Nodup
        simp [hva1_ne.symm, ha1_ne.2, ha12_ne, hv_ne.2, hva2_ne, hua2.ne]),
      ha12_ne⟩
  have hQe : Q.walk.toSubgraph.edgeSet = {s(a₁, v), s(v, u), s(u, a₂)} := by
    ext e; simp only [Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsub_exact : edgeUnion L_sub = G.edgeSet \ {s(a₁, v), s(v, u), s(u, a₂)} := by
    rw [hsub_u, hdec.2]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨⟨e', he', heq⟩, hne_va1⟩ | h | h | h)
        · induction e' using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet] at he'
            change s(p.1, q.1) = s(x, y) at heq
            have hxyG : G.Adj x y := by
              rcases sym2_eq_iff_s2.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he'; exact he'.symm
            refine ⟨hxyG, ?_⟩
            rintro (h | h | h)
            · exact hne_va1 (h.trans Sym2.eq_swap)
            · rw [← heq] at h; rcases sym2_eq_iff_s2.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              exact q.2.2 h2; exact p.2.2 h1
            · rw [← heq] at h; rcases sym2_eq_iff_s2.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              exact p.2.2 h1; exact q.2.2 h2
        · refine ⟨by rcases sym2_eq_iff_s2.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hzv.symm; exact hzv, ?_⟩
          rw [h]; rintro (h' | h' | h') <;>
            rcases sym2_eq_iff_s2.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hva1_ne h1
          · exact hza1_ne h2
          · exact hzu.ne h2
          · exact hv_ne.2 h1
          · exact hv_ne.2 h1
          · exact hzu.ne h2
        · refine ⟨by rcases sym2_eq_iff_s2.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hzu; exact hzu.symm, ?_⟩
          rw [h]; rintro (h' | h' | h') <;>
            rcases sym2_eq_iff_s2.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hza1_ne h1
          · exact hzv_ne h1
          · exact hzv_ne h1
          · exact hzu.ne h1
          · exact hzu.ne h1
          · exact hza2_ne h1
        · refine ⟨by rcases sym2_eq_iff_s2.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hua1; exact hua1.symm, ?_⟩
          rw [h]; rintro (h' | h' | h') <;>
            rcases sym2_eq_iff_s2.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ha1_ne.2 h1.symm
          · exact hv_ne.2 h1.symm
          · exact hv_ne.2 h1.symm
          · exact hva1_ne h2.symm
          · exact ha12_ne h2
          · exact ha1_ne.2 h2
      · rintro ⟨hxyG, hnotQ⟩
        by_cases hx_z : x = z
        · subst x
          have hy := hNz ▸ (mem_neighborFinset G z y).mpr hxyG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl Sym2.eq_swap)
        · by_cases hy_z : y = z
          · subst y
            have hx := hNz ▸ (mem_neighborFinset G z x).mpr hxyG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inl rfl)
          · by_cases hx_u : x = u
            · subst x
              have hy := hNu ▸ (mem_neighborFinset G u y).mpr hxyG
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact absurd rfl hy_z
              · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hnotQ
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact absurd (Or.inr (Or.inr rfl)) hnotQ
            · by_cases hy_u : y = u
              · subst y
                have hx := hNu ▸ (mem_neighborFinset G u x).mpr hxyG.symm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact absurd rfl hx_z
                · exact absurd (Or.inr (Or.inl rfl)) hnotQ
                · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
                · exact absurd (Or.inr (Or.inr Sym2.eq_swap)) hnotQ
              · refine Or.inl ⟨⟨s(⟨x, hx_z, hx_u⟩, ⟨y, hy_z, hy_u⟩), hxyG, rfl⟩, fun heq => ?_⟩
                exact hnotQ (Or.inl (heq.trans Sym2.eq_swap))
  refine ⟨Q :: L_sub, ⟨?_, ?_⟩, by simp [hsub_len]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => Set.disjoint_left.mpr fun e heQ heP => ?_, hsub_disj⟩
    have hmem : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    rw [hsub_exact] at hmem; rw [hQe] at heQ; exact hmem.2 heQ
  · rw [edgeUnion_cons, hQe, hsub_exact]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨h, _⟩)
      · exact hva1.symm
      · exact huv.symm
      · exact hua2
      · exact h
    · intro hG; by_cases h : e = s(a₁, v) ∨ e = s(v, u) ∨ e = s(u, a₂)
      · exact Or.inl h
      · exact Or.inr ⟨hG, h⟩

/-- **Non-Adjacent `(2, 4, d)` Triangle Lift (`¬ G.Adj v a₁`):**
When `N(z) = {u, v}`, `N(u) = {z, v, a₁, a₂}`, and `¬ G.Adj v a₁`, ANY path decomposition of
`G' = addOneEdgeGraph G z u v a₁ hva₁` (which unconditionally preserves `IsV6Indep`!) lifts to `G`
with `L.length = L'.length + 1`! -/
theorem tri24d_lift_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u v a₁ a₂ : V} (hva1_ne : v ≠ a₁)
    (hdz : G.degree z = 2) (hdu : G.degree u = 4)
    (hNz : G.neighborFinset z = {u, v}) (hNu : G.neighborFinset u = {z, v, a₁, a₂})
    (hnva1 : ¬ G.Adj v a₁)
    {L' : List (PathPiece (addOneEdgeGraph G z u v a₁ hva1_ne))}
    (hdec : IsPathListDecomp (addOneEdgeGraph G z u v a₁ hva1_ne) L') :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
  classical
  have hNu_card : ({z, v, a₁, a₂} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu]
  have ⟨hzv_ne, hza1_ne, hza2_ne, _, hva2_ne, ha12_ne⟩ := card_four_distinct_s2 hNu_card
  have hzu : G.Adj z u := (mem_neighborFinset G z u).mp (hNz ▸ by simp)
  have hzv : G.Adj z v := (mem_neighborFinset G z v).mp (hNz ▸ by simp)
  have huv : G.Adj u v := (mem_neighborFinset G u v).mp (hNu ▸ by simp)
  have hua1 : G.Adj u a₁ := (mem_neighborFinset G u a₁).mp (hNu ▸ by simp)
  have hua2 : G.Adj u a₂ := (mem_neighborFinset G u a₂).mp (hNu ▸ by simp)
  have hv_ne : v ≠ z ∧ v ≠ u := ⟨hzv_ne.symm, huv.ne.symm⟩
  have ha1_ne : a₁ ≠ z ∧ a₁ ≠ u := ⟨hza1_ne.symm, hua1.ne.symm⟩
  let G' := addOneEdgeGraph G z u v a₁ hva1_ne
  have hva1_mem : s(v, a₁) ∈ Sym2.map Subtype.val '' edgeUnion L' := by
    refine ⟨s(⟨v, hv_ne⟩, ⟨a₁, ha1_ne⟩), ?_, rfl⟩
    rw [hdec.2]; exact Or.inr rfl
  obtain ⟨L_sub, hsub_len, hsub_disj, hsub_u⟩ :=
    subdivide_pathList_two hzu.ne hva1_ne hv_ne ha1_ne hzv.symm hzu hua1 G'
      (fun x y hxy hne => hxy.resolve_right hne) hdec.1 hva1_mem
  -- Remaining uncovered edges = `{s(v, u), s(u, a₂)}` = path `Q = v - u - a₂`!
  let Q : PathPiece G :=
    ⟨v, a₂, Walk.cons huv.symm (Walk.cons hua2 Walk.nil),
      Walk.IsPath.mk' (by change ([v, u, a₂] : List V).Nodup; simp [hv_ne.2, hva2_ne, hua2.ne]),
      hva2_ne⟩
  have hQe : Q.walk.toSubgraph.edgeSet = {s(v, u), s(u, a₂)} := by
    ext e; simp only [Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsub_exact : edgeUnion L_sub = G.edgeSet \ {s(v, u), s(u, a₂)} := by
    rw [hsub_u, hdec.2]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨⟨e', he', heq⟩, hne_va1⟩ | h | h | h)
        · induction e' using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet] at he'
            change s(p.1, q.1) = s(x, y) at heq
            have hGpq : G.Adj p.1 q.1 := he'.resolve_right (fun h => hne_va1 (heq.symm.trans h))
            have hxyG : G.Adj x y := by
              rcases sym2_eq_iff_s2.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGpq; exact hGpq.symm
            refine ⟨hxyG, ?_⟩
            rintro (h | h) <;> (rw [← heq] at h; rcases sym2_eq_iff_s2.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact q.2.2 h2
            · exact p.2.2 h1
            · exact p.2.2 h1
            · exact q.2.2 h2
        · refine ⟨by rcases sym2_eq_iff_s2.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hzv.symm; exact hzv, ?_⟩
          rw [h]; rintro (h' | h') <;>
            rcases sym2_eq_iff_s2.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hzu.ne h2
          · exact hv_ne.2 h1
          · exact hv_ne.2 h1
          · exact hzu.ne h2
        · refine ⟨by rcases sym2_eq_iff_s2.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hzu; exact hzu.symm, ?_⟩
          rw [h]; rintro (h' | h') <;>
            rcases sym2_eq_iff_s2.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hzv_ne h1
          · exact hzu.ne h1
          · exact hzu.ne h1
          · exact hza2_ne h1
        · refine ⟨by rcases sym2_eq_iff_s2.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hua1; exact hua1.symm, ?_⟩
          rw [h]; rintro (h' | h') <;>
            rcases sym2_eq_iff_s2.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hv_ne.2 h1.symm
          · exact hva1_ne h2.symm
          · exact ha12_ne h2
          · exact ha1_ne.2 h2
      · rintro ⟨hxyG, hnotQ⟩
        by_cases hx_z : x = z
        · subst x
          have hy := hNz ▸ (mem_neighborFinset G z y).mpr hxyG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl Sym2.eq_swap)
        · by_cases hy_z : y = z
          · subst y
            have hx := hNz ▸ (mem_neighborFinset G z x).mpr hxyG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inl rfl)
          · by_cases hx_u : x = u
            · subst x
              have hy := hNu ▸ (mem_neighborFinset G u y).mpr hxyG
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact absurd rfl hy_z
              · exact absurd (Or.inl Sym2.eq_swap) hnotQ
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact absurd (Or.inr rfl) hnotQ
            · by_cases hy_u : y = u
              · subst y
                have hx := hNu ▸ (mem_neighborFinset G u x).mpr hxyG.symm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact absurd rfl hx_z
                · exact absurd (Or.inl rfl) hnotQ
                · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
                · exact absurd (Or.inr Sym2.eq_swap) hnotQ
              · refine Or.inl ⟨⟨s(⟨x, hx_z, hx_u⟩, ⟨y, hy_z, hy_u⟩), Or.inl hxyG, rfl⟩, fun heq => ?_⟩
                rcases sym2_eq_iff_s2.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnva1 hxyG
                · exact hnva1 hxyG.symm
  refine ⟨Q :: L_sub, ⟨?_, ?_⟩, by simp [hsub_len]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => Set.disjoint_left.mpr fun e heQ heP => ?_, hsub_disj⟩
    have hmem : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    rw [hsub_exact] at hmem; rw [hQe] at heQ; exact hmem.2 heQ
  · rw [edgeUnion_cons, hQe, hsub_exact]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | ⟨h, _⟩)
      · exact huv.symm
      · exact hua2
      · exact h
    · intro hG; by_cases h : e = s(v, u) ∨ e = s(u, a₂)
      · exact Or.inl h
      · exact Or.inr ⟨hG, h⟩

/- ### Part 2E: `del_2deg2_C4_lift` (Twin Degree-2 `C₄`-Splice, ALL `Δ`!) -/

/-- **Twin Degree-2 `C₄`-Splice Lift (`del_2deg2_C4_lift`):**
If `x₁ ≠ x₂` are non-adjacent degree-2 vertices sharing BOTH neighbors `{u, v}`, and `u` has at
least one neighbor outside `{x₁, x₂}`, then ANY path decomposition of `G - {x₁, x₂}` lifts to `G`
with `L.length = L_ind.length + 1` via `splice_C4_into_path_avoiding_one` (ZERO added edges, ALL `Δ`!)! -/
theorem del_2deg2_C4_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₁ x₂ u v : V} (hx12 : x₁ ≠ x₂)
    (hdx1 : G.degree x₁ = 2)
    (hN1 : G.neighborFinset x₁ = {u, v}) (hN2 : G.neighborFinset x₂ = {u, v})
    (hu_out : ∃ w : V, G.Adj u w ∧ w ≠ x₁ ∧ w ≠ x₂)
    {L_ind : List (PathPiece (G.induce {w : V | w ≠ x₁ ∧ w ≠ x₂}))}
    (hdec : IsPathListDecomp (G.induce {w : V | w ≠ x₁ ∧ w ≠ x₂}) L_ind) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L_ind.length + 1 := by
  classical
  have huv_card : ({u, v} : Finset V).card = 2 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hdx1]
  have huv : u ≠ v := card_two_distinct_s2 huv_card
  have hx1u : G.Adj x₁ u := (mem_neighborFinset G x₁ u).mp (hN1 ▸ by simp)
  have hx1v : G.Adj x₁ v := (mem_neighborFinset G x₁ v).mp (hN1 ▸ by simp)
  have hx2u : G.Adj x₂ u := (mem_neighborFinset G x₂ u).mp (hN2 ▸ by simp)
  have hx2v : G.Adj x₂ v := (mem_neighborFinset G x₂ v).mp (hN2 ▸ by simp)
  let S : Set V := {w : V | w ≠ x₁ ∧ w ≠ x₂}
  let emb : G.induce S →g G := { toFun := Subtype.val, map_rel' := fun hab => hab }
  let liftP : PathPiece (G.induce S) → PathPiece G := fun P =>
    ⟨P.fst.1, P.snd.1, P.walk.map emb,
      Walk.IsPath.mk' (by rw [Walk.support_map]; exact P.isPath.support_nodup.map Subtype.val_injective),
      fun h => P.ne_ends (Subtype.ext h)⟩
  let L_H := L_ind.map liftP
  have hlift_not_x2 : ∀ P : PathPiece (G.induce S), x₂ ∉ (liftP P).walk.support := by
    intro P hm
    rw [show (liftP P).walk.support = P.walk.support.map Subtype.val from Walk.support_map emb P.walk] at hm
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hm; exact y.2.2 hy
  have hlift_edge : ∀ (P : PathPiece (G.induce S)) (e : Sym2 V),
      e ∈ (liftP P).walk.toSubgraph.edgeSet ↔ ∃ e' ∈ P.walk.toSubgraph.edgeSet, Sym2.map Subtype.val e' = e := by
    intro P e; simp only [liftP, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]; rfl
  have hLH_pw : PairwiseEdgeDisj L_H := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hdec.1.imp fun {P Q} hd => Set.disjoint_left.mpr fun e heP heQ => ?_
    obtain ⟨e1, he1, rfl⟩ := (hlift_edge P e).mp heP
    obtain ⟨e2, he2, h12⟩ := (hlift_edge Q _).mp heQ
    exact Set.disjoint_left.mp hd he1 (Sym2.map.injective Subtype.val_injective h12 ▸ he2)
  have hLH_u : edgeUnion L_H = G.edgeSet \ {s(x₁, u), s(u, x₂), s(x₂, v), s(v, x₁)} := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [L_H, edgeUnion, Set.mem_iUnion, exists_prop, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨Q, hQ, heQ⟩
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
        obtain ⟨e', he'P, heq⟩ := (hlift_edge P _).mp heQ
        have he'G : e' ∈ (G.induce S).edgeSet := hdec.2 ▸ Set.mem_iUnion₂.mpr ⟨P, hP, he'P⟩
        induction e' using Sym2.ind with
        | _ p q =>
          rw [SimpleGraph.mem_edgeSet] at he'G
          change s(p.1, q.1) = s(a, b) at heq
          have habG : G.Adj a b := by
            rcases sym2_eq_iff_s2.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he'G; exact he'G.symm
          refine ⟨habG, ?_⟩
          rintro (h | h | h | h) <;>
            (rw [← heq] at h; rcases sym2_eq_iff_s2.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact p.2.1 h1
          · exact q.2.1 h2
          · exact q.2.2 h2
          · exact p.2.2 h1
          · exact p.2.2 h1
          · exact q.2.2 h2
          · exact q.2.1 h2
          · exact p.2.1 h1
      · rintro ⟨habG, hnotC4⟩
        have ha_ne : a ≠ x₁ ∧ a ≠ x₂ := by
          constructor <;> intro ha <;> subst a
          · have hb := hN1 ▸ (mem_neighborFinset G x₁ b).mpr habG
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact hnotC4 (Or.inl rfl)
            · exact hnotC4 (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
          · have hb := hN2 ▸ (mem_neighborFinset G x₂ b).mpr habG
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact hnotC4 (Or.inr (Or.inl Sym2.eq_swap))
            · exact hnotC4 (Or.inr (Or.inr (Or.inl rfl)))
        have hb_ne : b ≠ x₁ ∧ b ≠ x₂ := by
          constructor <;> intro hb <;> subst b
          · have ha := hN1 ▸ (mem_neighborFinset G x₁ a).mpr habG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact hnotC4 (Or.inl Sym2.eq_swap)
            · exact hnotC4 (Or.inr (Or.inr (Or.inr rfl)))
          · have ha := hN2 ▸ (mem_neighborFinset G x₂ a).mpr habG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact hnotC4 (Or.inr (Or.inl rfl))
            · exact hnotC4 (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        have hmem : s((⟨a, ha_ne⟩ : S), ⟨b, hb_ne⟩) ∈ edgeUnion L_ind := hdec.2.symm ▸ habG
        obtain ⟨P, hP, heP⟩ := Set.mem_iUnion₂.mp hmem
        exact ⟨liftP P, List.mem_map.mpr ⟨P, hP, rfl⟩, (hlift_edge P s(a, b)).mpr ⟨_, heP, rfl⟩⟩
  -- Pick some `P ∈ L_H` containing `u` (which automatically avoids `x₂`!)
  obtain ⟨w, huw, hwx1, hwx2⟩ := hu_out
  have huw_mem : s(u, w) ∈ edgeUnion L_H := by
    rw [hLH_u]; refine ⟨huw, ?_⟩
    rintro (h | h | h | h) <;> rcases sym2_eq_iff_s2.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hx1u.ne.symm h1
    · exact hwx1 h2
    · exact hwx2 h2
    · exact hx2u.ne.symm h1
    · exact hx2u.ne.symm h1
    · exact hwx2 h2
    · exact huv h1
    · exact hx1u.ne.symm h1
  obtain ⟨P, hP_mem, huwP⟩ := Set.mem_iUnion₂.mp huw_mem
  have huP : u ∈ P.walk.support :=
    Walk.mem_support_of_mem_edges (by simpa [Walk.mem_edges_toSubgraph] using huwP) (by simp)
  obtain ⟨P_ind, _, rfl⟩ := List.mem_map.mp hP_mem
  have hx2P : x₂ ∉ (liftP P_ind).walk.support := hlift_not_x2 P_ind
  have hP_disj_C4 : Disjoint (liftP P_ind).walk.toSubgraph.edgeSet
      {s(x₁, u), s(u, x₂), s(x₂, v), s(v, x₁)} := by
    rw [Set.disjoint_left]; intro e heP heC4
    have hmem : e ∈ edgeUnion L_H := Set.mem_iUnion₂.mpr ⟨liftP P_ind, hP_mem, heP⟩
    rw [hLH_u] at hmem; exact hmem.2 heC4
  obtain ⟨Q₁, Q₂, hQ12_disj, hQ12_u⟩ :=
    splice_C4_into_path_avoiding_one hx1u.ne hx12 hx1v.ne hx2u.ne.symm huv hx2v.ne
      hx1u hx2u.symm hx2v hx1v.symm (liftP P_ind) huP hx2P hP_disj_C4
  obtain ⟨A, B, hLH_eq⟩ := List.append_of_mem hP_mem
  let L_rest := A ++ B
  have hL_rest_pw : PairwiseEdgeDisj L_rest := by
    rw [hLH_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hLH_pw
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hLH_pw.1, hLH_pw.2.1.2, fun X hX Y hY => hLH_pw.2.2 X hX Y (List.mem_cons_of_mem _ hY)⟩
  have hQ_disj_rest : ∀ X ∈ L_rest,
      Disjoint Q₁.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet ∧
      Disjoint Q₂.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
    intro X hX
    have hX_disj_P : Disjoint (liftP P_ind).walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
      rw [hLH_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hLH_pw
      rcases List.mem_append.mp hX with hXA | hXB
      · exact (hLH_pw.2.2 X hXA (liftP P_ind) (List.mem_cons_self ..)).symm
      · exact hLH_pw.2.1.1 X hXB
    have hX_disj_C4 : Disjoint ({s(x₁, u), s(u, x₂), s(x₂, v), s(v, x₁)} : Set (Sym2 V))
        X.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e heC4 heX
      have hmem : e ∈ edgeUnion L_H := by
        refine Set.mem_iUnion₂.mpr ⟨X, ?_, heX⟩
        rw [hLH_eq]
        rcases List.mem_append.mp hX with hXA | hXB
        · exact List.mem_append_left _ hXA
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hXB)
      rw [hLH_u] at hmem; exact hmem.2 heC4
    exact Set.disjoint_union_left.mp (by rw [hQ12_u, Set.disjoint_union_left]; exact ⟨hX_disj_P, hX_disj_C4⟩)
  refine ⟨Q₁ :: Q₂ :: L_rest, ⟨?_, ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun X hX => ?_, fun X hX => (hQ_disj_rest X hX).2, hL_rest_pw⟩
    rcases List.mem_cons.mp hX with rfl | hXr
    · exact hQ12_disj
    · exact (hQ_disj_rest X hXr).1
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hQ12_u]
    have hLH_split : edgeUnion L_H = (liftP P_ind).walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
      rw [hLH_eq, C5BlockReduction.edgeUnion_append, edgeUnion_cons, C5BlockReduction.edgeUnion_append]
      ext e; simp only [Set.mem_union]; tauto
    have h1 : (liftP P_ind).walk.toSubgraph.edgeSet ∪ {s(x₁, u), s(u, x₂), s(x₂, v), s(v, x₁)} ∪ edgeUnion L_rest =
        edgeUnion L_H ∪ {s(x₁, u), s(u, x₂), s(x₂, v), s(v, x₁)} := by
      rw [hLH_split]; ext e; simp only [Set.mem_union]; tauto
    rw [h1, hLH_u]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, _⟩ | rfl | rfl | rfl | rfl)
      · exact h
      · exact hx1u
      · exact hx2u.symm
      · exact hx2v
      · exact hx1v.symm
    · intro hG
      by_cases hC4 : e = s(x₁, u) ∨ e = s(u, x₂) ∨ e = s(x₂, v) ∨ e = s(v, x₁)
      · exact Or.inr hC4
      · exact Or.inl ⟨hG, hC4⟩
  · have hlen := congrArg List.length hLH_eq
    simp only [List.length_map, List.length_append, List.length_cons, L_H, L_rest] at hlen ⊢
    omega

/- ### Part 2F: `del_2_4_K22_lift` (Non-Adjacent `z(2), u(4)` Sharing `{v₁, v₂}`) -/

/-- **Non-Adjacent `(2, 4)` `K₂,₂` Lift (`del_2_4_K22_lift`):**
When `z ≠ u` are non-adjacent with `N(z) = {v₁, v₂}`, `N(u) = {v₁, v₂, a₁, a₂}`, and `¬ G.Adj v₁ a₁`,
ANY path decomposition of `G' = addOneEdgeGraph G z u v₁ a₁ hv1a1_ne` (which unconditionally preserves
`IsV6Indep`!) lifts to `G` with `L.length = L'.length + 1`! -/
theorem del_2_4_K22_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u v₁ v₂ a₁ a₂ : V} (hzu : z ≠ u) (hnzu : ¬ G.Adj z u) (hv1a1_ne : v₁ ≠ a₁)
    (hdu : G.degree u = 4)
    (hNz : G.neighborFinset z = {v₁, v₂}) (hNu : G.neighborFinset u = {v₁, v₂, a₁, a₂})
    (hnv1a1 : ¬ G.Adj v₁ a₁)
    {L' : List (PathPiece (addOneEdgeGraph G z u v₁ a₁ hv1a1_ne))}
    (hdec : IsPathListDecomp (addOneEdgeGraph G z u v₁ a₁ hv1a1_ne) L') :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
  classical
  have hNu_card : ({v₁, v₂, a₁, a₂} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu]
  have ⟨hv12, _, hv1a2, hv2a1, hv2a2, ha12⟩ := card_four_distinct_s2 hNu_card
  have hzv1 : G.Adj z v₁ := (mem_neighborFinset G z v₁).mp (hNz ▸ by simp)
  have hzv2 : G.Adj z v₂ := (mem_neighborFinset G z v₂).mp (hNz ▸ by simp)
  have huv1 : G.Adj u v₁ := (mem_neighborFinset G u v₁).mp (hNu ▸ by simp)
  have huv2 : G.Adj u v₂ := (mem_neighborFinset G u v₂).mp (hNu ▸ by simp)
  have hua1 : G.Adj u a₁ := (mem_neighborFinset G u a₁).mp (hNu ▸ by simp)
  have hua2 : G.Adj u a₂ := (mem_neighborFinset G u a₂).mp (hNu ▸ by simp)
  have hv1_ne : v₁ ≠ z ∧ v₁ ≠ u := ⟨hzv1.ne.symm, huv1.ne.symm⟩
  have hv2_ne : v₂ ≠ z ∧ v₂ ≠ u := ⟨hzv2.ne.symm, huv2.ne.symm⟩
  have ha1_ne : a₁ ≠ z ∧ a₁ ≠ u := ⟨fun h => hnzu (h ▸ hua1).symm, hua1.ne.symm⟩
  have ha2_ne : a₂ ≠ z ∧ a₂ ≠ u := ⟨fun h => hnzu (h ▸ hua2).symm, hua2.ne.symm⟩
  let G' := addOneEdgeGraph G z u v₁ a₁ hv1a1_ne
  have hv1a1_mem : s(v₁, a₁) ∈ Sym2.map Subtype.val '' edgeUnion L' := by
    refine ⟨s(⟨v₁, hv1_ne⟩, ⟨a₁, ha1_ne⟩), ?_, rfl⟩
    rw [hdec.2]; exact Or.inr rfl
  obtain ⟨L_sub, hsub_len, hsub_disj, hsub_u, _, _⟩ :=
    single_subdivide_pathList (G := G) (G' := G') Subtype.val Subtype.val_injective u v₁ a₁
      (fun w => w.2.2) huv1 hua1 (fun x y hxy hne => hxy.resolve_right hne)
      hdec.1 hv1a1_mem
  -- Remaining uncovered edges = `{s(v₁, z), s(z, v₂), s(v₂, u), s(u, a₂)}` = path `Q = v₁ - z - v₂ - u - a₂`!
  let Q : PathPiece G :=
    ⟨v₁, a₂, Walk.cons hzv1.symm (Walk.cons hzv2 (Walk.cons huv2.symm (Walk.cons hua2 Walk.nil))),
      Walk.IsPath.mk' (by
        change ([v₁, z, v₂, u, a₂] : List V).Nodup
        simp [hv1_ne.1, hv12, hv1_ne.2, hv1a2, hv2_ne.1.symm, hzu, ha2_ne.1.symm, hv2_ne.2, hv2a2,
          hua2.ne]),
      hv1a2⟩
  have hQe : Q.walk.toSubgraph.edgeSet = {s(v₁, z), s(z, v₂), s(v₂, u), s(u, a₂)} := by
    ext e; simp only [Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsub_exact : edgeUnion L_sub = G.edgeSet \ {s(v₁, z), s(z, v₂), s(v₂, u), s(u, a₂)} := by
    rw [hsub_u, hdec.2]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨⟨e', he', heq⟩, hne_v1a1⟩ | h | h)
        · induction e' using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet] at he'
            change s(p.1, q.1) = s(x, y) at heq
            have hGpq : G.Adj p.1 q.1 := he'.resolve_right (fun h => hne_v1a1 (heq.symm.trans h))
            have hxyG : G.Adj x y := by
              rcases sym2_eq_iff_s2.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGpq; exact hGpq.symm
            refine ⟨hxyG, ?_⟩
            rintro (h | h | h | h) <;>
              (rw [← heq] at h; rcases sym2_eq_iff_s2.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact q.2.1 h2
            · exact p.2.1 h1
            · exact p.2.1 h1
            · exact q.2.1 h2
            · exact q.2.2 h2
            · exact p.2.2 h1
            · exact p.2.2 h1
            · exact q.2.2 h2
        · refine ⟨by rcases sym2_eq_iff_s2.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv1.symm; exact huv1, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;>
            rcases sym2_eq_iff_s2.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hzu h2.symm
          · exact hv1_ne.1 h1
          · exact hv1_ne.1 h1
          · exact hzu h2.symm
          · exact hv12 h1
          · exact hv1_ne.2 h1
          · exact hv1_ne.2 h1
          · exact hv1a2 h1
        · refine ⟨by rcases sym2_eq_iff_s2.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hua1; exact hua1.symm, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;>
            rcases sym2_eq_iff_s2.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hv1_ne.2 h1.symm
          · exact hzu h1.symm
          · exact hzu h1.symm
          · exact hv2_ne.2 h1.symm
          · exact hv2_ne.2 h1.symm
          · exact hv2a1 h2.symm
          · exact ha12 h2
          · exact ha1_ne.2 h2
      · rintro ⟨hxyG, hnotQ⟩
        by_cases hx_z : x = z
        · subst x
          have hy := hNz ▸ (mem_neighborFinset G z y).mpr hxyG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact absurd (Or.inl Sym2.eq_swap) hnotQ
          · exact absurd (Or.inr (Or.inl rfl)) hnotQ
        · by_cases hy_z : y = z
          · subst y
            have hx := hNz ▸ (mem_neighborFinset G z x).mpr hxyG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact absurd (Or.inl rfl) hnotQ
            · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hnotQ
          · by_cases hx_u : x = u
            · subst x
              have hy := hNu ▸ (mem_neighborFinset G u y).mpr hxyG
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inl Sym2.eq_swap)
              · exact absurd (Or.inr (Or.inr (Or.inl Sym2.eq_swap))) hnotQ
              · exact Or.inr (Or.inr rfl)
              · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hnotQ
            · by_cases hy_u : y = u
              · subst y
                have hx := hNu ▸ (mem_neighborFinset G u x).mpr hxyG.symm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnotQ
                · exact Or.inr (Or.inr Sym2.eq_swap)
                · exact absurd (Or.inr (Or.inr (Or.inr Sym2.eq_swap))) hnotQ
              · refine Or.inl ⟨⟨s(⟨x, hx_z, hx_u⟩, ⟨y, hy_z, hy_u⟩), Or.inl hxyG, rfl⟩, fun heq => ?_⟩
                rcases sym2_eq_iff_s2.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnv1a1 hxyG
                · exact hnv1a1 hxyG.symm
  refine ⟨Q :: L_sub, ⟨?_, ?_⟩, by simp [hsub_len]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => Set.disjoint_left.mpr fun e heQ heP => ?_, hsub_disj⟩
    have hmem : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    rw [hsub_exact] at hmem; rw [hQe] at heQ; exact hmem.2 heQ
  · rw [edgeUnion_cons, hQe, hsub_exact]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl | rfl) | ⟨h, _⟩)
      · exact hzv1.symm
      · exact hzv2
      · exact huv2.symm
      · exact hua2
      · exact h
    · intro hG; by_cases h : e = s(v₁, z) ∨ e = s(z, v₂) ∨ e = s(v₂, u) ∨ e = s(u, a₂)
      · exact Or.inl h
      · exact Or.inr ⟨hG, h⟩


/- ============================================================================
   SECTION 3: Degree-4 Edge Super-Lifts & IsV6Indep Closures
   ============================================================================ -/

private lemma sym2_eq_iff_s3 {V : Type*} {a b x y : V} :
    s(x, y) = s(a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

private lemma card_four_distinct_s3 {V : Type*} [DecidableEq V] {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; subst heq
    have h1 : ({a, a, c, d} : Finset V) = {a, c, d} := by ext x; simp
    have h2 : ({a, c, d} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, a, d} : Finset V) = {a, b, d} := by ext x; simp; tauto
    have h2 : ({a, b, d} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, c, a} : Finset V) = {a, b, c} := by ext x; simp; tauto
    have h2 : ({a, b, c} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, b, d} : Finset V) = {a, b, d} := by ext x; simp
    have h2 : ({a, b, d} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, c, b} : Finset V) = {a, b, c} := by ext x; simp; tauto
    have h2 : ({a, b, c} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega
  · intro heq; subst heq
    have h1 : ({a, b, c, c} : Finset V) = {a, b, c} := by ext x; simp
    have h2 : ({a, b, c} : Finset V).card ≤ 3 := Finset.card_le_three
    rw [h1] at h; omega

/- ### Part 3A: Unconditional `IsV6Indep` for `C3BPReductions.bpC3Graph` -/

/-- **Unconditional `IsV6Indep` Preservation for `bpC3Graph`:**
Both `c₁` and `c₂` lose BOTH `u` and `v` (`-2`) and gain at most 1 new edge (`c₁ ↦ w₃`, `c₂ ↦ t₃`),
so `deg_{G'}(c₁) ≤ 5` and `deg_{G'}(c₂) ≤ 5`. Hence NEITHER added edge can connect two deg-6 vertices! -/
theorem bpC3Graph_isV6Indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV6 : IsV6Indep G)
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v)
    (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    [DecidableRel (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Adj] :
    IsV6Indep (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  have hNu_card : ({v, c₁, c₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, c₁, c₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have ⟨_, _, _, hc12, hc1t3, _⟩ := card_four_distinct_s3 hNu_card
  have ⟨_, _, _, _, _, hc2w3⟩ := card_four_distinct_s3 hNv_card
  have huc1 : G.Adj u c₁ := (mem_neighborFinset G u c₁).mp (hNu ▸ by simp)
  have huc2 : G.Adj u c₂ := (mem_neighborFinset G u c₂).mp (hNu ▸ by simp)
  have hvc1 : G.Adj v c₁ := (mem_neighborFinset G v c₁).mp (hNv ▸ by simp)
  have hvc2 : G.Adj v c₂ := (mem_neighborFinset G v c₂).mp (hNv ▸ by simp)
  have hdeg_le : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, G'.degree x ≤ G.degree x.1 :=
    fun x => bpC3Graph_degree_le huv hdeg_u hdeg_v hNu hNv htw ht₃c₂ hc₁w₃ x
  have hdeg_c1_lt : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, x.1 = c₁ → G'.degree x + 1 ≤ G.degree x.1 := by
    intro x hx
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hsub : (G'.neighborFinset x).image Subtype.val ⊆ (G.neighborFinset x.1 \ {u, v}) ∪ {w₃} := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have hadj : G'.Adj x y := (mem_neighborFinset G' x y).mp hy
      rcases hadj with hG | hE1 | hE2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G x.1 y.1).mpr hG, by simp [y.2.1, y.2.2]⟩)
      · rw [hx] at hE1
        rcases sym2_eq_iff_s3.mp hE1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hc1t3
        · exact absurd h1 hc12
      · rw [hx] at hE2
        rcases sym2_eq_iff_s3.mp hE2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.mem_union_right _ (by simp [h2])
        · exact absurd h1 hc₁w₃
    have hinter_sub : ({u, v} : Finset V) ⊆ G.neighborFinset x.1 ∩ {u, v} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_inter.mpr ⟨?_, by simp [hz]⟩
      rcases hz with hzu | hzv
      · rw [hzu, hx]; exact (mem_neighborFinset G c₁ u).mpr huc1.symm
      · rw [hzv, hx]; exact (mem_neighborFinset G c₁ v).mpr hvc1.symm
    have hloss : 2 ≤ (G.neighborFinset x.1 ∩ {u, v}).card := by
      have := Finset.card_le_card hinter_sub; rwa [Finset.card_pair huv.ne] at this
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset x.1) {u, v}
    have hcard : (G'.neighborFinset x).card ≤ (G.neighborFinset x.1 \ {u, v}).card + 1 :=
      calc (G'.neighborFinset x).card
          = ((G'.neighborFinset x).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((G.neighborFinset x.1 \ {u, v}) ∪ {w₃}).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset x.1 \ {u, v}).card + ({w₃} : Finset V).card := Finset.card_union_le _ _
        _ = (G.neighborFinset x.1 \ {u, v}).card + 1 := by simp
    omega
  have hdeg_c2_lt : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, x.1 = c₂ → G'.degree x + 1 ≤ G.degree x.1 := by
    intro x hx
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hsub : (G'.neighborFinset x).image Subtype.val ⊆ (G.neighborFinset x.1 \ {u, v}) ∪ {t₃} := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have hadj : G'.Adj x y := (mem_neighborFinset G' x y).mp hy
      rcases hadj with hG | hE1 | hE2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G x.1 y.1).mpr hG, by simp [y.2.1, y.2.2]⟩)
      · rw [hx] at hE1
        rcases sym2_eq_iff_s3.mp hE1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm ht₃c₂
        · exact Finset.mem_union_right _ (by simp [h2])
      · rw [hx] at hE2
        rcases sym2_eq_iff_s3.mp hE2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1.symm hc12
        · exact absurd h1 hc2w3
    have hinter_sub : ({u, v} : Finset V) ⊆ G.neighborFinset x.1 ∩ {u, v} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_inter.mpr ⟨?_, by simp [hz]⟩
      rcases hz with hzu | hzv
      · rw [hzu, hx]; exact (mem_neighborFinset G c₂ u).mpr huc2.symm
      · rw [hzv, hx]; exact (mem_neighborFinset G c₂ v).mpr hvc2.symm
    have hloss : 2 ≤ (G.neighborFinset x.1 ∩ {u, v}).card := by
      have := Finset.card_le_card hinter_sub; rwa [Finset.card_pair huv.ne] at this
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset x.1) {u, v}
    have hcard : (G'.neighborFinset x).card ≤ (G.neighborFinset x.1 \ {u, v}).card + 1 :=
      calc (G'.neighborFinset x).card
          = ((G'.neighborFinset x).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((G.neighborFinset x.1 \ {u, v}) ∪ {t₃}).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset x.1 \ {u, v}).card + ({t₃} : Finset V).card := Finset.card_union_le _ _
        _ = (G.neighborFinset x.1 \ {u, v}).card + 1 := by simp
    omega
  refine ⟨fun x => (hdeg_le x).trans (hV6.1 x.1), fun x y hxy hdx hdy => ?_⟩
  change G'.degree x = 6 at hdx
  change G'.degree y = 6 at hdy
  rcases hxy with hG | hE1 | hE2
  · have hdx' : G.degree x.1 = 6 := le_antisymm (hV6.1 x.1) (hdx ▸ hdeg_le x)
    have hdy' : G.degree y.1 = 6 := le_antisymm (hV6.1 y.1) (hdy ▸ hdeg_le y)
    exact hV6.2 x.1 y.1 hG hdx' hdy'
  · rcases sym2_eq_iff_s3.mp hE1 with ⟨_, hyc2⟩ | ⟨hxc2, _⟩
    · have := hdeg_c2_lt y hyc2; have := hV6.1 y.1; omega
    · have := hdeg_c2_lt x hxc2; have := hV6.1 x.1; omega
  · rcases sym2_eq_iff_s3.mp hE2 with ⟨hxc1, _⟩ | ⟨_, hyc1⟩
    · have := hdeg_c1_lt x hxc1; have := hV6.1 x.1; omega
    · have := hdeg_c1_lt y hyc1; have := hV6.1 y.1; omega

/- ### Part 3B: `bp_C4_cross_lift` (Kills `(4, 4, 6)` `K₄` Triangles `G₇` & `(4, 4, 4)` Triangles!) -/

/-- **Cross-Edge `C4` Lift (`bp_C4_cross_lift`):**
If `u₁(4) ~ u₂(4)` share `v` with `N(u₁) = {u₂, v, a₁, a₂}`, `N(u₂) = {u₁, v, b₁, b₂}`,
`Disjoint {a₁, a₂} {b₁, b₂}`, and `¬ G.Adj a₁ b₁`, then ANY path decomposition of
`addOneEdgeGraph G u₁ u₂ a₁ b₁ ha1b1_ne` lifts to `G` with `L.length = L'.length + 1`!
(Note: `addOneEdgeGraph_isV6Indep_of_adj_each_not_both6` guarantees `IsV6Indep` whenever
`¬(G.degree a₁ = 6 ∧ G.degree b₁ = 6)`.) -/
theorem bp_C4_cross_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v a₁ a₂ b₁ b₂ : V} (hu12_adj : G.Adj u₁ u₂)
    (hd1 : G.degree u₁ = 4) (hd2 : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {u₂, v, a₁, a₂})
    (hN2 : G.neighborFinset u₂ = {u₁, v, b₁, b₂})
    (hdisj : Disjoint ({a₁, a₂} : Finset V) ({b₁, b₂} : Finset V))
    (ha1b1_ne : a₁ ≠ b₁) (hna1b1 : ¬ G.Adj a₁ b₁)
    {L' : List (PathPiece (addOneEdgeGraph G u₁ u₂ a₁ b₁ ha1b1_ne))}
    (hdec : IsPathListDecomp (addOneEdgeGraph G u₁ u₂ a₁ b₁ ha1b1_ne) L') :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
  classical
  have hN1_card : ({u₂, v, a₁, a₂} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hd1]
  have hN2_card : ({u₁, v, b₁, b₂} : Finset V).card = 4 := by
    rw [← hN2, G.card_neighborFinset_eq_degree, hd2]
  have ⟨hu2v, hu2a1, hu2a2, hva1, hva2, ha12⟩ := card_four_distinct_s3 hN1_card
  have ⟨hu1v, hu1b1, hu1b2, hvb1, hvb2, hb12⟩ := card_four_distinct_s3 hN2_card
  have ha2b2 : a₂ ≠ b₂ := fun h =>
    (Finset.disjoint_left.mp hdisj) (show a₂ ∈ ({a₁, a₂} : Finset V) by simp) (by simp [h])
  have hu1v_adj : G.Adj u₁ v := (mem_neighborFinset G u₁ v).mp (hN1 ▸ by simp)
  have hu1a1 : G.Adj u₁ a₁ := (mem_neighborFinset G u₁ a₁).mp (hN1 ▸ by simp)
  have hu1a2 : G.Adj u₁ a₂ := (mem_neighborFinset G u₁ a₂).mp (hN1 ▸ by simp)
  have hu2v_adj : G.Adj u₂ v := (mem_neighborFinset G u₂ v).mp (hN2 ▸ by simp)
  have hu2b1 : G.Adj u₂ b₁ := (mem_neighborFinset G u₂ b₁).mp (hN2 ▸ by simp)
  have hu2b2 : G.Adj u₂ b₂ := (mem_neighborFinset G u₂ b₂).mp (hN2 ▸ by simp)
  have ha1_ne : a₁ ≠ u₁ ∧ a₁ ≠ u₂ := ⟨hu1a1.ne.symm, hu2a1.symm⟩
  have hb1_ne : b₁ ≠ u₁ ∧ b₁ ≠ u₂ := ⟨hu1b1.symm, hu2b1.ne.symm⟩
  let G' := addOneEdgeGraph G u₁ u₂ a₁ b₁ ha1b1_ne
  have ha1b1_mem : s(a₁, b₁) ∈ Sym2.map Subtype.val '' edgeUnion L' := by
    refine ⟨s(⟨a₁, ha1_ne⟩, ⟨b₁, hb1_ne⟩), ?_, rfl⟩
    rw [hdec.2]; exact Or.inr rfl
  obtain ⟨L_sub, hsub_len, hsub_disj, hsub_u⟩ :=
    subdivide_pathList_two hu12_adj.ne ha1b1_ne ha1_ne hb1_ne hu1a1.symm hu12_adj hu2b1 G'
      (fun x y hxy hne => hxy.resolve_right hne) hdec.1 ha1b1_mem
  -- Remaining uncovered edges = `{s(a₂, u₁), s(u₁, v), s(v, u₂), s(u₂, b₂)}` = `Q = a₂ - u₁ - v - u₂ - b₂`!
  let Q : PathPiece G :=
    ⟨a₂, b₂, Walk.cons hu1a2.symm (Walk.cons hu1v_adj (Walk.cons hu2v_adj.symm (Walk.cons hu2b2 Walk.nil))),
      Walk.IsPath.mk' (by
        change ([a₂, u₁, v, u₂, b₂] : List V).Nodup
        simp [hu1a2.ne.symm, hva2.symm, hu2a2.symm, ha2b2, hu1v, hu12_adj.ne, hu1b2, hu2v.symm,
          hvb2, hu2b2.ne]),
      ha2b2⟩
  have hQe : Q.walk.toSubgraph.edgeSet = {s(a₂, u₁), s(u₁, v), s(v, u₂), s(u₂, b₂)} := by
    ext e; simp only [Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsub_exact : edgeUnion L_sub = G.edgeSet \ {s(a₂, u₁), s(u₁, v), s(v, u₂), s(u₂, b₂)} := by
    rw [hsub_u, hdec.2]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨⟨e', he', heq⟩, hne_a1b1⟩ | h | h | h)
        · induction e' using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet] at he'
            change s(p.1, q.1) = s(x, y) at heq
            have hGpq : G.Adj p.1 q.1 := he'.resolve_right (fun h => hne_a1b1 (heq.symm.trans h))
            have hxyG : G.Adj x y := by
              rcases sym2_eq_iff_s3.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGpq; exact hGpq.symm
            refine ⟨hxyG, ?_⟩
            rintro (h | h | h | h) <;>
              (rw [← heq] at h; rcases sym2_eq_iff_s3.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact q.2.1 h2
            · exact p.2.1 h1
            · exact p.2.1 h1
            · exact q.2.1 h2
            · exact q.2.2 h2
            · exact p.2.2 h1
            · exact p.2.2 h1
            · exact q.2.2 h2
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1a1.symm; exact hu1a1, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;>
            rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ha12 h1
          · exact ha1_ne.1 h1
          · exact ha1_ne.1 h1
          · exact hva1.symm h1
          · exact hu12_adj.ne h2
          · exact ha1_ne.2 h1
          · exact ha1_ne.2 h1
          · exact hu12_adj.ne h2
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu12_adj; exact hu12_adj.symm, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;>
            rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hu12_adj.ne.symm h2
          · exact hu2a2 h2
          · exact hu2v h2
          · exact hu1v h1
          · exact hu1v h1
          · exact hu12_adj.ne h1
          · exact hu12_adj.ne h1
          · exact hu1b2 h1
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2b1; exact hu2b1.symm, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;>
            rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hb1_ne.1 h2
          · exact hu12_adj.ne.symm h1
          · exact hu12_adj.ne.symm h1
          · exact hb1_ne.1 h2
          · exact hu2v h1
          · exact hvb1.symm h2
          · exact hb12 h2
          · exact hb1_ne.2 h2
      · rintro ⟨hxyG, hnotQ⟩
        by_cases hx1 : x = u₁
        · subst x
          have hy := hN1 ▸ (mem_neighborFinset G u₁ y).mpr hxyG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Or.inr (Or.inl rfl)) hnotQ
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact absurd (Or.inl Sym2.eq_swap) hnotQ
        · by_cases hy1 : y = u₁
          · subst y
            have hx := hN1 ▸ (mem_neighborFinset G u₁ x).mpr hxyG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hnotQ
            · exact Or.inr (Or.inl rfl)
            · exact absurd (Or.inl rfl) hnotQ
          · by_cases hx2 : x = u₂
            · subst x
              have hy := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hxyG
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact absurd rfl hy1
              · exact absurd (Or.inr (Or.inr (Or.inl Sym2.eq_swap))) hnotQ
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hnotQ
            · by_cases hy2 : y = u₂
              · subst y
                have hx := hN2 ▸ (mem_neighborFinset G u₂ x).mpr hxyG.symm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact absurd rfl hx1
                · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnotQ
                · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
                · exact absurd (Or.inr (Or.inr (Or.inr Sym2.eq_swap))) hnotQ
              · refine Or.inl ⟨⟨s(⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩), Or.inl hxyG, rfl⟩, fun heq => ?_⟩
                rcases sym2_eq_iff_s3.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hna1b1 hxyG
                · exact hna1b1 hxyG.symm
  refine ⟨Q :: L_sub, ⟨?_, ?_⟩, by simp [hsub_len]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => Set.disjoint_left.mpr fun e heQ heP => ?_, hsub_disj⟩
    have hmem : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    rw [hsub_exact] at hmem; rw [hQe] at heQ; exact hmem.2 heQ
  · rw [edgeUnion_cons, hQe, hsub_exact]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl | rfl) | ⟨h, _⟩)
      · exact hu1a2.symm
      · exact hu1v_adj
      · exact hu2v_adj.symm
      · exact hu2b2
      · exact h
    · intro hG; by_cases h : e = s(a₂, u₁) ∨ e = s(u₁, v) ∨ e = s(v, u₂) ∨ e = s(u₂, b₂)
      · exact Or.inl h
      · exact Or.inr ⟨hG, h⟩

/- ### Part 3C: Twin Degree-4 Non-`K₅` Lifts (`u₁ ~ u₂` sharing `{c₁, c₂, c₃}`) -/

/-- **Unconditional `IsV6Indep` for Twin-4 Two-Non-Edge Reduction (`bpC4_4w4Graph G u₁ u₂ c₁ c₂ c₂ c₃`):**
`c₁` and `c₃` each lose `{u₁, u₂}` (`-2`) and gain only `c₂` (`+1`), so both have `G'`-degree `≤ 5`!
`c₂` loses `{u₁, u₂}` (`-2`) and gains `{c₁, c₃}` (`+2`), so `deg_{G'}(c₂) ≤ deg_G(c₂) ≤ 6`. -/
theorem twin4TwoEdgesGraph_isV6Indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV6 : IsV6Indep G)
    {u₁ u₂ c₁ c₂ c₃ : V} (hu12_adj : G.Adj u₁ u₂)
    (hd1 : G.degree u₁ = 4)
    (hN1 : G.neighborFinset u₁ = {u₂, c₁, c₂, c₃})
    (hN2 : G.neighborFinset u₂ = {u₁, c₁, c₂, c₃})
    (hc12 : c₁ ≠ c₂) (hc23 : c₂ ≠ c₃)
    [DecidableRel (bpC4_4w4Graph G u₁ u₂ c₁ c₂ c₂ c₃ hc12 hc23).Adj] :
    IsV6Indep (bpC4_4w4Graph G u₁ u₂ c₁ c₂ c₂ c₃ hc12 hc23) := by
  let G' := bpC4_4w4Graph G u₁ u₂ c₁ c₂ c₂ c₃ hc12 hc23
  have hN1_card : ({u₂, c₁, c₂, c₃} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hd1]
  have ⟨_, _, _, _, hc13, _⟩ := card_four_distinct_s3 hN1_card
  have hu1c1 : G.Adj u₁ c₁ := (mem_neighborFinset G u₁ c₁).mp (hN1 ▸ by simp)
  have hu1c2 : G.Adj u₁ c₂ := (mem_neighborFinset G u₁ c₂).mp (hN1 ▸ by simp)
  have hu1c3 : G.Adj u₁ c₃ := (mem_neighborFinset G u₁ c₃).mp (hN1 ▸ by simp)
  have hu2c1 : G.Adj u₂ c₁ := (mem_neighborFinset G u₂ c₁).mp (hN2 ▸ by simp)
  have hu2c2 : G.Adj u₂ c₂ := (mem_neighborFinset G u₂ c₂).mp (hN2 ▸ by simp)
  have hu2c3 : G.Adj u₂ c₃ := (mem_neighborFinset G u₂ c₃).mp (hN2 ▸ by simp)
  have hloss2 : ∀ (x : {z : V // z ≠ u₁ ∧ z ≠ u₂}),
      G.Adj x.1 u₁ → G.Adj x.1 u₂ → 2 ≤ (G.neighborFinset x.1 ∩ {u₁, u₂}).card := by
    intro x h1 h2
    have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset x.1 ∩ {u₁, u₂} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_inter.mpr ⟨?_, by simp [hz]⟩
      rcases hz with hzu1 | hzu2
      · rw [hzu1]; exact (mem_neighborFinset G x.1 u₁).mpr h1
      · rw [hzu2]; exact (mem_neighborFinset G x.1 u₂).mpr h2
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hu12_adj.ne] at this
  have hdeg_c1_lt : ∀ x : {z : V // z ≠ u₁ ∧ z ≠ u₂}, x.1 = c₁ → G'.degree x + 1 ≤ G.degree x.1 := by
    intro x hx
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hsub : (G'.neighborFinset x).image Subtype.val ⊆ (G.neighborFinset x.1 \ {u₁, u₂}) ∪ {c₂} := by
      intro w hw; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      rcases (mem_neighborFinset G' x y).mp hy with hG | hE1 | hE2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G x.1 y.1).mpr hG, by simp [y.2.1, y.2.2]⟩)
      · rw [hx] at hE1; rcases sym2_eq_iff_s3.mp hE1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.mem_union_right _ (by simp [h2])
        · exact absurd h1 hc12
      · rw [hx] at hE2; rcases sym2_eq_iff_s3.mp hE2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hc12
        · exact absurd h1 hc13
    have hloss := hloss2 x (hx ▸ hu1c1.symm) (hx ▸ hu2c1.symm)
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset x.1) {u₁, u₂}
    have hcard : (G'.neighborFinset x).card ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + 1 :=
      calc (G'.neighborFinset x).card
          = ((G'.neighborFinset x).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((G.neighborFinset x.1 \ {u₁, u₂}) ∪ {c₂}).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + ({c₂} : Finset V).card := Finset.card_union_le _ _
        _ = (G.neighborFinset x.1 \ {u₁, u₂}).card + 1 := by simp
    omega
  have hdeg_c3_lt : ∀ x : {z : V // z ≠ u₁ ∧ z ≠ u₂}, x.1 = c₃ → G'.degree x + 1 ≤ G.degree x.1 := by
    intro x hx
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hsub : (G'.neighborFinset x).image Subtype.val ⊆ (G.neighborFinset x.1 \ {u₁, u₂}) ∪ {c₂} := by
      intro w hw; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      rcases (mem_neighborFinset G' x y).mp hy with hG | hE1 | hE2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G x.1 y.1).mpr hG, by simp [y.2.1, y.2.2]⟩)
      · rw [hx] at hE1; rcases sym2_eq_iff_s3.mp hE1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1.symm hc13
        · exact absurd h1.symm hc23
      · rw [hx] at hE2; rcases sym2_eq_iff_s3.mp hE2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hc23
        · exact Finset.mem_union_right _ (by simp [h2])
    have hloss := hloss2 x (hx ▸ hu1c3.symm) (hx ▸ hu2c3.symm)
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset x.1) {u₁, u₂}
    have hcard : (G'.neighborFinset x).card ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + 1 :=
      calc (G'.neighborFinset x).card
          = ((G'.neighborFinset x).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((G.neighborFinset x.1 \ {u₁, u₂}) ∪ {c₂}).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + ({c₂} : Finset V).card := Finset.card_union_le _ _
        _ = (G.neighborFinset x.1 \ {u₁, u₂}).card + 1 := by simp
    omega
  have hdeg_le : ∀ x : {z : V // z ≠ u₁ ∧ z ≠ u₂}, G'.degree x ≤ G.degree x.1 := by
    intro x
    by_cases h1 : x.1 = c₁
    · have := hdeg_c1_lt x h1; omega
    · by_cases h3 : x.1 = c₃
      · have := hdeg_c3_lt x h3; omega
      · by_cases h2 : x.1 = c₂
        · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          have hsub : (G'.neighborFinset x).image Subtype.val ⊆
              (G.neighborFinset x.1 \ {u₁, u₂}) ∪ {c₁, c₃} := by
            intro w hw; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
            rcases (mem_neighborFinset G' x y).mp hy with hG | hE1 | hE2
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset G x.1 y.1).mpr hG, by simp [y.2.1, y.2.2]⟩)
            · rw [h2] at hE1; rcases sym2_eq_iff_s3.mp hE1 with ⟨h', _⟩ | ⟨_, hy1⟩
              · exact absurd h'.symm hc12
              · exact Finset.mem_union_right _ (by simp [hy1])
            · rw [h2] at hE2; rcases sym2_eq_iff_s3.mp hE2 with ⟨_, hy3⟩ | ⟨h', _⟩
              · exact Finset.mem_union_right _ (by simp [hy3])
              · exact absurd h' hc23
          have hloss := hloss2 x (h2 ▸ hu1c2.symm) (h2 ▸ hu2c2.symm)
          have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset x.1) {u₁, u₂}
          have hcard : (G'.neighborFinset x).card ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + 2 :=
            calc (G'.neighborFinset x).card
                = ((G'.neighborFinset x).image Subtype.val).card :=
                    (Finset.card_image_of_injective _ Subtype.val_injective).symm
              _ ≤ ((G.neighborFinset x.1 \ {u₁, u₂}) ∪ {c₁, c₃}).card := Finset.card_le_card hsub
              _ ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + ({c₁, c₃} : Finset V).card :=
                    Finset.card_union_le _ _
              _ ≤ (G.neighborFinset x.1 \ {u₁, u₂}).card + 2 := by
                    have := Finset.card_le_two (a := c₁) (b := c₃); omega
          omega
        · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          have hsub : (G'.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
            intro w hw; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
            rcases (mem_neighborFinset G' x y).mp hy with hG | hE1 | hE2
            · exact (mem_neighborFinset G x.1 y.1).mpr hG
            · rcases sym2_eq_iff_s3.mp hE1 with ⟨h', _⟩ | ⟨h', _⟩
              exact absurd h' h1; exact absurd h' h2
            · rcases sym2_eq_iff_s3.mp hE2 with ⟨h', _⟩ | ⟨h', _⟩
              exact absurd h' h2; exact absurd h' h3
          calc (G'.neighborFinset x).card
              = ((G'.neighborFinset x).image Subtype.val).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (G.neighborFinset x.1).card := Finset.card_le_card hsub
  refine ⟨fun x => (hdeg_le x).trans (hV6.1 x.1), fun x y hxy hdx hdy => ?_⟩
  change G'.degree x = 6 at hdx
  change G'.degree y = 6 at hdy
  rcases hxy with hG | hE1 | hE2
  · have hdx' : G.degree x.1 = 6 := le_antisymm (hV6.1 x.1) (hdx ▸ hdeg_le x)
    have hdy' : G.degree y.1 = 6 := le_antisymm (hV6.1 y.1) (hdy ▸ hdeg_le y)
    exact hV6.2 x.1 y.1 hG hdx' hdy'
  · rcases sym2_eq_iff_s3.mp hE1 with ⟨hx1, _⟩ | ⟨_, hy1⟩
    · have := hdeg_c1_lt x hx1; have := hV6.1 x.1; omega
    · have := hdeg_c1_lt y hy1; have := hV6.1 y.1; omega
  · rcases sym2_eq_iff_s3.mp hE2 with ⟨_, hy3⟩ | ⟨hx3, _⟩
    · have := hdeg_c3_lt y hy3; have := hV6.1 y.1; omega
    · have := hdeg_c3_lt x hx3; have := hV6.1 x.1; omega

/-- **Twin-4 Non-`K₅` Lift, Subcase A (`¬ G.Adj c₁ c₂ ∧ ¬ G.Adj c₂ c₃`):**
Deletes `{u₁, u₂}` and adds `s(c₁, c₂), s(c₂, c₃)` (`bpC4_4w4Graph`), which unconditionally
preserves `IsV6Indep`. -/
theorem twin4_nonK5_lift_twoNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ c₁ c₂ c₃ : V} (hu12_adj : G.Adj u₁ u₂)
    (hd1 : G.degree u₁ = 4)
    (hN1 : G.neighborFinset u₁ = {u₂, c₁, c₂, c₃})
    (hN2 : G.neighborFinset u₂ = {u₁, c₁, c₂, c₃})
    (hc12 : c₁ ≠ c₂) (hc23 : c₂ ≠ c₃)
    (hnc12 : ¬ G.Adj c₁ c₂) (hnc23 : ¬ G.Adj c₂ c₃)
    {L' : List (PathPiece (bpC4_4w4Graph G u₁ u₂ c₁ c₂ c₂ c₃ hc12 hc23))}
    (hdec : IsPathListDecomp (bpC4_4w4Graph G u₁ u₂ c₁ c₂ c₂ c₃ hc12 hc23) L') :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
  classical
  have hN1_card : ({u₂, c₁, c₂, c₃} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hd1]
  have ⟨hu2c1, hu2c2, hu2c3, _, hc13, _⟩ := card_four_distinct_s3 hN1_card
  have hu1c1 : G.Adj u₁ c₁ := (mem_neighborFinset G u₁ c₁).mp (hN1 ▸ by simp)
  have hu1c2 : G.Adj u₁ c₂ := (mem_neighborFinset G u₁ c₂).mp (hN1 ▸ by simp)
  have hu1c3 : G.Adj u₁ c₃ := (mem_neighborFinset G u₁ c₃).mp (hN1 ▸ by simp)
  have hu2c1_adj : G.Adj u₂ c₁ := (mem_neighborFinset G u₂ c₁).mp (hN2 ▸ by simp)
  have hu2c2_adj : G.Adj u₂ c₂ := (mem_neighborFinset G u₂ c₂).mp (hN2 ▸ by simp)
  have hu2c3_adj : G.Adj u₂ c₃ := (mem_neighborFinset G u₂ c₃).mp (hN2 ▸ by simp)
  have hc1_ne : c₁ ≠ u₁ ∧ c₁ ≠ u₂ := ⟨hu1c1.ne.symm, hu2c1.symm⟩
  have hc2_ne : c₂ ≠ u₁ ∧ c₂ ≠ u₂ := ⟨hu1c2.ne.symm, hu2c2.symm⟩
  have hc3_ne : c₃ ≠ u₁ ∧ c₃ ≠ u₂ := ⟨hu1c3.ne.symm, hu2c3.symm⟩
  have he12 : s(c₁, c₂) ≠ s(c₂, c₃) := by
    intro h; rcases sym2_eq_iff_s3.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hc12 h1
    · exact hc13 h1
  obtain ⟨L_sub, hsub_len, hsub_disj, hsub_u, _, _, _⟩ :=
    double_subdivide_pathList hu12_adj.ne hu1c1 hu1c2 hu2c2_adj hu2c3_adj hc12 hc23 he12
      hc1_ne hc2_ne hc2_ne hc3_ne
      (bpC4_4w4Graph G u₁ u₂ c₁ c₂ c₂ c₃ hc12 hc23) (fun _ _ => Iff.rfl) hdec
  -- Remaining uncovered edges = `{s(c₃, u₁), s(u₁, u₂), s(u₂, c₁)}` = `Q = c₃ - u₁ - u₂ - c₁`!
  let Q : PathPiece G :=
    ⟨c₃, c₁, Walk.cons hu1c3.symm (Walk.cons hu12_adj (Walk.cons hu2c1_adj Walk.nil)),
      Walk.IsPath.mk' (by
        change ([c₃, u₁, u₂, c₁] : List V).Nodup
        simp [hc3_ne.1, hc3_ne.2, hc13.symm, hu12_adj.ne, hc1_ne.1.symm, hc1_ne.2.symm]),
      hc13.symm⟩
  have hQe : Q.walk.toSubgraph.edgeSet = {s(c₃, u₁), s(u₁, u₂), s(u₂, c₁)} := by
    ext e; simp only [Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsub_exact : edgeUnion L_sub = G.edgeSet \ {s(c₃, u₁), s(u₁, u₂), s(u₂, c₁)} := by
    rw [hsub_u]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨⟨hxyG, hno⟩, _⟩ | h | h | h | h)
        · refine ⟨hxyG, ?_⟩
          rintro (h' | h' | h')
          · exact hno (Or.inl (by rw [h']; simp))
          · exact hno (Or.inl (by rw [h']; simp))
          · exact hno (Or.inr (by rw [h']; simp))
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1c1.symm; exact hu1c1, ?_⟩
          rw [h]; rintro (h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hc13 h1
          · exact hc1_ne.1 h1
          · exact hc1_ne.1 h1
          · exact hc1_ne.2 h1
          · exact hc1_ne.2 h1
          · exact hu12_adj.ne h2
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1c2; exact hu1c2.symm, ?_⟩
          rw [h]; rintro (h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hc3_ne.1 h1.symm
          · exact hc23 h2
          · exact hc2_ne.2 h2
          · exact hu12_adj.ne h1
          · exact hu12_adj.ne h1
          · exact hc2_ne.2 h2
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2c2_adj.symm; exact hu2c2_adj, ?_⟩
          rw [h]; rintro (h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hu12_adj.ne.symm h2
          · exact hc2_ne.1 h1
          · exact hc2_ne.1 h1
          · exact hu12_adj.ne.symm h2
          · exact hc2_ne.2 h1
          · exact hc12.symm h1
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2c3_adj; exact hu2c3_adj.symm, ?_⟩
          rw [h]; rintro (h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hc3_ne.2 h1.symm
          · exact hu12_adj.ne.symm h1
          · exact hu12_adj.ne.symm h1
          · exact hc3_ne.1 h2
          · exact hc13.symm h2
          · exact hc3_ne.2 h2
      · rintro ⟨hxyG, hnotQ⟩
        by_cases hx1 : x = u₁
        · subst x
          have hy := hN1 ▸ (mem_neighborFinset G u₁ y).mpr hxyG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact absurd (Or.inr (Or.inl rfl)) hnotQ
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Or.inl Sym2.eq_swap) hnotQ
        · by_cases hy1 : y = u₁
          · subst y
            have hx := hN1 ▸ (mem_neighborFinset G u₁ x).mpr hxyG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hnotQ
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact absurd (Or.inl rfl) hnotQ
          · by_cases hx2 : x = u₂
            · subst x
              have hy := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hxyG
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact absurd rfl hy1
              · exact absurd (Or.inr (Or.inr rfl)) hnotQ
              · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · by_cases hy2 : y = u₂
              · subst y
                have hx := hN2 ▸ (mem_neighborFinset G u₂ x).mpr hxyG.symm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact absurd rfl hx1
                · exact absurd (Or.inr (Or.inr Sym2.eq_swap)) hnotQ
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
              · refine Or.inl ⟨⟨hxyG, ?_⟩, ?_⟩
                · rintro (h | h) <;> rcases Sym2.mem_iff.mp h with rfl | rfl
                  exact hx1 rfl; exact hy1 rfl; exact hx2 rfl; exact hy2 rfl
                · rintro (heq | heq)
                  · rcases sym2_eq_iff_s3.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    exact hnc12 hxyG; exact hnc12 hxyG.symm
                  · rcases sym2_eq_iff_s3.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    exact hnc23 hxyG; exact hnc23 hxyG.symm
  refine ⟨Q :: L_sub, ⟨?_, ?_⟩, by simp [hsub_len]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => Set.disjoint_left.mpr fun e heQ heP => ?_, hsub_disj⟩
    have hmem : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    rw [hsub_exact] at hmem; rw [hQe] at heQ; exact hmem.2 heQ
  · rw [edgeUnion_cons, hQe, hsub_exact]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨h, _⟩)
      · exact hu1c3.symm
      · exact hu12_adj
      · exact hu2c1_adj
      · exact h
    · intro hG; by_cases h : e = s(c₃, u₁) ∨ e = s(u₁, u₂) ∨ e = s(u₂, c₁)
      · exact Or.inl h
      · exact Or.inr ⟨hG, h⟩

/-- **Twin-4 Non-`K₅` Lift, Subcase B (`¬ G.Adj c₁ c₂ ∧ G.Adj c₂ c₃`):**
Deletes `{u₁, u₂}` and adds ONLY `s(c₁, c₂)` (`addOneEdgeGraph`), which unconditionally preserves
`IsV6Indep` by `addOneEdgeGraph_isV6Indep_of_adj_both_and_one`! Subdivides both `s(c₁, c₂)` and
real edge `s(c₂, c₃)` via `double_subdivide_pathList`, leaving `Q = c₁ - u₂ - u₁ - c₃ - c₂`! -/
theorem twin4_nonK5_lift_oneNonEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ c₁ c₂ c₃ : V} (hu12_adj : G.Adj u₁ u₂)
    (hd1 : G.degree u₁ = 4)
    (hN1 : G.neighborFinset u₁ = {u₂, c₁, c₂, c₃})
    (hN2 : G.neighborFinset u₂ = {u₁, c₁, c₂, c₃})
    (hc12 : c₁ ≠ c₂)
    (hnc12 : ¬ G.Adj c₁ c₂) (hc23_adj : G.Adj c₂ c₃)
    {L' : List (PathPiece (addOneEdgeGraph G u₁ u₂ c₁ c₂ hc12))}
    (hdec : IsPathListDecomp (addOneEdgeGraph G u₁ u₂ c₁ c₂ hc12) L') :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
  classical
  have hN1_card : ({u₂, c₁, c₂, c₃} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hd1]
  have ⟨hu2c1, hu2c2, hu2c3, _, hc13, hc23⟩ := card_four_distinct_s3 hN1_card
  have hu1c1 : G.Adj u₁ c₁ := (mem_neighborFinset G u₁ c₁).mp (hN1 ▸ by simp)
  have hu1c2 : G.Adj u₁ c₂ := (mem_neighborFinset G u₁ c₂).mp (hN1 ▸ by simp)
  have hu1c3 : G.Adj u₁ c₃ := (mem_neighborFinset G u₁ c₃).mp (hN1 ▸ by simp)
  have hu2c1_adj : G.Adj u₂ c₁ := (mem_neighborFinset G u₂ c₁).mp (hN2 ▸ by simp)
  have hu2c2_adj : G.Adj u₂ c₂ := (mem_neighborFinset G u₂ c₂).mp (hN2 ▸ by simp)
  have hu2c3_adj : G.Adj u₂ c₃ := (mem_neighborFinset G u₂ c₃).mp (hN2 ▸ by simp)
  have hc1_ne : c₁ ≠ u₁ ∧ c₁ ≠ u₂ := ⟨hu1c1.ne.symm, hu2c1.symm⟩
  have hc2_ne : c₂ ≠ u₁ ∧ c₂ ≠ u₂ := ⟨hu1c2.ne.symm, hu2c2.symm⟩
  have hc3_ne : c₃ ≠ u₁ ∧ c₃ ≠ u₂ := ⟨hu1c3.ne.symm, hu2c3.symm⟩
  have he12 : s(c₁, c₂) ≠ s(c₂, c₃) := by
    intro h; rcases sym2_eq_iff_s3.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hc12 h1
    · exact hc13 h1
  have hG'_adj : ∀ x y : {z : V // z ≠ u₁ ∧ z ≠ u₂},
      (addOneEdgeGraph G u₁ u₂ c₁ c₂ hc12).Adj x y ↔
        G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(c₁, c₂) ∨ s(x.1, y.1) = s(c₂, c₃) := by
    intro x y; constructor
    · rintro (hG | hE); exact Or.inl hG; exact Or.inr (Or.inl hE)
    · rintro (hG | hE1 | hE2)
      · exact Or.inl hG
      · exact Or.inr hE1
      · refine Or.inl ?_
        rcases sym2_eq_iff_s3.mp hE2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hc23_adj
        · rw [h1, h2]; exact hc23_adj.symm
  obtain ⟨L_sub, hsub_len, hsub_disj, hsub_u, _, _, _⟩ :=
    double_subdivide_pathList hu12_adj.ne hu1c1 hu1c2 hu2c2_adj hu2c3_adj hc12 hc23 he12
      hc1_ne hc2_ne hc2_ne hc3_ne
      (addOneEdgeGraph G u₁ u₂ c₁ c₂ hc12) hG'_adj hdec
  -- Remaining uncovered edges = `{s(c₁, u₂), s(u₂, u₁), s(u₁, c₃), s(c₃, c₂)}` = `Q = c₁ - u₂ - u₁ - c₃ - c₂`!
  let Q : PathPiece G :=
    ⟨c₁, c₂, Walk.cons hu2c1_adj.symm (Walk.cons hu12_adj.symm (Walk.cons hu1c3 (Walk.cons hc23_adj.symm Walk.nil))),
      Walk.IsPath.mk' (by
        change ([c₁, u₂, u₁, c₃, c₂] : List V).Nodup
        simp [hc1_ne.2, hc1_ne.1, hc13, hc12, hu12_adj.ne.symm, hc3_ne.2.symm, hc2_ne.2.symm,
          hc3_ne.1.symm, hc2_ne.1.symm, hc23.symm]),
      hc12⟩
  have hQe : Q.walk.toSubgraph.edgeSet = {s(c₁, u₂), s(u₂, u₁), s(u₁, c₃), s(c₃, c₂)} := by
    ext e; simp only [Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsub_exact : edgeUnion L_sub = G.edgeSet \ {s(c₁, u₂), s(u₂, u₁), s(u₁, c₃), s(c₃, c₂)} := by
    rw [hsub_u]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨⟨hxyG, hno⟩, hne12⟩ | h | h | h | h)
        · refine ⟨hxyG, ?_⟩
          rintro (h' | h' | h' | h')
          · exact hno (Or.inr (by rw [h']; simp))
          · exact hno (Or.inl (by rw [h']; simp))
          · exact hno (Or.inl (by rw [h']; simp))
          · exact hne12 (Or.inr (h'.trans Sym2.eq_swap))
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1c1.symm; exact hu1c1, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hu12_adj.ne h2
          · exact hc1_ne.2 h1
          · exact hc1_ne.2 h1
          · exact hc1_ne.1 h1
          · exact hc1_ne.1 h1
          · exact hc13 h1
          · exact hc13 h1
          · exact hc12 h1
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1c2; exact hu1c2.symm, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hc1_ne.1 h1.symm
          · exact hu12_adj.ne h1
          · exact hu12_adj.ne h1
          · exact hc2_ne.2 h2
          · exact hc23 h2
          · exact hc3_ne.1 h1.symm
          · exact hc3_ne.1 h1.symm
          · exact hc2_ne.1 h1.symm
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2c2_adj.symm; exact hu2c2_adj, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hc12.symm h1
          · exact hc2_ne.2 h1
          · exact hc2_ne.2 h1
          · exact hc2_ne.1 h1
          · exact hc2_ne.1 h1
          · exact hu12_adj.ne.symm h2
          · exact hc23 h1
          · exact hc3_ne.2 h2.symm
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2c3_adj; exact hu2c3_adj.symm, ?_⟩
          rw [h]; rintro (h' | h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hc1_ne.2 h1.symm
          · exact hc13.symm h2
          · exact hc3_ne.1 h2
          · exact hu12_adj.ne.symm h1
          · exact hu12_adj.ne.symm h1
          · exact hc3_ne.2 h1.symm
          · exact hc3_ne.2 h1.symm
          · exact hc2_ne.2 h1.symm
      · rintro ⟨hxyG, hnotQ⟩
        by_cases hx1 : x = u₁
        · subst x
          have hy := hN1 ▸ (mem_neighborFinset G u₁ y).mpr hxyG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hnotQ
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnotQ
        · by_cases hy1 : y = u₁
          · subst y
            have hx := hN1 ▸ (mem_neighborFinset G u₁ x).mpr hxyG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact absurd (Or.inr (Or.inl rfl)) hnotQ
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact absurd (Or.inr (Or.inr (Or.inl Sym2.eq_swap))) hnotQ
          · by_cases hx2 : x = u₂
            · subst x
              have hy := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hxyG
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact absurd rfl hy1
              · exact absurd (Or.inl Sym2.eq_swap) hnotQ
              · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · by_cases hy2 : y = u₂
              · subst y
                have hx := hN2 ▸ (mem_neighborFinset G u₂ x).mpr hxyG.symm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact absurd rfl hx1
                · exact absurd (Or.inl rfl) hnotQ
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
              · refine Or.inl ⟨⟨hxyG, ?_⟩, ?_⟩
                · rintro (h | h) <;> rcases Sym2.mem_iff.mp h with rfl | rfl
                  exact hx1 rfl; exact hy1 rfl; exact hx2 rfl; exact hy2 rfl
                · rintro (heq | heq)
                  · rcases sym2_eq_iff_s3.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    exact hnc12 hxyG; exact hnc12 hxyG.symm
                  · exact hnotQ (Or.inr (Or.inr (Or.inr (heq.trans Sym2.eq_swap))))
  refine ⟨Q :: L_sub, ⟨?_, ?_⟩, by simp [hsub_len]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => Set.disjoint_left.mpr fun e heQ heP => ?_, hsub_disj⟩
    have hmem : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    rw [hsub_exact] at hmem; rw [hQe] at heQ; exact hmem.2 heQ
  · rw [edgeUnion_cons, hQe, hsub_exact]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl | rfl) | ⟨h, _⟩)
      · exact hu2c1_adj.symm
      · exact hu12_adj.symm
      · exact hu1c3
      · exact hc23_adj.symm
      · exact h
    · intro hG; by_cases h : e = s(c₁, u₂) ∨ e = s(u₂, u₁) ∨ e = s(u₁, c₃) ∨ e = s(c₃, c₂)
      · exact Or.inl h
      · exact Or.inr ⟨hG, h⟩

/- ### Part 3D: `bp_C4_C3_splice_lift` (Zero-Exception Triangle Splice for `C4` with `t₃ = w₃ = v`) -/

/-- Helper: splice a triangle `{s(v, u₁), s(u₁, u₂), s(u₂, v)}` into a single `PathPiece G` `P`
when `v ∈ P.walk.support`, `u₂ ∉ P.walk.support`, and EITHER `u₁ ∉ P.walk.support` OR `v` is
strictly internal to `P` (`v ≠ P.fst ∧ v ≠ P.snd`)! -/
lemma splice_C3_into_path_avoiding_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u₁ u₂ : V} (hvu1 : G.Adj v u₁) (hu1u2 : G.Adj u₁ u₂) (hu2v : G.Adj u₂ v)
    (P : PathPiece G) (hvP : v ∈ P.walk.support) (hu2P : u₂ ∉ P.walk.support)
    (hcond : u₁ ∉ P.walk.support ∨ (v ≠ P.fst ∧ v ≠ P.snd))
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet {s(v, u₁), s(u₁, u₂), s(u₂, v)}) :
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ {s(v, u₁), s(u₁, u₂), s(u₂, v)} := by
  by_cases hvf : v = P.fst
  · have hu1P : u₁ ∉ P.walk.support := hcond.resolve_right (fun h => h.1 hvf)
    let Q₁ : PathPiece G :=
      ⟨u₂, P.snd, Walk.cons hu1u2.symm (Walk.cons (hvf ▸ hvu1.symm) P.walk),
        (Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath, hu1P⟩,
          by simp [hu1u2.ne.symm, hu2P]⟩,
        fun h => hu2P (by rw [h]; exact Walk.end_mem_support P.walk)⟩
    let Q₂ : PathPiece G :=
      ⟨u₂, v, Walk.cons hu2v Walk.nil, by simp [Walk.cons_isPath_iff, hu2v.ne], hu2v.ne⟩
    refine ⟨Q₁, Q₂, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro e he1 he2
      have he2' : e = s(u₂, v) := by simpa [Q₂] using he2
      subst he2'
      simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he1
      rcases he1 with h1 | h2 | h3
      · rcases sym2_eq_iff_s3.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact hvu1.ne h
        · exact hu1u2.ne.symm h
      · rcases sym2_eq_iff_s3.mp h2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact hu1u2.ne.symm h
        · exact hvu1.ne h
      · exact hu2P (Walk.mem_support_of_mem_edges h3 (by simp))
    · ext e; simp only [Q₁, Q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
        Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, hvf.symm, Sym2.eq_swap]
      tauto
  · by_cases hvs : v = P.snd
    · have hu1P : u₁ ∉ P.walk.support := hcond.resolve_right (fun h => h.2 hvs)
      let Q₁ : PathPiece G :=
        ⟨u₂, P.fst, Walk.cons hu1u2.symm (Walk.cons (hvs ▸ hvu1.symm) P.walk.reverse),
          (Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr
            ⟨P.isPath.reverse, by simpa using hu1P⟩, by simp [hu1u2.ne.symm, hu2P]⟩,
          fun h => hu2P (by rw [h]; exact Walk.start_mem_support P.walk)⟩
      let Q₂ : PathPiece G :=
        ⟨u₂, v, Walk.cons hu2v Walk.nil, by simp [Walk.cons_isPath_iff, hu2v.ne], hu2v.ne⟩
      refine ⟨Q₁, Q₂, ?_, ?_⟩
      · rw [Set.disjoint_left]; intro e he1 he2
        have he2' : e = s(u₂, v) := by simpa [Q₂] using he2
        subst he2'
        simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he1
        rcases he1 with h1 | h2 | h3
        · rcases sym2_eq_iff_s3.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact hvu1.ne h
          · exact hu1u2.ne.symm h
        · rcases sym2_eq_iff_s3.mp h2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact hu1u2.ne.symm h
          · exact hvu1.ne h
        · rw [Walk.edges_reverse, List.mem_reverse] at h3
          exact hu2P (Walk.mem_support_of_mem_edges h3 (by simp))
      · ext e; simp only [Q₁, Q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
          Walk.edges_nil, Walk.edges_reverse, List.mem_cons, List.mem_reverse, List.not_mem_nil,
          or_false, Set.mem_insert_iff, Set.mem_singleton_iff, hvs.symm, Sym2.eq_swap]
        tauto
    · -- `v` is strictly internal to `P`! Split `P` directly at `v` into `PL` and `PR`.
      let wL := P.walk.takeUntil v hvP
      let wR := P.walk.dropUntil v hvP
      have hspec : wL.append wR = P.walk := Walk.take_spec P.walk hvP
      let PL : PathPiece G := ⟨P.fst, v, wL, P.isPath.takeUntil hvP, Ne.symm hvf⟩
      let PR : PathPiece G := ⟨v, P.snd, wR, P.isPath.dropUntil hvP, hvs⟩
      have hPLsub : PL.walk.support ⊆ P.walk.support := by
        intro x hx; rw [← hspec, Walk.mem_support_append_iff]; exact Or.inl hx
      have hPRsub : PR.walk.support ⊆ P.walk.support := by
        intro x hx; rw [← hspec, Walk.mem_support_append_iff]; exact Or.inr hx
      have hLR_disj : Disjoint PL.walk.toSubgraph.edgeSet PR.walk.toSubgraph.edgeSet := by
        rw [Set.disjoint_left]; intro e heL heR
        rw [Walk.mem_edges_toSubgraph] at heL heR
        have hnd : P.walk.edges.Nodup := P.isPath.edges_nodup
        rw [← hspec, Walk.edges_append, List.nodup_append] at hnd
        exact hnd.2.2 e heL e heR rfl
      have hLR_u : PL.walk.toSubgraph.edgeSet ∪ PR.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
        ext e; simp only [Set.mem_union, Walk.mem_edges_toSubgraph]
        rw [← hspec, Walk.edges_append, List.mem_append]
      -- Since `u₁ ≠ v` and `P.isPath`, `u₁` CANNOT lie in BOTH `PL` and `PR`!
      have hu1_not_both : u₁ ∉ PL.walk.support ∨ u₁ ∉ PR.walk.support := by
        by_contra hboth; push Not at hboth
        obtain ⟨hu1L, hu1R⟩ := hboth
        have hnd : P.walk.support.Nodup := P.isPath.support_nodup
        have h2_tail : u₁ ∈ wR.support.tail := by
          cases hdrop : wR.support with
          | nil => exact absurd (hdrop ▸ hu1R) List.not_mem_nil
          | cons hd tl =>
            have hhd : hd = v := by
              have := Walk.head_support wR
              simp [hdrop] at this; exact this
            change u₁ ∈ wR.support at hu1R
            rw [hdrop, List.mem_cons] at hu1R
            rcases hu1R with h_eq | htl
            · exact absurd (h_eq.trans hhd) hvu1.ne.symm
            · exact htl
        rw [← hspec, Walk.support_append, List.nodup_append] at hnd
        exact hnd.2.2 u₁ hu1L u₁ h2_tail rfl
      have hclose : ∀ (S1 S2 : PathPiece G),
          S1.snd = v → S2.fst = v →
          u₁ ∉ S1.walk.support → u₂ ∉ S1.walk.support → u₂ ∉ S2.walk.support →
          Disjoint S1.walk.toSubgraph.edgeSet S2.walk.toSubgraph.edgeSet →
          S1.walk.toSubgraph.edgeSet ∪ S2.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet →
          ∃ Q₁ Q₂ : PathPiece G,
            Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
            Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
              P.walk.toSubgraph.edgeSet ∪ {s(v, u₁), s(u₁, u₂), s(u₂, v)} := by
        intro S1 S2 hS1s hS2f hu1S1 hu2S1 hu2S2 hS12_disj hS12_u
        let Q₁ : PathPiece G :=
          ⟨u₂, S1.fst, Walk.cons hu1u2.symm (Walk.cons (hS1s ▸ hvu1.symm) S1.walk.reverse),
            (Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr
              ⟨S1.isPath.reverse, by simpa using hu1S1⟩, by simp [hu1u2.ne.symm, hu2S1]⟩,
            fun h => hu2S1 (by rw [h]; exact Walk.start_mem_support S1.walk)⟩
        let Q₂ : PathPiece G :=
          ⟨u₂, S2.snd, Walk.cons (hS2f ▸ hu2v) S2.walk,
            (Walk.cons_isPath_iff _ _).mpr ⟨S2.isPath, hu2S2⟩,
            fun h => hu2S2 (by rw [h]; exact Walk.end_mem_support S2.walk)⟩
        refine ⟨Q₁, Q₂, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro e he1 he2
          simp only [Q₁, Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_reverse,
            List.mem_cons, List.mem_reverse] at he1 he2
          rcases he1 with rfl | rfl | he1
          · rcases he2 with h | he2
            · rcases sym2_eq_iff_s3.mp h with ⟨_, h'⟩ | ⟨h', _⟩
              · exact hvu1.ne.symm (h'.trans hS2f)
              · exact hu2v.ne (h'.trans hS2f)
            · exact hu2S2 (Walk.mem_support_of_mem_edges he2 (by simp))
          · rcases he2 with h | he2
            · rcases sym2_eq_iff_s3.mp h with ⟨h', _⟩ | ⟨_, h'⟩
              · exact hu1u2.ne h'
              · exact hu2v.ne (h'.symm.trans hS1s)
            · have he2P : s(u₁, S1.snd) ∈ P.walk.toSubgraph.edgeSet := by
                rw [← hS12_u]; exact Or.inr (by simpa [Walk.mem_edges_toSubgraph] using he2)
              rw [hS1s] at he2P
              exact Set.disjoint_left.mp hdisj he2P (Or.inl Sym2.eq_swap)
          · rcases he2 with rfl | he2
            · exact hu2S1 (Walk.mem_support_of_mem_edges he1 (by simp))
            · exact Set.disjoint_left.mp hS12_disj
                (by simpa [Walk.mem_edges_toSubgraph] using he1)
                (by simpa [Walk.mem_edges_toSubgraph] using he2)
        · rw [← hS12_u]; ext e
          simp only [Q₁, Q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
            Walk.edges_reverse, List.mem_cons, List.mem_reverse, Set.mem_insert_iff,
            Set.mem_singleton_iff, hS1s, hS2f, Sym2.eq_swap]
          tauto
      have hu2L : u₂ ∉ PL.walk.support := fun h => hu2P (hPLsub h)
      have hu2R : u₂ ∉ PR.walk.support := fun h => hu2P (hPRsub h)
      rcases hu1_not_both with hu1L | hu1R
      · exact hclose PL PR rfl rfl hu1L hu2L hu2R hLR_disj hLR_u
      · let PR_rev : PathPiece G := ⟨PR.snd, PR.fst, PR.walk.reverse, PR.isPath.reverse, PR.ne_ends.symm⟩
        let PL_rev : PathPiece G := ⟨PL.snd, PL.fst, PL.walk.reverse, PL.isPath.reverse, PL.ne_ends.symm⟩
        have hPR_rev_e : PR_rev.walk.toSubgraph.edgeSet = PR.walk.toSubgraph.edgeSet := by
          ext e; simp [PR_rev]
        have hPL_rev_e : PL_rev.walk.toSubgraph.edgeSet = PL.walk.toSubgraph.edgeSet := by
          ext e; simp [PL_rev]
        exact hclose PR_rev PL_rev rfl rfl
          (by simpa [PR_rev] using hu1R) (by simpa [PR_rev] using hu2R)
          (by simpa [PL_rev] using hu2L)
          (by rw [hPR_rev_e, hPL_rev_e]; exact hLR_disj.symm)
          (by rw [hPR_rev_e, hPL_rev_e, Set.union_comm]; exact hLR_u)

open scoped Classical in
private lemma piece_inc_le_s3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (z : V) :
    (Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)).card ≤
      if z = P.fst ∨ z = P.snd then 1 else 2 := by
  have hwalk_le : ∀ {a b : V} (p : G.Walk a b), p.IsPath →
      p.edges.countP (fun e => decide (z ∈ e)) ≤ if z = a ∨ z = b then 1 else 2 := by
    intro a b p hp
    induction p with
    | nil => simp
    | @cons x y b hxy q ih =>
      have hq_path : q.IsPath := ((Walk.cons_isPath_iff hxy q).mp hp).1
      have hx_notq : x ∉ q.support := ((Walk.cons_isPath_iff hxy q).mp hp).2
      have hih := ih hq_path
      rw [Walk.edges_cons, List.countP_cons]
      by_cases hzx : z = x
      · subst hzx
        have hz_not_q : q.edges.countP (fun e => decide (z ∈ e)) = 0 := by
          rw [List.countP_eq_zero]
          intro e he; simp only [decide_eq_true_eq]
          intro hze; exact hx_notq (Walk.mem_support_of_mem_edges he hze)
        rw [hz_not_q]; simp
      · by_cases hzy : z = y
        · subst hzy
          have h1 : decide (z ∈ s(x, z)) = true := by simp
          rw [h1]; simp only [↓reduceIte]
          rw [if_pos (Or.inl rfl)] at hih
          by_cases hzb : z = b
          · subst hzb
            cases q with
            | nil => simp
            | cons h _ =>
              have hnd := hq_path.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnd
              exact absurd (Walk.end_mem_support _) hnd.1
          · rw [if_neg (by rintro (h | h); exact hzx h; exact hzb h)]; omega
        · have h0 : decide (z ∈ s(x, y)) = false := by simp [Sym2.mem_iff, hzx, hzy]
          rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases hzb : z = b
          · rw [if_pos (Or.inr hzb)] at hih; rw [if_pos (Or.inr hzb)]; exact hih
          · rw [if_neg (by rintro (h | h); exact hzy h; exact hzb h)] at hih
            rw [if_neg (by rintro (h | h); exact hzx h; exact hzb h)]; exact hih
  have hcount := hwalk_le P.walk P.isPath
  have hcard_le : (Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)).card ≤
      P.walk.edges.countP (fun e => decide (z ∈ e)) := by
    have hinj : Set.InjOn (fun y : V => s(z, y))
        (Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)) := by
      intro y₁ _ y₂ _ heq
      rcases sym2_eq_iff_s3.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    rw [← Finset.card_image_of_injOn hinj]
    have hsub_e : ((Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)).image
        (fun y => s(z, y))) ⊆ (P.walk.edges.filter (fun e => decide (z ∈ e))).toFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨by simpa [Walk.mem_edges_toSubgraph] using (Finset.mem_filter.mp hy).2, by simp⟩
    exact (Finset.card_le_card hsub_e).trans (by
      rw [List.countP_eq_length_filter]; exact List.toFinset_card_le _)
  omega

open scoped Classical in
private lemma piece_internal_ge2_s3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (z : V) (hz : z ∈ P.walk.support) (hzf : z ≠ P.fst) (hzs : z ≠ P.snd) :
    2 ≤ (Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet)).card := by
  have hwalk_ge2 : ∀ {a b : V} (p : G.Walk a b), p.IsPath →
      z ∈ p.support → z ≠ a → z ≠ b →
      ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ s(z, y₁) ∈ p.edges ∧ s(z, y₂) ∈ p.edges := by
    intro a b p hp hzp hza hzb
    induction p with
    | nil => simp at hzp; exact absurd hzp hza
    | @cons x y b hxy q ih =>
      have hq_path : q.IsPath := ((Walk.cons_isPath_iff hxy q).mp hp).1
      have hx_notq : x ∉ q.support := ((Walk.cons_isPath_iff hxy q).mp hp).2
      rw [Walk.support_cons, List.mem_cons] at hzp
      rcases hzp with rfl | hzq
      · exact absurd rfl hza
      · by_cases hzy : z = y
        · subst hzy
          cases q with
          | nil => exact absurd rfl hzb
          | @cons _ w' _ hzw' q' =>
            have hxw' : x ≠ w' := fun h => hx_notq (by
              rw [Walk.support_cons, h]; exact List.mem_cons_of_mem z (Walk.start_mem_support q'))
            refine ⟨x, w', hxw', ?_, ?_⟩
            · rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self ..
            · rw [Walk.edges_cons, Walk.edges_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · obtain ⟨y₁, y₂, hne, h1, h2⟩ := ih hq_path hzq hzy hzb
          exact ⟨y₁, y₂, hne, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  obtain ⟨y₁, y₂, hne, h1, h2⟩ := hwalk_ge2 P.walk P.isPath hz hzf hzs
  have hsub : ({y₁, y₂} : Finset V) ⊆ Finset.univ.filter (fun y : V => s(z, y) ∈ P.walk.toSubgraph.edgeSet) := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases hy with rfl | rfl <;> simpa [Walk.mem_edges_toSubgraph]
  have hle := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hle

open scoped Classical in
private lemma countP_support_le1_s3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L_sub : List (PathPiece G)} (hL_disj : PairwiseEdgeDisj L_sub)
    {u₀ c₁' c₂' : V} (hc12' : c₁' ≠ c₂') (hEnd0 : endCount L_sub u₀ = 0)
    (hNbrs : ∀ y : V, s(u₀, y) ∈ edgeUnion L_sub → y = c₁' ∨ y = c₂') :
    L_sub.countP (fun P => decide (u₀ ∈ P.walk.support)) ≤ 1 := by
  by_contra hge2
  have h2 : 2 ≤ L_sub.countP (fun P => decide (u₀ ∈ P.walk.support)) := by omega
  have hex2 : ∀ (M : List (PathPiece G)), PairwiseEdgeDisj M →
      2 ≤ M.countP (fun P => decide (u₀ ∈ P.walk.support)) →
      ∃ P₁ P₂ : PathPiece G, P₁ ∈ M ∧ P₂ ∈ M ∧
        Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
        u₀ ∈ P₁.walk.support ∧ u₀ ∈ P₂.walk.support := by
    intro M hMd hM2
    induction M with
    | nil => simp at hM2
    | cons Q rest ih =>
      rw [List.countP_cons] at hM2
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hMd
      by_cases hQ : u₀ ∈ Q.walk.support
      · rw [if_pos (by simp [hQ])] at hM2
        have hpos : 0 < rest.countP (fun P => decide (u₀ ∈ P.walk.support)) := by omega
        obtain ⟨P₂, hP₂r, hP₂u⟩ := List.countP_pos_iff.mp hpos
        exact ⟨Q, P₂, List.mem_cons_self .., List.mem_cons_of_mem _ hP₂r,
          hMd.1 P₂ hP₂r, hQ, by simpa using hP₂u⟩
      · rw [if_neg (by simp [hQ])] at hM2
        obtain ⟨P₁, P₂, h1, h2', hd, hu1, hu2⟩ := ih hMd.2 (by omega)
        exact ⟨P₁, P₂, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2', hd, hu1, hu2⟩
  obtain ⟨P₁, P₂, hP₁, hP₂, hdisj12, hu1, hu2⟩ := hex2 L_sub hL_disj h2
  have hne_end : ∀ P ∈ L_sub, u₀ ≠ P.fst ∧ u₀ ≠ P.snd := by
    have hgen : ∀ (M : List (PathPiece G)), endCount M u₀ = 0 →
        ∀ P ∈ M, u₀ ≠ P.fst ∧ u₀ ≠ P.snd := by
      intro M hM0 P hP
      induction M with
      | nil => exact absurd hP List.not_mem_nil
      | cons Q rest ih =>
        rw [endCount_cons] at hM0
        rcases List.mem_cons.mp hP with rfl | hPr
        · constructor <;> intro heq <;> subst heq <;> simp at hM0
        · exact ih (by omega) hPr
    exact hgen L_sub hEnd0
  let S₁ := Finset.univ.filter (fun y : V => s(u₀, y) ∈ P₁.walk.toSubgraph.edgeSet)
  let S₂ := Finset.univ.filter (fun y : V => s(u₀, y) ∈ P₂.walk.toSubgraph.edgeSet)
  have hS1_ge2 : 2 ≤ S₁.card := piece_internal_ge2_s3 P₁ u₀ hu1 (hne_end P₁ hP₁).1 (hne_end P₁ hP₁).2
  have hS2_ge2 : 2 ≤ S₂.card := piece_internal_ge2_s3 P₂ u₀ hu2 (hne_end P₂ hP₂).1 (hne_end P₂ hP₂).2
  have hS12_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun y hy1 hy2 =>
    Set.disjoint_left.mp hdisj12 (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
  have hS12_sub : S₁ ∪ S₂ ⊆ {c₁', c₂'} := by
    intro y hy
    have hmem : s(u₀, y) ∈ edgeUnion L_sub := by
      rcases Finset.mem_union.mp hy with h | h
      · exact Set.mem_iUnion₂.mpr ⟨P₁, hP₁, (Finset.mem_filter.mp h).2⟩
      · exact Set.mem_iUnion₂.mpr ⟨P₂, hP₂, (Finset.mem_filter.mp h).2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact hNbrs y hmem
  have hcard := Finset.card_le_card hS12_sub
  rw [Finset.card_union_of_disjoint hS12_disj, Finset.card_pair hc12'] at hcard; omega

/-- **Zero-Exception `C4` Triangle-Splice Lift (`bp_C4_C3_splice_lift`):**
When `u₁(4) ~ u₂(4)` share `v` with `N(u₁) = {u₂, a₁, a₂, v}`, `N(u₂) = {u₁, b₁, b₂, v}`,
`¬ G.Adj a₁ a₂`, `¬ G.Adj b₁ b₂`, `s(a₁, a₂) ≠ s(b₁, b₂)`, and `4 ≤ (G.neighborFinset v \ {u₁, u₂}).card`,
ANY path decomposition `L'` of `bpC4_4w4Graph G u₁ u₂ a₁ a₂ b₁ b₂ ha12 hb12` lifts to `G`
with `L.length = L'.length + 1`! -/
theorem bp_C4_C3_splice_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v a₁ a₂ b₁ b₂ : V} (hu12_adj : G.Adj u₁ u₂)
    (hd1 : G.degree u₁ = 4) (hd2 : G.degree u₂ = 4)
    (hN1 : G.neighborFinset u₁ = {u₂, a₁, a₂, v})
    (hN2 : G.neighborFinset u₂ = {u₁, b₁, b₂, v})
    (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
    (hna : ¬ G.Adj a₁ a₂) (hnb : ¬ G.Adj b₁ b₂)
    (he12 : s(a₁, a₂) ≠ s(b₁, b₂))
    (hv_deg4 : 4 ≤ (G.neighborFinset v \ {u₁, u₂}).card)
    {L' : List (PathPiece (bpC4_4w4Graph G u₁ u₂ a₁ a₂ b₁ b₂ ha12 hb12))}
    (hdec : IsPathListDecomp (bpC4_4w4Graph G u₁ u₂ a₁ a₂ b₁ b₂ ha12 hb12) L') :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
  classical
  have hN1_card : ({u₂, a₁, a₂, v} : Finset V).card = 4 := by
    rw [← hN1, G.card_neighborFinset_eq_degree, hd1]
  have hN2_card : ({u₁, b₁, b₂, v} : Finset V).card = 4 := by
    rw [← hN2, G.card_neighborFinset_eq_degree, hd2]
  have ⟨hu2a1, hu2a2, hu2v, _, ha1v, ha2v⟩ := card_four_distinct_s3 hN1_card
  have ⟨hu1b1, hu1b2, hu1v, _, hb1v, hb2v⟩ := card_four_distinct_s3 hN2_card
  have hu1a1 : G.Adj u₁ a₁ := (mem_neighborFinset G u₁ a₁).mp (hN1 ▸ by simp)
  have hu1a2 : G.Adj u₁ a₂ := (mem_neighborFinset G u₁ a₂).mp (hN1 ▸ by simp)
  have hu1v_adj : G.Adj u₁ v := (mem_neighborFinset G u₁ v).mp (hN1 ▸ by simp)
  have hu2b1 : G.Adj u₂ b₁ := (mem_neighborFinset G u₂ b₁).mp (hN2 ▸ by simp)
  have hu2b2 : G.Adj u₂ b₂ := (mem_neighborFinset G u₂ b₂).mp (hN2 ▸ by simp)
  have hu2v_adj : G.Adj u₂ v := (mem_neighborFinset G u₂ v).mp (hN2 ▸ by simp)
  have ha1_ne : a₁ ≠ u₁ ∧ a₁ ≠ u₂ := ⟨hu1a1.ne.symm, hu2a1.symm⟩
  have ha2_ne : a₂ ≠ u₁ ∧ a₂ ≠ u₂ := ⟨hu1a2.ne.symm, hu2a2.symm⟩
  have hb1_ne : b₁ ≠ u₁ ∧ b₁ ≠ u₂ := ⟨hu1b1.symm, hu2b1.ne.symm⟩
  have hb2_ne : b₂ ≠ u₁ ∧ b₂ ≠ u₂ := ⟨hu1b2.symm, hu2b2.ne.symm⟩
  obtain ⟨L_sub, hL_len, hL_disj, hL_union, _, hL_u1, hL_u2⟩ :=
    double_subdivide_pathList hu12_adj.ne hu1a1 hu1a2 hu2b1 hu2b2 ha12 hb12 he12
      ha1_ne ha2_ne hb1_ne hb2_ne
      (bpC4_4w4Graph G u₁ u₂ a₁ a₂ b₁ b₂ ha12 hb12) (fun _ _ => Iff.rfl) hdec
  -- Step 1: `edgeUnion L_sub = G.edgeSet \ {s(v, u₁), s(u₁, u₂), s(u₂, v)}`!
  have hL_exact : edgeUnion L_sub = G.edgeSet \ {s(v, u₁), s(u₁, u₂), s(u₂, v)} := by
    rw [hL_union]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨⟨hxyG, hno⟩, _⟩ | h | h | h | h)
        · refine ⟨hxyG, ?_⟩
          rintro (h' | h' | h')
          · exact hno (Or.inl (by rw [h']; simp))
          · exact hno (Or.inl (by rw [h']; simp))
          · exact hno (Or.inr (by rw [h']; simp))
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1a1.symm; exact hu1a1, ?_⟩
          rw [h]; rintro (h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ha1v h1
          · exact ha1_ne.1 h1
          · exact ha1_ne.1 h1
          · exact ha1_ne.2 h1
          · exact ha1_ne.2 h1
          · exact hu12_adj.ne h2
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1a2; exact hu1a2.symm, ?_⟩
          rw [h]; rintro (h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hu1v h1
          · exact ha2v h2
          · exact ha2_ne.2 h2
          · exact hu12_adj.ne h1
          · exact hu12_adj.ne h1
          · exact hu1v h1
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2b1.symm; exact hu2b1, ?_⟩
          rw [h]; rintro (h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hu12_adj.ne.symm h2
          · exact hb1_ne.1 h1
          · exact hb1_ne.1 h1
          · exact hu12_adj.ne.symm h2
          · exact hb1_ne.2 h1
          · exact hb1v h1
        · refine ⟨by rcases sym2_eq_iff_s3.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu2b2; exact hu2b2.symm, ?_⟩
          rw [h]; rintro (h' | h' | h') <;> rcases sym2_eq_iff_s3.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hu2v h1
          · exact hu12_adj.ne.symm h1
          · exact hu12_adj.ne.symm h1
          · exact hb2_ne.1 h2
          · exact hb2v h2
          · exact hu2v h1
      · rintro ⟨hxyG, hnotT⟩
        by_cases hx1 : x = u₁
        · subst x
          have hy := hN1 ▸ (mem_neighborFinset G u₁ y).mpr hxyG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact absurd (Or.inr (Or.inl rfl)) hnotT
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Or.inl Sym2.eq_swap) hnotT
        · by_cases hy1 : y = u₁
          · subst y
            have hx := hN1 ▸ (mem_neighborFinset G u₁ x).mpr hxyG.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hnotT
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact absurd (Or.inl rfl) hnotT
          · by_cases hx2 : x = u₂
            · subst x
              have hy := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hxyG
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact absurd rfl hy1
              · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · exact absurd (Or.inr (Or.inr rfl)) hnotT
            · by_cases hy2 : y = u₂
              · subst y
                have hx := hN2 ▸ (mem_neighborFinset G u₂ x).mpr hxyG.symm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact absurd rfl hx1
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                · exact absurd (Or.inr (Or.inr Sym2.eq_swap)) hnotT
              · refine Or.inl ⟨⟨hxyG, ?_⟩, ?_⟩
                · rintro (h | h) <;> rcases Sym2.mem_iff.mp h with rfl | rfl
                  exact hx1 rfl; exact hy1 rfl; exact hx2 rfl; exact hy2 rfl
                · rintro (heq | heq)
                  · rcases sym2_eq_iff_s3.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    exact hna hxyG; exact hna hxyG.symm
                  · rcases sym2_eq_iff_s3.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    exact hnb hxyG; exact hnb hxyG.symm
  -- Step 2 & 3: At most ONE piece in `L_sub` contains `u₁`, and at most ONE contains `u₂`!
  have hu1_le1 : L_sub.countP (fun P => decide (u₁ ∈ P.walk.support)) ≤ 1 := by
    refine countP_support_le1_s3 hL_disj ha12 hL_u1 ?_
    intro y hy; rw [hL_exact] at hy
    have hyN := hN1 ▸ (mem_neighborFinset G u₁ y).mpr hy.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
    rcases hyN with rfl | rfl | rfl | rfl
    · exact absurd (Or.inr (Or.inl rfl)) hy.2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Or.inl Sym2.eq_swap) hy.2
  have hu2_le1 : L_sub.countP (fun P => decide (u₂ ∈ P.walk.support)) ≤ 1 := by
    refine countP_support_le1_s3 hL_disj hb12 hL_u2 ?_
    intro y hy; rw [hL_exact] at hy
    have hyN := hN2 ▸ (mem_neighborFinset G u₂ y).mpr hy.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
    rcases hyN with rfl | rfl | rfl | rfl
    · exact absurd (Or.inr (Or.inl Sym2.eq_swap)) hy.2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Or.inr (Or.inr rfl)) hy.2
  -- Step 4: Find `P ∈ L_sub` touching `v` satisfying the splice condition (for `(u₁, u₂)` OR `(u₂, u₁)`)!
  have hex_good : ∃ (A B : List (PathPiece G)) (P : PathPiece G),
      L_sub = A ++ P :: B ∧ v ∈ P.walk.support ∧
      ((u₂ ∉ P.walk.support ∧ (u₁ ∉ P.walk.support ∨ (v ≠ P.fst ∧ v ≠ P.snd))) ∨
       (u₁ ∉ P.walk.support ∧ (u₂ ∉ P.walk.support ∨ (v ≠ P.fst ∧ v ≠ P.snd)))) := by
    by_contra hno
    have hbad : ∀ P ∈ L_sub, v ∈ P.walk.support →
        (u₁ ∈ P.walk.support ∨ u₂ ∈ P.walk.support) ∧
        (Finset.univ.filter (fun y : V => s(v, y) ∈ P.walk.toSubgraph.edgeSet)).card ≤
          (if u₁ ∈ P.walk.support then 1 else 0) + (if u₂ ∈ P.walk.support then 1 else 0) := by
      intro P hP hvP
      have hnot : ¬ ((u₂ ∉ P.walk.support ∧ (u₁ ∉ P.walk.support ∨ (v ≠ P.fst ∧ v ≠ P.snd))) ∨
          (u₁ ∉ P.walk.support ∧ (u₂ ∉ P.walk.support ∨ (v ≠ P.fst ∧ v ≠ P.snd)))) := by
        intro hg; obtain ⟨A, B, hEq⟩ := List.append_of_mem hP
        exact hno ⟨A, B, P, hEq, hvP, hg⟩
      have hinc := piece_inc_le_s3 P v
      by_cases h1 : u₁ ∈ P.walk.support <;> by_cases h2 : u₂ ∈ P.walk.support
      · refine ⟨Or.inl h1, ?_⟩; simp only [h1, h2, ↓reduceIte]; split_ifs at hinc <;> omega
      · refine ⟨Or.inl h1, ?_⟩
        have hend : v = P.fst ∨ v = P.snd := by
          by_contra hne; push Not at hne; exact hnot (Or.inl ⟨h2, Or.inr hne⟩)
        rw [if_pos hend] at hinc; simp only [h1, h2, ↓reduceIte, add_zero]; exact hinc
      · refine ⟨Or.inr h2, ?_⟩
        have hend : v = P.fst ∨ v = P.snd := by
          by_contra hne; push Not at hne; exact hnot (Or.inr ⟨h1, Or.inr hne⟩)
        rw [if_pos hend] at hinc; simp only [h1, h2, ↓reduceIte, zero_add]; exact hinc
      · exact absurd (Or.inl ⟨h2, Or.inl h1⟩) hnot
    -- Now sum `card` over `L_sub.toFinset`!
    let V_nbrs := G.neighborFinset v \ {u₁, u₂}
    have hV_sub : V_nbrs ⊆ L_sub.toFinset.biUnion (fun P =>
        Finset.univ.filter (fun y : V => s(v, y) ∈ P.walk.toSubgraph.edgeSet)) := by
      intro y hy
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      have hmem : s(v, y) ∈ edgeUnion L_sub := by
        rw [hL_exact]; refine ⟨hy.1, ?_⟩
        rintro (h | h | h) <;> rcases sym2_eq_iff_s3.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hy.2 (Or.inl h2)
        · exact hu1v.symm h1
        · exact hu1v.symm h1
        · exact hu2v.symm h1
        · exact hu2v.symm h1
        · exact hy.2 (Or.inr h2)
      obtain ⟨P, hP, heP⟩ := Set.mem_iUnion₂.mp hmem
      exact Finset.mem_biUnion.mpr ⟨P, List.mem_toFinset.mpr hP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heP⟩⟩
    have hsum_bound : V_nbrs.card ≤
        L_sub.countP (fun P => decide (u₁ ∈ P.walk.support)) +
        L_sub.countP (fun P => decide (u₂ ∈ P.walk.support)) := by
      have h1 : V_nbrs.card ≤ L_sub.toFinset.sum (fun P =>
          (if u₁ ∈ P.walk.support then 1 else 0) + (if u₂ ∈ P.walk.support then 1 else 0)) := by
        refine (Finset.card_le_card hV_sub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun P hP => ?_
        by_cases hvP : v ∈ P.walk.support
        · exact (hbad P (List.mem_toFinset.mp hP) hvP).2
        · have hemp : Finset.univ.filter (fun y : V => s(v, y) ∈ P.walk.toSubgraph.edgeSet) = ∅ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro he; exact hvP (Walk.mem_support_of_mem_edges (by simpa [Walk.mem_edges_toSubgraph] using he) (by simp))
          rw [hemp, Finset.card_empty]; omega
      have h2 : L_sub.toFinset.sum (fun P => (if u₁ ∈ P.walk.support then 1 else 0)) ≤
          L_sub.countP (fun P => decide (u₁ ∈ P.walk.support)) := by
        rw [Finset.sum_boole, Nat.cast_id, List.countP_eq_length_filter]
        refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
        intro P hP; rw [Finset.mem_filter] at hP
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hP.1, by simp [hP.2]⟩)
      have h3 : L_sub.toFinset.sum (fun P => (if u₂ ∈ P.walk.support then 1 else 0)) ≤
          L_sub.countP (fun P => decide (u₂ ∈ P.walk.support)) := by
        rw [Finset.sum_boole, Nat.cast_id, List.countP_eq_length_filter]
        refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
        intro P hP; rw [Finset.mem_filter] at hP
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hP.1, by simp [hP.2]⟩)
      rw [Finset.sum_add_distrib] at h1; omega
    have hv4 : 4 ≤ V_nbrs.card := hv_deg4
    omega
  -- Step 5: Splice the triangle `{s(v, u₁), s(u₁, u₂), s(u₂, v)}` into `P`!
  obtain ⟨A, B, P, hL_eq, hvP, hcase⟩ := hex_good
  have hP_disj : Disjoint P.walk.toSubgraph.edgeSet {s(v, u₁), s(u₁, u₂), s(u₂, v)} := by
    rw [Set.disjoint_left]; intro e heP heT
    have hmem : e ∈ edgeUnion L_sub :=
      Set.mem_iUnion₂.mpr ⟨P, hL_eq ▸ List.mem_append_right A (List.mem_cons_self ..), heP⟩
    rw [hL_exact] at hmem; exact hmem.2 heT
  have hex_Q12 : ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ {s(v, u₁), s(u₁, u₂), s(u₂, v)} := by
    rcases hcase with ⟨hu2P, hc⟩ | ⟨hu1P, hc⟩
    · exact splice_C3_into_path_avoiding_one hu1v_adj.symm hu12_adj hu2v_adj P hvP hu2P hc hP_disj
    · have hT_eq : ({s(v, u₂), s(u₂, u₁), s(u₁, v)} : Set (Sym2 V)) = {s(v, u₁), s(u₁, u₂), s(u₂, v)} := by
        ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_swap]; tauto
      obtain ⟨Q₁, Q₂, hd, hu⟩ :=
        splice_C3_into_path_avoiding_one hu2v_adj.symm hu12_adj.symm hu1v_adj P hvP hu1P hc
          (hT_eq.symm ▸ hP_disj)
      exact ⟨Q₁, Q₂, hd, by rwa [hT_eq] at hu⟩
  obtain ⟨Q₁, Q₂, hQ12_disj, hQ12_u⟩ := hex_Q12
  let L_rest := A ++ B
  have hL_rest_pw : PairwiseEdgeDisj L_rest := by
    rw [hL_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hL_disj
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hL_disj.1, hL_disj.2.1.2, fun X hX Y hY => hL_disj.2.2 X hX Y (List.mem_cons_of_mem _ hY)⟩
  have hQ_disj_rest : ∀ X ∈ L_rest,
      Disjoint Q₁.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet ∧
      Disjoint Q₂.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
    intro X hX
    have hX_disj_P : Disjoint P.walk.toSubgraph.edgeSet X.walk.toSubgraph.edgeSet := by
      rw [hL_eq, PairwiseEdgeDisj, List.pairwise_append, List.pairwise_cons] at hL_disj
      rcases List.mem_append.mp hX with hXA | hXB
      · exact (hL_disj.2.2 X hXA P (List.mem_cons_self ..)).symm
      · exact hL_disj.2.1.1 X hXB
    have hX_disj_T : Disjoint ({s(v, u₁), s(u₁, u₂), s(u₂, v)} : Set (Sym2 V)) X.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e heT heX
      have hmem : e ∈ edgeUnion L_sub := by
        refine Set.mem_iUnion₂.mpr ⟨X, ?_, heX⟩
        rw [hL_eq]
        rcases List.mem_append.mp hX with hXA | hXB
        · exact List.mem_append_left _ hXA
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hXB)
      rw [hL_exact] at hmem; exact hmem.2 heT
    exact Set.disjoint_union_left.mp (by rw [hQ12_u, Set.disjoint_union_left]; exact ⟨hX_disj_P, hX_disj_T⟩)
  refine ⟨Q₁ :: Q₂ :: L_rest, ⟨?_, ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun X hX => ?_, fun X hX => (hQ_disj_rest X hX).2, hL_rest_pw⟩
    rcases List.mem_cons.mp hX with rfl | hXr
    · exact hQ12_disj
    · exact (hQ_disj_rest X hXr).1
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hQ12_u]
    have hL_split : edgeUnion L_sub = P.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
      rw [hL_eq, C5BlockReduction.edgeUnion_append, edgeUnion_cons, C5BlockReduction.edgeUnion_append,
        Set.union_left_comm]
    have h1 : P.walk.toSubgraph.edgeSet ∪ {s(v, u₁), s(u₁, u₂), s(u₂, v)} ∪ edgeUnion L_rest =
        edgeUnion L_sub ∪ {s(v, u₁), s(u₁, u₂), s(u₂, v)} := by
      rw [hL_split, Set.union_right_comm]
    rw [h1, hL_exact]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, _⟩ | rfl | rfl | rfl)
      · exact h
      · exact hu1v_adj.symm
      · exact hu12_adj
      · exact hu2v_adj
    · intro hG; by_cases h : e = s(v, u₁) ∨ e = s(u₁, u₂) ∨ e = s(u₂, v)
      · exact Or.inr h
      · exact Or.inl ⟨hG, h⟩
  · have hlen := congrArg List.length hL_eq
    simp only [List.length_append, List.length_cons, L_rest] at hlen ⊢
    omega


/- ============================================================================
   SECTION 4: Generalized Ordered-Matching Engine & Shortest-Cycle Dichotomy
   ============================================================================ -/

/- ### Part 4A: `IsOrderMatchReducible` & Unconditional ALL-`Δ` Clean Gallai / `StrongBP` / Erdős #583 -/

/-- A graph `F` is **ordered-matching reducible** if every induced subgraph `F[S]` containing an
edge admits a nonempty vertex-disjoint matching `M` inside `S` whose left endpoints have all their
`S`-neighbors inside `V(M)` and have no backwards edges `(M[i]).1 ~ (M[j]).2` (`j < i`). -/
def IsOrderMatchReducible {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (∃ a ∈ S, ∃ b ∈ S, F.Adj a b) →
    ∃ M : List (V × V),
      M ≠ [] ∧
      IsDisjMatching F M ∧
      (∀ q ∈ M, q.1 ∈ S ∧ q.2 ∈ S) ∧
      (∀ q ∈ M, ∀ w ∈ S, F.Adj q.1 w → ∃ r ∈ M, w = r.1 ∨ w = r.2) ∧
      (∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
        j < i → ¬ F.Adj (M[i]).1 (M[j]).2)

/-- `IsOrderMatchReducible` strictly generalizes `C1OrderedEvenMatching.IsDeg2Reducible`! -/
theorem isOrderMatchReducible_of_isDeg2Reducible {V : Type*} (F : SimpleGraph V)
    (hred : C1OrderedEvenMatching.IsDeg2Reducible F) :
    IsOrderMatchReducible F := by
  intro S hS_edge
  rcases hred S hS_edge with
    ⟨b, hb, a, ha, hba, huniq⟩ |
    ⟨x₁, hx₁, x₂, hx₂, u, hu, w, hw, h12, h1u, h2w, hux₂, hwx₁, huw, hd1, hd2⟩
  · refine ⟨[(b, a)], by simp, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; exact hba,
        fun i j hi hj hij => by simp at hi hj; omega⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]; exact ⟨hb, ha⟩
    · intro q hq z hz hqz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq] at hqz
      exact ⟨(b, a), by simp, Or.inr (huniq z hz hqz)⟩
    · intro j i hj hi hji; simp at hj hi; omega
  · refine ⟨[(x₁, u), (x₂, w)], by simp, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun q hq => ?_, fun i j hi hj hij => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl; exact h1u; exact h2w
      · have hi2 : i < 2 := by simpa using hi
        have hj2 : j < 2 := by simpa using hj
        have h1 : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h12.ne, hwx₁.symm, hux₂, huw⟩
        · exact ⟨h12.ne.symm, hux₂.symm, hwx₁, huw.symm⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact ⟨hx₁, hu⟩; exact ⟨hx₂, hw⟩
    · intro q hq z hz hqz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rcases hd1 z hz hqz with h1 | h2
        · exact ⟨(x₂, w), by simp, Or.inl h1⟩
        · exact ⟨(x₁, u), by simp, Or.inr h2⟩
      · rcases hd2 z hz hqz with h1 | h2
        · exact ⟨(x₁, u), by simp, Or.inl h1⟩
        · exact ⟨(x₂, w), by simp, Or.inr h2⟩
    · intro j i hj hi hji
      have hi2 : i < 2 := by simpa using hi
      have hj2 : j < 2 := by simpa using hj
      have h0 : j = 0 := by omega
      have h1 : i = 1 := by omega
      subst h0; subst h1
      intro hadj
      rcases hd2 u hu hadj with hux1 | huw'
      · exact h1u.ne hux1.symm
      · exact huw huw'

private lemma degree_pos_of_adj_s4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr h⟩

/-- Deleting a vertex-disjoint matching `M` inside `evenVerts G` preserves `IsOrderMatchReducible`
on `evenSubgraph (delEdges G (matchingEdgeSet M))`! -/
private lemma isOrderMatchReducible_delEdges_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : List (V × V)) (hM : IsDisjMatching G M)
    (heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2))
    (hred : IsOrderMatchReducible (evenSubgraph G))
    [DecidableRel (delEdges G (matchingEdgeSet M)).Adj] :
    IsOrderMatchReducible (evenSubgraph (delEdges G (matchingEdgeSet M))) := by
  let G' := delEdges G (matchingEdgeSet M)
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  have hodd_in : ∀ q ∈ M, Odd (G'.degree q.1) ∧ Odd (G'.degree q.2) := by
    intro q hq
    have h1 : G'.degree q.1 + 1 = G.degree q.1 := (hdeg_in q hq).1
    have h2 : G'.degree q.2 + 1 = G.degree q.2 := (hdeg_in q hq).2
    have hp1 := degree_pos_of_adj_s4 (hM.1 q hq)
    have hp2 := degree_pos_of_adj_s4 (hM.1 q hq).symm
    rcases (heven_in q hq).1 with ⟨k1, hk1⟩
    rcases (heven_in q hq).2 with ⟨k2, hk2⟩
    exact ⟨⟨k1 - 1, by omega⟩, ⟨k2 - 1, by omega⟩⟩
  have hev_out : ∀ v : V, Even (G'.degree v) → (∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2) ∧ Even (G.degree v) := by
    intro v hv
    have hout : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := fun q hq =>
      ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr (hodd_in q hq).1) hv,
       fun h => by subst h; exact (Nat.not_even_iff_odd.mpr (hodd_in q hq).2) hv⟩
    have hrel : G'.degree v = G.degree v := hdeg_out v hout
    exact ⟨hout, by rwa [← hrel]⟩
  intro S hS_edge
  let S' := S.filter (fun v : V => Even (G'.degree v))
  have hadj_iff : ∀ u ∈ S', ∀ v ∈ S', (evenSubgraph G').Adj u v ↔ (evenSubgraph G).Adj u v := by
    intro u hu v hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    obtain ⟨hu_out, hu_G⟩ := hev_out u hu'
    obtain ⟨hv_out, hv_G⟩ := hev_out v hv'
    constructor
    · rintro ⟨huv', _, _⟩; exact ⟨huv'.1, hu_G, hv_G⟩
    · rintro ⟨huv, _, _⟩
      refine ⟨⟨huv, ?_⟩, hu', hv'⟩
      rintro ⟨q, hq, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hu_out q hq).1 h1
      · exact (hu_out q hq).2 h1
  have hS'_edge : ∃ a ∈ S', ∃ b ∈ S', (evenSubgraph G).Adj a b := by
    rcases hS_edge with ⟨a, ha, b, hb, hab⟩
    have ha' : a ∈ S' := Finset.mem_filter.mpr ⟨ha, hab.2.1⟩
    have hb' : b ∈ S' := Finset.mem_filter.mpr ⟨hb, hab.2.2⟩
    exact ⟨a, ha', b, hb', (hadj_iff a ha' b hb').mp hab⟩
  obtain ⟨M', hM'_ne, hM'_disj, hM'_in, hM'_nbr, hM'_ord⟩ := hred S' hS'_edge
  refine ⟨M', hM'_ne, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun q hq => (hadj_iff q.1 (hM'_in q hq).1 q.2 (hM'_in q hq).2).mpr (hM'_disj.1 q hq),
      hM'_disj.2⟩
  · intro q hq
    exact ⟨(Finset.mem_filter.mp (hM'_in q hq).1).1, (Finset.mem_filter.mp (hM'_in q hq).2).1⟩
  · intro q hq w hw hqw
    have hw' : w ∈ S' := Finset.mem_filter.mpr ⟨hw, hqw.2.2⟩
    exact hM'_nbr q hq w hw' ((hadj_iff q.1 (hM'_in q hq).1 w hw').mp hqw)
  · intro j i hj hi hji hadj
    exact hM'_ord j i hj hi hji
      ((hadj_iff _ (hM'_in _ (List.getElem_mem hi)).1 _ (hM'_in _ (List.getElem_mem hj)).2).mp hadj)

/-- **Unconditional ALL-`Δ` Clean Gallai for Ordered-Matching-Reducible `G[V_E]`:**
Every finite simple graph `G` (connected or disconnected, arbitrary `Δ`!) whose even-degree
subgraph `evenSubgraph G` is `IsOrderMatchReducible` admits a clean pure path decomposition of
size `≤ Fintype.card V / 2`! -/
theorem clean_gallai_of_orderMatchReducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsOrderMatchReducible (evenSubgraph G)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  suffices ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (C1OrderedEvenMatching.evenVerts G).card = k →
      IsOrderMatchReducible (evenSubgraph G) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 from
    this (C1OrderedEvenMatching.evenVerts G).card G rfl hred
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ hk hred
    by_cases hEdge : ∃ a ∈ C1OrderedEvenMatching.evenVerts G,
        ∃ b ∈ C1OrderedEvenMatching.evenVerts G, (evenSubgraph G).Adj a b
    · obtain ⟨M, hM_ne, hM_disjE, hM_in, hM_nbr, hM_ord⟩ :=
        hred (C1OrderedEvenMatching.evenVerts G) hEdge
      have hM_disjG : IsDisjMatching G M :=
        ⟨fun q hq => (hM_disjE.1 q hq).1, hM_disjE.2⟩
      have heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2) :=
        fun q hq => ⟨(hM_disjE.1 q hq).2.1, (hM_disjE.1 q hq).2.2⟩
      let G' := delEdges G (matchingEdgeSet M)
      have hred' : IsOrderMatchReducible (evenSubgraph G') :=
        isOrderMatchReducible_delEdges_matching G M hM_disjG heven_in hred
      obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM_disjG
      have hodd_in : ∀ q ∈ M, Odd (G'.degree q.1) ∧ Odd (G'.degree q.2) := by
        intro q hq
        have h1 : G'.degree q.1 + 1 = G.degree q.1 := (hdeg_in q hq).1
        have h2 : G'.degree q.2 + 1 = G.degree q.2 := (hdeg_in q hq).2
        have hp1 := degree_pos_of_adj_s4 (hM_disjG.1 q hq)
        have hp2 := degree_pos_of_adj_s4 (hM_disjG.1 q hq).symm
        rcases (heven_in q hq).1 with ⟨k1, hk1⟩
        rcases (heven_in q hq).2 with ⟨k2, hk2⟩
        exact ⟨⟨k1 - 1, by omega⟩, ⟨k2 - 1, by omega⟩⟩
      have hsub : C1OrderedEvenMatching.evenVerts G' ⊂ C1OrderedEvenMatching.evenVerts G := by
        rw [Finset.ssubset_iff_of_subset]
        · cases M with
          | nil => exact absurd rfl hM_ne
          | cons q0 rest =>
            refine ⟨q0.1, (hM_in q0 (List.mem_cons_self ..)).1, ?_⟩
            intro hm
            exact (Nat.not_even_iff_odd.mpr (hodd_in q0 (List.mem_cons_self ..)).1)
              (Finset.mem_filter.mp hm).2
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          have hout : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := fun q hq =>
            ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr (hodd_in q hq).1) hv',
             fun h => by subst h; exact (Nat.not_even_iff_odd.mpr (hodd_in q hq).2) hv'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hdeg_out v hout]⟩
      have hlt : (C1OrderedEvenMatching.evenVerts G').card < k := hk ▸ Finset.card_lt_card hsub
      obtain ⟨L', hclean', hlen'⟩ := ih (C1OrderedEvenMatching.evenVerts G').card hlt G' rfl hred'
      have hN_sub : ∀ q ∈ M, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
          ∃ r ∈ M, w = r.1 ∨ w = r.2 := by
        intro q hq w hqw hwev
        exact hM_nbr q hq w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwev⟩)
          ⟨hqw, (heven_in q hq).1, hwev⟩
      have hSemi : ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
          j < i → ¬ G.Adj (M[i]).1 (M[j]).2 := by
        intro j i hj hi hji hadj
        exact hM_ord j i hj hi hji
          ⟨hadj, (heven_in _ (List.getElem_mem hi)).1, (heven_in _ (List.getElem_mem hj)).2⟩
      obtain ⟨L, hclean, hlen, _, _⟩ :=
        C1OrderedEvenMatching.clean_absorb_ordered_even_matching G M hM_disjG heven_in hN_sub hSemi hclean'
      exact ⟨L, hclean, hlen.symm ▸ hlen'⟩
    · -- Base case: `evenVerts G` is an independent set ⇒ `C5PyberClean.pyber_1996_clean_indep`!
      have hind : IsEvenIndepSet G := by
        intro u v huv huev
        rw [← Nat.not_even_iff_odd]
        intro hvev
        exact hEdge ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huev⟩,
          v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvev⟩, ⟨huv, huev, hvev⟩⟩
      exact pyber_1996_clean_indep G hind

/-- **Unconditional ALL-`Δ` `StrongBP` for Ordered-Matching-Reducible `G[V_E]`!** -/
theorem strongBP_of_orderMatchReducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsOrderMatchReducible (evenSubgraph G)) :
    StrongBP G := by
  obtain ⟨L, hclean, hlen⟩ := clean_gallai_of_orderMatchReducible_GE G hred
  exact ⟨L, hclean.1, fun _ => hlen.trans (by omega), fun _ => hlen⟩

/-- **Unconditional ALL-`Δ` Erdős #583 for Ordered-Matching-Reducible `G[V_E]`!** -/
theorem erdos_583_of_orderMatchReducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsOrderMatchReducible (evenSubgraph G)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_gallai_of_orderMatchReducible_GE G hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [Erdos583.C6Api.ceil_div_two_eq]
  omega

/- ### Part 4B: Shortest-Cycle Dichotomy (`shortest_cycle_deg3_matching_or_K23`) -/

/-- A simple cycle `C : List V` inside `F[S]` (length `≥ 3`, nodup, all vertices in `S`, cyclic
adjacencies `C[i] ~ C[(i + 1) % k]`). -/
def IsSimpleCycleIn {V : Type*} (F : SimpleGraph V) (S : Finset V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ (∀ x ∈ C, x ∈ S) ∧
    ∀ (i : ℕ) (hi : i < C.length), F.Adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))

/-- A shortest simple cycle inside `F[S]`. -/
def IsShortestCycleIn {V : Type*} (F : SimpleGraph V) (S : Finset V) (C : List V) : Prop :=
  IsSimpleCycleIn F S C ∧ ∀ C' : List V, IsSimpleCycleIn F S C' → C.length ≤ C'.length

/-- In a triangle-free induced subgraph `F[S]`, any simple cycle has length `≥ 4`. -/
lemma cycle_length_ge4_of_triFree {V : Type*} {F : SimpleGraph V} {S : Finset V} {C : List V}
    (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F.Adj a b → F.Adj b c → ¬ F.Adj a c)
    (hC : IsSimpleCycleIn F S C) :
    4 ≤ C.length := by
  rcases hC with ⟨h3, _, hS, hadj⟩
  by_contra hlt
  have hlen : C.length = 3 := by omega
  have h01 : F.Adj (C[0]'(by omega)) (C[1]'(by omega)) := by
    have := hadj 0 (by omega); simpa [hlen] using this
  have h12 : F.Adj (C[1]'(by omega)) (C[2]'(by omega)) := by
    have := hadj 1 (by omega); simpa [hlen] using this
  have h20 : F.Adj (C[2]'(by omega)) (C[0]'(by omega)) := by
    have := hadj 2 (by omega); simpa [hlen] using this
  exact htf _ (hS _ (List.getElem_mem (by omega)))
    _ (hS _ (List.getElem_mem (by omega)))
    _ (hS _ (List.getElem_mem (by omega))) h01 h12 h20.symm

/-- Helper: arc `C[i], C[i+1], ..., C[j]` (`i < j < C.length`), expressed via `List.ofFn`. -/
private def cycleArc1 {V : Type*} (C : List V) (i j : ℕ) (hij : i < j) (hj : j < C.length) :
    List V :=
  List.ofFn (fun t : Fin (j - i + 1) => C[i + t.1]'(by omega))

/-- Helper: complementary arc `C[j], C[j+1], ..., C[k-1], C[0], ..., C[i]` (`i < j < C.length`). -/
private def cycleArc2 {V : Type*} (C : List V) (i j : ℕ) (hij : i < j) (hj : j < C.length) :
    List V :=
  List.ofFn (fun t : Fin (C.length - (j - i) + 1) => C[(j + t.1) % C.length]'(Nat.mod_lt _ (by omega)))

private lemma cycleArc1_nodup {V : Type*} {C : List V} (hnd : C.Nodup) {i j : ℕ}
    (hij : i < j) (hj : j < C.length) :
    (cycleArc1 C i j hij hj).Nodup := by
  rw [cycleArc1, List.nodup_ofFn]
  intro t₁ t₂ heq
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
  exact Fin.ext (by omega)

private lemma cycleArc2_nodup {V : Type*} {C : List V} (hnd : C.Nodup) {i j : ℕ}
    (hij : i < j) (hj : j < C.length) :
    (cycleArc2 C i j hij hj).Nodup := by
  rw [cycleArc2, List.nodup_ofFn]
  intro t₁ t₂ heq
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
  have ht1 : t₁.1 ≤ C.length - (j - i) := by omega
  have ht2 : t₂.1 ≤ C.length - (j - i) := by omega
  have hmod : ∀ t : ℕ, t ≤ C.length - (j - i) →
      (j + t) % C.length = if j + t < C.length then j + t else j + t - C.length := by
    intro t ht
    by_cases h : j + t < C.length
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have hge : C.length ≤ j + t := by omega
      have hlt' : j + t - C.length < C.length := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
  rw [hmod t₁.1 ht1, hmod t₂.1 ht2] at hidx
  split_ifs at hidx <;> exact Fin.ext (by omega)

private lemma cycleArc1_mem {V : Type*} {C : List V} {i j : ℕ} (hij : i < j) (hj : j < C.length)
    {x : V} (hx : x ∈ cycleArc1 C i j hij hj) : x ∈ C := by
  rw [cycleArc1, List.mem_ofFn] at hx
  obtain ⟨t, rfl⟩ := hx
  exact List.getElem_mem _

private lemma cycleArc2_mem {V : Type*} {C : List V} {i j : ℕ} (hij : i < j) (hj : j < C.length)
    {x : V} (hx : x ∈ cycleArc2 C i j hij hj) : x ∈ C := by
  rw [cycleArc2, List.mem_ofFn] at hx
  obtain ⟨t, rfl⟩ := hx
  exact List.getElem_mem _

/-- **Shortest Cycle Is Chordless:**
In a triangle-free induced subgraph `F[S]`, any shortest cycle `C` has NO chords! -/
theorem shortest_cycle_chordless {V : Type*} {F : SimpleGraph V} {S : Finset V} {C : List V}
    (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F.Adj a b → F.Adj b c → ¬ F.Adj a c)
    (hshort : IsShortestCycleIn F S C)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (hij : i < j)
    (hadj : F.Adj (C[i]'hi) (C[j]'hj)) :
    j = i + 1 ∨ (i = 0 ∧ j = C.length - 1) := by
  have hk4 : 4 ≤ C.length := cycle_length_ge4_of_triFree htf hshort.1
  rcases hshort with ⟨⟨_, hnd, hS, hCadj⟩, hmin⟩
  by_contra hnot
  have hgap1 : 2 ≤ j - i := by omega
  have hgap2 : 2 ≤ C.length - (j - i) := by omega
  -- `cycleArc1` is a simple cycle of length `j - i + 1 ≥ 3`!
  have hcyc1 : IsSimpleCycleIn F S (cycleArc1 C i j hij hj) := by
    refine ⟨by simp [cycleArc1]; omega, cycleArc1_nodup hnd hij hj,
      fun x hx => hS x (cycleArc1_mem hij hj hx), ?_⟩
    intro t ht
    have ht' : t < j - i + 1 := by simpa [cycleArc1] using ht
    simp only [cycleArc1, List.length_ofFn, List.getElem_ofFn]
    by_cases hlast : t = j - i
    · subst hlast
      have hmod0 : (j - i + 1) % (j - i + 1) = 0 := Nat.mod_self _
      have heq1 : i + (j - i) = j := by omega
      have heq2 : i + (j - i + 1) % (j - i + 1) = i := by rw [hmod0]; omega
      simp only [heq1, heq2]; exact hadj.symm
    · have hmod : (t + 1) % (j - i + 1) = t + 1 := Nat.mod_eq_of_lt (by omega)
      have heq : (i + t + 1) % C.length = i + (t + 1) % (j - i + 1) := by
        rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
      have hstep := hCadj (i + t) (by omega)
      simpa [heq] using hstep
  have hle1 : C.length ≤ j - i + 1 := by
    have := hmin _ hcyc1; simpa [cycleArc1] using this
  omega

/-- **Shortest Cycle Common-Outside-Neighbor Dichotomy (`k = 4` & opposite vertices!):**
In a triangle-free induced subgraph `F[S]`, if an outside vertex `y ∈ S \ C` is adjacent to two
distinct vertices `C[i]` and `C[j]` (`i < j`) of a shortest cycle `C`, then `C.length = 4` AND
`j = i + 2` (so `C[i]` and `C[j]` are opposite vertices of the 4-cycle)! -/
theorem shortest_cycle_common_outside_nbr {V : Type*} {F : SimpleGraph V} {S : Finset V} {C : List V}
    (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F.Adj a b → F.Adj b c → ¬ F.Adj a c)
    (hshort : IsShortestCycleIn F S C)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (hij : i < j)
    {y : V} (hyS : y ∈ S) (hyC : y ∉ C)
    (hyi : F.Adj (C[i]'hi) y) (hyj : F.Adj (C[j]'hj) y) :
    C.length = 4 ∧ j = i + 2 := by
  have hk4 : 4 ≤ C.length := cycle_length_ge4_of_triFree htf hshort.1
  rcases hshort with ⟨⟨_, hnd, hS, hCadj⟩, hmin⟩
  -- Build cycle 1: `y :: cycleArc1 C i j` (length `j - i + 2 ≥ 3`)!
  let C1 := y :: cycleArc1 C i j hij hj
  have hC1_len : C1.length = j - i + 2 := by simp [C1, cycleArc1]
  have hcyc1 : IsSimpleCycleIn F S C1 := by
    refine ⟨by omega,
      List.nodup_cons.mpr ⟨fun hm => hyC (cycleArc1_mem hij hj hm), cycleArc1_nodup hnd hij hj⟩,
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hyS
        · exact hS x (cycleArc1_mem hij hj hx'), ?_⟩
    intro t ht
    have ht' : t < j - i + 2 := hC1_len ▸ ht
    by_cases ht0 : t = 0
    · subst ht0
      have hmod1 : (0 + 1) % C1.length = 1 := by rw [hC1_len]; exact Nat.mod_eq_of_lt (by omega)
      simp_rw [hmod1]
      simp only [C1, cycleArc1, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_ofFn,
        Nat.add_zero]
      exact hyi.symm
    · by_cases hlast : t = j - i + 1
      · subst hlast
        have hmod0 : (j - i + 1 + 1) % C1.length = 0 := by rw [hC1_len]; exact Nat.mod_self _
        have heq : i + (j - i) = j := by omega
        simp_rw [hmod0]
        simp only [C1, cycleArc1, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getElem_ofFn, heq]
        exact hyj
      · have hmod : (t + 1) % C1.length = t + 1 := by rw [hC1_len]; exact Nat.mod_eq_of_lt (by omega)
        simp_rw [hmod]
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        simp only [C1, cycleArc1, List.getElem_cons_succ, List.getElem_ofFn]
        have hstep := hCadj (i + s) (by omega)
        have heq : (i + s + 1) % C.length = i + (s + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa [heq] using hstep
  -- Build cycle 2: `y :: cycleArc2 C i j` (length `C.length - (j - i) + 2 ≥ 3`)!
  let C2 := y :: cycleArc2 C i j hij hj
  have hC2_len : C2.length = C.length - (j - i) + 2 := by simp [C2, cycleArc2]
  have hcyc2 : IsSimpleCycleIn F S C2 := by
    refine ⟨by omega,
      List.nodup_cons.mpr ⟨fun hm => hyC (cycleArc2_mem hij hj hm), cycleArc2_nodup hnd hij hj⟩,
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hyS
        · exact hS x (cycleArc2_mem hij hj hx'), ?_⟩
    intro t ht
    have ht' : t < C.length - (j - i) + 2 := hC2_len ▸ ht
    by_cases ht0 : t = 0
    · subst ht0
      have hmod1 : (0 + 1) % C2.length = 1 := by rw [hC2_len]; exact Nat.mod_eq_of_lt (by omega)
      have hmodj : (j + 0) % C.length = j := Nat.mod_eq_of_lt hj
      simp_rw [hmod1]
      simp only [C2, cycleArc2, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_ofFn,
        hmodj]
      exact hyj.symm
    · by_cases hlast : t = C.length - (j - i) + 1
      · subst hlast
        have hmod0 : (C.length - (j - i) + 1 + 1) % C2.length = 0 := by rw [hC2_len]; exact Nat.mod_self _
        have hmodi : (j + (C.length - (j - i))) % C.length = i := by
          have heq : j + (C.length - (j - i)) = C.length + i := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
        simp_rw [hmod0]
        simp only [C2, cycleArc2, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getElem_ofFn, hmodi]
        exact hyi
      · have hmod : (t + 1) % C2.length = t + 1 := by rw [hC2_len]; exact Nat.mod_eq_of_lt (by omega)
        simp_rw [hmod]
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        simp only [C2, cycleArc2, List.getElem_cons_succ, List.getElem_ofFn]
        have hstep := hCadj ((j + s) % C.length) (Nat.mod_lt _ (by omega))
        have heq : ((j + s) % C.length + 1) % C.length = (j + (s + 1)) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [heq] using hstep
  have hle1 : C.length ≤ j - i + 2 := hC1_len ▸ hmin C1 hcyc1
  have hle2 : C.length ≤ C.length - (j - i) + 2 := hC2_len ▸ hmin C2 hcyc2
  omega

/-- **Shortest-Cycle Degree-3 Dichotomy (`shortest_cycle_deg3_matching_or_K23`):**
In ANY triangle-free induced subgraph `F[S]`, given a shortest cycle `C` whose vertices ALL have
degree 3 in `F[S]`, EITHER:
1. (`K₂,₃` outcome, ONLY possible when `|C| = 4`): `F[S]` contains an explicit `K₂,₃` (`{a₁, a₂}`
   completely joined to `{b₁, b₂, b₃}` inside `S`), OR
2. (Ordered Matching outcome): `F[S]` admits a nonempty matching `M = [(C[i], y_i)]` satisfying
   ALL hypotheses of `IsOrderMatchReducible` (in fact `¬ F.Adj (M[i]).1 (M[j]).2` for ALL `i ≠ j`)!

In particular, for ANY shortest cycle of length `≥ 5` (`girth ≥ 5`, e.g., Petersen, Heawood,
snarks, cages), Outcome 1 is IMPOSSIBLE and Outcome 2 ALWAYS fires! -/
theorem shortest_cycle_deg3_matching_or_K23 {V : Type*} [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {S : Finset V} {C : List V}
    (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F.Adj a b → F.Adj b c → ¬ F.Adj a c)
    (hshort : IsShortestCycleIn F S C)
    (hdeg3 : ∀ x ∈ C, (S.filter (F.Adj x)).card = 3) :
    (C.length = 4 ∧ ∃ a₁ a₂ b₁ b₂ b₃ : V,
      a₁ ∈ S ∧ a₂ ∈ S ∧ b₁ ∈ S ∧ b₂ ∈ S ∧ b₃ ∈ S ∧
      a₁ ≠ a₂ ∧ ({b₁, b₂, b₃} : Finset V).card = 3 ∧
      ∀ a ∈ ({a₁, a₂} : Finset V), ∀ b ∈ ({b₁, b₂, b₃} : Finset V), F.Adj a b) ∨
    (∃ M : List (V × V),
      M ≠ [] ∧
      IsDisjMatching F M ∧
      (∀ q ∈ M, q.1 ∈ S ∧ q.2 ∈ S) ∧
      (∀ q ∈ M, ∀ w ∈ S, F.Adj q.1 w → ∃ r ∈ M, w = r.1 ∨ w = r.2) ∧
      (∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
        j < i → ¬ F.Adj (M[i]).1 (M[j]).2)) := by
  classical
  have hk4 : 4 ≤ C.length := cycle_length_ge4_of_triFree htf hshort.1
  let k := C.length
  have hk_pos : 0 < k := by omega
  have hnd : C.Nodup := hshort.1.2.1
  have hS : ∀ x ∈ C, x ∈ S := hshort.1.2.2.1
  have hCadj : ∀ (i : ℕ) (hi : i < k), F.Adj (C[i]'hi) (C[(i + 1) % k]'(Nat.mod_lt _ hk_pos)) :=
    hshort.1.2.2.2
  -- For each `i : Fin k`, let `prev(i) = (i + k - 1) % k` and `next(i) = (i + 1) % k`.
  -- Both `C[prev(i)]` and `C[next(i)]` are distinct neighbors of `C[i]` in `S`.
  have hprev_adj : ∀ i : Fin k, F.Adj (C[i.1]'i.2) (C[(i.1 + k - 1) % k]'(Nat.mod_lt _ hk_pos)) := by
    intro i
    have hstep := hCadj ((i.1 + k - 1) % k) (Nat.mod_lt _ hk_pos)
    have hmod : ((i.1 + k - 1) % k + 1) % k = i.1 := by
      have : (i.1 + k - 1) % k + 1 ≡ i.1 + k [MOD k] := by
        calc (i.1 + k - 1) % k + 1 ≡ (i.1 + k - 1) + 1 [MOD k] :=
              Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
          _ = i.1 + k := by omega
      rw [Nat.ModEq] at this
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    simpa [hmod] using hstep.symm
  have hprev_ne_next : ∀ i : Fin k,
      C[(i.1 + k - 1) % k]'(Nat.mod_lt _ hk_pos) ≠ C[(i.1 + 1) % k]'(Nat.mod_lt _ hk_pos) := by
    intro i heq
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
    by_cases hi0 : i.1 = 0
    · rw [hi0] at hidx; simp only [Nat.zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega),
        Nat.mod_eq_of_lt (show 1 < k by omega)] at hidx; omega
    · by_cases hik : i.1 + 1 = k
      · have h1 : (i.1 + k - 1) % k = i.1 - 1 := by
          have : i.1 + k - 1 = k + (i.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.1 + 1) % k = 0 := by rw [hik, Nat.mod_self]
        rw [h1, h2] at hidx; omega
      · have h1 : (i.1 + k - 1) % k = i.1 - 1 := by
          have : i.1 + k - 1 = k + (i.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hidx; omega
  -- Hence for each `i : Fin k`, `S.filter (F.Adj C[i]) \ {C[prev(i)], C[next(i)]}` has card 1!
  have hex_out : ∀ i : Fin k, ∃ y : V,
      y ∈ S ∧ y ∉ C ∧ F.Adj (C[i.1]'i.2) y ∧
      ∀ w ∈ S, F.Adj (C[i.1]'i.2) w →
        w = C[(i.1 + k - 1) % k]'(Nat.mod_lt _ hk_pos) ∨
        w = C[(i.1 + 1) % k]'(Nat.mod_lt _ hk_pos) ∨ w = y := by
    intro i
    let N_i := S.filter (F.Adj (C[i.1]'i.2))
    let p_i := C[(i.1 + k - 1) % k]'(Nat.mod_lt _ hk_pos)
    let n_i := C[(i.1 + 1) % k]'(Nat.mod_lt _ hk_pos)
    have hsub : ({p_i, n_i} : Finset V) ⊆ N_i := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rcases hz with rfl | rfl <;> exact hS _ (List.getElem_mem _)
      · rcases hz with rfl | rfl; exact hprev_adj i; exact hCadj i.1 i.2
    have hcard1 : (N_i \ {p_i, n_i}).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 : ({p_i, n_i} : Finset V).card = 2 := Finset.card_pair (hprev_ne_next i)
      have h3 : N_i.card = 3 := hdeg3 (C[i.1]'i.2) (List.getElem_mem i.2)
      omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1
    have hy_mem : y ∈ N_i \ {p_i, n_i} := by rw [hy_eq]; simp
    have hyN := (Finset.mem_sdiff.mp hy_mem).1
    have hy_not_pn := (Finset.mem_sdiff.mp hy_mem).2
    have hyS : y ∈ S := (Finset.mem_filter.mp hyN).1
    have hy_adj : F.Adj (C[i.1]'i.2) y := (Finset.mem_filter.mp hyN).2
    have hy_notC : y ∉ C := by
      intro hyC
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyC
      have hij_ne : i.1 ≠ j := fun h => by subst h; exact F.loopless.irrefl _ hy_adj
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · rcases shortest_cycle_chordless htf hshort i.2 hj hlt hy_adj with rfl | ⟨hi0, hjlast⟩
        · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hj
          exact hy_not_pn (by simp [n_i, hmod])
        · have hmod : (i.1 + k - 1) % k = k - 1 := by rw [hi0]; simp [Nat.mod_eq_of_lt (show k - 1 < k by omega)]
          exact hy_not_pn (by simp [p_i, hmod, hjlast, k])
      · rcases shortest_cycle_chordless htf hshort hj i.2 hgt hy_adj.symm with hi_eq | ⟨hj0, hilast⟩
        · have hmod : (i.1 + k - 1) % k = j := by
            have : i.1 + k - 1 = k + j := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
          exact hy_not_pn (by simp [p_i, hmod])
        · have hmod : (i.1 + 1) % k = 0 := by rw [show i.1 + 1 = k by omega, Nat.mod_self]
          exact hy_not_pn (by simp [n_i, hmod, hj0])
    refine ⟨y, hyS, hy_notC, hy_adj, fun w hwS hwi => ?_⟩
    by_cases hpn : w ∈ ({p_i, n_i} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpn
      rcases hpn with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · have hw_sd : w ∈ N_i \ {p_i, n_i} := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwS, hwi⟩, hpn⟩
      rw [hy_eq, Finset.mem_singleton] at hw_sd
      exact Or.inr (Or.inr hw_sd)
  choose y hyS hyC hy_adj hy_uniq using hex_out
  -- Dichotomy: either `y` is injective (⇒ ordered matching!) or `y i = y j` for some `i < j` (⇒ `K₂,₃`!)
  by_cases hinj : Function.Injective y
  · right
    let M : List (V × V) := List.ofFn (fun i : Fin k => (C[i.1]'i.2, y i))
    have hM_len : M.length = k := List.length_ofFn
    refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnil; have hlen : M.length = 0 := by rw [hnil]; rfl
      rw [hM_len] at hlen; omega
    · refine ⟨fun q hq => ?_, fun i j hi hj hij => ?_⟩
      · rw [List.mem_ofFn] at hq; obtain ⟨t, rfl⟩ := hq; exact hy_adj t
      · rw [hM_len] at hi hj
        simp only [M, List.getElem_ofFn]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact hij ((List.Nodup.getElem_inj_iff hnd).mp h)
        · intro h; exact hyC ⟨j, hj⟩ (h ▸ List.getElem_mem hi)
        · intro h; exact hyC ⟨i, hi⟩ (h.symm ▸ List.getElem_mem hj)
        · intro h; exact hij (congrArg Fin.val (hinj h))
    · intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨t, rfl⟩ := hq
      exact ⟨hS _ (List.getElem_mem t.2), hyS t⟩
    · intro q hq w hwS hqw
      rw [List.mem_ofFn] at hq; obtain ⟨t, rfl⟩ := hq
      rcases hy_uniq t w hwS hqw with rfl | rfl | rfl
      · exact ⟨(C[(t.1 + k - 1) % k]'(Nat.mod_lt _ hk_pos), y ⟨(t.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩),
          List.mem_ofFn.mpr ⟨⟨(t.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩, rfl⟩, Or.inl rfl⟩
      · exact ⟨(C[(t.1 + 1) % k]'(Nat.mod_lt _ hk_pos), y ⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩),
          List.mem_ofFn.mpr ⟨⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩, rfl⟩, Or.inl rfl⟩
      · exact ⟨(C[t.1]'t.2, y t), List.mem_ofFn.mpr ⟨t, rfl⟩, Or.inr rfl⟩
    · intro j i hj hi hji hadj
      rw [hM_len] at hj hi
      simp only [M, List.getElem_ofFn] at hadj
      rcases hy_uniq ⟨i, hi⟩ (y ⟨j, hj⟩) (hyS ⟨j, hj⟩) hadj with h1 | h2 | h3
      · exact hyC ⟨j, hj⟩ (h1 ▸ List.getElem_mem _)
      · exact hyC ⟨j, hj⟩ (h2 ▸ List.getElem_mem _)
      · have := congrArg Fin.val (hinj h3); dsimp at this; omega
  · left
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i₁, i₂, hy_eq, hne⟩ := hinj
    have hval_ne : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
    -- Wlog `a < b < k` with `y a = y b`!
    have hex_lt : ∃ (a b : Fin k), a.1 < b.1 ∧ y a = y b := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact ⟨i₁, i₂, hlt, hy_eq⟩
      · exact ⟨i₂, i₁, hgt, hy_eq.symm⟩
    obtain ⟨a, b, hab, hy_ab⟩ := hex_lt
    obtain ⟨hk4_eq, hb_eq⟩ := shortest_cycle_common_outside_nbr htf hshort a.2 b.2 hab
      (hyS a) (hyC a) (hy_adj a) (hy_ab ▸ hy_adj b)
    -- `k = 4` and `b = a + 2`, so `a ∈ {0, 1}`!
    let c1 := C[(a.1 + 1) % k]'(Nat.mod_lt _ hk_pos)
    let c3 := C[(a.1 + 3) % k]'(Nat.mod_lt _ hk_pos)
    have ha_ne_b : C[a.1]'a.2 ≠ C[b.1]'b.2 := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    have hc1_ne_c3 : c1 ≠ c3 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp h
      have ha_cases : a.1 = 0 ∨ a.1 = 1 := by omega
      rcases ha_cases with ha0 | ha1
      · simp [ha0, hk4_eq, k] at hidx
      · simp [ha1, hk4_eq, k] at hidx
    have hc1_ne_y : c1 ≠ y a := fun h => hyC a (h ▸ List.getElem_mem _)
    have hc3_ne_y : c3 ≠ y a := fun h => hyC a (h ▸ List.getElem_mem _)
    have hcard3 : ({c1, c3, y a} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hc1_ne_c3, hc1_ne_y]), Finset.card_pair hc3_ne_y]
    have ha_adj_c1 : F.Adj (C[a.1]'a.2) c1 := hCadj a.1 a.2
    have ha_adj_c3 : F.Adj (C[a.1]'a.2) c3 := by
      have h1 := hprev_adj a
      have hmod : (a.1 + k - 1) % k = (a.1 + 3) % k := by
        have : a.1 + k - 1 = a.1 + 3 := by omega
        rw [this]
      simpa [c3, hmod] using h1
    have hb_adj_c1 : F.Adj (C[b.1]'b.2) c1 := by
      have h1 := hprev_adj b
      have hmod : (b.1 + k - 1) % k = (a.1 + 1) % k := by
        have : b.1 + k - 1 = k + (a.1 + 1) := by omega
        rw [this, Nat.add_mod_left]
      simpa [c1, hmod] using h1
    have hb_adj_c3 : F.Adj (C[b.1]'b.2) c3 := by
      have h1 := hCadj b.1 b.2
      have hmod : (b.1 + 1) % k = (a.1 + 3) % k := by rw [hb_eq]
      simpa [c3, hmod] using h1
    refine ⟨hk4_eq, C[a.1]'a.2, C[b.1]'b.2, c1, c3, y a,
      hS _ (List.getElem_mem a.2), hS _ (List.getElem_mem b.2),
      hS _ (List.getElem_mem _), hS _ (List.getElem_mem _), hyS a,
      ha_ne_b, hcard3, ?_⟩
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact ha_adj_c1
    · exact ha_adj_c3
    · exact hy_adj a
    · exact hb_adj_c1
    · exact hb_adj_c3
    · exact hy_ab ▸ hy_adj b

/- ============================================================================
   SECTION 5: Master Upgraded Chu–Fan–Liu (2021) Strong-Induction Assembly
   ============================================================================ -/

/-- Generic `StrongBP` step for ANY 2-vertex reduction graph `G'` on `{z : V // z ≠ u₁ ∧ z ≠ u₂}`. -/
theorem strongBP_of_twoVertex_subtype_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (G' : SimpleGraph {z : V // z ≠ u₁ ∧ z ≠ u₂}) [DecidableRel G'.Adj]
    (hbal : BalancedComponents G')
    (hcomp : ∀ cc : G'.ConnectedComponent,
      letI : Fintype ↑{x : {z : V // z ≠ u₁ ∧ z ≠ u₂} | G'.connectedComponentMk x = cc} :=
        Fintype.ofFinite _
      letI : DecidableRel (G'.induce {x | G'.connectedComponentMk x = cc}).Adj :=
        fun a b => inferInstanceAs (Decidable (G'.Adj a.1 b.1))
      StrongBP (G'.induce {x | G'.connectedComponentMk x = cc}))
    (hlift : ∀ L' : List (PathPiece G'), IsPathListDecomp G' L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1) :
    StrongBP G := by
  obtain ⟨L', hL'_dec, hL'_len⟩ := decomp_floor_of_components_balanced G' hbal hcomp
  obtain ⟨L, hdec, hlen⟩ := hlift L' hL'_dec
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : ({u₁, u₂} : Finset V).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hu12, Finset.card_univ] at this
    exact this
  have hcard_sub := card_subtype_ne_pair hu12
  have hlen_le : L.length ≤ Fintype.card V / 2 := by omega
  exact ⟨L, hdec, fun _ => hlen_le.trans (by omega), fun _ => hlen_le⟩

/-- Generic `StrongBP` step for ANY 2-vertex reduction graph `G'` on `↑{z : V | z ≠ u₁ ∧ z ≠ u₂}`. -/
theorem strongBP_of_twoVertex_set_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (G' : SimpleGraph ↑{z : V | z ≠ u₁ ∧ z ≠ u₂}) [DecidableRel G'.Adj]
    (hbal : BalancedComponents G')
    (hcomp : ∀ cc : G'.ConnectedComponent,
      letI : Fintype ↑{x : ↑{z : V | z ≠ u₁ ∧ z ≠ u₂} | G'.connectedComponentMk x = cc} :=
        Fintype.ofFinite _
      letI : DecidableRel (G'.induce {x | G'.connectedComponentMk x = cc}).Adj :=
        fun a b => inferInstanceAs (Decidable (G'.Adj a.1 b.1))
      StrongBP (G'.induce {x | G'.connectedComponentMk x = cc}))
    (hlift : ∀ L' : List (PathPiece G'), IsPathListDecomp G' L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1) :
    StrongBP G := by
  obtain ⟨L', hL'_dec, hL'_len⟩ := decomp_floor_of_components_balanced G' hbal hcomp
  obtain ⟨L, hdec, hlen⟩ := hlift L' hL'_dec
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have : ({u₁, u₂} : Finset V).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hu12, Finset.card_univ] at this
    exact this
  have hcard_sub : Fintype.card ↑{z : V | z ≠ u₁ ∧ z ≠ u₂} = Fintype.card V - 2 :=
    (Fintype.card_congr (Equiv.refl _)).trans (card_subtype_ne_pair hu12)
  have hlen_le : L.length ≤ Fintype.card V / 2 := by omega
  exact ⟨L, hdec, fun _ => hlen_le.trans (by omega), fun _ => hlen_le⟩

private theorem strongBP_of_twoVertex_subtype_step_fin {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u₁ u₂ : Fin n} (hu12 : u₁ ≠ u₂)
    (G' : SimpleGraph {z : Fin n // z ≠ u₁ ∧ z ≠ u₂}) [DecidableRel G'.Adj]
    (hV6' : IsV6Indep G') (hbal : BalancedComponents G')
    (ih : ∀ m : ℕ, m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → StrongBP H)
    (hlift : ∀ L' : List (PathPiece G'), IsPathListDecomp G' L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1) :
    StrongBP G := by
  have hcard_ge2 : 2 ≤ n := by
    have : ({u₁, u₂} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hu12, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hlt : Fintype.card {z : Fin n // z ≠ u₁ ∧ z ≠ u₂} < n := by
    rw [card_subtype_ne_pair hu12, Fintype.card_fin]; omega
  exact strongBP_of_twoVertex_subtype_lift hu12 G' hbal (strongBP_components_of_lt hlt hV6' ih) hlift

private theorem strongBP_of_twoVertex_set_step_fin {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u₁ u₂ : Fin n} (hu12 : u₁ ≠ u₂)
    (G' : SimpleGraph ↑{z : Fin n | z ≠ u₁ ∧ z ≠ u₂}) [DecidableRel G'.Adj]
    (hV6' : IsV6Indep G') (hbal : BalancedComponents G')
    (ih : ∀ m : ℕ, m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → StrongBP H)
    (hlift : ∀ L' : List (PathPiece G'), IsPathListDecomp G' L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1) :
    StrongBP G := by
  have hcard_ge2 : 2 ≤ n := by
    have : ({u₁, u₂} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hu12, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hlt : Fintype.card ↑{z : Fin n | z ≠ u₁ ∧ z ≠ u₂} < n := by
    have h := card_subtype_ne_pair hu12
    rw [Fintype.card_fin] at h
    have hEq : Fintype.card ↑{z : Fin n | z ≠ u₁ ∧ z ≠ u₂} = n - 2 :=
      (Fintype.card_congr (Equiv.refl _)).trans h
    omega
  exact strongBP_of_twoVertex_set_lift hu12 G' hbal (strongBP_components_of_lt hlt hV6' ih) hlift

/- ### Upgraded Balanced Reduction Predicates (Sections 1–4) -/

/-- Sec 1A: Non-adjacent `u₁, u₂` sharing `w` with `≤ 3` remaining disjoint even neighbors each. -/
def HasDelPairCommonEvenBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u₁ u₂ w : V,
    u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ ∧ G.Adj u₁ w ∧ G.Adj u₂ w ∧
    ((G.neighborFinset u₁).erase w).card ≤ 3 ∧
    ((G.neighborFinset u₂).erase w).card ≤ 3 ∧
    Disjoint ((G.neighborFinset u₁).erase w) ((G.neighborFinset u₂).erase w) ∧
    (∀ a ∈ (G.neighborFinset u₁).erase w, Even (G.degree a)) ∧
    (∀ b ∈ (G.neighborFinset u₂).erase w, Even (G.degree b)) ∧
    BalancedComponents (G.induce {z : V | z ≠ u₁ ∧ z ≠ u₂})

/-- Sec 1B: Adjacent `u₁ ~ u₂` with `≤ 3` remaining disjoint even neighbors each. -/
def HasDelPairAdjEvenBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u₁ u₂ : V,
    G.Adj u₁ u₂ ∧
    ((G.neighborFinset u₁).erase u₂).card ≤ 3 ∧
    ((G.neighborFinset u₂).erase u₁).card ≤ 3 ∧
    Disjoint ((G.neighborFinset u₁).erase u₂) ((G.neighborFinset u₂).erase u₁) ∧
    (∀ a ∈ (G.neighborFinset u₁).erase u₂, Even (G.degree a)) ∧
    (∀ b ∈ (G.neighborFinset u₂).erase u₁, Even (G.degree b)) ∧
    BalancedComponents (G.induce {z : V | z ≠ u₁ ∧ z ≠ u₂})

/-- Sec 1C: `u₁(4) ≁ u₂(4)` sharing `w`, `o ~ w`, `H'' = (G - {u₁, u₂}) - s(o, w)`. -/
def HasDel4w4TriEdgeBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u₁ u₂ w a₁ a₂ a₃ b₁ b₂ o : V,
    u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4 ∧
    G.neighborFinset u₁ = {w, a₁, a₂, a₃} ∧
    G.neighborFinset u₂ = {w, b₁, b₂, o} ∧
    Disjoint ({a₁, a₂, a₃} : Finset V) ({b₁, b₂, o} : Finset V) ∧
    G.Adj o w ∧ Even (G.degree w) ∧
    Even (G.degree a₁) ∧ Even (G.degree a₂) ∧ Even (G.degree a₃) ∧
    Even (G.degree b₁) ∧ Even (G.degree b₂) ∧
    BalancedComponents ((G.deleteEdges {s(o, w)}).induce {z : V | z ≠ u₁ ∧ z ≠ u₂})

/-- Sec 2A: `(2, 2, d)` triangle `z - x - v - z` with `v` having an outside neighbor. -/
def HasTri22dBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ z x v : V,
    G.degree z = 2 ∧ G.neighborFinset z = {x, v} ∧ G.neighborFinset x = {z, v} ∧
    (∃ w : V, G.Adj v w ∧ w ≠ z ∧ w ≠ x) ∧
    BalancedComponents (G.induce {w : V | w ≠ z ∧ w ≠ x})

/-- Sec 2B: `(2, 4, d)` triangle `z - u - v - z` (`G.Adj v a₁`, ZERO added edges). -/
def HasTri24dAdjBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ z u v a₁ a₂ : V,
    G.degree z = 2 ∧ G.degree u = 4 ∧
    G.neighborFinset z = {u, v} ∧ G.neighborFinset u = {z, v, a₁, a₂} ∧
    G.Adj v a₁ ∧
    BalancedComponents (G.induce {w : V | w ≠ z ∧ w ≠ u})

/-- Sec 2C: `(2, 4, d)` triangle `z - u - v - z` (`¬ G.Adj v a₁`, unconditionally `V₆`-safe!). -/
def HasTri24dNonAdjBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (z u v a₁ a₂ : V) (hva1_ne : v ≠ a₁),
    G.degree z = 2 ∧ G.degree u = 4 ∧
    G.neighborFinset z = {u, v} ∧ G.neighborFinset u = {z, v, a₁, a₂} ∧
    ¬ G.Adj v a₁ ∧
    BalancedComponents (addOneEdgeGraph G z u v a₁ hva1_ne)

/-- Sec 2D: Twin degree-2 `C₄`-splice (`x₁, x₂` sharing `{u, v}`, `u` has an outside neighbor). -/
def HasDel2Deg2C4Balanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ x₁ x₂ u v : V,
    x₁ ≠ x₂ ∧ G.degree x₁ = 2 ∧
    G.neighborFinset x₁ = {u, v} ∧ G.neighborFinset x₂ = {u, v} ∧
    (∃ w : V, G.Adj u w ∧ w ≠ x₁ ∧ w ≠ x₂) ∧
    BalancedComponents (G.induce {w : V | w ≠ x₁ ∧ w ≠ x₂})

/-- Sec 2E: Non-adjacent `(2, 4)` `K₂,₂` (`¬ G.Adj v₁ a₁`, unconditionally `V₆`-safe!). -/
def HasDel24K22Balanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (z u v₁ v₂ a₁ a₂ : V) (hv1a1_ne : v₁ ≠ a₁),
    z ≠ u ∧ ¬ G.Adj z u ∧ G.degree u = 4 ∧
    G.neighborFinset z = {v₁, v₂} ∧ G.neighborFinset u = {v₁, v₂, a₁, a₂} ∧
    ¬ G.Adj v₁ a₁ ∧
    BalancedComponents (addOneEdgeGraph G z u v₁ a₁ hv1a1_ne)

/-- Sec 3A: `C3` deg-4 edge with 2 common neighbors (`bpC3Graph`, unconditionally `V₆`-safe!). -/
def HasBPC3Balanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u v c₁ c₂ t₃ w₃ : V) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃),
    G.Adj u v ∧ G.degree u = 4 ∧ G.degree v = 4 ∧
    G.neighborFinset u = {v, c₁, c₂, t₃} ∧ G.neighborFinset v = {u, c₁, c₂, w₃} ∧
    t₃ ≠ w₃ ∧
    BalancedComponents (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)

/-- Sec 3B: Cross-edge `C4` (`u₁(4) ~ u₂(4)` sharing `v`, `¬ G.Adj a₁ b₁`, not both deg-6). -/
def HasBPC4CrossBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u₁ u₂ v a₁ a₂ b₁ b₂ : V) (ha1b1_ne : a₁ ≠ b₁),
    G.Adj u₁ u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4 ∧
    G.neighborFinset u₁ = {u₂, v, a₁, a₂} ∧ G.neighborFinset u₂ = {u₁, v, b₁, b₂} ∧
    Disjoint ({a₁, a₂} : Finset V) ({b₁, b₂} : Finset V) ∧
    ¬ G.Adj a₁ b₁ ∧ ¬ (G.degree a₁ = 6 ∧ G.degree b₁ = 6) ∧
    BalancedComponents (addOneEdgeGraph G u₁ u₂ a₁ b₁ ha1b1_ne)

/-- Sec 3C-i: Twin-4 non-`K₅`, two non-edges (`¬ G.Adj c₁ c₂ ∧ ¬ G.Adj c₂ c₃`, unconditionally `V₆`-safe!). -/
def HasTwin4NonK5TwoBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u₁ u₂ c₁ c₂ c₃ : V) (hc12 : c₁ ≠ c₂) (hc23 : c₂ ≠ c₃),
    G.Adj u₁ u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4 ∧
    G.neighborFinset u₁ = {u₂, c₁, c₂, c₃} ∧ G.neighborFinset u₂ = {u₁, c₁, c₂, c₃} ∧
    ¬ G.Adj c₁ c₂ ∧ ¬ G.Adj c₂ c₃ ∧
    BalancedComponents (bpC4_4w4Graph G u₁ u₂ c₁ c₂ c₂ c₃ hc12 hc23)

/-- Sec 3C-ii: Twin-4 non-`K₅`, one non-edge (`¬ G.Adj c₁ c₂ ∧ G.Adj c₂ c₃`, unconditionally `V₆`-safe!). -/
def HasTwin4NonK5OneBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u₁ u₂ c₁ c₂ c₃ : V) (hc12 : c₁ ≠ c₂),
    G.Adj u₁ u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4 ∧
    G.neighborFinset u₁ = {u₂, c₁, c₂, c₃} ∧ G.neighborFinset u₂ = {u₁, c₁, c₂, c₃} ∧
    ¬ G.Adj c₁ c₂ ∧ G.Adj c₂ c₃ ∧
    BalancedComponents (addOneEdgeGraph G u₁ u₂ c₁ c₂ hc12)

/-- Sec 3D: `C4` deg-4 edge with non-adjacent pairs (`t₃ ≠ w₃` OR `t₃ = w₃ = v` with `deg_{G'}(v) ≥ 4`). -/
def HasBPC4EdgeBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u₁ u₂ t₁ t₂ t₃ w₁ w₂ w₃ : V) (ht12 : t₁ ≠ t₂) (hw12 : w₁ ≠ w₂),
    G.Adj u₁ u₂ ∧ G.degree u₁ = 4 ∧ G.degree u₂ = 4 ∧
    G.neighborFinset u₁ = {u₂, t₁, t₂, t₃} ∧ G.neighborFinset u₂ = {u₁, w₁, w₂, w₃} ∧
    ¬ G.Adj t₁ t₂ ∧ ¬ G.Adj w₁ w₂ ∧ s(t₁, t₂) ≠ s(w₁, w₂) ∧
    (t₃ ≠ w₃ ∨ (t₃ = w₃ ∧ 4 ≤ (G.neighborFinset t₃ \ {u₁, u₂}).card)) ∧
    (@IsV6Indep _ _ (bpC4_4w4Graph G u₁ u₂ t₁ t₂ w₁ w₂ ht12 hw12) (Classical.decRel _)) ∧
    BalancedComponents (bpC4_4w4Graph G u₁ u₂ t₁ t₂ w₁ w₂ ht12 hw12)

/-- **Full Upgraded Chu–Fan–Liu (2021) Reduction Suite (`HasCFLFullReduction`):**
Strictly extends `T2ChuFanLiu2021.HasCFLReduction` with `IsOrderMatchReducible (evenSubgraph G)`
and all 13 newly formalized lifts across Sections 1–4! -/
def HasCFLFullReduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  HasCFLReduction G ∨
  IsOrderMatchReducible (evenSubgraph G) ∨
  HasDelPairCommonEvenBalanced G ∨
  HasDelPairAdjEvenBalanced G ∨
  HasDel4w4TriEdgeBalanced G ∨
  HasTri22dBalanced G ∨
  HasTri24dAdjBalanced G ∨
  HasTri24dNonAdjBalanced G ∨
  HasDel2Deg2C4Balanced G ∨
  HasDel24K22Balanced G ∨
  HasBPC3Balanced G ∨
  HasBPC4CrossBalanced G ∨
  HasTwin4NonK5TwoBalanced G ∨
  HasTwin4NonK5OneBalanced G ∨
  HasBPC4EdgeBalanced G

/-- `HasCFLFullReduction` strictly generalizes `T2ChuFanLiu2021.HasCFLReduction`. -/
theorem hasCFLFullReduction_of_hasCFLReduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : HasCFLReduction G) :
    HasCFLFullReduction G := Or.inl h

/-- **Master Upgraded Chu–Fan–Liu (2021) Strong-Induction Theorem on `Fin n`:**
Every connected `IsV6Indep` graph on `Fin n` satisfies `StrongBP` as soon as the sharp irreducible
core (`¬ HasCFLFullReduction`) satisfies `StrongBP`! -/
theorem strongBP_of_isV6Indep_full_fin_of_remaining
    (hrem : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → ¬ HasCFLFullReduction H → StrongBP H)
    (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → IsV6Indep G → StrongBP G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hconn hV6
    by_cases hred : HasCFLFullReduction G
    · rcases hred with
        hOld | hOM | hCE | hAE | h4w4E | hT22 | hT24A | hT24N | h2D2 | h24K | hC3 | hC4X | hTw2 | hTw1 | hC4E
      · -- Existing `HasCFLReduction` (5 cases from `T2ChuFanLiu2021`)
        rcases hOld with hΔ5 | hGE | hC3K | hC4 | hDel
        · exact strongBP_of_maxDeg_le5 G hconn hΔ5
        · exact strongBP_of_reducible_GE G hGE
        · rcases hC3K with ⟨u₁, u₂, w₁, w₂, c, a₁, b₁, ha₁w₂, hw₁b₁,
              hu12, hnadj12, hd1, hd2, hN1, hN2, hsimple, hbal⟩
          classical
          have hV6' := bpC3K23Graph_isV6Indep hV6 hu12 hd1 hd2 hN1 hN2 ha₁w₂ hw₁b₁
          exact strongBP_of_twoVertex_subtype_step_fin hu12 _ hV6' hbal ih (fun L' hL' => by
            obtain ⟨Q, L_sub, hdec, hlen, _, _⟩ :=
              bp_C3_K23_lift hu12 hnadj12 hd1 hd2 hN1 hN2 ha₁w₂ hw₁b₁ hsimple hL'
            exact ⟨Q :: L_sub, hdec, by simp [hlen]⟩)
        · rcases hC4 with ⟨u₁, u₂, w, a₁, a₂, a₃, c₁, c₂, c₃, ha₁₂, hc₁₂,
              hu12, hnadj12, hd1, hd2, hN1, hN2, hna, hnc, he12, hcase, hV6', hbal⟩
          let _ : DecidableRel (bpC4_4w4Graph G u₁ u₂ a₁ a₂ c₁ c₂ ha₁₂ hc₁₂).Adj := Classical.decRel _
          refine strongBP_of_twoVertex_subtype_step_fin hu12 _ hV6' hbal ih (fun L' hL' => ?_)
          rcases hcase with hne | ⟨rfl, hw4⟩
          · obtain ⟨Q, L_sub, hdec, hlen, _, _⟩ :=
              bp_C4_4w4_lift_distinct hu12 hnadj12 hd1 hd2 hN1 hN2 ha₁₂ hc₁₂ hna hnc he12 hne hL'
            exact ⟨Q :: L_sub, hdec, by simp [hlen]⟩
          · exact bp_C4_4w4_lift_C4_splice hu12 hnadj12 hd1 hd2 hN1 hN2 ha₁₂ hc₁₂ hna hnc he12 hw4 hL'
        · rcases hDel with ⟨v₀, u₁, hv0u1, hdv0, hdu1, hA_even, hB_deg4, hdisj_AB, hbal⟩
          classical
          exact strongBP_of_twoVertex_set_step_fin hv0u1.ne _ (delDeg6Deg4Graph_isV6Indep hV6 v₀ u₁)
            hbal ih (fun L' hL' => del_deg6_deg4_allEven_lift_induce hv0u1 hdv0 hdu1 hA_even hB_deg4 hdisj_AB hL')
      · -- Sec 4: `IsOrderMatchReducible (evenSubgraph G)` (UNCONDITIONAL ALL-`Δ`!)
        exact strongBP_of_orderMatchReducible_GE G hOM
      · -- Sec 1A: `HasDelPairCommonEvenBalanced`
        rcases hCE with ⟨u₁, u₂, w, hu12, hnadj12, hu1w, hu2w, hA_le, hB_le, hdisj, hA_ev, hB_ev, hbal⟩
        classical
        exact strongBP_of_twoVertex_set_step_fin hu12 _ (isV6Indep_induce hV6 _) hbal ih
          (fun L' hL' => del_pair_common_even_nbrs_lift_induce hu12 hnadj12 hu1w hu2w hA_le hB_le hdisj hA_ev hB_ev hL')
      · -- Sec 1B: `HasDelPairAdjEvenBalanced`
        rcases hAE with ⟨u₁, u₂, hadj12, hA_le, hB_le, hdisj, hA_ev, hB_ev, hbal⟩
        classical
        exact strongBP_of_twoVertex_set_step_fin hadj12.ne _ (isV6Indep_induce hV6 _) hbal ih
          (fun L' hL' => del_pair_adj_even_nbrs_lift_induce hadj12 hA_le hB_le hdisj hA_ev hB_ev hL')
      · -- Sec 1C: `HasDel4w4TriEdgeBalanced`
        rcases h4w4E with ⟨u₁, u₂, w, a₁, a₂, a₃, b₁, b₂, o, hu12, hnadj12, hd1, hd2, hN1, hN2,
            hdisj, how, hew, hea1, hea2, hea3, heb1, heb2, hbal⟩
        classical
        have hV6' : IsV6Indep ((G.deleteEdges {s(o, w)}).induce {z : Fin n | z ≠ u₁ ∧ z ≠ u₂}) :=
          isV6Indep_induce (isV6Indep_deleteEdges hV6 {s(o, w)}) _
        exact strongBP_of_twoVertex_set_step_fin hu12 _ hV6' hbal ih
          (fun L' hL' => del_4w4_tri_edge_lift_induce hu12 hnadj12 hd1 hd2 hN1 hN2 hdisj how hew
            hea1 hea2 hea3 heb1 heb2 hL')
      · -- Sec 2A: `HasTri22dBalanced`
        rcases hT22 with ⟨z, x, v, hdz, hNz, hNx, hv_out, hbal⟩
        classical
        have hzx : G.Adj z x := (mem_neighborFinset G z x).mp (hNz ▸ by simp)
        exact strongBP_of_twoVertex_set_step_fin hzx.ne _ (isV6Indep_induce hV6 _) hbal ih
          (fun L' hL' => tri22d_lift hNz hNx hdz hv_out hL')
      · -- Sec 2B: `HasTri24dAdjBalanced`
        rcases hT24A with ⟨z, u, v, a₁, a₂, hdz, hdu, hNz, hNu, hva1, hbal⟩
        classical
        have hzu : G.Adj z u := (mem_neighborFinset G z u).mp (hNz ▸ by simp)
        exact strongBP_of_twoVertex_set_step_fin hzu.ne _ (isV6Indep_induce hV6 _) hbal ih
          (fun L' hL' => tri24d_lift_adj hdz hdu hNz hNu hva1 hL')
      · -- Sec 2C: `HasTri24dNonAdjBalanced`
        rcases hT24N with ⟨z, u, v, a₁, a₂, hva1_ne, hdz, hdu, hNz, hNu, hnva1, hbal⟩
        classical
        have hzu : G.Adj z u := (mem_neighborFinset G z u).mp (hNz ▸ by simp)
        have hzv : G.Adj z v := (mem_neighborFinset G z v).mp (hNz ▸ by simp)
        have huv : G.Adj u v := (mem_neighborFinset G u v).mp (hNu ▸ by simp)
        have hua1 : G.Adj u a₁ := (mem_neighborFinset G u a₁).mp (hNu ▸ by simp)
        have hV6' := addOneEdgeGraph_isV6Indep_of_adj_both_and_one hV6 hzu.ne hva1_ne
          hzv.symm huv.symm (Or.inr hua1.symm)
        exact strongBP_of_twoVertex_subtype_step_fin hzu.ne _ hV6' hbal ih
          (fun L' hL' => tri24d_lift_nonadj hva1_ne hdz hdu hNz hNu hnva1 hL')
      · -- Sec 2D: `HasDel2Deg2C4Balanced`
        rcases h2D2 with ⟨x₁, x₂, u, v, hx12, hdx1, hN1, hN2, hu_out, hbal⟩
        classical
        exact strongBP_of_twoVertex_set_step_fin hx12 _ (isV6Indep_induce hV6 _) hbal ih
          (fun L' hL' => del_2deg2_C4_lift hx12 hdx1 hN1 hN2 hu_out hL')
      · -- Sec 2E: `HasDel24K22Balanced`
        rcases h24K with ⟨z, u, v₁, v₂, a₁, a₂, hv1a1_ne, hzu, hnzu, hdu, hNz, hNu, hnv1a1, hbal⟩
        classical
        have hzv1 : G.Adj z v₁ := (mem_neighborFinset G z v₁).mp (hNz ▸ by simp)
        have huv1 : G.Adj u v₁ := (mem_neighborFinset G u v₁).mp (hNu ▸ by simp)
        have hua1 : G.Adj u a₁ := (mem_neighborFinset G u a₁).mp (hNu ▸ by simp)
        have hV6' := addOneEdgeGraph_isV6Indep_of_adj_both_and_one hV6 hzu hv1a1_ne
          hzv1.symm huv1.symm (Or.inr hua1.symm)
        exact strongBP_of_twoVertex_subtype_step_fin hzu _ hV6' hbal ih
          (fun L' hL' => del_2_4_K22_lift hzu hnzu hv1a1_ne hdu hNz hNu hnv1a1 hL')
      · -- Sec 3A: `HasBPC3Balanced`
        rcases hC3 with ⟨u, v, c₁, c₂, t₃, w₃, ht3c2, hc1w3, huv, hdu, hdv, hNu, hNv, htw, hbal⟩
        classical
        have hV6' := bpC3Graph_isV6Indep hV6 huv hdu hdv hNu hNv htw ht3c2 hc1w3
        exact strongBP_of_twoVertex_subtype_step_fin huv.ne _ hV6' hbal ih (fun L' hL' => by
          obtain ⟨Q, L_sub, hdec, hlen, _, _, _, _, _⟩ :=
            bp_C3_deg4_edge_two_common_lift huv hdu hdv hNu hNv htw ht3c2 hc1w3 hL'
          exact ⟨Q :: L_sub, hdec, by simp [hlen]⟩)
      · -- Sec 3B: `HasBPC4CrossBalanced`
        rcases hC4X with ⟨u₁, u₂, v, a₁, a₂, b₁, b₂, ha1b1_ne, hu12_adj, hd1, hd2, hN1, hN2,
            hdisj, hna1b1, hnot66, hbal⟩
        classical
        have hu1a1 : G.Adj u₁ a₁ := (mem_neighborFinset G u₁ a₁).mp (hN1 ▸ by simp)
        have hu2b1 : G.Adj u₂ b₁ := (mem_neighborFinset G u₂ b₁).mp (hN2 ▸ by simp)
        have hV6' := addOneEdgeGraph_isV6Indep_of_adj_each_not_both6 hV6 ha1b1_ne
          (Or.inl hu1a1.symm) (Or.inr hu2b1.symm) hnot66
        exact strongBP_of_twoVertex_subtype_step_fin hu12_adj.ne _ hV6' hbal ih
          (fun L' hL' => bp_C4_cross_lift hu12_adj hd1 hd2 hN1 hN2 hdisj ha1b1_ne hna1b1 hL')
      · -- Sec 3C-i: `HasTwin4NonK5TwoBalanced`
        rcases hTw2 with ⟨u₁, u₂, c₁, c₂, c₃, hc12, hc23, hu12_adj, hd1, hd2, hN1, hN2, hnc12, hnc23, hbal⟩
        classical
        have hV6' := twin4TwoEdgesGraph_isV6Indep hV6 hu12_adj hd1 hN1 hN2 hc12 hc23
        exact strongBP_of_twoVertex_subtype_step_fin hu12_adj.ne _ hV6' hbal ih
          (fun L' hL' => twin4_nonK5_lift_twoNonEdges hu12_adj hd1 hN1 hN2 hc12 hc23 hnc12 hnc23 hL')
      · -- Sec 3C-ii: `HasTwin4NonK5OneBalanced`
        rcases hTw1 with ⟨u₁, u₂, c₁, c₂, c₃, hc12, hu12_adj, hd1, hd2, hN1, hN2, hnc12, hc23_adj, hbal⟩
        classical
        have hu1c1 : G.Adj u₁ c₁ := (mem_neighborFinset G u₁ c₁).mp (hN1 ▸ by simp)
        have hu2c1 : G.Adj u₂ c₁ := (mem_neighborFinset G u₂ c₁).mp (hN2 ▸ by simp)
        have hu1c2 : G.Adj u₁ c₂ := (mem_neighborFinset G u₁ c₂).mp (hN1 ▸ by simp)
        have hV6' := addOneEdgeGraph_isV6Indep_of_adj_both_and_one hV6 hu12_adj.ne hc12
          hu1c1.symm hu2c1.symm (Or.inl hu1c2.symm)
        exact strongBP_of_twoVertex_subtype_step_fin hu12_adj.ne _ hV6' hbal ih
          (fun L' hL' => twin4_nonK5_lift_oneNonEdge hu12_adj hd1 hN1 hN2 hc12 hnc12 hc23_adj hL')
      · -- Sec 3D: `HasBPC4EdgeBalanced`
        rcases hC4E with ⟨u₁, u₂, t₁, t₂, t₃, w₁, w₂, w₃, ht12, hw12, hu12_adj, hd1, hd2, hN1, hN2,
            hnt, hnw, he12, hcase, hV6', hbal⟩
        let _ : DecidableRel (bpC4_4w4Graph G u₁ u₂ t₁ t₂ w₁ w₂ ht12 hw12).Adj := Classical.decRel _
        refine strongBP_of_twoVertex_subtype_step_fin hu12_adj.ne _ hV6' hbal ih (fun L' hL' => ?_)
        rcases hcase with hne | ⟨rfl, hv4⟩
        · let iso : bpC4_4w4Graph G u₁ u₂ t₁ t₂ w₁ w₂ ht12 hw12 ≃g
              bpC4Graph G u₁ u₂ t₁ t₂ w₁ w₂ ht12 hw12 :=
            { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
          let L'' : List (PathPiece (bpC4Graph G u₁ u₂ t₁ t₂ w₁ w₂ ht12 hw12)) :=
            L'.map (PathPiece.map iso.toHom iso.injective)
          have hL'' : IsPathListDecomp (bpC4Graph G u₁ u₂ t₁ t₂ w₁ w₂ ht12 hw12) L'' :=
            ⟨hL'.1.map iso.toHom iso.injective, by
              rw [edgeUnion_map, hL'.2]
              ext e; induction e using Sym2.ind with
              | _ x y => simp [iso]; exact Iff.rfl⟩
          obtain ⟨Q, L_sub, hdec, hlen, _, _, _, _, _, _⟩ :=
            bp_C4_deg4_edge_nonadj_lift hu12_adj hd1 hd2 hN1 hN2 hnt hnw hne he12 ht12 hw12 hL''
          exact ⟨Q :: L_sub, hdec, by simp [hlen, L'']⟩
        · exact bp_C4_C3_splice_lift hu12_adj hd1 hd2 hN1 hN2 ht12 hw12 hnt hnw he12 hv4 hL'
    · exact hrem n G hconn hV6 hred

/-- **Master Upgraded Chu–Fan–Liu (2021) `StrongBP` Theorem (Arbitrary Finite Type `V`):** -/
theorem strongBP_of_isV6Indep_full_of_remaining
    (hrem : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → ¬ HasCFLFullReduction H → StrongBP H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hV6 : IsV6Indep G) :
    StrongBP G := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Gfin : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let iso : G ≃g Gfin := { toEquiv := e, map_rel_iff' := by intro x y; simp [Gfin] }
  have hGfin_conn : Gfin.Connected := by
    have hne : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.choice hconn.nonempty)⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro a b
    obtain ⟨w⟩ := hconn (e.symm a) (e.symm b)
    exact ⟨(w.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hGfin_V6 : IsV6Indep Gfin := isV6Indep_of_iso iso hV6
  exact strongBP_of_iso iso.symm
    (strongBP_of_isV6Indep_full_fin_of_remaining hrem (Fintype.card V) Gfin hGfin_conn hGfin_V6)

/-- **Master Upgraded Chu–Fan–Liu (2021) Erdős #583 Theorem (Arbitrary Finite Type `V`):**
Every connected graph `G` with `Δ(G) ≤ 6` and `V₆(G)` an independent set decomposes into at most
`⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint paths, reduced cleanly to the ultra-sharp
`¬ HasCFLFullReduction` core! -/
theorem erdos_583_of_isV6Indep_full_of_remaining
    (hrem : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → IsV6Indep H → ¬ HasCFLFullReduction H → StrongBP H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hV6 : IsV6Indep G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hL, hlen⟩ :=
    erdos_583_of_strongBP (strongBP_of_isV6Indep_full_of_remaining hrem G hconn hV6)
  obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [Erdos583.C6Api.ceil_div_two_eq]
  omega

end Erdos583.T2ChuFanLiu2021Uncond
