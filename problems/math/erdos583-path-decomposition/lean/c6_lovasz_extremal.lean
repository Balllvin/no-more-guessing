import C6LovaszFull
import C3CycleKill
import C1LocalPivot
import C5PyberClean

/-!
# Erdős Problem 583 — Extremal Minimal-Cycle Lovász Launchpad & Book Proof #4 (Coworker 6)

Builds the Lean 4 extremal Lovász infrastructure (ready for Favaron–Kouider `Δ ≤ 4` and
Bonamy–Perrett `Δ ≤ 5`) AND proves Book Proof #4 (`clean_odd_by_even_path` /
`erdos_583_odd_g_le_five_ne_K5`):

### Part 1: Minimal-Cycle Lovász Decomposition (`exists_min_cycle_lovasz_decomp`)
- `cycleCount D`, `pathCount D`, `cycleEdgeSum D`, `IsMinCycleDecomp G B D`.
- `exists_min_cycle_lovasz_decomp`: for ANY graph `G` and budget `B ≥ Fintype.card V / 2`,
  a valid `Piece G` decomposition minimizing `(cycleCount D, cycleEdgeSum D)` lexicographically.
- Surgery primitives: `replace_one_with_two`, `replace_two_with_one`, `replace_two_with_two`.
- **Extremal Forbidden Configurations:**
  1. `minimal_no_spare_slot`: `0 < cycleCount D → D.length = B`.
  2. `minimal_odd_has_path`: on odd `n = 2k + 1` at budget `⌈n/2⌉ = k + 1`,
     `0 < cycleCount D → 2 ≤ pathCount D`!
  3. `minimal_no_disjoint_merge` & `minimal_no_path_merge`: no two paths in `D` can merge into one
     path when `0 < cycleCount D`.
  4. `minimal_no_S1`: forbids `C3CycleKill.cycle_path_first_hit_split` (`S1`).
  5. `minimal_no_S3`: forbids `C3CycleKill.two_cycles_touch_split` (`S3`).
  6. `minimal_no_S4`: forbids `C3CycleKill.cycle_path_endpoint_posa` (`S4`).

### Part 2: Book Proof #4 (`clean_odd_by_even_path` & `erdos_583_odd_g_le_five_ne_K5`)
Parameterized by `hPyber` (exact type of `C5PyberClean.pyber_1996_clean`):
- `clean_odd_by_even_path`: deleting any simple path `P` whose endpoints are even-degree vertices
  and whose removal leaves `IsEvenForest (delEdges G P.edgeSet)` yields a **clean** pure path
  decomposition of `G` of size `≤ Fintype.card V / 2 + 1`!
- `erdos_583_odd_g_le_five_ne_K5`: for ANY odd-order graph `G` with `(evenVerts G).card ≤ 5` and
  `G[V_E] ≠ K_5` (covering ALL odd `g ≤ 3` and ALL non-`K_5` `g = 5`!), `G` admits a **clean**
  pure path decomposition of size `≤ (Fintype.card V + 1) / 2` (and hence satisfies `Erdos583`)!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C6LovaszFull
open Erdos583.C3CycleKill
open Erdos583.C1LocalPivot

namespace Erdos583.C6LovaszExtremal

/-! ## 1. Cycle-Count / Path-Count / Cycle-Edge-Sum Measures & Extremal Existence -/

/-- Number of cycle pieces in `D`. -/
def cycleCount {V : Type*} {G : SimpleGraph V} (D : List (Piece G)) : ℕ :=
  D.countP (fun a => match a with | Piece.cycle _ => true | Piece.path _ => false)

/-- Number of path pieces in `D`. -/
def pathCount {V : Type*} {G : SimpleGraph V} (D : List (Piece G)) : ℕ :=
  D.countP (fun a => match a with | Piece.path _ => true | Piece.cycle _ => false)

/-- Sum of edge counts (walk lengths) of all cycle pieces in `D`. -/
def cycleEdgeSum {V : Type*} {G : SimpleGraph V} (D : List (Piece G)) : ℕ :=
  (D.map (fun a => match a with | Piece.cycle C => C.walk.length | Piece.path _ => 0)).sum

lemma pathCount_add_cycleCount {V : Type*} {G : SimpleGraph V} (D : List (Piece G)) :
    pathCount D + cycleCount D = D.length := by
  induction D with
  | nil => simp [pathCount, cycleCount]
  | cons a t ih =>
    cases a <;> simp only [pathCount, cycleCount, List.countP_cons, List.length_cons,
      Bool.false_eq_true, ↓reduceIte, add_zero] at ih ⊢ <;> omega

lemma cycleCount_le_length {V : Type*} {G : SimpleGraph V} (D : List (Piece G)) :
    cycleCount D ≤ D.length := by
  have := pathCount_add_cycleCount D; omega

lemma cycleCount_nil {V : Type*} {G : SimpleGraph V} :
    cycleCount ([] : List (Piece G)) = 0 := rfl

lemma cycleCount_cons {V : Type*} {G : SimpleGraph V} (a : Piece G) (D : List (Piece G)) :
    cycleCount (a :: D) = cycleCount D + match a with | Piece.cycle _ => 1 | Piece.path _ => 0 := by
  cases a <;> simp [cycleCount]

lemma cycleCount_cons_path {V : Type*} {G : SimpleGraph V} (P : PathPiece G) (D : List (Piece G)) :
    cycleCount (Piece.path P :: D) = cycleCount D := by
  simp [cycleCount]

lemma cycleCount_cons_cycle {V : Type*} {G : SimpleGraph V} (C : CyclePiece G) (D : List (Piece G)) :
    cycleCount (Piece.cycle C :: D) = cycleCount D + 1 := by
  simp [cycleCount]

lemma cycleCount_pos_iff {V : Type*} {G : SimpleGraph V} (D : List (Piece G)) :
    0 < cycleCount D ↔ ∃ (i : Fin D.length) (C : CyclePiece G), D[i.val] = Piece.cycle C := by
  constructor
  · intro hpos
    unfold cycleCount at hpos
    rw [List.countP_pos_iff] at hpos
    rcases hpos with ⟨a, ha, hpred⟩
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    cases hDi : D[i] with
    | path _ => rw [hDi] at hpred; simp at hpred
    | cycle C => exact ⟨⟨i, hi⟩, C, hDi⟩
  · rintro ⟨i, C, hDi⟩
    unfold cycleCount
    rw [List.countP_pos_iff]
    exact ⟨D[i.val], List.getElem_mem i.isLt, by rw [hDi]⟩

/-- A `Piece G` decomposition `D` within budget `B` minimizing `(cycleCount D, cycleEdgeSum D)`
lexicographically. -/
structure IsMinCycleDecomp {V : Type*} (G : SimpleGraph V) (B : ℕ) (D : List (Piece G)) : Prop where
  decomp : IsPieceDecomp G D
  len_le : D.length ≤ B
  min_cycles : ∀ D' : List (Piece G), IsPieceDecomp G D' → D'.length ≤ B →
    cycleCount D ≤ cycleCount D'
  min_edgeSum : ∀ D' : List (Piece G), IsPieceDecomp G D' → D'.length ≤ B →
    cycleCount D' = cycleCount D → cycleEdgeSum D ≤ cycleEdgeSum D'

/-- **Existence of a Lexicographically Minimal-Cycle Lovász Decomposition:**
For any finite simple graph `G` and any budget `B ≥ Fintype.card V / 2`, there exists a valid
`Piece G` decomposition `D` with `D.length ≤ B` minimizing `(cycleCount D, cycleEdgeSum D)`! -/
theorem exists_min_cycle_lovasz_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : ℕ) (hB : Fintype.card V / 2 ≤ B) :
    ∃ D : List (Piece G), IsMinCycleDecomp G B D := by
  classical
  have hP1 : ∃ k : ℕ, ∃ D : List (Piece G), IsPieceDecomp G D ∧ D.length ≤ B ∧ cycleCount D = k := by
    obtain ⟨D₀, hD₀, hlen₀⟩ := lovasz_1968_list G.edgeFinset.card G le_rfl
    exact ⟨cycleCount D₀, D₀, hD₀, le_trans hlen₀ hB, rfl⟩
  let k₀ : ℕ := Nat.find hP1
  have hk₀_spec : ∃ D : List (Piece G), IsPieceDecomp G D ∧ D.length ≤ B ∧ cycleCount D = k₀ :=
    Nat.find_spec hP1
  have hk₀_min : ∀ D' : List (Piece G), IsPieceDecomp G D' → D'.length ≤ B → k₀ ≤ cycleCount D' :=
    fun D' hD' hlen' => Nat.find_min' hP1 ⟨D', hD', hlen', rfl⟩
  have hP2 : ∃ s : ℕ, ∃ D : List (Piece G),
      IsPieceDecomp G D ∧ D.length ≤ B ∧ cycleCount D = k₀ ∧ cycleEdgeSum D = s := by
    obtain ⟨D₁, hD₁, hlen₁, hcyc₁⟩ := hk₀_spec
    exact ⟨cycleEdgeSum D₁, D₁, hD₁, hlen₁, hcyc₁, rfl⟩
  let s₀ : ℕ := Nat.find hP2
  obtain ⟨D, hD, hlen, hcyc, hsum⟩ := Nat.find_spec hP2
  refine ⟨D, hD, hlen, ?_, ?_⟩
  · intro D' hD' hlen'
    rw [hcyc]; exact hk₀_min D' hD' hlen'
  · intro D' hD' hlen' hcyc'
    rw [hsum]
    exact Nat.find_min' hP2 ⟨D', hD', hlen', hcyc'.trans hcyc, rfl⟩

/-! ## 2. Clean `Piece G` List-Surgery Primitives -/

lemma cycleCount_set {V : Type*} {G : SimpleGraph V}
    (D : List (Piece G)) (i : Fin D.length) (a' : Piece G) :
    cycleCount (D.set i.val a') + cycleCount [D[i.val]] = cycleCount [a'] + cycleCount D := by
  induction D with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, cycleCount_cons, cycleCount_nil]
      cases a <;> cases a' <;> omega
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ]
      have hsub := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
      dsimp only at hsub
      rw [cycleCount_cons a (t.set k a'), cycleCount_cons a t]
      omega

lemma cycleCount_eraseIdx {V : Type*} {G : SimpleGraph V}
    (D : List (Piece G)) (i : Fin D.length) :
    cycleCount (D.eraseIdx i.val) + cycleCount [D[i.val]] = cycleCount D := by
  induction D with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [List.eraseIdx_cons_zero, List.getElem_cons_zero, cycleCount_cons, cycleCount_nil]
      omega
    | succ k =>
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ]
      have hsub := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
      dsimp only at hsub
      rw [cycleCount_cons a (t.eraseIdx k), cycleCount_cons a t]
      omega

lemma piecePairwiseDisj_eraseIdx {V : Type*} {G : SimpleGraph V}
    {D : List (Piece G)} (hD : PiecePairwiseDisj D) (i : Fin D.length) :
    PiecePairwiseDisj (D.eraseIdx i.val) :=
  hD.sublist (List.eraseIdx_sublist D i.val)

lemma pieceEdgeUnion_eraseIdx {V : Type*} {G : SimpleGraph V}
    (D : List (Piece G)) (i : Fin D.length) (hD : PiecePairwiseDisj D) :
    pieceEdgeUnion (D.eraseIdx i.val) = pieceEdgeUnion D \ (D[i.val]).edgeSet := by
  have hmem_erase : ∀ (L : List (Piece G)) (i : Fin L.length) (a : Piece G),
      a ∈ L.eraseIdx i.val → ∃ j : Fin L.length, j ≠ i ∧ L[j.val] = a := by
    intro L
    induction L with
    | nil => intro i; exact Fin.elim0 i
    | cons x xs ih =>
      intro i a ha
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        simp only [List.eraseIdx_cons_zero] at ha
        rw [List.mem_iff_getElem] at ha
        rcases ha with ⟨j, hj, rfl⟩
        exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, (by intro h; cases h), rfl⟩
      | succ k =>
        simp only [List.eraseIdx_cons_succ, List.mem_cons] at ha
        rcases ha with rfl | hmem
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, (by intro h; cases h), rfl⟩
        · obtain ⟨j, hjk, hj_eq⟩ := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ a hmem
          refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_, hj_eq⟩
          intro h; apply hjk; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  have hmem_of_ne : ∀ (L : List (Piece G)) (i j : Fin L.length),
      j ≠ i → L[j.val] ∈ L.eraseIdx i.val := by
    intro L
    induction L with
    | nil => intro i; exact Fin.elim0 i
    | cons x xs ih =>
      intro i j hji
      rcases i with ⟨ii, hii⟩
      rcases j with ⟨jj, hjj⟩
      cases ii with
      | zero =>
        cases jj with
        | zero => exact absurd rfl hji
        | succ jj' => simp [List.getElem_mem]
      | succ ii' =>
        cases jj with
        | zero => simp
        | succ jj' =>
          simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.mem_cons]
          right
          exact ih ⟨ii', Nat.lt_of_succ_lt_succ hii⟩ ⟨jj', Nat.lt_of_succ_lt_succ hjj⟩
            (fun h => hji (Fin.ext (congrArg (· + 1) (congrArg Fin.val h))))
  ext e
  simp only [pieceEdgeUnion, Set.mem_iUnion, Set.mem_sdiff, exists_prop]
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨j, hji, rfl⟩ := hmem_erase D i a ha
    refine ⟨⟨D[j.val], List.getElem_mem j.isLt, he⟩, ?_⟩
    intro hei
    exact Set.disjoint_left.mp (piecePairwiseDisj_getElem_disjoint hD hji) he hei
  · rintro ⟨⟨a, ha, he⟩, heNot⟩
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨j, hj, rfl⟩
    have hji : (⟨j, hj⟩ : Fin D.length) ≠ i := by
      intro h
      have heq : D[j] = D[i.val] := by congr 1; exact congrArg Fin.val h
      exact heNot (heq ▸ he)
    exact ⟨D[j], hmem_of_ne D i ⟨j, hj⟩ hji, he⟩

/-- Replace ONE piece `D[i]` by TWO edge-disjoint pieces `a₁, a₂` covering `(D[i]).edgeSet`. -/
lemma replace_one_with_two {V : Type*} {G : SimpleGraph V}
    {D : List (Piece G)} (hD : IsPieceDecomp G D) (i : Fin D.length) (a₁ a₂ : Piece G)
    (h12 : Disjoint a₁.edgeSet a₂.edgeSet)
    (hcov : a₁.edgeSet ∪ a₂.edgeSet = (D[i.val]).edgeSet) :
    ∃ D' : List (Piece G),
      IsPieceDecomp G D' ∧
      D'.length = D.length + 1 ∧
      cycleCount D' + cycleCount [D[i.val]] = cycleCount [a₁, a₂] + cycleCount D := by
  let Drest := D.eraseIdx i.val
  let D' := a₁ :: a₂ :: Drest
  have hrest_disj : PiecePairwiseDisj Drest := piecePairwiseDisj_eraseIdx hD.1 i
  have hrest_union : pieceEdgeUnion Drest = pieceEdgeUnion D \ (D[i.val]).edgeSet :=
    pieceEdgeUnion_eraseIdx D i hD.1
  have hdisj_from_rest : ∀ a : Piece G, a.edgeSet ⊆ (D[i.val]).edgeSet →
      ∀ b ∈ Drest, Disjoint a.edgeSet b.edgeSet := by
    intro a hsub b hb
    rw [Set.disjoint_left]
    intro e hea heb
    have hm : e ∈ pieceEdgeUnion Drest := Set.mem_iUnion₂.mpr ⟨b, hb, heb⟩
    rw [hrest_union] at hm
    exact hm.2 (hsub hea)
  have h1_sub : a₁.edgeSet ⊆ (D[i.val]).edgeSet := hcov ▸ Set.subset_union_left
  have h2_sub : a₂.edgeSet ⊆ (D[i.val]).edgeSet := hcov ▸ Set.subset_union_right
  refine ⟨D', ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PiecePairwiseDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, hdisj_from_rest a₂ h2_sub, hrest_disj⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb_rest
    · exact h12
    · exact hdisj_from_rest a₁ h1_sub b hb_rest
  · have hDi_sub : (D[i.val]).edgeSet ⊆ pieceEdgeUnion D :=
      fun e he => Set.mem_iUnion₂.mpr ⟨D[i.val], List.getElem_mem i.isLt, he⟩
    have hunion_eq : pieceEdgeUnion D' = a₁.edgeSet ∪ a₂.edgeSet ∪ pieceEdgeUnion Drest := by
      ext e
      simp only [D', pieceEdgeUnion, Set.mem_iUnion, List.mem_cons, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨b, rfl | rfl | hb, he⟩
        · exact Or.inl (Or.inl he)
        · exact Or.inl (Or.inr he)
        · exact Or.inr ⟨b, hb, he⟩
      · rintro ((he | he) | ⟨b, hb, he⟩)
        · exact ⟨a₁, Or.inl rfl, he⟩
        · exact ⟨a₂, Or.inr (Or.inl rfl), he⟩
        · exact ⟨b, Or.inr (Or.inr hb), he⟩
    rw [hunion_eq, hcov, hrest_union, Set.union_sdiff_cancel hDi_sub, hD.2]
  · dsimp only [D', Drest]
    rw [List.length_cons, List.length_cons, List.length_eraseIdx_of_lt i.isLt]
    have := i.isLt; omega
  · have her := cycleCount_eraseIdx D i
    dsimp only [D', Drest]
    simp only [cycleCount_cons, cycleCount_nil] at her ⊢
    omega

/-- Replace TWO distinct pieces `D[i], D[j]` by TWO edge-disjoint pieces `a₁, a₂` covering their
union. Preserves `D.length` EXACTLY! -/
lemma replace_two_with_two {V : Type*} {G : SimpleGraph V}
    {D : List (Piece G)} (hD : IsPieceDecomp G D) {i j : Fin D.length} (hij : i ≠ j)
    (a₁ a₂ : Piece G) (h12 : Disjoint a₁.edgeSet a₂.edgeSet)
    (hcov : a₁.edgeSet ∪ a₂.edgeSet = (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet) :
    ∃ D' : List (Piece G),
      IsPieceDecomp G D' ∧
      D'.length = D.length ∧
      cycleCount D' + cycleCount [D[i.val], D[j.val]] = cycleCount [a₁, a₂] + cycleCount D := by
  let D' := (D.set i.val a₁).set j.val a₂
  have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have hsub_ij : ∀ a : Piece G, a.edgeSet ⊆ (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet →
      ∀ k : Fin D.length, k ≠ i → k ≠ j → Disjoint a.edgeSet (D[k.val]).edgeSet := by
    intro a hsub k hki hkj
    refine Disjoint.mono_left hsub ?_
    rw [Set.disjoint_union_left]
    exact ⟨piecePairwiseDisj_getElem_disjoint hD.1 hki.symm,
           piecePairwiseDisj_getElem_disjoint hD.1 hkj.symm⟩
  have h1_sub : a₁.edgeSet ⊆ (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet := hcov ▸ Set.subset_union_left
  have h2_sub : a₂.edgeSet ⊆ (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet := hcov ▸ Set.subset_union_right
  have hD'_len : D'.length = D.length := by simp [D']
  refine ⟨D', ⟨?_, ?_⟩, hD'_len, ?_⟩
  · rw [PiecePairwiseDisj, List.pairwise_iff_getElem]
    intro x y hx hy hxy
    simp only [hD'_len] at hx hy
    have hget : ∀ (k : ℕ) (hk : k < D.length),
        D'[k]'(by omega) =
          if k = j.val then a₂ else if k = i.val then a₁ else D[k] := by
      intro k hk
      dsimp only [D']
      by_cases hkj : k = j.val
      · subst hkj; simp [List.getElem_set_self]
      · rw [if_neg hkj, List.getElem_set_ne (Ne.symm hkj)]
        by_cases hki : k = i.val
        · subst hki; simp [List.getElem_set_self]
        · rw [if_neg hki, List.getElem_set_ne (Ne.symm hki)]
    rw [hget x hx, hget y hy]
    by_cases hxj : x = j.val
    · have hyj : y ≠ j.val := by omega
      rw [if_pos hxj, if_neg hyj]
      by_cases hyi : y = i.val
      · rw [if_pos hyi]; exact h12.symm
      · rw [if_neg hyi]
        exact hsub_ij a₂ h2_sub ⟨y, hy⟩ (fun h => hyi (congrArg Fin.val h))
          (fun h => hyj (congrArg Fin.val h))
    · rw [if_neg hxj]
      by_cases hxi : x = i.val
      · rw [if_pos hxi]
        by_cases hyj : y = j.val
        · rw [if_pos hyj]; exact h12
        · have hyi : y ≠ i.val := by omega
          rw [if_neg hyj, if_neg hyi]
          exact hsub_ij a₁ h1_sub ⟨y, hy⟩ (fun h => hyi (congrArg Fin.val h))
            (fun h => hyj (congrArg Fin.val h))
      · rw [if_neg hxi]
        by_cases hyj : y = j.val
        · rw [if_pos hyj]
          exact (hsub_ij a₂ h2_sub ⟨x, hx⟩ (fun h => hxi (congrArg Fin.val h))
            (fun h => hxj (congrArg Fin.val h))).symm
        · rw [if_neg hyj]
          by_cases hyi : y = i.val
          · rw [if_pos hyi]
            exact (hsub_ij a₁ h1_sub ⟨x, hx⟩ (fun h => hxi (congrArg Fin.val h))
              (fun h => hxj (congrArg Fin.val h))).symm
          · rw [if_neg hyi]
            exact List.pairwise_iff_getElem.mp hD.1 x y hx hy hxy
  · rw [← hD.2]
    ext e
    simp only [pieceEdgeUnion, Set.mem_iUnion, exists_prop]
    have hget : ∀ (k : ℕ) (hk : k < D.length),
        D'[k]'(by omega) =
          if k = j.val then a₂ else if k = i.val then a₁ else D[k] := by
      intro k hk
      dsimp only [D']
      by_cases hkj : k = j.val
      · subst hkj; simp [List.getElem_set_self]
      · rw [if_neg hkj, List.getElem_set_ne (Ne.symm hkj)]
        by_cases hki : k = i.val
        · subst hki; simp [List.getElem_set_self]
        · rw [if_neg hki, List.getElem_set_ne (Ne.symm hki)]
    constructor
    · rintro ⟨a, ha, he⟩
      rw [List.mem_iff_getElem] at ha
      rcases ha with ⟨k, hk, rfl⟩
      have hkD : k < D.length := by omega
      rw [hget k hkD] at he
      by_cases hkj : k = j.val
      · rw [if_pos hkj] at he
        have hmem : e ∈ (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet := h2_sub he
        rcases hmem with h1 | h2
        · exact ⟨D[i.val], List.getElem_mem i.isLt, h1⟩
        · exact ⟨D[j.val], List.getElem_mem j.isLt, h2⟩
      · rw [if_neg hkj] at he
        by_cases hki : k = i.val
        · rw [if_pos hki] at he
          have hmem : e ∈ (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet := h1_sub he
          rcases hmem with h1 | h2
          · exact ⟨D[i.val], List.getElem_mem i.isLt, h1⟩
          · exact ⟨D[j.val], List.getElem_mem j.isLt, h2⟩
        · rw [if_neg hki] at he
          exact ⟨D[k], List.getElem_mem hkD, he⟩
    · rintro ⟨a, ha, he⟩
      rw [List.mem_iff_getElem] at ha
      rcases ha with ⟨k, hk, rfl⟩
      by_cases hki : k = i.val
      · subst hki
        have hmem : e ∈ a₁.edgeSet ∪ a₂.edgeSet := hcov.symm ▸ Or.inl he
        rcases hmem with h1 | h2
        · refine ⟨D'[i.val]'(by omega), List.getElem_mem (by omega), ?_⟩
          rw [hget i.val i.isLt, if_neg hij_val, if_pos rfl]; exact h1
        · refine ⟨D'[j.val]'(by omega), List.getElem_mem (by omega), ?_⟩
          rw [hget j.val j.isLt, if_pos rfl]; exact h2
      · by_cases hkj : k = j.val
        · subst hkj
          have hmem : e ∈ a₁.edgeSet ∪ a₂.edgeSet := hcov.symm ▸ Or.inr he
          rcases hmem with h1 | h2
          · refine ⟨D'[i.val]'(by omega), List.getElem_mem (by omega), ?_⟩
            rw [hget i.val i.isLt, if_neg hij_val, if_pos rfl]; exact h1
          · refine ⟨D'[j.val]'(by omega), List.getElem_mem (by omega), ?_⟩
            rw [hget j.val j.isLt, if_pos rfl]; exact h2
        · refine ⟨D'[k]'(by omega), List.getElem_mem (by omega), ?_⟩
          rw [hget k hk, if_neg hkj, if_neg hki]; exact he
  · have h1 := cycleCount_set D i a₁
    let D₁ := D.set i.val a₁
    have h2 := cycleCount_set D₁ ⟨j.val, by simp [D₁]⟩ a₂
    have hD₁j : D₁[j.val]'(by simp [D₁]) = D[j.val] := List.getElem_set_ne hij_val _
    rw [hD₁j] at h2
    change cycleCount D₁ + cycleCount [D[i.val]] = cycleCount [a₁] + cycleCount D at h1
    change cycleCount D' + cycleCount [D[j.val]] = cycleCount [a₂] + cycleCount D₁ at h2
    simp only [cycleCount_cons, cycleCount_nil] at h1 h2 ⊢
    omega

/-- Replace TWO distinct pieces `D[i], D[j]` by ONE piece `a` covering their union.
Strictly shrinks `D.length` by 1! -/
lemma replace_two_with_one {V : Type*} {G : SimpleGraph V}
    {D : List (Piece G)} (hD : IsPieceDecomp G D) {i j : Fin D.length} (hij : i ≠ j)
    (a : Piece G) (hcov : a.edgeSet = (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet) :
    ∃ D' : List (Piece G),
      IsPieceDecomp G D' ∧
      D'.length + 1 = D.length ∧
      cycleCount D' + cycleCount [D[i.val], D[j.val]] = cycleCount [a] + cycleCount D := by
  let D₁ := D.set i.val a
  let j₁ : Fin D₁.length := ⟨j.val, by simp [D₁]⟩
  let D' := D₁.eraseIdx j₁.val
  have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have hD₁_len : D₁.length = D.length := List.length_set
  have hD'_len : D'.length + 1 = D.length := by
    dsimp only [D', j₁]
    rw [List.length_eraseIdx_of_lt (by omega)]
    have := j.isLt; omega
  have hmem_D' : ∀ x ∈ D', x = a ∨ ∃ k : Fin D.length, k ≠ i ∧ k ≠ j ∧ D[k.val] = x := by
    intro x hx
    -- Every element of `D₁.eraseIdx j.val` comes from `D₁[k]` for some `k ≠ j.val`!
    have hmem_erase : ∀ (L : List (Piece G)) (idx : Fin L.length) (y : Piece G),
        y ∈ L.eraseIdx idx.val → ∃ k : Fin L.length, k ≠ idx ∧ L[k.val] = y := by
      intro L
      induction L with
      | nil => intro idx; exact Fin.elim0 idx
      | cons hd tl ih =>
        intro idx y hy
        rcases idx with ⟨m, hm⟩
        cases m with
        | zero =>
          simp only [List.eraseIdx_cons_zero] at hy
          rw [List.mem_iff_getElem] at hy
          rcases hy with ⟨k, hk, rfl⟩
          exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, (by intro h; cases h), rfl⟩
        | succ m' =>
          simp only [List.eraseIdx_cons_succ, List.mem_cons] at hy
          rcases hy with rfl | hmem
          · exact ⟨⟨0, Nat.zero_lt_succ _⟩, (by intro h; cases h), rfl⟩
          · obtain ⟨k, hkm, hk_eq⟩ := ih ⟨m', Nat.lt_of_succ_lt_succ hm⟩ y hmem
            refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ?_, hk_eq⟩
            intro h; apply hkm; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
    obtain ⟨k, hkj₁, rfl⟩ := hmem_erase D₁ j₁ x hx
    have hkj : k.val ≠ j.val := fun h => hkj₁ (Fin.ext h)
    by_cases hki : k.val = i.val
    · left; dsimp only [D₁]; simp [hki]
    · right
      refine ⟨⟨k.val, by omega⟩, fun h => hki (congrArg Fin.val h), fun h => hkj (congrArg Fin.val h), ?_⟩
      dsimp only [D₁]; exact (List.getElem_set_ne (Ne.symm hki) _).symm
  have hsub_disj : ∀ k : Fin D.length, k ≠ i → k ≠ j → Disjoint a.edgeSet (D[k.val]).edgeSet := by
    intro k hki hkj
    rw [hcov, Set.disjoint_union_left]
    exact ⟨piecePairwiseDisj_getElem_disjoint hD.1 hki.symm,
           piecePairwiseDisj_getElem_disjoint hD.1 hkj.symm⟩
  -- Prove `PiecePairwiseDisj D'` cleanly by indexing `D₁.eraseIdx j.val`!
  have hD'_disj : PiecePairwiseDisj D' := by
    rw [PiecePairwiseDisj, List.pairwise_iff_getElem]
    intro x y hx hy hxy
    -- Map `x < y < D'.length` back to indices `px < py < D.length` both `≠ j.val`!
    let mapIdx (t : ℕ) : ℕ := if t < j.val then t else t + 1
    have hget_er : ∀ (t : ℕ) (ht : t < D'.length),
        D'[t]'ht = D₁[mapIdx t]'(by dsimp only [mapIdx]; split_ifs <;> omega) := by
      intro t ht
      dsimp only [D', j₁, mapIdx]
      rw [List.getElem_eraseIdx]
      split_ifs <;> rfl
    rw [hget_er x hx, hget_er y hy]
    have hpx_lt : mapIdx x < D.length := by dsimp only [mapIdx]; split_ifs <;> omega
    have hpy_lt : mapIdx y < D.length := by dsimp only [mapIdx]; split_ifs <;> omega
    have hpx_lt_py : mapIdx x < mapIdx y := by dsimp only [mapIdx]; split_ifs <;> omega
    have hpx_ne_j : mapIdx x ≠ j.val := by dsimp only [mapIdx]; split_ifs <;> omega
    have hpy_ne_j : mapIdx y ≠ j.val := by dsimp only [mapIdx]; split_ifs <;> omega
    by_cases hpxi : mapIdx x = i.val
    · have hpyi : mapIdx y ≠ i.val := by omega
      have h1 : D₁[mapIdx x]'(by omega) = a := by dsimp only [D₁]; simp [hpxi]
      have h2 : D₁[mapIdx y]'(by omega) = D[mapIdx y]'hpy_lt := by
        dsimp only [D₁]; exact List.getElem_set_ne (Ne.symm hpyi) _
      rw [h1, h2]
      exact hsub_disj ⟨mapIdx y, hpy_lt⟩ (fun h => hpyi (congrArg Fin.val h))
        (fun h => hpy_ne_j (congrArg Fin.val h))
    · have h1 : D₁[mapIdx x]'(by omega) = D[mapIdx x]'hpx_lt := by
        dsimp only [D₁]; exact List.getElem_set_ne (Ne.symm hpxi) _
      by_cases hpyi : mapIdx y = i.val
      · have h2 : D₁[mapIdx y]'(by omega) = a := by dsimp only [D₁]; simp [hpyi]
        rw [h1, h2]
        exact (hsub_disj ⟨mapIdx x, hpx_lt⟩ (fun h => hpxi (congrArg Fin.val h))
          (fun h => hpx_ne_j (congrArg Fin.val h))).symm
      · have h2 : D₁[mapIdx y]'(by omega) = D[mapIdx y]'hpy_lt := by
          dsimp only [D₁]; exact List.getElem_set_ne (Ne.symm hpyi) _
        rw [h1, h2]
        exact List.pairwise_iff_getElem.mp hD.1 (mapIdx x) (mapIdx y) hpx_lt hpy_lt hpx_lt_py
  have hD'_union : pieceEdgeUnion D' = G.edgeSet := by
    rw [← hD.2]
    ext e
    simp only [pieceEdgeUnion, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, he⟩
      rcases hmem_D' x hx with rfl | ⟨k, _, _, rfl⟩
      · rw [hcov] at he
        rcases he with h1 | h2
        · exact ⟨D[i.val], List.getElem_mem i.isLt, h1⟩
        · exact ⟨D[j.val], List.getElem_mem j.isLt, h2⟩
      · exact ⟨D[k.val], List.getElem_mem k.isLt, he⟩
    · rintro ⟨x, hx, he⟩
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨k, hk, rfl⟩
      have hmem_of_ne : ∀ (t : ℕ) (ht : t < D₁.length), t ≠ j.val → D₁[t]'ht ∈ D' := by
        intro t ht htj
        rw [List.mem_iff_getElem]
        by_cases hlt : t < j.val
        · refine ⟨t, by omega, ?_⟩
          have hlt' : t < (D₁.eraseIdx j₁.val).length := by change t < D'.length; omega
          dsimp only [D']
          rw [List.getElem_eraseIdx_of_lt hlt' hlt]
        · refine ⟨t - 1, by omega, ?_⟩
          have hlt' : t - 1 < (D₁.eraseIdx j₁.val).length := by change t - 1 < D'.length; omega
          have hge : j₁.val ≤ t - 1 := by dsimp only [j₁]; omega
          dsimp only [D']
          rw [List.getElem_eraseIdx_of_ge hlt' hge]
          congr 1; omega
      by_cases hki : k = i.val
      · subst hki
        have ha_mem : a ∈ D' := by
          have h := hmem_of_ne i.val (by omega) hij_val
          dsimp only [D₁] at h; simpa using h
        exact ⟨a, ha_mem, hcov.symm ▸ Or.inl he⟩
      · by_cases hkj : k = j.val
        · subst hkj
          have ha_mem : a ∈ D' := by
            have h := hmem_of_ne i.val (by omega) hij_val
            dsimp only [D₁] at h; simpa using h
          exact ⟨a, ha_mem, hcov.symm ▸ Or.inr he⟩
        · have hk_mem : D[k] ∈ D' := by
            have h := hmem_of_ne k (by omega) hkj
            have hEq : D₁[k]'(by omega) = D[k] := List.getElem_set_ne (Ne.symm hki) _
            rwa [hEq] at h
          exact ⟨D[k], hk_mem, he⟩
  refine ⟨D', ⟨hD'_disj, hD'_union⟩, hD'_len, ?_⟩
  have h1 := cycleCount_set D i a
  have h2 := cycleCount_eraseIdx D₁ j₁
  have hD₁j : D₁[j₁.val] = D[j.val] := List.getElem_set_ne hij_val _
  rw [hD₁j] at h2
  change cycleCount D₁ + cycleCount [D[i.val]] = cycleCount [a] + cycleCount D at h1
  change cycleCount D' + cycleCount [D[j.val]] = cycleCount D₁ at h2
  simp only [cycleCount_cons, cycleCount_nil] at h1 h2 ⊢
  omega

/-- Open ANY cycle `C : CyclePiece G` into TWO edge-disjoint `PathPiece G`s covering `C.edgeSet`. -/
lemma split_cycle_into_two_paths {V : Type*} {G : SimpleGraph V} (C : CyclePiece G) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = C.walk.toSubgraph.edgeSet := by
  obtain ⟨v, h_uv, p, hp_path, hp_not_nil, huv_not_p, hC_edges⟩ :=
    cycle_open_at_first_edge C.walk C.isCycle
  have huv_ne : C.base ≠ v := h_uv.ne
  let P₁ : PathPiece G := ⟨C.base, v, Walk.cons h_uv Walk.nil,
    Walk.IsPath.cons Walk.IsPath.nil (by simp [huv_ne]), huv_ne⟩
  let P₂ : PathPiece G := ⟨v, C.base, p, hp_path, huv_ne.symm⟩
  have hP₁_e : P₁.walk.toSubgraph.edgeSet = {s(C.base, v)} := by
    ext e; simp [P₁]
  refine ⟨P₁, P₂, ?_, ?_⟩
  · rw [hP₁_e, Set.disjoint_singleton_left]; exact huv_not_p
  · rw [hP₁_e, hC_edges, Set.singleton_union]

/-! ## 3. Structural Theorems for Minimal-Cycle Lovász Decompositions -/

/-- **No Spare Slot:** If `IsMinCycleDecomp G B D` has `cycleCount D > 0`, then `D.length = B`. -/
theorem minimal_no_spare_slot {V : Type*} {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)}
    (hmin : IsMinCycleDecomp G B D) (hpos : 0 < cycleCount D) :
    D.length = B := by
  by_contra hne
  have hlt : D.length < B := lt_of_le_of_ne hmin.len_le hne
  obtain ⟨i, C, hDi⟩ := (cycleCount_pos_iff D).mp hpos
  obtain ⟨P₁, P₂, h12, hcov⟩ := split_cycle_into_two_paths C
  obtain ⟨D', hD', hlen', hcyc'⟩ := replace_one_with_two hmin.decomp i (Piece.path P₁) (Piece.path P₂)
    h12 (by rw [hDi]; exact hcov)
  have hle := hmin.min_cycles D' hD' (by omega)
  rw [hDi] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  omega

/-- **Odd-Order Minimal-Cycle Has `≥ 2` Paths:**
On an odd-order graph (`Odd (Fintype.card V)`), any minimal-cycle decomposition at the Gallai budget
`B = (Fintype.card V + 1) / 2` that still contains at least one cycle MUST have `2 ≤ pathCount D`! -/
theorem minimal_odd_has_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (Piece G)} (hodd : Odd (Fintype.card V))
    (hmin : IsMinCycleDecomp G ((Fintype.card V + 1) / 2) D) (hpos : 0 < cycleCount D) :
    2 ≤ pathCount D := by
  classical
  rcases hodd with ⟨k, hk⟩
  have hB : (Fintype.card V + 1) / 2 = k + 1 := by omega
  have hhalf : Fintype.card V / 2 = k := by omega
  have hlenD : D.length = k + 1 := (minimal_no_spare_slot hmin hpos).trans hB
  obtain ⟨D₀, hD₀, hlen₀⟩ := lovasz_1968_list G.edgeFinset.card G le_rfl
  rw [hhalf] at hlen₀
  have hcyc₀_pos : 0 < cycleCount D₀ := by
    by_contra h0
    have h0' : cycleCount D₀ = 0 := by omega
    have hle := hmin.min_cycles D₀ hD₀ (by omega)
    omega
  obtain ⟨i, C, hDi⟩ := (cycleCount_pos_iff D₀).mp hcyc₀_pos
  obtain ⟨P₁, P₂, h12, hcov⟩ := split_cycle_into_two_paths C
  obtain ⟨D₁, hD₁, hlen₁, hcyc₁⟩ := replace_one_with_two hD₀ i (Piece.path P₁) (Piece.path P₂)
    h12 (by rw [hDi]; exact hcov)
  rw [hDi] at hcyc₁
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc₁
  have hcycD_le : cycleCount D ≤ cycleCount D₁ := hmin.min_cycles D₁ hD₁ (by omega)
  have hcyc₀_le : cycleCount D₀ ≤ k := le_trans (cycleCount_le_length D₀) hlen₀
  have hsum := pathCount_add_cycleCount D
  omega

/-- **No Path Merge:** When `0 < cycleCount D`, no two distinct paths `D[i] = Piece.path P₁`,
`D[j] = Piece.path P₂` can be merged into a single simple path covering `P₁.edgeSet ∪ P₂.edgeSet`. -/
theorem minimal_no_path_merge {V : Type*} {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)}
    (hmin : IsMinCycleDecomp G B D) (hpos : 0 < cycleCount D)
    {i j : Fin D.length} (hij : i ≠ j) {P₁ P₂ : PathPiece G}
    (hi : D[i.val] = Piece.path P₁) (hj : D[j.val] = Piece.path P₂) :
    ¬∃ P : PathPiece G,
      P.walk.toSubgraph.edgeSet = P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet := by
  rintro ⟨P, hP_cov⟩
  obtain ⟨D₁, hD₁, hlen₁, hcyc₁⟩ := replace_two_with_one hmin.decomp hij (Piece.path P)
    (by rw [hi, hj]; exact hP_cov)
  rw [hi, hj] at hcyc₁
  simp only [cycleCount_cons_path, cycleCount_nil] at hcyc₁
  have hpos₁ : 0 < cycleCount D₁ := by omega
  obtain ⟨k, C, hD₁k⟩ := (cycleCount_pos_iff D₁).mp hpos₁
  obtain ⟨Q₁, Q₂, hq12, hqcov⟩ := split_cycle_into_two_paths C
  obtain ⟨D₂, hD₂, hlen₂, hcyc₂⟩ := replace_one_with_two hD₁ k (Piece.path Q₁) (Piece.path Q₂)
    hq12 (by rw [hD₁k]; exact hqcov)
  rw [hD₁k] at hcyc₂
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc₂
  have hle := hmin.min_cycles D₂ hD₂ (by have := hmin.len_le; omega)
  omega

/-- **No Disjoint-Interior Shared-Endpoint Merge:**
When `0 < cycleCount D`, no two distinct path pieces `P₁, P₂` can meet ONLY at a shared endpoint
`P₁.snd = P₂.fst` (with `P₁.walk.support.Disjoint P₂.walk.support.tail`)! -/
theorem minimal_no_disjoint_merge {V : Type*} {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)}
    (hmin : IsMinCycleDecomp G B D) (hpos : 0 < cycleCount D)
    {i j : Fin D.length} (hij : i ≠ j) {P₁ P₂ : PathPiece G}
    (hi : D[i.val] = Piece.path P₁) (hj : D[j.val] = Piece.path P₂)
    (hjoin : P₁.snd = P₂.fst)
    (hdisj_supp : P₁.walk.support.Disjoint P₂.walk.support.tail) :
    False := by
  let w₂ : G.Walk P₁.snd P₂.snd := P₂.walk.copy hjoin.symm rfl
  have hw₂_path : w₂.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy]; exact P₂.isPath.support_nodup
  have hdisj' : P₁.walk.support.Disjoint w₂.support.tail := by
    simpa [w₂, Walk.support_copy] using hdisj_supp
  have happ_path : (P₁.walk.append w₂).IsPath :=
    isPath_append_of_disjoint P₁.isPath hw₂_path hdisj'
  have hne : P₁.fst ≠ P₂.snd := by
    intro hEq
    have hmem_tail_gen : ∀ {a b : V} (q : G.Walk a b), a ≠ b → b ∈ q.support.tail := by
      intro a b q hab
      cases q with
      | nil => exact absurd rfl hab
      | cons _ q' => rw [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support q'
    exact hdisj_supp (hEq ▸ Walk.start_mem_support P₁.walk) (hmem_tail_gen P₂.walk P₂.ne_ends)
  let P : PathPiece G := ⟨P₁.fst, P₂.snd, P₁.walk.append w₂, happ_path, hne⟩
  refine minimal_no_path_merge hmin hpos hij hi hj ⟨P, ?_⟩
  ext e
  change e ∈ (P₁.walk.append w₂).toSubgraph.edgeSet ↔ _
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union,
    w₂, Walk.edges_copy]

/-- **Switch `S1` Forbidden in Minimal-Cycle Decompositions (`minimal_no_S1`):**
Bridges `C3CycleKill.cycle_path_first_hit_split` directly onto `IsMinCycleDecomp`! -/
theorem minimal_no_S1 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)}
    (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {x x₁ : V} (hx : x ∈ P.walk.support)
    (hfirst : ∀ u ∈ (P.walk.takeUntil x hx).support, u ∈ C.walk.support → u = x)
    (he : s(x, x₁) ∈ C.walk.edges)
    (hx₁_not_drop : x₁ ∉ (P.walk.dropUntil x hx).support) :
    False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
    cycle_path_first_hit_split P C.walk C.isCycle hdisj hx hfirst he hx₁_not_drop
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path P₁) (Piece.path P₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- **Switch `S3` Forbidden in Minimal-Cycle Decompositions (`minimal_no_S3`):**
Bridges `C3CycleKill.two_cycles_touch_split` directly onto `IsMinCycleDecomp`! -/
theorem minimal_no_S3 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)}
    (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {C₁ C₂ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hj : D[j.val] = Piece.cycle C₂)
    {u v₁ v₂ : V}
    (he₁ : s(u, v₁) ∈ C₁.walk.edges) (hv₁_not : v₁ ∉ C₂.walk.support)
    (he₂ : s(u, v₂) ∈ C₂.walk.edges) (hv₂_not : v₂ ∉ C₁.walk.support) :
    False := by
  have hdisj : Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
    two_cycles_touch_split C₁.walk C₁.isCycle C₂.walk C₂.isCycle hdisj he₁ hv₁_not he₂ hv₂_not
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path P₁) (Piece.path P₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- **Switch `S4` Forbidden in Minimal-Cycle Decompositions (`minimal_no_S4`):**
Bridges `C3CycleKill.cycle_path_endpoint_posa` directly onto `IsMinCycleDecomp`! -/
theorem minimal_no_S4 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)}
    (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {w v₁ : V} (pL : G.Walk P.fst w) (h_wv₁ : G.Adj w v₁) (pR : G.Walk v₁ P.snd)
    (hP_eq : P.walk = pL.append (Walk.cons h_wv₁ pR))
    (he : s(P.fst, v₁) ∈ C.walk.edges) (hw_not : w ∉ C.walk.support) :
    False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
    cycle_path_endpoint_posa P pL h_wv₁ pR hP_eq C.walk C.isCycle hdisj he hw_not
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path P₁) (Piece.path P₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-! ## 4. Book Proof #4: Clean Odd-Order Graphs with `g ≤ 5` and `G[V_E] ≠ K_5`! -/

/-- Set of even-degree vertices of `G`. -/
def evenVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V => Even (G.degree v))

/-- Push a `PathPiece H` forward along `H ≤ G`. -/
def mapPathPieceLe {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (P : PathPiece H) :
    PathPiece G where
  fst := (homLe hle) P.fst
  snd := (homLe hle) P.snd
  walk := P.walk.map (homLe hle)
  isPath := P.isPath.map (homLe_injective hle)
  ne_ends := P.ne_ends

lemma mapPathPieceLe_edgeSet {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (P : PathPiece H) :
    (mapPathPieceLe hle P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e
  dsimp only [mapPathPieceLe]
  rw [Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with | _ x y => simpa [homLe] using he₀
  · intro he
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with | _ x y => simp [homLe]

lemma endCount_mapPathPieceLe {V : Type*} [DecidableEq V] {H G : SimpleGraph V}
    (hle : H ≤ G) (L : List (PathPiece H)) (v : V) :
    endCount (L.map (mapPathPieceLe hle)) v = endCount L v := by
  induction L with
  | nil => simp [endCount_nil]
  | cons P t ih =>
    simp only [List.map_cons, endCount_cons, ih, mapPathPieceLe, homLe]
    rfl

/-- **General Even-Path Deletion Clean Theorem (`clean_odd_by_even_path`):**
Given `hPyber` (Clean Pyber 1996) and ANY simple path `P : PathPiece G` whose endpoints `P.fst, P.snd`
both have EVEN degree in `G`, if deleting `E(P)` leaves `IsEvenForest (delEdges G P.edgeSet)`, then
`G` admits a **clean** pure path decomposition `L` with `L.length ≤ Fintype.card V / 2 + 1`! -/
theorem clean_odd_by_even_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hPyber : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsEvenForest H → ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ Fintype.card V / 2)
    (P : PathPiece G) (hfst_ev : Even (G.degree P.fst)) (hsnd_ev : Even (G.degree P.snd))
    (hfor : letI : DecidableRel (delEdges G P.walk.toSubgraph.edgeSet).Adj := Classical.decRel _
      IsEvenForest (delEdges G P.walk.toSubgraph.edgeSet)) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 + 1 := by
  classical
  let H := delEdges G P.walk.toSubgraph.edgeSet
  have hH_le : H ≤ G := delEdges_le G P.walk.toSubgraph.edgeSet
  have hfor' : IsEvenForest H := by convert hfor
  obtain ⟨L_H, hLH_clean, hLH_len⟩ := hPyber H hfor'
  let L_emb := L_H.map (mapPathPieceLe hH_le)
  let L := P :: L_emb
  have hLemb_disj : PairwiseEdgeDisj L_emb := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    exact hLH_clean.1.1.imp fun {A B} hAB => by
      rwa [mapPathPieceLe_edgeSet, mapPathPieceLe_edgeSet]
  have hLemb_union : edgeUnion L_emb = H.edgeSet := by
    rw [← hLH_clean.1.2]
    ext e
    simp only [L_emb, edgeUnion, Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, he⟩
      rw [mapPathPieceLe_edgeSet] at he; exact ⟨A, hA, he⟩
    · rintro ⟨A, hA, he⟩
      exact ⟨mapPathPieceLe hH_le A, ⟨A, hA, rfl⟩, (mapPathPieceLe_edgeSet hH_le A).symm ▸ he⟩
  have hL_decomp : IsPathListDecomp G L := by
    refine ⟨?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨?_, hLemb_disj⟩
      intro Q hQ
      rw [Set.disjoint_left]
      intro e heP heQ
      have hm : e ∈ H.edgeSet := hLemb_union ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [delEdges_edgeSet] at hm
      exact hm.2 heP
    · rw [edgeUnion_cons, hLemb_union, delEdges_edgeSet, Set.union_sdiff_cancel]
      exact P.walk.toSubgraph.edgeSet_subset
  -- Degree parity comparison between `H` and `G` via `degree_delEdges_subgraph`!
  have hdeg_rel : ∀ v : V, H.degree v + (incEdges P.walk.toSubgraph v).card = G.degree v :=
    fun v => degree_delEdges_subgraph G P.walk.toSubgraph v
  refine ⟨L, ⟨hL_decomp, ?_, ?_⟩, ?_⟩
  · -- Odd `v` in `G` (`v ≠ P.fst ∧ v ≠ P.snd` since `P.fst, P.snd` are even!)
    intro v hv_odd
    have hv_ne1 : v ≠ P.fst := fun h => (Nat.not_odd_iff_even.mpr (h ▸ hfst_ev)) hv_odd
    have hv_ne2 : v ≠ P.snd := fun h => (Nat.not_odd_iff_even.mpr (h ▸ hsnd_ev)) hv_odd
    have hinc_ev : Even (incEdges P.walk.toSubgraph v).card :=
      even_incEdges_of_isPath_of_ne_endpoints P.isPath hv_ne1 hv_ne2
    have hH_odd : Odd (H.degree v) := by
      have hrel := hdeg_rel v
      rcases hv_odd with ⟨k, hk⟩
      rcases hinc_ev with ⟨m, hm⟩
      exact ⟨k - m, by omega⟩
    rw [show L = P :: L_emb from rfl, endCount_cons, if_neg (by push Not; exact ⟨hv_ne1, hv_ne2⟩),
        endCount_mapPathPieceLe, hLH_clean.2.1 v hH_odd]
  · -- Even `v` in `G`
    intro v hv_ev
    by_cases hv_end : v = P.fst ∨ v = P.snd
    · have hinc1 : (incEdges P.walk.toSubgraph v).card = 1 := by
        rcases hv_end with rfl | rfl
        · exact card_incEdges_startpoint_of_isPath P.isPath P.ne_ends
        · exact card_incEdges_endpoint_of_isPath P.isPath P.ne_ends
      have hH_odd : Odd (H.degree v) := by
        have hrel := hdeg_rel v
        rcases hv_ev with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      right
      rw [show L = P :: L_emb from rfl, endCount_cons, if_pos hv_end,
          endCount_mapPathPieceLe, hLH_clean.2.1 v hH_odd]
    · push Not at hv_end
      have hinc_ev : Even (incEdges P.walk.toSubgraph v).card :=
        even_incEdges_of_isPath_of_ne_endpoints P.isPath hv_end.1 hv_end.2
      have hH_ev : Even (H.degree v) := by
        have hrel := hdeg_rel v
        rcases hv_ev with ⟨k, hk⟩
        rcases hinc_ev with ⟨m, hm⟩
        exact ⟨k - m, by omega⟩
      rw [show L = P :: L_emb from rfl, endCount_cons, if_neg (by push Not; exact hv_end),
          zero_add, endCount_mapPathPieceLe]
      exact hLH_clean.2.2 v hH_ev
  · dsimp only [L, L_emb]
    rw [List.length_cons, List.length_map]
    omega

/-- Any graph `H` whose even-degree vertices have cardinality `≤ 3` and do NOT form a triangle
(`¬∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ evenSubgraph H` triangle) is an even-forest (`IsEvenForest H`)! -/
lemma isEvenForest_of_card_le_three_no_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : (evenVerts H).card ≤ 3)
    (hnot_tri : ∀ a b c : V, a ∈ evenVerts H → b ∈ evenVerts H → c ∈ evenVerts H →
      a ≠ b → b ≠ c → a ≠ c → ¬(H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) :
    IsEvenForest H := by
  intro v c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hsub : ∀ x ∈ c.support.tail, x ∈ evenVerts H := by
    intro x hx
    have hx_supp : x ∈ c.support := List.mem_of_mem_tail hx
    -- Every vertex of a cycle `c` has an incident edge in `c` (so `Even (H.degree x)`)!
    have hdeg_ev : Even (H.degree x) := by
      cases c with
      | nil => exact absurd hc Walk.not_isCycle_nil
      | @cons _ w _ hadj p' =>
        rw [Walk.support_cons, List.mem_cons] at hx_supp
        rcases hx_supp with rfl | hmem_p'
        · exact hadj.2.1
        · -- `x ∈ p'.support`: if `p'` is nil then `x = w` (`hadj.2.2`), else step along `p'`!
          have hmem_walk : ∀ {a b : V} (q : (evenSubgraph H).Walk a b),
              Even (H.degree a) → ∀ y ∈ q.support, Even (H.degree y) := by
            intro a b q
            induction q with
            | nil => intro ha y hy; simp only [Walk.support_nil, List.mem_singleton] at hy; rwa [hy]
            | cons h' q' ih =>
              intro ha y hy
              rw [Walk.support_cons, List.mem_cons] at hy
              rcases hy with rfl | hy'
              · exact ha
              · exact ih h'.2.2 y hy'
          exact hmem_walk p' hadj.2.2 x hmem_p'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_ev⟩
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hlen_le3 : c.length ≤ 3 := by
    have hcard_le : c.support.tail.toFinset.card ≤ (evenVerts H).card :=
      Finset.card_le_card (fun x hx => hsub x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hnd, htail_len] at hcard_le
    omega
  have hlen_eq3 : c.length = 3 := by omega
  -- Extract the exact 3 edges of the 3-cycle `c`!
  cases c with
  | nil => simp at hlen_eq3
  | @cons _ v₁ _ h01 c1 =>
    cases c1 with
    | nil => simp at hlen_eq3
    | @cons _ v₂ _ h12 c2 =>
      cases c2 with
      | nil => simp at hlen_eq3
      | @cons _ v₃ _ h23 c3 =>
        cases c3 with
        | cons _ _ => simp at hlen_eq3
        | nil =>
          have hnd' : [v₁, v₂, v].Nodup := by simpa [Walk.support_cons] using hnd
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hnd'
          have hv1 : v₁ ∈ evenVerts H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01.2.2⟩
          have hv2 : v₂ ∈ evenVerts H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12.2.2⟩
          have hv3 : v ∈ evenVerts H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23.2.2⟩
          exact hnot_tri v₁ v₂ v hv1 hv2 hv3 hnd'.1.1 hnd'.2.1 hnd'.1.2 ⟨h12.1, h23.1, h01.1⟩

/-- Deleting a single edge `s(a, b)` with `a, b ∈ evenVerts G` gives `evenVerts H = (evenVerts G \ {a}) \ {b}`. -/
lemma evenVerts_delSingleEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    (ha : a ∈ evenVerts G) (hb : b ∈ evenVerts G)
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    evenVerts (delEdges G {s(a, b)}) = ((evenVerts G).erase a).erase b := by
  classical
  let P : PathPiece G := ⟨a, b, Walk.cons hab Walk.nil,
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), hab.ne⟩
  have hPe : P.walk.toSubgraph.edgeSet = {s(a, b)} := by ext e; simp [P]
  have hdeg : ∀ v : V,
      (delEdges G {s(a, b)}).degree v + (incEdges P.walk.toSubgraph v).card = G.degree v := by
    intro v
    have hsub := degree_delEdges_subgraph G P.walk.toSubgraph v
    have hdeg_eq :
        (delEdges G {s(a, b)}).degree v = (delEdges G P.walk.toSubgraph.edgeSet).degree v := by
      simp only [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext x
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      simp only [delEdges, hPe]
    rw [hdeg_eq]; exact hsub
  ext v
  simp only [evenVerts, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha_ev : Even (G.degree a) := (Finset.mem_filter.mp ha).2
  have hb_ev : Even (G.degree b) := (Finset.mem_filter.mp hb).2
  by_cases hva : v = a
  · subst hva
    have h1 : (incEdges P.walk.toSubgraph v).card = 1 :=
      card_incEdges_startpoint_of_isPath P.isPath P.ne_ends
    have hd := hdeg v; rw [h1] at hd
    rcases ha_ev with ⟨k, hk⟩
    have hodd : ¬Even ((delEdges G {s(v, b)}).degree v) := by rintro ⟨m, hm⟩; omega
    simp [hodd]
  · by_cases hvb : v = b
    · subst hvb
      have h1 : (incEdges P.walk.toSubgraph v).card = 1 :=
        card_incEdges_endpoint_of_isPath P.isPath P.ne_ends
      have hd := hdeg v; rw [h1] at hd
      rcases hb_ev with ⟨k, hk⟩
      have hodd : ¬Even ((delEdges G {s(a, v)}).degree v) := by rintro ⟨m, hm⟩; omega
      simp [hodd]
    · have h0 : Even (incEdges P.walk.toSubgraph v).card :=
        even_incEdges_of_isPath_of_ne_endpoints P.isPath hva hvb
      have hd := hdeg v
      simp only [hva, hvb, ne_eq, not_false_eq_true, true_and]
      rcases h0 with ⟨m, hm⟩
      constructor <;> rintro ⟨k, hk⟩
      · exact ⟨k + m, by omega⟩
      · exact ⟨k - m, by omega⟩

/-- **Book Proof #4 (`clean_odd_g_le_five_ne_K5`):**
For ANY finite simple graph `G` on **ODD** order (`Odd (Fintype.card V)`) with at most 5
even-degree vertices (`(evenVerts G).card ≤ 5`) whose even subgraph is NOT `K_5`
(`(evenVerts G).card = 5 → ¬∀ u ∈ evenVerts G, ∀ v ∈ evenVerts G, u ≠ v → G.Adj u v`),
assuming `hPyber` (`C5PyberClean.pyber_1996_clean`), `G` admits a **clean** pure path decomposition
of size **`≤ (Fintype.card V + 1) / 2`**! -/
theorem clean_odd_g_le_five_ne_K5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hPyber : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsEvenForest H → ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ Fintype.card V / 2)
    (hodd : Odd (Fintype.card V))
    (hg5 : (evenVerts G).card ≤ 5)
    (hneK5 : (evenVerts G).card = 5 →
      ∃ u ∈ evenVerts G, ∃ v ∈ evenVerts G, u ≠ v ∧ ¬G.Adj u v) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  classical
  have hceil : Fintype.card V / 2 + 1 = (Fintype.card V + 1) / 2 := by
    rcases hodd with ⟨k, hk⟩; omega
  -- If `IsEvenForest G` already holds, `hPyber G` finishes immediately!
  by_cases hfor : IsEvenForest G
  · obtain ⟨L, hL, hlen⟩ := hPyber G hfor
    exact ⟨L, hL, by omega⟩
  -- Otherwise `G_E` has at least one cycle (hence `(evenVerts G).card ≥ 3`)!
  have hcard_ge3 : 3 ≤ (evenVerts G).card := by
    by_contra hlt
    apply hfor
    refine isEvenForest_of_card_le_three_no_triangle G (by omega) ?_
    intro a b c ha hb hc hab hbc hac _
    have hsub : ({a, b, c} : Finset V) ⊆ evenVerts G := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have := Finset.card_le_card hsub; omega
  -- Parity of `(evenVerts G).card`: on odd `n`, `evenVerts G` has ODD cardinality (so `3` or `5`)!
  have hcard_odd : Odd (evenVerts G).card := by
    have hodd_even : Even (Finset.univ.filter (fun v : V => Odd (G.degree v))).card :=
      even_card_odd_degree_vertices G
    have hpart : (evenVerts G).card + (Finset.univ.filter (fun v : V => Odd (G.degree v))).card =
        Fintype.card V := by
      rw [← Finset.card_union_of_disjoint]
      · have huniv : evenVerts G ∪ Finset.univ.filter (fun v : V => Odd (G.degree v)) = Finset.univ := by
          ext v; simp only [Finset.mem_union, evenVerts, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; exact Nat.even_or_odd (G.degree v)
        rw [huniv, Finset.card_univ]
      · rw [Finset.disjoint_left]; intro v h1 h2
        exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
    rcases hodd with ⟨k, hk⟩
    rcases hodd_even with ⟨m, hm⟩
    exact ⟨k - m, by omega⟩
  -- Helper: given an edge `hab : G.Adj a b` in `evenVerts G` whose deletion leaves `IsEvenForest`, finish!
  have hfinish_edge : ∀ {a b : V}, a ∈ evenVerts G → b ∈ evenVerts G → G.Adj a b →
      (letI : DecidableRel (delEdges G {s(a, b)}).Adj := Classical.decRel _
       IsEvenForest (delEdges G {s(a, b)})) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
    intro a b ha hb hab hforH
    let P : PathPiece G := ⟨a, b, Walk.cons hab Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), hab.ne⟩
    have hPe : P.walk.toSubgraph.edgeSet = {s(a, b)} := by ext e; simp [P]
    have hforP : letI : DecidableRel (delEdges G P.walk.toSubgraph.edgeSet).Adj := Classical.decRel _
        IsEvenForest (delEdges G P.walk.toSubgraph.edgeSet) := by
      convert hforH using 2
    obtain ⟨L, hL, hlen⟩ := clean_odd_by_even_path G hPyber P
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hforP
    exact ⟨L, hL, by omega⟩
  -- Since `¬IsEvenForest G`, `evenSubgraph G` has at least one edge `s(a₀, b₀)`!
  have hex_edge : ∃ a ∈ evenVerts G, ∃ b ∈ evenVerts G, G.Adj a b := by
    by_contra hno
    push Not at hno
    apply hfor
    intro v c hc
    cases c with
    | nil => exact absurd hc Walk.not_isCycle_nil
    | @cons _ w _ hadj _ =>
      exact hno v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.1⟩)
        w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.2⟩) hadj.1
  have h3_or_5 : (evenVerts G).card = 3 ∨ (evenVerts G).card = 5 := by
    rcases hcard_odd with ⟨m, hm⟩; omega
  rcases h3_or_5 with h3 | h5
  · -- **Subcase `g = 3`:** deleting ANY edge `s(a, b)` in `G_E` leaves 1 even vertex → trivially acyclic!
    obtain ⟨a, ha, b, hb, hab⟩ := hex_edge
    refine hfinish_edge ha hb hab ?_
    let _ : DecidableRel (delEdges G {s(a, b)}).Adj := Classical.decRel _
    have hevH : evenVerts (delEdges G {s(a, b)}) = ((evenVerts G).erase a).erase b :=
      evenVerts_delSingleEdge G hab ha hb
    have hcardH : (evenVerts (delEdges G {s(a, b)})).card = 1 := by
      rw [hevH, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩),
          Finset.card_erase_of_mem ha, h3]
    refine isEvenForest_of_card_le_three_no_triangle _ (by omega) ?_
    intro x y z hx hy hz hxy hyz hxz _
    have hsub : ({x, y, z} : Finset V) ⊆ evenVerts (delEdges G {s(a, b)}) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have h3c : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyz]
      · simp [hxy, hxz]
    have := Finset.card_le_card hsub; omega
  · -- **Subcase `g = 5` and `G[V_E] ≠ K_5`:**
    obtain ⟨u, hu, v, hv, huv, hnot_uv⟩ := hneK5 h5
    let R := ((evenVerts G).erase u).erase v
    have hR_card : R.card = 3 := by
      dsimp only [R]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
          Finset.card_erase_of_mem hu, h5]
    by_cases hR_edge : ∃ a ∈ R, ∃ b ∈ R, G.Adj a b
    · -- Edge `s(a, b)` inside `R`: deleting `s(a, b)` leaves `u, v` (non-adjacent!) in `evenVerts H`!
      obtain ⟨a, haR, b, hbR, hab⟩ := hR_edge
      have ha : a ∈ evenVerts G := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase haR)
      have hb : b ∈ evenVerts G := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbR)
      have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase haR)).1
      have hav : a ≠ v := (Finset.mem_erase.mp haR).1
      have hbu : b ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hbR)).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hbR).1
      refine hfinish_edge ha hb hab ?_
      let _ : DecidableRel (delEdges G {s(a, b)}).Adj := Classical.decRel _
      have hevH : evenVerts (delEdges G {s(a, b)}) = ((evenVerts G).erase a).erase b :=
        evenVerts_delSingleEdge G hab ha hb
      have hcardH : (evenVerts (delEdges G {s(a, b)})).card = 3 := by
        rw [hevH, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩),
            Finset.card_erase_of_mem ha, h5]
      have huH : u ∈ evenVerts (delEdges G {s(a, b)}) := by
        rw [hevH]; exact Finset.mem_erase.mpr ⟨hbu.symm, Finset.mem_erase.mpr ⟨hau.symm, hu⟩⟩
      have hvH : v ∈ evenVerts (delEdges G {s(a, b)}) := by
        rw [hevH]; exact Finset.mem_erase.mpr ⟨hbv.symm, Finset.mem_erase.mpr ⟨hav.symm, hv⟩⟩
      refine isEvenForest_of_card_le_three_no_triangle _ (by omega) ?_
      intro x y z hx hy hz hxy hyz hxz ⟨h1, h2, h3'⟩
      -- Since `{x, y, z} ⊆ evenVerts H` and both have card 3, `{x, y, z} = evenVerts H`, so `u, v ∈ {x, y, z}`!
      have hsub : ({x, y, z} : Finset V) ⊆ evenVerts (delEdges G {s(a, b)}) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3c : ({x, y, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz]
        · simp [hxy, hxz]
      have heq : ({x, y, z} : Finset V) = evenVerts (delEdges G {s(a, b)}) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu_in : u ∈ ({x, y, z} : Finset V) := heq ▸ huH
      have hv_in : v ∈ ({x, y, z} : Finset V) := heq ▸ hvH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
      rcases hu_in with rfl | rfl | rfl <;> rcases hv_in with rfl | rfl | rfl
      · exact huv rfl
      · exact hnot_uv h1.1
      · exact hnot_uv h3'.1.symm
      · exact hnot_uv h1.1.symm
      · exact huv rfl
      · exact hnot_uv h2.1
      · exact hnot_uv h3'.1
      · exact hnot_uv h2.1.symm
      · exact huv rfl
    · -- No edge inside `R` (`R` is an independent set of size 3!):
      push Not at hR_edge
      -- Pick ANY edge `s(a, b)` in `evenVerts G`: since neither `{u, v}` nor `R` has edges,
      -- one endpoint is in `{u, v}` and the other is in `R`!
      obtain ⟨a, ha, b, hb, hab⟩ := hex_edge
      -- Show `R \ {a, b}` has at least 2 distinct vertices `r₁ ≠ r₂` (which are non-adjacent in `G`)!
      have hRa : ¬(a ∈ R ∧ b ∈ R) := fun ⟨h1, h2⟩ => hR_edge a h1 b h2 hab
      have hcard_Rrem : 2 ≤ ((R.erase a).erase b).card := by
        by_cases haR : a ∈ R
        · have hbR : b ∉ R := fun hb' => hRa ⟨haR, hb'⟩
          rw [Finset.erase_eq_of_notMem (fun h => hbR (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem haR]
          omega
        · by_cases hbR : b ∈ R
          · rw [Finset.erase_eq_of_notMem haR, Finset.card_erase_of_mem hbR]; omega
          · rw [Finset.erase_eq_of_notMem haR, Finset.erase_eq_of_notMem hbR]; omega
      obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((R.erase a).erase b).card)
      have hr₁R : r₁ ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr₁)
      have hr₂R : r₂ ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr₂)
      have hnot_r12 : ¬G.Adj r₁ r₂ := hR_edge r₁ hr₁R r₂ hr₂R
      refine hfinish_edge ha hb hab ?_
      let _ : DecidableRel (delEdges G {s(a, b)}).Adj := Classical.decRel _
      have hevH : evenVerts (delEdges G {s(a, b)}) = ((evenVerts G).erase a).erase b :=
        evenVerts_delSingleEdge G hab ha hb
      have hcardH : (evenVerts (delEdges G {s(a, b)})).card = 3 := by
        rw [hevH, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩),
            Finset.card_erase_of_mem ha, h5]
      have hr1H : r₁ ∈ evenVerts (delEdges G {s(a, b)}) := by
        rw [hevH]
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr₁).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hr₁)).1,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr₁R)⟩⟩
      have hr2H : r₂ ∈ evenVerts (delEdges G {s(a, b)}) := by
        rw [hevH]
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr₂).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hr₂)).1,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr₂R)⟩⟩
      refine isEvenForest_of_card_le_three_no_triangle _ (by omega) ?_
      intro x y z hx hy hz hxy hyz hxz ⟨h1, h2, h3'⟩
      have hsub : ({x, y, z} : Finset V) ⊆ evenVerts (delEdges G {s(a, b)}) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3c : ({x, y, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz]
        · simp [hxy, hxz]
      have heq : ({x, y, z} : Finset V) = evenVerts (delEdges G {s(a, b)}) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have h1_in : r₁ ∈ ({x, y, z} : Finset V) := heq ▸ hr1H
      have h2_in : r₂ ∈ ({x, y, z} : Finset V) := heq ▸ hr2H
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
      rcases h1_in with rfl | rfl | rfl <;> rcases h2_in with rfl | rfl | rfl
      · exact hr12 rfl
      · exact hnot_r12 h1.1
      · exact hnot_r12 h3'.1.symm
      · exact hnot_r12 h1.1.symm
      · exact hr12 rfl
      · exact hnot_r12 h2.1
      · exact hnot_r12 h3'.1
      · exact hnot_r12 h2.1.symm
      · exact hr12 rfl

/-- Immediate `Erdos583` (`Finset G.Subgraph`) corollary of `clean_odd_g_le_five_ne_K5`! -/
theorem erdos_583_odd_g_le_five_ne_K5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hPyber : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsEvenForest H → ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ Fintype.card V / 2)
    (hodd : Odd (Fintype.card V))
    (hg5 : (evenVerts G).card ≤ 5)
    (hneK5 : (evenVerts G).card = 5 →
      ∃ u ∈ evenVerts G, ∃ v ∈ evenVerts G, u ≠ v ∧ ¬G.Adj u v) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  obtain ⟨L, hL_clean, hlen⟩ := clean_odd_g_le_five_ne_K5 G hPyber hodd hg5 hneK5
  let D : Finset G.Subgraph := (L.map (fun P => P.walk.toSubgraph)).toFinset
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rw [List.mem_toFinset, List.mem_map] at hH
    rcases hH with ⟨P, _, rfl⟩
    exact ⟨P.fst, P.snd, P.walk, P.isPath, rfl⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH₁ hH₂
    rcases hH₁ with ⟨P₁, hP₁, rfl⟩
    rcases hH₂ with ⟨P₂, hP₂, rfl⟩
    have hPne : P₁ ≠ P₂ := fun h => hne (by subst h; rfl)
    rw [List.mem_iff_getElem] at hP₁ hP₂
    rcases hP₁ with ⟨i₁, hi₁, rfl⟩
    rcases hP₂ with ⟨i₂, hi₂, rfl⟩
    rcases lt_or_gt_of_ne (show i₁ ≠ i₂ by intro h; subst h; exact hPne rfl) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hL_clean.1.1 i₁ i₂ hi₁ hi₂ hlt
    · exact (List.pairwise_iff_getElem.mp hL_clean.1.1 i₂ i₁ hi₂ hi₁ hgt).symm
  · rw [← hL_clean.1.2]
    ext e
    simp only [Set.mem_iUnion, D, List.mem_toFinset, List.mem_map, edgeUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, he⟩; exact ⟨P, hP, he⟩
    · rintro ⟨P, hP, he⟩; exact ⟨P.walk.toSubgraph, ⟨P, hP, rfl⟩, he⟩
  · rw [ceil_div_two_eq]
    exact le_trans (List.toFinset_card_le _) (by simpa using hlen)

/-- **UNCONDITIONAL Book Proof #4 (`clean_odd_g_le_five_ne_K5_uncond`):**
Plugs Coworker 5's kernel-verified `C5PyberClean.pyber_1996_clean` into `clean_odd_g_le_five_ne_K5`!
EVERY odd-order graph `G` with `g ≤ 5` and `G[V_E] ≠ K_5` admits a **clean** pure path decomposition
of size `≤ (Fintype.card V + 1) / 2`! -/
theorem clean_odd_g_le_five_ne_K5_uncond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    (hg5 : (evenVerts G).card ≤ 5)
    (hneK5 : (evenVerts G).card = 5 →
      ∃ u ∈ evenVerts G, ∃ v ∈ evenVerts G, u ≠ v ∧ ¬G.Adj u v) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 :=
  clean_odd_g_le_five_ne_K5 G (fun H _ hfor => Erdos583.C5PyberClean.pyber_1996_clean H hfor)
    hodd hg5 hneK5

/-- **UNCONDITIONAL Erdős #583 for ALL odd-order graphs with `g ≤ 5` and `G[V_E] ≠ K_5`!** -/
theorem erdos_583_odd_g_le_five_ne_K5_uncond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    (hg5 : (evenVerts G).card ≤ 5)
    (hneK5 : (evenVerts G).card = 5 →
      ∃ u ∈ evenVerts G, ∃ v ∈ evenVerts G, u ≠ v ∧ ¬G.Adj u v) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  erdos_583_odd_g_le_five_ne_K5 G (fun H _ hfor => Erdos583.C5PyberClean.pyber_1996_clean H hfor)
    hodd hg5 hneK5

end Erdos583.C6LovaszExtremal
