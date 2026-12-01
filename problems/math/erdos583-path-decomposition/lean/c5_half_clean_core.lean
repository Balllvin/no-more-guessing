import C5TriFreeCactusPTree
import C3BPReductions

/-!
# `C5HalfCleanCore`: Core `HalfCleanExc` Framework & Universal `H1` (`Δ ≤ 5`) Lifts

This module provides the kernel-verified core engine for full `Erdos583.erdos_583.R2.H1`
(`∀ B, IsTwoConnected B → Δ(B) ≤ 5 → PTree B`):

1. **`IsExcGraph` & `HalfCleanExc`**:
   - Exact characterization of the three exceptions `{K₃, K₅, K₅ - e}`,
   - Explicit clean decompositions for `K₃`, `K₅`, `K₅ - e` (`halfCleanExc_of_isExcGraph`),
   - Explicit 3-path `ec(o₁) = 3` decomposition of `K₅ - e` (`k5MinusE_decomp_ec3`),
   - `halfCleanExc_of_evenForest`, `halfCleanExc_implies_pTree_of_twoConnected` (all `¬ IsK5MinusE B`,
     in particular all `6 ≤ Fintype.card W`).
2. **Master Path-Incidence Counting Lemma (`two_mul_countP_mem_support_le`) & PathPiece Combinators**:
   - `revPiece`, `extendPieceAt`, `extendPieceByTwo`, `concatPiecesAt`, `merge_piece_at_endpoint`.
3. **Universal Rule #2 (`halfClean_deg4_notB0_universal`)**:
   - For ANY connected graph `G` with `Δ(G) ≤ 5`, any `B₀ ⊆ V_E(G)`, and any `v ∈ V_E(G) \ B₀`
     with `G.degree v = 4` and at least `2` even neighbors, deleting `v` and lifting `HalfCleanExc`
     across connected components of `G - v` (including `k5MinusE_decomp_ec3` on all `exc_full`
     components and all `a_cnt ∈ {0, 1, 2, 3, 4}`) yields a clean decomposition `L` of `G` with
     `2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card`.
4. **Unconditional `C1` Series Lift (`halfClean_C1_series`)**:
   - Lifts `HalfCleanExc G'` across a non-triangle degree-2 vertex `v` to FULL `HalfClean G`
     (including explicit 4- and 6-vertex decompositions when `G' ∈ {K₃, K₅, K₅ - e}`!).
5. **Unconditional `C2` Even-Even Bridge Lift (`halfClean_C2_bridge`)**:
   - Lifts `HalfCleanExc G₁` and `HalfCleanExc G₂` across an even-even bridge `s(u, v)` to FULL
     `HalfClean G` (using `k5MinusE_decomp_ec3` whenever a side is `K₅ - e` with bridge endpoint
     outside `B₀`!).
6. **`C4` Deg-4 Non-Adjacent Edge Lift (`bp_C4_clean_lift`, `halfClean_C4_lift`,
   `halfClean_C4_exc_merge`)**:
   - Clean 8-line lift under Rule #2 (`¬(u ∉ B₀ ∧ Even (deg t₃))`, `¬(v ∉ B₀ ∧ Even (deg w₃))`),
     plus `exc_full` `Q`-merge parametrized cleanly over endpoint-avoiding pieces.
-/

namespace Erdos583.C5HalfCleanCore

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C1OrderedEvenMatching
open Erdos583.C5PyberClean
open Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions

/- ## Section 0: PathPiece Combinators & Master Path-Incidence Bound -/

/-- Reverse a `PathPiece`, swapping `fst` and `snd` while preserving its edge set and vertex support. -/
def revPiece {V : Type*} {G : SimpleGraph V} (P : PathPiece G) : PathPiece G :=
  ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩

lemma revPiece_edgeSet {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    (revPiece P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [revPiece, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]

lemma revPiece_mem_support {V : Type*} {G : SimpleGraph V} (P : PathPiece G) (z : V) :
    z ∈ (revPiece P).walk.support ↔ z ∈ P.walk.support := by
  simp only [revPiece, Walk.support_reverse, List.mem_reverse]

/-- Orient a `PathPiece` so that a specified endpoint `w ∈ {P.fst, P.snd}` becomes `snd`. -/
def orientToSnd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w : V) : PathPiece G :=
  if P.snd = w then P else revPiece P

lemma orientToSnd_snd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (hw : P.fst = w ∨ P.snd = w) :
    (orientToSnd P w).snd = w := by
  by_cases h : P.snd = w
  · simp [orientToSnd, h]
  · simp only [orientToSnd, if_neg h, revPiece]
    rcases hw with h1 | h2
    · exact h1
    · exact absurd h2 h

lemma orientToSnd_fst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w : V) :
    (orientToSnd P w).fst = if P.snd = w then P.fst else P.snd := by
  by_cases h : P.snd = w <;> simp [orientToSnd, h, revPiece]

lemma endCount_cons_add {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if P.fst = v then 1 else 0) + (if P.snd = v then 1 else 0) + endCount L v := by
  rw [endCount_cons]
  have hne := P.ne_ends
  by_cases h1 : P.fst = v <;> by_cases h2 : P.snd = v
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1.symm, hne.symm]
  · simp [h2.symm, hne]
  · have h1' : v ≠ P.fst := fun h => h1 h.symm
    have h2' : v ≠ P.snd := fun h => h2 h.symm
    simp [h1, h2, h1', h2']

lemma orientToSnd_eq_self {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (h : P.snd = w) : orientToSnd P w = P := if_pos h

lemma orientToSnd_eq_rev {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (h : P.snd ≠ w) : orientToSnd P w = revPiece P := if_neg h

lemma orientToSnd_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w : V) :
    (orientToSnd P w).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  by_cases h : P.snd = w
  · rw [orientToSnd_eq_self P h]
  · rw [orientToSnd_eq_rev P h]; exact revPiece_edgeSet P

lemma orientToSnd_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w z : V) :
    z ∈ (orientToSnd P w).walk.support ↔ z ∈ P.walk.support := by
  by_cases h : P.snd = w
  · rw [orientToSnd_eq_self P h]
  · rw [orientToSnd_eq_rev P h]; exact revPiece_mem_support P z

/-- Orient a `PathPiece` so that a specified endpoint `w ∈ {P.fst, P.snd}` becomes `fst`. -/
def orientToFst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w : V) : PathPiece G :=
  if P.fst = w then P else revPiece P

lemma orientToFst_eq_self {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (h : P.fst = w) : orientToFst P w = P := if_pos h

lemma orientToFst_eq_rev {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (h : P.fst ≠ w) : orientToFst P w = revPiece P := if_neg h

lemma orientToFst_fst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (hw : P.fst = w ∨ P.snd = w) :
    (orientToFst P w).fst = w := by
  by_cases h : P.fst = w
  · rw [orientToFst_eq_self P h]; exact h
  · rw [orientToFst_eq_rev P h]
    rcases hw with h1 | h2
    · exact absurd h1 h
    · exact h2

lemma orientToFst_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w : V) :
    (orientToFst P w).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  by_cases h : P.fst = w
  · rw [orientToFst_eq_self P h]
  · rw [orientToFst_eq_rev P h]; exact revPiece_edgeSet P

lemma orientToFst_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w z : V) :
    z ∈ (orientToFst P w).walk.support ↔ z ∈ P.walk.support := by
  by_cases h : P.fst = w
  · rw [orientToFst_eq_self P h]
  · rw [orientToFst_eq_rev P h]; exact revPiece_mem_support P z

/-- Extend a `PathPiece P` at endpoint `w ∈ {P.fst, P.snd}` along a fresh edge `w - v`
with `v ∉ P.walk.support`. The resulting piece has `fst = v`, `snd = other endpoint of P`,
edge set `insert s(v, w) P.edgeSet`, and support `{v} ∪ P.support`. -/
def extendPieceAt {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hwv : G.Adj w v) : PathPiece G :=
  let Q := orientToFst P w
  have hQ_fst : Q.fst = w := orientToFst_fst P hw
  let wQ : G.Walk w Q.snd := Q.walk.copy hQ_fst rfl
  let wExt : G.Walk v Q.snd := Walk.cons hwv.symm wQ
  have hv_not_wQ : v ∉ wQ.support := by
    rw [Walk.support_copy]
    exact fun h => hv_not ((orientToFst_mem_support P w v).mp h)
  have hpath : wExt.IsPath := by
    rw [Walk.isPath_def]
    simp only [wExt, Walk.support_cons, List.nodup_cons]
    refine ⟨hv_not_wQ, ?_⟩
    rw [Walk.support_copy]
    exact Q.isPath.support_nodup
  have hne : v ≠ Q.snd := fun h => hv_not_wQ (h ▸ wQ.end_mem_support)
  ⟨v, Q.snd, wExt, hpath, hne⟩

lemma extendPieceAt_fst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hwv : G.Adj w v) :
    (extendPieceAt P hw hv_not hwv).fst = v := rfl

lemma extendPieceAt_snd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hwv : G.Adj w v) :
    (extendPieceAt P hw hv_not hwv).snd = if P.fst = w then P.snd else P.fst := by
  simp only [extendPieceAt, orientToFst]
  split_ifs <;> rfl

lemma extendPieceAt_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hwv : G.Adj w v) :
    (extendPieceAt P hw hv_not hwv).walk.toSubgraph.edgeSet =
      insert s(w, v) P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [extendPieceAt, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_copy,
    List.mem_cons, Set.mem_insert_iff]
  rw [Sym2.eq_swap (a := v) (b := w)]
  have hmem : e ∈ (orientToFst P w).walk.edges ↔ e ∈ P.walk.edges := by
    have := orientToFst_edgeSet P w
    have h1 : e ∈ (orientToFst P w).walk.toSubgraph.edgeSet ↔ e ∈ P.walk.toSubgraph.edgeSet := by
      rw [this]
    simpa only [Walk.mem_edges_toSubgraph] using h1
  rw [hmem]

lemma extendPieceAt_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hwv : G.Adj w v) (z : V) :
    z ∈ (extendPieceAt P hw hv_not hwv).walk.support ↔ z = v ∨ z ∈ P.walk.support := by
  simp only [extendPieceAt, Walk.support_cons, Walk.support_copy, List.mem_cons]
  rw [orientToFst_mem_support P w z]

lemma extendPieceAt_endContrib {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hwv : G.Adj w v) (z : V) :
    (if (extendPieceAt P hw hv_not hwv).fst = z then 1 else 0) +
      (if (extendPieceAt P hw hv_not hwv).snd = z then 1 else 0) +
      (if z = w then 1 else 0) =
    (if P.fst = z then 1 else 0) + (if P.snd = z then 1 else 0) +
      (if z = v then 1 else 0) := by
  rw [extendPieceAt_fst, extendPieceAt_snd]
  have hne := P.ne_ends
  have hzv_eq : (if v = z then 1 else 0) = (if z = v then 1 else 0) := by
    by_cases h : v = z
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [hzv_eq]
  rcases hw with h1 | h2
  · rw [if_pos h1, ← h1]
    by_cases h : P.fst = z
    · rw [if_pos h, if_pos h.symm]; omega
    · rw [if_neg h, if_neg (Ne.symm h)]; omega
  · by_cases h1 : P.fst = w
    · exact absurd (h1.trans h2.symm) hne
    · rw [if_neg h1, ← h2]
      by_cases h : P.snd = z
      · rw [if_pos h, if_pos h.symm]; omega
      · rw [if_neg h, if_neg (Ne.symm h)]; omega

/-- Concatenate two `PathPiece`s `P` and `Q` that meet ONLY at a shared endpoint `w`. -/
def concatPiecesAt {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P Q : PathPiece G) {w : V}
    (hP : P.fst = w ∨ P.snd = w) (hQ : Q.fst = w ∨ Q.snd = w)
    (hinter : ∀ z, z ∈ P.walk.support → z ∈ Q.walk.support → z = w) : PathPiece G :=
  let P' := orientToSnd P w
  let Q' := orientToFst Q w
  have hP'_snd : P'.snd = w := orientToSnd_snd P hP
  have hQ'_fst : Q'.fst = w := orientToFst_fst Q hQ
  let wP : G.Walk P'.fst w := P'.walk.copy rfl hP'_snd
  let wQ : G.Walk w Q'.snd := Q'.walk.copy hQ'_fst rfl
  let wCat : G.Walk P'.fst Q'.snd := wP.append wQ
  have hpath : wCat.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnodP : wP.support.Nodup := by
      rw [Walk.support_copy]; exact P'.isPath.support_nodup
    have hnodQ : wQ.support.Nodup := by
      rw [Walk.support_copy]; exact Q'.isPath.support_nodup
    have htailQ : wQ.support.tail.Nodup := hnodQ.sublist (List.tail_sublist _)
    rw [List.nodup_append]
    refine ⟨hnodP, htailQ, ?_⟩
    intro x hxP y hxQ hxy
    subst hxy
    have hxP_mem : x ∈ P.walk.support := by
      rw [Walk.support_copy] at hxP
      exact (orientToSnd_mem_support P w x).mp hxP
    have hxQ_mem : x ∈ Q.walk.support := by
      have : x ∈ wQ.support := List.mem_of_mem_tail hxQ
      rw [Walk.support_copy] at this
      exact (orientToFst_mem_support Q w x).mp this
    have hxw : x = w := hinter x hxP_mem hxQ_mem
    have hcons : w :: wQ.support.tail = wQ.support := Walk.cons_tail_support wQ
    rw [← hcons, List.nodup_cons] at hnodQ
    exact hnodQ.1 (hxw ▸ hxQ)
  have hne : P'.fst ≠ Q'.snd := by
    intro heq
    have h1 : P'.fst ∈ P.walk.support :=
      (orientToSnd_mem_support P w P'.fst).mp P'.walk.start_mem_support
    have h2 : P'.fst ∈ Q.walk.support := by
      rw [heq]
      exact (orientToFst_mem_support Q w Q'.snd).mp Q'.walk.end_mem_support
    have hw_eq := hinter P'.fst h1 h2
    exact P'.ne_ends (hw_eq.trans hP'_snd.symm)
  ⟨P'.fst, Q'.snd, wCat, hpath, hne⟩

lemma concatPiecesAt_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P Q : PathPiece G) {w : V}
    (hP : P.fst = w ∨ P.snd = w) (hQ : Q.fst = w ∨ Q.snd = w)
    (hinter : ∀ z, z ∈ P.walk.support → z ∈ Q.walk.support → z = w) :
    (concatPiecesAt P Q hP hQ hinter).walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet := by
  ext e
  simp only [concatPiecesAt, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_copy,
    List.mem_append, Set.mem_union]
  have h1 : e ∈ (orientToSnd P w).walk.edges ↔ e ∈ P.walk.edges := by
    have := orientToSnd_edgeSet P w
    have h : e ∈ (orientToSnd P w).walk.toSubgraph.edgeSet ↔ e ∈ P.walk.toSubgraph.edgeSet := by
      rw [this]
    simpa only [Walk.mem_edges_toSubgraph] using h
  have h2 : e ∈ (orientToFst Q w).walk.edges ↔ e ∈ Q.walk.edges := by
    have := orientToFst_edgeSet Q w
    have h : e ∈ (orientToFst Q w).walk.toSubgraph.edgeSet ↔ e ∈ Q.walk.toSubgraph.edgeSet := by
      rw [this]
    simpa only [Walk.mem_edges_toSubgraph] using h
  rw [h1, h2]

lemma concatPiecesAt_endContrib {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P Q : PathPiece G) {w : V}
    (hP : P.fst = w ∨ P.snd = w) (hQ : Q.fst = w ∨ Q.snd = w)
    (hinter : ∀ z, z ∈ P.walk.support → z ∈ Q.walk.support → z = w) (z : V) :
    (if (concatPiecesAt P Q hP hQ hinter).fst = z then 1 else 0) +
      (if (concatPiecesAt P Q hP hQ hinter).snd = z then 1 else 0) +
      (if z = w then 2 else 0) =
    (if P.fst = z then 1 else 0) + (if P.snd = z then 1 else 0) +
      ((if Q.fst = z then 1 else 0) + (if Q.snd = z then 1 else 0)) := by
  have hPf : (concatPiecesAt P Q hP hQ hinter).fst = if P.snd = w then P.fst else P.snd := by
    by_cases h : P.snd = w <;> simp [concatPiecesAt, orientToSnd, revPiece, h]
  have hQs : (concatPiecesAt P Q hP hQ hinter).snd = if Q.fst = w then Q.snd else Q.fst := by
    by_cases h : Q.fst = w <;> simp [concatPiecesAt, orientToFst, revPiece, h]
  rw [hPf, hQs]
  have hP1 : (if (if P.snd = w then P.fst else P.snd) = z then 1 else 0) + (if z = w then 1 else 0) =
      (if P.fst = z then 1 else 0) + (if P.snd = z then 1 else 0) := by
    rcases hP with h1 | h2
    · have hne_snd : P.snd ≠ w := fun h => P.ne_ends (h1.trans h.symm)
      rw [if_neg hne_snd, ← h1]
      by_cases h : P.fst = z
      · rw [if_pos h, if_pos h.symm]; omega
      · rw [if_neg h, if_neg (Ne.symm h)]; omega
    · rw [if_pos h2, ← h2]
      by_cases h : P.snd = z
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
  have hQ1 : (if (if Q.fst = w then Q.snd else Q.fst) = z then 1 else 0) + (if z = w then 1 else 0) =
      (if Q.fst = z then 1 else 0) + (if Q.snd = z then 1 else 0) := by
    rcases hQ with h1 | h2
    · rw [if_pos h1, ← h1]
      by_cases h : Q.fst = z
      · rw [if_pos h, if_pos h.symm]; omega
      · rw [if_neg h, if_neg (Ne.symm h)]; omega
    · have hne_fst : Q.fst ≠ w := fun h => Q.ne_ends (h.trans h2.symm)
      rw [if_neg hne_fst, ← h2]
      by_cases h : Q.snd = z
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
  by_cases hzw : z = w <;> simp only [hzw, ite_true, ite_false] at hP1 hQ1 ⊢ <;> omega

/-- **Master Path-Incidence Lemma (single piece):**
For any `PathPiece P` in `G` and any vertex `x`, the number of edges of `P` incident to `x`
is at least `2` if `x` is internal to `P`, `1` if `x` is an endpoint of `P`, and `0` otherwise. -/
lemma piece_incident_edges_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (x : V) :
    2 * (if x ∈ P.walk.support then 1 else 0) ≤
      (P.walk.edges.toFinset.filter (fun e => x ∈ e)).card +
        ((if P.fst = x then 1 else 0) + (if P.snd = x then 1 else 0)) := by
  by_cases hx : x ∈ P.walk.support
  · rw [if_pos hx]
    have hcard_walk : ∀ {a b : V} (p : G.Walk a b), p.IsPath → a ≠ b → x ∈ p.support →
        2 ≤ (p.edges.toFinset.filter (fun e => x ∈ e)).card +
          ((if a = x then 1 else 0) + (if b = x then 1 else 0)) := by
      intro a b p hp hab hxp
      induction p with
      | nil => exact absurd rfl hab
      | @cons u v w huv q ih =>
        have hnod := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnod
        have hq_path : q.IsPath := (Walk.isPath_def q).mpr hnod.2
        have hu_not_q : u ∉ q.support := hnod.1
        have he_not_q : s(u, v) ∉ q.edges := fun h =>
          hu_not_q (Walk.fst_mem_support_of_mem_edges q h)
        by_cases hxu : u = x
        · subst hxu
          have hmem : s(u, v) ∈ ((Walk.cons huv q).edges.toFinset.filter (fun e => u ∈ e)) := by
            simp [Walk.edges_cons]
          have hpos : 1 ≤ ((Walk.cons huv q).edges.toFinset.filter (fun e => u ∈ e)).card :=
            Finset.card_pos.mpr ⟨s(u, v), hmem⟩
          simp only [ite_true]
          omega
        · have hxq : x ∈ q.support := by
            rw [Walk.support_cons, List.mem_cons] at hxp
            rcases hxp with rfl | hmem
            · exact absurd rfl hxu
            · exact hmem
          cases q with
          | nil =>
            have hxv : x = v := by simpa using hxq
            subst hxv
            have hmem : s(u, x) ∈ ((Walk.cons huv Walk.nil).edges.toFinset.filter (fun e => x ∈ e)) := by
              simp [Walk.edges_cons]
            have hpos : 1 ≤ ((Walk.cons huv Walk.nil).edges.toFinset.filter (fun e => x ∈ e)).card :=
              Finset.card_pos.mpr ⟨s(u, x), hmem⟩
            simp only [ite_true]
            omega
          | @cons _ v'' _ hv' q' =>
            have hv_ne_w : v ≠ w := by
              intro heq
              have hnd := hq_path.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (heq ▸ q'.end_mem_support)
            have hih := ih hq_path hv_ne_w hxq
            have hsub : (Walk.cons hv' q').edges.toFinset.filter (fun e => x ∈ e) ⊆
                (Walk.cons huv (Walk.cons hv' q')).edges.toFinset.filter (fun e => x ∈ e) := by
              intro e he
              simp only [Finset.mem_filter, List.mem_toFinset, Walk.edges_cons, List.mem_cons] at he ⊢
              exact ⟨Or.inr he.1, he.2⟩
            by_cases hxv : v = x
            · subst hxv
              have hnot_in : s(u, v) ∉ (Walk.cons hv' q').edges.toFinset.filter (fun e => v ∈ e) := by
                simp only [Finset.mem_filter, List.mem_toFinset, not_and]
                intro hmem _; exact he_not_q hmem
              have hmem_new : s(u, v) ∈
                  (Walk.cons huv (Walk.cons hv' q')).edges.toFinset.filter (fun e => v ∈ e) := by
                simp [Walk.edges_cons]
              have hlt : ((Walk.cons hv' q').edges.toFinset.filter (fun e => v ∈ e)).card <
                  ((Walk.cons huv (Walk.cons hv' q')).edges.toFinset.filter (fun e => v ∈ e)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
                  hnot_in (heq ▸ hmem_new)⟩)
              by_cases hwx : w = v <;> simp only [if_neg hxu, hwx, ite_true, ite_false] at hih ⊢ <;> omega
            · have hle := Finset.card_le_card hsub
              by_cases hwx : w = x <;> simp only [if_neg hxu, if_neg hxv, hwx, ite_true, ite_false] at hih ⊢ <;> omega
    simpa only [mul_one] using hcard_walk P.walk P.isPath P.ne_ends hx
  · rw [if_neg hx]; omega

/-- **Master Path-Incidence Counting Lemma (whole path list):**
For any pairwise edge-disjoint path list `L` in `G` whose edges are contained in a finset `E`,
and any vertex `x`,
`2 * (L.countP (fun P => decide (x ∈ P.walk.support))) ≤ (E.filter (fun e => x ∈ e)).card + endCount L x`. -/
theorem two_mul_countP_mem_support_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hdisj : PairwiseEdgeDisj L)
    (E : Finset (Sym2 V)) (hE : ∀ P ∈ L, ∀ e ∈ P.walk.edges, e ∈ E) (x : V) :
    2 * L.countP (fun P => decide (x ∈ P.walk.support)) ≤
      (E.filter (fun e => x ∈ e)).card + endCount L x := by
  induction L generalizing E with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hdisj
    have hdisj_rest : PairwiseEdgeDisj rest := hdisj.2
    let E_P := P.walk.edges.toFinset.filter (fun e => x ∈ e)
    let E' := E \ E_P
    have hE' : ∀ Q ∈ rest, ∀ e ∈ Q.walk.edges, e ∈ E' := by
      intro Q hQ e he
      rw [Finset.mem_sdiff]
      refine ⟨hE Q (List.mem_cons_of_mem P hQ) e he, ?_⟩
      intro heP
      have heP' : e ∈ P.walk.toSubgraph.edgeSet := by
        rw [Walk.mem_edges_toSubgraph]
        exact List.mem_toFinset.mp (Finset.mem_filter.mp heP).1
      have heQ' : e ∈ Q.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr he
      exact Set.disjoint_left.mp (hdisj.1 Q hQ) heP' heQ'
    have hih := ih hdisj_rest E' hE'
    have hsub_EP : E_P ⊆ E.filter (fun e => x ∈ e) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨hE P (List.mem_cons_self) e (List.mem_toFinset.mp he.1), he.2⟩
    have hsplit_card : (E'.filter (fun e => x ∈ e)).card + E_P.card =
        (E.filter (fun e => x ∈ e)).card := by
      have heq : E'.filter (fun e => x ∈ e) = (E.filter (fun e => x ∈ e)) \ E_P := by
        ext e; simp only [E', E_P, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [heq, Finset.card_sdiff_add_card_eq_card hsub_EP]
    have hP := piece_incident_edges_card P x
    dsimp only [E_P] at hsplit_card
    have hcons_end := endCount_cons_add P rest x
    rw [List.countP_cons, hcons_end]
    by_cases hx : x ∈ P.walk.support
    · simp only [hx, decide_true, ↓reduceIte] at hP ⊢
      omega
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte] at hP ⊢
      omega

/-- Corollary for a graph `G`: using `G.edgeFinset`, `(E.filter (x ∈ ·)).card = G.degree x`. -/
theorem two_mul_countP_mem_support_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hdisj : PairwiseEdgeDisj L) (x : V) :
    2 * L.countP (fun P => decide (x ∈ P.walk.support)) ≤ G.degree x + endCount L x := by
  have h1 := two_mul_countP_mem_support_le hdisj G.edgeFinset
    (fun P _ e he => G.mem_edgeFinset.mpr (P.walk.edges_subset_edgeSet he)) x
  have hdeg : (G.edgeFinset.filter (fun e => x ∈ e)).card = G.degree x := by
    have hinc : G.edgeFinset.filter (fun e => x ∈ e) = G.incidenceFinset x := by
      ext e
      simp only [Finset.mem_filter, G.mem_edgeFinset, G.mem_incidenceFinset, SimpleGraph.incidenceSet,
        Set.mem_ofPred_eq, and_comm]
    rw [hinc, G.card_incidenceFinset_eq_degree]
  omega

/-- General `Q`-merge lemma: given a clean decomposition `Q :: L₂`, an endpoint `q_end ∈ {Q.fst, Q.snd}`,
and a piece `P ∈ L₂` ending at `q_end` whose vertex support meets `Q.walk.support` ONLY at `q_end`,
merging `P` and `Q` produces a clean decomposition `L_m` with `endCount L_m q_end + 2 = endCount (Q :: L₂) q_end`
and identical `endCount` at every other vertex! -/
theorem merge_piece_at_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : PathPiece G} {L₂ : List (PathPiece G)}
    (hcl : IsCleanDecomp G (Q :: L₂))
    {q_end : V} (hq : Q.fst = q_end ∨ Q.snd = q_end)
    {P : PathPiece G} (hP_mem : P ∈ L₂)
    (hP_end : P.fst = q_end ∨ P.snd = q_end)
    (hinter : ∀ z, z ∈ P.walk.support → z ∈ Q.walk.support → z = q_end) :
    ∃ L_m : List (PathPiece G),
      IsCleanDecomp G L_m ∧
      endCount L_m q_end + 2 = endCount (Q :: L₂) q_end ∧
      (∀ z : V, z ≠ q_end → endCount L_m z = endCount (Q :: L₂) z) := by
  obtain ⟨A, B, hL₂_eq⟩ := List.append_of_mem hP_mem
  let M := concatPiecesAt P Q hP_end hq hinter
  let L_m := M :: (A ++ B)
  have hQ_disj : ∀ R ∈ L₂, Disjoint Q.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    have hpd := hcl.1.1
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
    exact hpd.1
  have hL₂_disj : PairwiseEdgeDisj L₂ := by
    have hpd := hcl.1.1
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
    exact hpd.2
  have hAB_disj : PairwiseEdgeDisj (A ++ B) := by
    rw [hL₂_eq] at hL₂_disj
    have h1 := List.pairwise_append.mp hL₂_disj
    have h2 := List.pairwise_cons.mp h1.2.1
    exact List.pairwise_append.mpr ⟨h1.1, h2.2, fun a ha b hb => h1.2.2 a ha b (List.mem_cons_of_mem P hb)⟩
  have hP_disj_AB : ∀ R ∈ A ++ B, Disjoint P.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    rw [hL₂_eq] at hL₂_disj
    have h1 := List.pairwise_append.mp hL₂_disj
    have h2 := List.pairwise_cons.mp h1.2.1
    intro R hR
    rcases List.mem_append.mp hR with hA | hB
    · exact (h1.2.2 R hA P List.mem_cons_self).symm
    · exact h2.1 R hB
  have hLm_disj : PairwiseEdgeDisj L_m := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun R hR => ?_, hAB_disj⟩
    rw [concatPiecesAt_edgeSet, Set.disjoint_union_left]
    refine ⟨hP_disj_AB R hR, hQ_disj R ?_⟩
    rw [hL₂_eq]
    rcases List.mem_append.mp hR with hA | hB
    · exact List.mem_append_left _ hA
    · exact List.mem_append_right _ (List.mem_cons_of_mem P hB)
  have hLm_union : edgeUnion L_m = G.edgeSet := by
    rw [← hcl.1.2]
    ext e
    simp only [L_m, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.mem_append, hL₂_eq]
    constructor
    · rintro ⟨R, rfl | hA | hB, he⟩
      · rw [show M.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet
            from concatPiecesAt_edgeSet P Q hP_end hq hinter] at he
        rcases he with heP | heQ
        · exact ⟨P, Or.inr (Or.inr (Or.inl rfl)), heP⟩
        · exact ⟨Q, Or.inl rfl, heQ⟩
      · exact ⟨R, Or.inr (Or.inl hA), he⟩
      · exact ⟨R, Or.inr (Or.inr (Or.inr hB)), he⟩
    · rintro ⟨R, hR, he⟩
      rcases hR with rfl | (hA | rfl | hB)
      · exact ⟨M, Or.inl rfl, by rw [concatPiecesAt_edgeSet]; exact Or.inr he⟩
      · exact ⟨R, Or.inr (Or.inl hA), he⟩
      · exact ⟨M, Or.inl rfl, by rw [concatPiecesAt_edgeSet]; exact Or.inl he⟩
      · exact ⟨R, Or.inr (Or.inr hB), he⟩
  have hend_rel : ∀ z : V, endCount L_m z + (if z = q_end then 2 else 0) = endCount (Q :: L₂) z := by
    intro z
    have hL₂_end : endCount L₂ z = endCount (A ++ B) z +
        ((if P.fst = z then 1 else 0) + (if P.snd = z then 1 else 0)) := by
      rw [hL₂_eq, endCount_append, endCount_cons_add, endCount_append]
      omega
    have hLm_end : endCount L_m z =
        ((if M.fst = z then 1 else 0) + (if M.snd = z then 1 else 0)) + endCount (A ++ B) z :=
      endCount_cons_add M (A ++ B) z
    have hQL₂_end : endCount (Q :: L₂) z =
        ((if Q.fst = z then 1 else 0) + (if Q.snd = z then 1 else 0)) + endCount L₂ z :=
      endCount_cons_add Q L₂ z
    have hc := concatPiecesAt_endContrib P Q hP_end hq hinter z
    dsimp only [M] at hLm_end
    omega
  have hclean : IsCleanDecomp G L_m := by
    refine ⟨⟨hLm_disj, hLm_union⟩, ?_, ?_⟩
    · intro v hv
      have h1 := hend_rel v
      have h2 := hcl.2.1 v hv
      by_cases hvq : v = q_end
      · simp only [if_pos hvq] at h1; omega
      · simp only [if_neg hvq] at h1; omega
    · intro v hv
      have h1 := hend_rel v
      have h2 := hcl.2.2 v hv
      by_cases hvq : v = q_end
      · simp only [if_pos hvq] at h1; rcases h2 with h0 | h2' <;> omega
      · simp only [if_neg hvq] at h1; rcases h2 with h0 | h2' <;> [left; right] <;> omega
  refine ⟨L_m, hclean, ?_, ?_⟩
  · simpa using hend_rel q_end
  · intro z hz
    simpa [if_neg hz] using hend_rel z

/- ## Section 1: `IsExcGraph`, `HalfCleanExc`, Explicit Exceptions & `PTree` Bridge -/

/-- `G` is the complete graph `K₅`. -/
def IsK5 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 5 ∧ ∀ u v : V, u ≠ v → G.Adj u v

/-- `G` is `K₅ - e`: 5 vertices with a single non-edge `s(a, b)` and all other pairs adjacent. -/
def IsK5MinusE {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 5 ∧ ∃ a b : V, a ≠ b ∧
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ s(u, v) ≠ s(a, b))

/-- The three exception graphs `{K₃, K₅, K₅ - e}` for `HalfClean`. -/
def IsExcGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsK3 G ∨ IsK5 G ∨ IsK5MinusE G

/-- **`HalfCleanExc G`**: `G` satisfies `HalfClean` for every subset `B₀ ⊆ V_E(G)` EXCEPT possibly
`+1` slack when `G ∈ {K₃, K₅, K₅ - e}` AND `B₀ = V_E(G)`. -/
def HalfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ B₀ : Finset V, (∀ v ∈ B₀, Even (G.degree v)) →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤
        B₀.card + (by classical exact if IsExcGraph G ∧ B₀ = evenVerts G then 1 else 0)

theorem halfClean_implies_halfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hhc : HalfClean G) : HalfCleanExc G := by
  intro B₀ hB₀
  obtain ⟨L, hcl, hle⟩ := hhc B₀ hB₀
  exact ⟨L, hcl, le_trans hle (Nat.le_add_right _ _)⟩

theorem halfCleanExc_of_evenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfor : IsEvenForest G) : HalfCleanExc G :=
  halfClean_implies_halfCleanExc (halfClean_of_evenForest G hfor)

theorem halfCleanExc_implies_halfClean_of_not_exc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnot : ¬ IsExcGraph G)
    (hhc : HalfCleanExc G) : HalfClean G := by
  intro B₀ hB₀
  obtain ⟨L, hcl, hle⟩ := hhc B₀ hB₀
  refine ⟨L, hcl, ?_⟩
  have hzero : (by classical exact if IsExcGraph G ∧ B₀ = evenVerts G then 1 else 0) = 0 := by
    classical exact if_neg (fun h => hnot h.1)
  omega

theorem not_isExcGraph_of_card_ge_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h6 : 6 ≤ Fintype.card V) : ¬ IsExcGraph G := by
  rintro (h3 | h5 | h5e)
  · have := h3.1; omega
  · have := h5.1; omega
  · have := h5e.1; omega

/-- Helper: every vertex of `K₃` has degree `2` (even). -/
lemma isK3_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK3 : IsK3 G) (v : V) :
    G.degree v = 2 := by
  have hnbr : G.neighborFinset v = Finset.univ.erase v := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.ne.symm, fun h => hK3.2 v u h.symm⟩
  rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, hK3.1]

/-- Helper: every vertex of `K₅` has degree `4` (even). -/
lemma isK5_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK5 : IsK5 G) (v : V) :
    G.degree v = 4 := by
  have hnbr : G.neighborFinset v = Finset.univ.erase v := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.ne.symm, fun h => hK5.2 v u h.symm⟩
  rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, hK5.1]

/-- Helper: in `K₅ - e` with non-edge `s(a, b)`, `a` and `b` have degree `3` and the other 3
vertices have degree `4`. -/
lemma isK5MinusE_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {a b : V} (hab : a ≠ b)
    (hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ s(u, v) ≠ s(a, b))) (v : V) :
    G.degree v = if v = a ∨ v = b then 3 else 4 := by
  by_cases hv : v = a ∨ v = b
  · rw [if_pos hv]
    rcases hv with hva | hvb
    · rw [hva]
      have hnbr : G.neighborFinset a = (Finset.univ.erase a).erase b := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro h
          refine ⟨fun hba => ?_, h.ne.symm⟩
          rw [hba] at h; exact ((hadj a b hab).mp h) rfl
        · rintro ⟨hub, hua⟩
          exact (hadj a u (Ne.symm hua)).mpr (by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hub h2
            · exact hab h1)
      rw [← G.card_neighborFinset_eq_degree, hnbr,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
    · rw [hvb]
      have hnbr : G.neighborFinset b = (Finset.univ.erase b).erase a := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro h
          refine ⟨fun hua => ?_, h.ne.symm⟩
          rw [hua] at h; exact ((hadj b a hab.symm).mp h) Sym2.eq_swap
        · rintro ⟨hua, hub⟩
          exact (hadj b u (Ne.symm hub)).mpr (by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hab h1.symm
            · exact hua h2)
      rw [← G.card_neighborFinset_eq_degree, hnbr,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hcard]
  · rw [if_neg hv]
    push Not at hv
    have hnbr : G.neighborFinset v = Finset.univ.erase v := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun h => h.ne.symm, fun huv => (hadj v u (Ne.symm huv)).mpr ?_⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv.1 h1
      · exact hv.2 h1
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard]

/-- **`HalfCleanExc B → PTree B`** for EVERY 2-connected graph `B` with `¬ IsK5MinusE B`
(in particular for ALL 2-connected graphs on `|V| ≥ 6`, PLUS `K₃` and `K₅`!). -/
theorem halfCleanExc_implies_pTree_of_twoConnected {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hnot5e : ¬ IsK5MinusE B)
    (hhc : HalfCleanExc B) : PTree B := by
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := by
    intro v _
    have hcard : 2 ≤ Fintype.card W := by have := h2c.1; omega
    obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card hcard v
    obtain ⟨p⟩ := h2c.2.1 v u
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hvw _ => exact ⟨w, hvw⟩
  intro y t ht
  set B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0) with hB0_def
  have hB0_ev : ∀ v ∈ B₀, Even (B.degree v) := fun v hv => (Finset.mem_filter.mp hv).2.1
  obtain ⟨L₀, hclean, hhalf⟩ := hhc B₀ hB0_ev
  have hnot_ef : ¬ (IsExcGraph B ∧ B₀ = evenVerts B) := by
    rintro ⟨hexc, hBeq⟩
    by_cases hy : Even (B.degree y)
    · have hy_mem : y ∈ evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [← hBeq] at hy_mem
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hy_mem).1).1 rfl
    · rcases hexc with h3 | h5 | h5e
      · exact hy (by rw [isK3_degree h3 y]; exact ⟨1, rfl⟩)
      · exact hy (by rw [isK5_degree h5 y]; exact ⟨2, rfl⟩)
      · exact hnot5e h5e
  have hhalf' : 2 * (B₀ ∩ evenSupport B L₀).card ≤ B₀.card := by
    have hzero : (by classical exact if IsExcGraph B ∧ B₀ = evenVerts B then 1 else 0) = 0 := by
      classical exact if_neg hnot_ef
    omega
  obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
  rw [← hB0_def] at hbound
  have herase : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  have hey_le2 : endCount L₀ y ≤ 2 := by
    by_cases hev : Even (B.degree y)
    · rcases hclean.2.2 y hev with h0 | h2 <;> omega
    · rw [hclean.2.1 y (Nat.not_even_iff_odd.mp hev)]; omega
  refine ⟨L, hL, ?_, ?_⟩ <;> omega

/-- Immediate corollary: for `|W| ≥ 6`, `IsTwoConnected B → HalfCleanExc B → PTree B`. -/
theorem halfCleanExc_implies_pTree_of_twoConnected_ge6 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h6 : 6 ≤ Fintype.card W) (h2c : IsTwoConnected B) (hhc : HalfCleanExc B) : PTree B :=
  halfCleanExc_implies_pTree_of_twoConnected h2c
    (fun h5e => by have := h5e.1; omega) hhc

/- ### Explicit Clean Decompositions for `K₃`, `K₅`, `K₅ - e` (plus `ec(o₁) = 3` for `K₅ - e`) -/

private lemma exists_two_of_card_eq_two {V : Type*} [DecidableEq V] {S : Finset V}
    (hS : S.card = 2) : ∃ a b : V, a ≠ b ∧ S = {a, b} :=
  Finset.card_eq_two.mp hS

private lemma exists_three_of_card_eq_three {V : Type*} [DecidableEq V] {S : Finset V}
    (hS : S.card = 3) : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} :=
  Finset.card_eq_three.mp hS

/-- Explicit clean decomposition of `K₃` avoiding any chosen vertex `w`. -/
theorem k3_clean_avoiding {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK3 : IsK3 G) (w : V) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ w ∉ evenSupport G L := by
  have hcard : (Finset.univ.erase w).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hK3.1]
  obtain ⟨a, b, hab, hS⟩ := exists_two_of_card_eq_two hcard
  have haw : a ≠ w := (Finset.mem_erase.mp (hS ▸ Finset.mem_insert_self a {b})).1
  have hbw : b ≠ w := (Finset.mem_erase.mp (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
  have hall : ∀ z : V, z = w ∨ z = a ∨ z = b := by
    intro z
    by_cases hzw : z = w
    · exact Or.inl hzw
    · have hz : z ∈ ({a, b} : Finset V) := hS ▸ Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      exact Or.inr hz
  let w1 : G.Walk a b := Walk.cons (hK3.2 a w haw) (Walk.cons (hK3.2 w b hbw.symm) Walk.nil)
  let w2 : G.Walk a b := Walk.cons (hK3.2 a b hab) Walk.nil
  have hp1 : w1.IsPath := by
    rw [Walk.isPath_def]; simp [w1, haw, hab, hbw.symm]
  have hp2 : w2.IsPath := by
    rw [Walk.isPath_def]; simp [w2, hab]
  let P1 : PathPiece G := ⟨a, b, w1, hp1, hab⟩
  let P2 : PathPiece G := ⟨a, b, w2, hp2, hab⟩
  let L : List (PathPiece G) := [P1, P2]
  have hE1 : P1.walk.toSubgraph.edgeSet = {s(a, w), s(w, b)} := by
    ext e
    simp only [P1, w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE2 : P2.walk.toSubgraph.edgeSet = {s(a, b)} := by
    ext e
    simp only [P2, w2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]
  have hdisj : PairwiseEdgeDisj L := by
    refine List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
    rcases List.mem_singleton.mp hQ with rfl
    rw [hE1, hE2, Set.disjoint_singleton_right]
    rintro (h | h)
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hbw h2
      · exact haw h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact haw h1
      · exact hbw h2
  have hunion : edgeUnion L = G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, hE1, hE2, Set.mem_insert_iff, Set.mem_singleton_iff,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h1 | h2)
      · exact P1.walk.toSubgraph.edgeSet_subset (by rw [hE1]; exact h1)
      · exact P2.walk.toSubgraph.edgeSet_subset (by rw [hE2]; exact h2)
    · intro hxy
      rcases hall x with hx | hx | hx <;> rcases hall y with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact absurd rfl hxy.ne
      · exact Or.inr rfl
      · exact Or.inl (Or.inr Sym2.eq_swap)
      · exact Or.inr Sym2.eq_swap
      · exact absurd rfl hxy.ne
  have hend : ∀ z : V, endCount L z = if z = w then 0 else 2 := by
    intro z
    rcases hall z with hz | hz | hz <;> rw [hz]
    · simp [L, P1, P2, endCount, haw.symm, hbw.symm]
    · simp [L, P1, P2, endCount, haw, hab]
    · simp [L, P1, P2, endCount, hbw, hab.symm]
  have hcl : IsCleanDecomp G L := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro v hv
      have : Even (G.degree v) := by rw [isK3_degree hK3 v]; exact ⟨1, rfl⟩
      exact absurd this (Nat.not_even_iff_odd.mpr hv)
    · intro v _
      rw [hend v]; split_ifs <;> [left; right] <;> rfl
  refine ⟨L, hcl, ?_⟩
  intro hmem
  have h2 := (mem_evenSupport.mp hmem).2
  rw [hend w, if_pos rfl] at h2
  omega

theorem halfCleanExc_of_isK3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK3 : IsK3 G) : HalfCleanExc G := by
  intro B₀ _
  by_cases hne : B₀.Nonempty
  · obtain ⟨w, hw⟩ := hne
    obtain ⟨L, hcl, hw_not⟩ := k3_clean_avoiding hK3 w
    refine ⟨L, hcl, ?_⟩
    have hsub : B₀ ∩ evenSupport G L ⊆ B₀.erase w := by
      intro z hz
      rw [Finset.mem_inter] at hz
      exact Finset.mem_erase.mpr ⟨fun h => hw_not (h ▸ hz.2), hz.1⟩
    have hcard_le : (B₀ ∩ evenSupport G L).card ≤ B₀.card - 1 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw] at this
      exact this
    have hB0_le3 : B₀.card ≤ 3 := by
      calc B₀.card ≤ Finset.univ.card := Finset.card_le_univ B₀
        _ = 3 := by rw [Finset.card_univ, hK3.1]
    by_cases h3 : B₀.card = 3
    · have hBeq : B₀ = evenVerts G := by
        apply Finset.eq_of_subset_of_card_le
        · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by rw [isK3_degree hK3 z]; exact ⟨1, rfl⟩⟩
        · rw [h3]
          calc (evenVerts G).card ≤ Finset.univ.card := Finset.card_le_univ _
            _ = 3 := by rw [Finset.card_univ, hK3.1]
      have hone : (by classical exact if IsExcGraph G ∧ B₀ = evenVerts G then 1 else 0) = 1 := by
        classical exact if_pos ⟨Or.inl hK3, hBeq⟩
      omega
    · omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hpos : 0 < Fintype.card V := by rw [hK3.1]; omega
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨L, hcl, _⟩ := k3_clean_avoiding hK3 w
    exact ⟨L, hcl, by simp⟩

/-- Explicit clean decomposition of `K₅` avoiding any two distinct vertices `z₀ ≠ z₁`. -/
theorem k5_clean_avoiding_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK5 : IsK5 G) {z₀ z₁ : V} (hz01 : z₀ ≠ z₁) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      z₀ ∉ evenSupport G L ∧ z₁ ∉ evenSupport G L := by
  have hcard : ((Finset.univ.erase z₀).erase z₁).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, hK5.1]
  obtain ⟨s₀, s₁, s₂, hs01, hs02, hs12, hS⟩ := exists_three_of_card_eq_three hcard
  have hmemS : ∀ x ∈ ({s₀, s₁, s₂} : Finset V), x ≠ z₀ ∧ x ≠ z₁ := by
    intro x hx
    rw [← hS, Finset.mem_erase, Finset.mem_erase] at hx
    exact ⟨hx.2.1, hx.1⟩
  have ⟨hs0z0, hs0z1⟩ := hmemS s₀ (by simp)
  have ⟨hs1z0, hs1z1⟩ := hmemS s₁ (by simp)
  have ⟨hs2z0, hs2z1⟩ := hmemS s₂ (by simp)
  have hall : ∀ x : V, x = z₀ ∨ x = z₁ ∨ x = s₀ ∨ x = s₁ ∨ x = s₂ := by
    intro x
    by_cases hx0 : x = z₀
    · exact Or.inl hx0
    · by_cases hx1 : x = z₁
      · exact Or.inr (Or.inl hx1)
      · have hx : x ∈ ({s₀, s₁, s₂} : Finset V) :=
          hS ▸ Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        tauto
  -- P1: s0 - s1 - z0 - z1 - s2 (4 edges)
  let w1 : G.Walk s₀ s₂ :=
    Walk.cons (hK5.2 s₀ s₁ hs01) (Walk.cons (hK5.2 s₁ z₀ hs1z0)
      (Walk.cons (hK5.2 z₀ z₁ hz01) (Walk.cons (hK5.2 z₁ s₂ hs2z1.symm) Walk.nil)))
  -- P2: s1 - z1 - s0 - z0 - s2 (4 edges)
  let w2 : G.Walk s₁ s₂ :=
    Walk.cons (hK5.2 s₁ z₁ hs1z1) (Walk.cons (hK5.2 z₁ s₀ hs0z1.symm)
      (Walk.cons (hK5.2 s₀ z₀ hs0z0) (Walk.cons (hK5.2 z₀ s₂ hs2z0.symm) Walk.nil)))
  -- P3: s0 - s2 - s1 (2 edges)
  let w3 : G.Walk s₀ s₁ :=
    Walk.cons (hK5.2 s₀ s₂ hs02) (Walk.cons (hK5.2 s₂ s₁ hs12.symm) Walk.nil)
  have hp1 : w1.IsPath := by
    rw [Walk.isPath_def]
    simp [w1, hs01, hs0z0, hs0z1, hs02, hs1z0, hs1z1, hs12, hz01, hs2z0.symm, hs2z1.symm]
  have hp2 : w2.IsPath := by
    rw [Walk.isPath_def]
    simp [w2, hs1z1, hs01.symm, hs1z0, hs12, hs0z1.symm, hz01.symm, hs2z1.symm, hs0z0, hs02, hs2z0.symm]
  have hp3 : w3.IsPath := by
    rw [Walk.isPath_def]
    simp [w3, hs02, hs01, hs12.symm]
  let P1 : PathPiece G := ⟨s₀, s₂, w1, hp1, hs02⟩
  let P2 : PathPiece G := ⟨s₁, s₂, w2, hp2, hs12⟩
  let P3 : PathPiece G := ⟨s₀, s₁, w3, hp3, hs01⟩
  let L : List (PathPiece G) := [P1, P2, P3]
  have hE1 : P1.walk.toSubgraph.edgeSet = {s(s₀, s₁), s(s₁, z₀), s(z₀, z₁), s(z₁, s₂)} := by
    ext e
    simp only [P1, w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE2 : P2.walk.toSubgraph.edgeSet = {s(s₁, z₁), s(z₁, s₀), s(s₀, z₀), s(z₀, s₂)} := by
    ext e
    simp only [P2, w2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE3 : P3.walk.toSubgraph.edgeSet = {s(s₀, s₂), s(s₂, s₁)} := by
    ext e
    simp only [P3, w3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [hE1, hE2, Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
  have hdisj13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [hE1, hE3, Set.disjoint_left]
    intro e he1 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he3
    rcases he1 with rfl | rfl | rfl | rfl <;> rcases he3 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
  have hdisj23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [hE2, hE3, Set.disjoint_left]
    intro e he2 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2 he3
    rcases he2 with rfl | rfl | rfl | rfl <;> rcases he3 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
  have hdisj : PairwiseEdgeDisj L := by
    refine List.Pairwise.cons (fun Q hQ => ?_)
      (List.Pairwise.cons (fun Q hQ => ?_)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
    · rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hdisj12
      · rcases List.mem_singleton.mp hQ' with rfl; exact hdisj13
    · rcases List.mem_singleton.mp hQ with rfl; exact hdisj23
  have hunion : edgeUnion L = G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, hE1, hE2, hE3, Set.mem_insert_iff, Set.mem_singleton_iff,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h1 | h2 | h3)
      · exact P1.walk.toSubgraph.edgeSet_subset (by rw [hE1]; exact h1)
      · exact P2.walk.toSubgraph.edgeSet_subset (by rw [hE2]; exact h2)
      · exact P3.walk.toSubgraph.edgeSet_subset (by rw [hE3]; exact h3)
    · intro hxy
      rcases hall x with hx | hx | hx | hx | hx <;>
        rcases hall y with hy | hy | hy | hy | hy <;> rw [hx, hy] at hxy ⊢
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl hxy.ne
  have hend : ∀ x : V, endCount L x = if x = z₀ ∨ x = z₁ then 0 else 2 := by
    intro x
    rcases hall x with hx | hx | hx | hx | hx <;> rw [hx]
    · simp [L, P1, P2, P3, endCount, hs0z0.symm, hs1z0.symm, hs2z0.symm]
    · simp [L, P1, P2, P3, endCount, hs0z1.symm, hs1z1.symm, hs2z1.symm]
    · simp [L, P1, P2, P3, endCount, hs0z0, hs0z1, hs01, hs02]
    · simp [L, P1, P2, P3, endCount, hs1z0, hs1z1, hs01.symm, hs12]
    · simp [L, P1, P2, P3, endCount, hs2z0, hs2z1, hs02.symm, hs12.symm]
  have hcl : IsCleanDecomp G L := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro v hv
      have : Even (G.degree v) := by rw [isK5_degree hK5 v]; exact ⟨2, rfl⟩
      exact absurd this (Nat.not_even_iff_odd.mpr hv)
    · intro v _
      rw [hend v]; split_ifs <;> [left; right] <;> rfl
  refine ⟨L, hcl, ?_, ?_⟩
  · intro hmem; have h2 := (mem_evenSupport.mp hmem).2; rw [hend z₀, if_pos (Or.inl rfl)] at h2; omega
  · intro hmem; have h2 := (mem_evenSupport.mp hmem).2; rw [hend z₁, if_pos (Or.inr rfl)] at h2; omega

theorem halfCleanExc_of_isK5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK5 : IsK5 G) : HalfCleanExc G := by
  intro B₀ _
  have hB0_le5 : B₀.card ≤ 5 := by
    calc B₀.card ≤ Finset.univ.card := Finset.card_le_univ B₀
      _ = 5 := by rw [Finset.card_univ, hK5.1]
  by_cases h2 : 2 ≤ B₀.card
  · obtain ⟨z₀, hz₀, z₁, hz₁, hz01⟩ := Finset.one_lt_card.mp (by omega : 1 < B₀.card)
    obtain ⟨L, hcl, hz0_not, hz1_not⟩ := k5_clean_avoiding_two hK5 hz01
    refine ⟨L, hcl, ?_⟩
    have hsub : B₀ ∩ evenSupport G L ⊆ (B₀.erase z₀).erase z₁ := by
      intro x hx
      rw [Finset.mem_inter] at hx
      exact Finset.mem_erase.mpr ⟨fun h => hz1_not (h ▸ hx.2),
        Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ hx.2), hx.1⟩⟩
    have hcard_le : (B₀ ∩ evenSupport G L).card ≤ B₀.card - 2 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, hz₁⟩),
        Finset.card_erase_of_mem hz₀] at this
      exact this
    by_cases h5 : B₀.card = 5
    · have hBeq : B₀ = evenVerts G := by
        apply Finset.eq_of_subset_of_card_le
        · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by rw [isK5_degree hK5 z]; exact ⟨2, rfl⟩⟩
        · rw [h5]
          calc (evenVerts G).card ≤ Finset.univ.card := Finset.card_le_univ _
            _ = 5 := by rw [Finset.card_univ, hK5.1]
      have hone : (by classical exact if IsExcGraph G ∧ B₀ = evenVerts G then 1 else 0) = 1 := by
        classical exact if_pos ⟨Or.inr (Or.inl hK5), hBeq⟩
      omega
    · omega
  · -- `B₀.card ≤ 1`
    by_cases h0 : B₀.card = 0
    · have hB0_emp : B₀ = ∅ := Finset.card_eq_zero.mp h0
      subst hB0_emp
      have hlt : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ, hK5.1]; omega
      obtain ⟨z₀, _, z₁, _, hz01⟩ := Finset.one_lt_card.mp hlt
      obtain ⟨L, hcl, _, _⟩ := k5_clean_avoiding_two hK5 hz01
      exact ⟨L, hcl, by simp⟩
    · have h1 : B₀.card = 1 := by omega
      obtain ⟨z₀, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨z₁, hz10⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hK5.1]; omega) z₀
      obtain ⟨L, hcl, hz0_not, _⟩ := k5_clean_avoiding_two hK5 hz10.symm
      refine ⟨L, hcl, ?_⟩
      have hemp : ({z₀} ∩ evenSupport G L) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; exact hz0_not
      rw [hemp]; simp

/-- Explicit clean decomposition of `K₅ - e` avoiding any chosen even vertex `z₀ ∉ {a, b}`. -/
theorem k5MinusE_clean_avoiding {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {a b : V} (hab : a ≠ b)
    (hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ s(u, v) ≠ s(a, b)))
    {z₀ : V} (hza : z₀ ≠ a) (hzb : z₀ ≠ b) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ z₀ ∉ evenSupport G L := by
  have hS_card : (((Finset.univ.erase a).erase b).erase z₀).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, Finset.mem_univ z₀⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  obtain ⟨s₀, s₁, hs01, hS⟩ := exists_two_of_card_eq_two hS_card
  have hmemS : ∀ x ∈ ({s₀, s₁} : Finset V), x ≠ a ∧ x ≠ b ∧ x ≠ z₀ := by
    intro x hx
    rw [← hS, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hx
    exact ⟨hx.2.2.1, hx.2.1, hx.1⟩
  have ⟨hs0a, hs0b, hs0z⟩ := hmemS s₀ (by simp)
  have ⟨hs1a, hs1b, hs1z⟩ := hmemS s₁ (by simp)
  have hall : ∀ x : V, x = a ∨ x = b ∨ x = z₀ ∨ x = s₀ ∨ x = s₁ := by
    intro x
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · by_cases hxz : x = z₀
        · exact Or.inr (Or.inr (Or.inl hxz))
        · have hx : x ∈ ({s₀, s₁} : Finset V) :=
            hS ▸ Finset.mem_erase.mpr ⟨hxz, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          tauto
  have adj_of : ∀ {x y : V}, x ≠ y → (x ≠ a ∧ x ≠ b ∨ y ≠ a ∧ y ≠ b) → G.Adj x y := by
    intro x y hxy hnot
    refine (hadj x y hxy).mpr fun heq => ?_
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  -- P1: a - s0 - b - s1 (3 edges)
  let w1 : G.Walk a s₁ :=
    Walk.cons (adj_of hs0a.symm (Or.inr ⟨hs0a, hs0b⟩))
      (Walk.cons (adj_of hs0b (Or.inl ⟨hs0a, hs0b⟩))
        (Walk.cons (adj_of hs1b.symm (Or.inr ⟨hs1a, hs1b⟩)) Walk.nil))
  -- P2: b - z0 - a - s1 - s0 (4 edges)
  let w2 : G.Walk b s₀ :=
    Walk.cons (adj_of hzb.symm (Or.inr ⟨hza, hzb⟩))
      (Walk.cons (adj_of hza (Or.inl ⟨hza, hzb⟩))
        (Walk.cons (adj_of hs1a.symm (Or.inr ⟨hs1a, hs1b⟩))
          (Walk.cons (adj_of hs01.symm (Or.inl ⟨hs1a, hs1b⟩)) Walk.nil)))
  -- P3: s0 - z0 - s1 (2 edges)
  let w3 : G.Walk s₀ s₁ :=
    Walk.cons (adj_of hs0z (Or.inl ⟨hs0a, hs0b⟩))
      (Walk.cons (adj_of hs1z.symm (Or.inl ⟨hza, hzb⟩)) Walk.nil)
  have hp1 : w1.IsPath := by
    rw [Walk.isPath_def]
    simp [w1, hs0a.symm, hab, hs1a.symm, hs0b, hs01, hs1b.symm]
  have hp2 : w2.IsPath := by
    rw [Walk.isPath_def]
    simp [w2, hzb.symm, hab.symm, hs1b.symm, hs0b.symm, hza, hs1z.symm, hs0z.symm, hs1a.symm, hs0a.symm, hs01.symm]
  have hp3 : w3.IsPath := by
    rw [Walk.isPath_def]
    simp [w3, hs0z, hs01, hs1z.symm]
  let P1 : PathPiece G := ⟨a, s₁, w1, hp1, hs1a.symm⟩
  let P2 : PathPiece G := ⟨b, s₀, w2, hp2, hs0b.symm⟩
  let P3 : PathPiece G := ⟨s₀, s₁, w3, hp3, hs01⟩
  let L : List (PathPiece G) := [P1, P2, P3]
  have hE1 : P1.walk.toSubgraph.edgeSet = {s(a, s₀), s(s₀, b), s(b, s₁)} := by
    ext e
    simp only [P1, w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE2 : P2.walk.toSubgraph.edgeSet = {s(b, z₀), s(z₀, a), s(a, s₁), s(s₁, s₀)} := by
    ext e
    simp only [P2, w2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE3 : P3.walk.toSubgraph.edgeSet = {s(s₀, z₀), s(z₀, s₁)} := by
    ext e
    simp only [P3, w3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [hE1, hE2, Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
  have hdisj13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [hE1, hE3, Set.disjoint_left]
    intro e he1 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he3
    rcases he1 with rfl | rfl | rfl <;> rcases he3 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
  have hdisj23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [hE2, hE3, Set.disjoint_left]
    intro e he2 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2 he3
    rcases he2 with rfl | rfl | rfl | rfl <;> rcases he3 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind
  have hdisj : PairwiseEdgeDisj L := by
    refine List.Pairwise.cons (fun Q hQ => ?_)
      (List.Pairwise.cons (fun Q hQ => ?_)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
    · rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hdisj12
      · rcases List.mem_singleton.mp hQ' with rfl; exact hdisj13
    · rcases List.mem_singleton.mp hQ with rfl; exact hdisj23
  have hunion : edgeUnion L = G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, hE1, hE2, hE3, Set.mem_insert_iff, Set.mem_singleton_iff,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h1 | h2 | h3)
      · exact P1.walk.toSubgraph.edgeSet_subset (by rw [hE1]; exact h1)
      · exact P2.walk.toSubgraph.edgeSet_subset (by rw [hE2]; exact h2)
      · exact P3.walk.toSubgraph.edgeSet_subset (by rw [hE3]; exact h3)
    · intro hxy
      rcases hall x with hx | hx | hx | hx | hx <;>
        rcases hall y with hy | hy | hy | hy | hy <;> rw [hx, hy] at hxy ⊢
      · exact absurd rfl hxy.ne
      · exact absurd rfl ((hadj a b hab).mp hxy)
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact absurd Sym2.eq_swap ((hadj b a hab.symm).mp hxy)
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact absurd rfl hxy.ne
  have hend : ∀ x : V, endCount L x =
      if x = a ∨ x = b then 1 else if x = z₀ then 0 else 2 := by
    intro x
    rcases hall x with hx | hx | hx | hx | hx <;> rw [hx]
    · simp [L, P1, P2, P3, endCount, hab, hs0a.symm, hs1a.symm]
    · simp [L, P1, P2, P3, endCount, hab.symm, hs0b.symm, hs1b.symm]
    · simp [L, P1, P2, P3, endCount, hza, hzb, hs0z.symm, hs1z.symm]
    · simp [L, P1, P2, P3, endCount, hs0a, hs0b, hs0z, hs01]
    · simp [L, P1, P2, P3, endCount, hs1a, hs1b, hs1z, hs01.symm]
  have hcl : IsCleanDecomp G L := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro v hv
      have hdeg := isK5MinusE_degree hcard hab hadj v
      rw [hend v]
      by_cases h : v = a ∨ v = b
      · rw [if_pos h]
      · rw [if_neg h] at hdeg
        exact absurd (by rw [hdeg]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hv)
    · intro v hv
      have hdeg := isK5MinusE_degree hcard hab hadj v
      rw [hend v]
      by_cases h : v = a ∨ v = b
      · rw [if_pos h] at hdeg
        exact absurd hv (by rw [hdeg]; decide)
      · rw [if_neg h]; split_ifs <;> [left; right] <;> rfl
  refine ⟨L, hcl, ?_⟩
  intro hmem
  have h2 := (mem_evenSupport.mp hmem).2
  rw [hend z₀, if_neg (by tauto), if_pos rfl] at h2
  omega

theorem halfCleanExc_of_isK5MinusE {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK5e : IsK5MinusE G) : HalfCleanExc G := by
  obtain ⟨hcard, a, b, hab, hadj⟩ := hK5e
  have hev_eq : evenVerts G = (Finset.univ.erase a).erase b := by
    ext x
    simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    rw [isK5MinusE_degree hcard hab hadj x]
    by_cases h : x = a ∨ x = b
    · rw [if_pos h]
      exact ⟨fun hev => absurd hev (by decide), fun ⟨h1, h2⟩ => by tauto⟩
    · rw [if_neg h]
      push Not at h
      exact ⟨fun _ => ⟨h.2, h.1, trivial⟩, fun _ => ⟨2, rfl⟩⟩
  have hev_card : (evenVerts G).card = 3 := by
    rw [hev_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  intro B₀ hB₀
  have hB0_sub : B₀ ⊆ evenVerts G := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hB₀ x hx⟩
  have hB0_le3 : B₀.card ≤ 3 := hev_card ▸ Finset.card_le_card hB0_sub
  by_cases hne : B₀.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hz_ab : z₀ ≠ a ∧ z₀ ≠ b := by
      have hm := hB0_sub hz₀
      rw [hev_eq, Finset.mem_erase, Finset.mem_erase] at hm
      exact ⟨hm.2.1, hm.1⟩
    obtain ⟨L, hcl, hz0_not⟩ := k5MinusE_clean_avoiding hcard hab hadj hz_ab.1 hz_ab.2
    refine ⟨L, hcl, ?_⟩
    have hsub : B₀ ∩ evenSupport G L ⊆ B₀.erase z₀ := by
      intro x hx
      rw [Finset.mem_inter] at hx
      exact Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ hx.2), hx.1⟩
    have hcard_le : (B₀ ∩ evenSupport G L).card ≤ B₀.card - 1 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hz₀] at this
      exact this
    by_cases h3 : B₀.card = 3
    · have hBeq : B₀ = evenVerts G := Finset.eq_of_subset_of_card_le hB0_sub (by omega)
      have hone : (by classical exact if IsExcGraph G ∧ B₀ = evenVerts G then 1 else 0) = 1 := by
        classical exact if_pos ⟨Or.inr (Or.inr ⟨hcard, a, b, hab, hadj⟩), hBeq⟩
      omega
    · omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < (evenVerts G).card)
    rw [hev_eq, Finset.mem_erase, Finset.mem_erase] at hz₀
    obtain ⟨L, hcl, _⟩ := k5MinusE_clean_avoiding hcard hab hadj hz₀.2.1 hz₀.1
    exact ⟨L, hcl, by simp⟩

theorem halfCleanExc_of_isExcGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hexc : IsExcGraph G) : HalfCleanExc G := by
  rcases hexc with h3 | h5 | h5e
  · exact halfCleanExc_of_isK3 h3
  · exact halfCleanExc_of_isK5 h5
  · exact halfCleanExc_of_isK5MinusE h5e

/-- **The 4-line `K₅ - e` `ec(o₁) = 3` Decomposition (`k5MinusE_decomp_ec3`):**
For `K₅ - e` with odd vertices `o₁ ≠ o₂`, produces 3 edge-disjoint paths `[P1, P2, P3]`
such that `P2` has endpoints `o₁` and an even vertex `e₁`, `endCount L o₁ = 3`, `endCount L o₂ = 1`,
`endCount L e₁ = 2`, and `endCount L e₂ = endCount L e₃ = 0` (so ONLY 1 of the 3 even vertices
has `endCount = 2`!). -/
theorem k5MinusE_decomp_ec3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {o₁ o₂ : V} (ho12 : o₁ ≠ o₂)
    (hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ s(u, v) ≠ s(o₁, o₂))) :
    ∃ (P1 P2 P3 : PathPiece G) (e₁ e₂ e₃ : V),
      IsPathListDecomp G [P1, P2, P3] ∧
      P2.fst = o₁ ∧ P2.snd = e₁ ∧
      e₁ ≠ o₁ ∧ e₁ ≠ o₂ ∧ e₂ ≠ o₁ ∧ e₂ ≠ o₂ ∧ e₃ ≠ o₁ ∧ e₃ ≠ o₂ ∧
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      endCount [P1, P2, P3] o₁ = 3 ∧
      endCount [P1, P2, P3] o₂ = 1 ∧
      endCount [P1, P2, P3] e₁ = 2 ∧
      endCount [P1, P2, P3] e₂ = 0 ∧
      endCount [P1, P2, P3] e₃ = 0 ∧
      (∀ z : V, z = o₁ ∨ z = o₂ ∨ z = e₁ ∨ z = e₂ ∨ z = e₃) := by
  have hS_card : ((Finset.univ.erase o₁).erase o₂).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, Finset.mem_univ o₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ o₁), Finset.card_univ, hcard]
  obtain ⟨e₁, e₂, e₃, he12, he13, he23, hS⟩ := exists_three_of_card_eq_three hS_card
  have hmemS : ∀ x ∈ ({e₁, e₂, e₃} : Finset V), x ≠ o₁ ∧ x ≠ o₂ := by
    intro x hx
    rw [← hS, Finset.mem_erase, Finset.mem_erase] at hx
    exact ⟨hx.2.1, hx.1⟩
  have ⟨he1o1, he1o2⟩ := hmemS e₁ (by simp)
  have ⟨he2o1, he2o2⟩ := hmemS e₂ (by simp)
  have ⟨he3o1, he3o2⟩ := hmemS e₃ (by simp)
  have hall : ∀ z : V, z = o₁ ∨ z = o₂ ∨ z = e₁ ∨ z = e₂ ∨ z = e₃ := by
    intro z
    by_cases hz1 : z = o₁
    · exact Or.inl hz1
    · by_cases hz2 : z = o₂
      · exact Or.inr (Or.inl hz2)
      · have hz : z ∈ ({e₁, e₂, e₃} : Finset V) :=
          hS ▸ Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, Finset.mem_univ z⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        tauto
  have adj_of : ∀ {x y : V}, x ≠ y → (x ≠ o₁ ∧ x ≠ o₂ ∨ y ≠ o₁ ∧ y ≠ o₂) → G.Adj x y := by
    intro x y hxy hnot
    refine (hadj x y hxy).mpr fun heq => ?_
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  -- P1: o1 - e1 - e2 - o2
  let w1 : G.Walk o₁ o₂ :=
    Walk.cons (adj_of he1o1.symm (Or.inr ⟨he1o1, he1o2⟩))
      (Walk.cons (adj_of he12 (Or.inl ⟨he1o1, he1o2⟩))
        (Walk.cons (adj_of he2o2 (Or.inl ⟨he2o1, he2o2⟩)) Walk.nil))
  -- P2: o1 - e2 - e3 - e1
  let w2 : G.Walk o₁ e₁ :=
    Walk.cons (adj_of he2o1.symm (Or.inr ⟨he2o1, he2o2⟩))
      (Walk.cons (adj_of he23 (Or.inl ⟨he2o1, he2o2⟩))
        (Walk.cons (adj_of he13.symm (Or.inl ⟨he3o1, he3o2⟩)) Walk.nil))
  -- P3: o1 - e3 - o2 - e1
  let w3 : G.Walk o₁ e₁ :=
    Walk.cons (adj_of he3o1.symm (Or.inr ⟨he3o1, he3o2⟩))
      (Walk.cons (adj_of he3o2 (Or.inl ⟨he3o1, he3o2⟩))
        (Walk.cons (adj_of he1o2.symm (Or.inr ⟨he1o1, he1o2⟩)) Walk.nil))
  have hp1 : w1.IsPath := by
    rw [Walk.isPath_def]; simp [w1, he1o1.symm, he2o1.symm, ho12, he12, he1o2, he2o2]
  have hp2 : w2.IsPath := by
    rw [Walk.isPath_def]; simp [w2, he2o1.symm, he3o1.symm, he1o1.symm, he23, he12.symm, he13.symm]
  have hp3 : w3.IsPath := by
    rw [Walk.isPath_def]; simp [w3, he3o1.symm, ho12, he1o1.symm, he3o2, he13.symm, he1o2.symm]
  let P1 : PathPiece G := ⟨o₁, o₂, w1, hp1, ho12⟩
  let P2 : PathPiece G := ⟨o₁, e₁, w2, hp2, he1o1.symm⟩
  let P3 : PathPiece G := ⟨o₁, e₁, w3, hp3, he1o1.symm⟩
  have hE1 : P1.walk.toSubgraph.edgeSet = {s(o₁, e₁), s(e₁, e₂), s(e₂, o₂)} := by
    ext e
    simp only [P1, w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE2 : P2.walk.toSubgraph.edgeSet = {s(o₁, e₂), s(e₂, e₃), s(e₃, e₁)} := by
    ext e
    simp only [P2, w2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE3 : P3.walk.toSubgraph.edgeSet = {s(o₁, e₃), s(e₃, o₂), s(o₂, e₁)} := by
    ext e
    simp only [P3, w3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [hE1, hE2, Set.disjoint_left]
    intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩ <;> grind
  have hdisj13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [hE1, hE3, Set.disjoint_left]
    intro e h1 h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h3
    rcases h1 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩ <;> grind
  have hdisj23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [hE2, hE3, Set.disjoint_left]
    intro e h2 h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 h3
    rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩ <;> grind
  have hdisj : PairwiseEdgeDisj [P1, P2, P3] := by
    refine List.Pairwise.cons (fun Q hQ => ?_)
      (List.Pairwise.cons (fun Q hQ => ?_)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
    · rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hdisj12
      · rcases List.mem_singleton.mp hQ' with rfl; exact hdisj13
    · rcases List.mem_singleton.mp hQ with rfl; exact hdisj23
  have hunion : edgeUnion [P1, P2, P3] = G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, hE1, hE2, hE3, Set.mem_insert_iff, Set.mem_singleton_iff,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h1 | h2 | h3)
      · exact P1.walk.toSubgraph.edgeSet_subset (by rw [hE1]; exact h1)
      · exact P2.walk.toSubgraph.edgeSet_subset (by rw [hE2]; exact h2)
      · exact P3.walk.toSubgraph.edgeSet_subset (by rw [hE3]; exact h3)
    · intro hxy
      rcases hall x with hx | hx | hx | hx | hx <;>
        rcases hall y with hy | hy | hy | hy | hy <;> rw [hx, hy] at hxy ⊢
      · exact absurd rfl hxy.ne
      · exact absurd rfl ((hadj o₁ o₂ ho12).mp hxy)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd Sym2.eq_swap ((hadj o₂ o₁ ho12.symm).mp hxy)
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact absurd rfl hxy.ne
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact absurd rfl hxy.ne
  refine ⟨P1, P2, P3, e₁, e₂, e₃, ⟨hdisj, hunion⟩, rfl, rfl,
    he1o1, he1o2, he2o1, he2o2, he3o1, he3o2, he12, he13, he23, ?_, ?_, ?_, ?_, ?_, hall⟩
  · simp [P1, P2, P3, endCount, ho12, he1o1.symm]
  · simp [P1, P2, P3, endCount, ho12.symm, he1o2.symm]
  · simp [P1, P2, P3, endCount, he1o1, he1o2]
  · simp [P1, P2, P3, endCount, he2o1, he2o2, he12.symm]
  · simp [P1, P2, P3, endCount, he3o1, he3o2, he13.symm]

/- ## Section 3: Unconditional `C1` Series Lift (`halfClean_C1_series`) -/

/-- The reduced graph `G'` for `C1`: delete degree-2 vertex `v` and add edge `s(x, y)`. -/
def bpC1Graph {V : Type*} (G : SimpleGraph V) (v x y : V) (hxy : x ≠ y) :
    SimpleGraph {z : V // z ≠ v} where
  Adj a b := G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(x, y)
  symm := ⟨by
    intro a b h
    rcases h with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr (Sym2.eq_swap.trans h2)⟩
  loopless := ⟨by
    intro a h
    rcases h with h1 | h2
    · exact G.loopless.irrefl a.1 h1
    · rcases Sym2.eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hxy (h1'.symm.trans h2')
      · exact hxy (h2'.symm.trans h1')⟩

/-- Every vertex `z ≠ v` has the exact same degree in `bpC1Graph G v x y hxy` as in `G`. -/
lemma bpC1Graph_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x y : V} (hdeg : G.degree v = 2) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    [DecidableRel (bpC1Graph G v x y hxy).Adj]
    (z : {z : V // z ≠ v}) :
    (bpC1Graph G v x y hxy).degree z = G.degree z.1 := by
  have hNv' : G.neighborFinset v = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu2
      · rw [hu1]; exact (mem_neighborFinset G v x).mpr hvx
      · rw [hu2]; exact (mem_neighborFinset G v y).mpr hvy
    · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  have hG'_card : (bpC1Graph G v x y hxy).degree z =
      (((bpC1Graph G v x y hxy).neighborFinset z).image Subtype.val).card := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [hG'_card, ← G.card_neighborFinset_eq_degree]
  by_cases hzx : z.1 = x
  · have himg : ((bpC1Graph G v x y hxy).neighborFinset z).image Subtype.val =
        insert y ((G.neighborFinset z.1).erase v) := by
      ext u
      simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨⟨w, hwv⟩, hzw, rfl⟩
        rcases hzw with hG | hpair
        · exact Or.inr ⟨hwv, hG⟩
        · rw [hzx] at hpair
          rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h2
          · exact absurd h1 hxy
      · rintro (huy | ⟨huv, hG⟩)
        · rw [huy]; refine ⟨⟨y, hvy.ne.symm⟩, Or.inr ?_, rfl⟩
          rw [hzx]
        · exact ⟨⟨u, huv⟩, Or.inl hG, rfl⟩
    rw [himg, Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
    · have hpos : 0 < (G.neighborFinset z.1).card := Finset.card_pos.mpr
        ⟨v, (mem_neighborFinset G z.1 v).mpr (hzx ▸ hvx.symm)⟩
      omega
    · exact (mem_neighborFinset G z.1 v).mpr (hzx ▸ hvx.symm)
    · intro hmem
      have hG := (mem_neighborFinset G z.1 y).mp (Finset.mem_erase.mp hmem).2
      exact hnadj (hzx ▸ hG)
  · by_cases hzy : z.1 = y
    · have himg : ((bpC1Graph G v x y hxy).neighborFinset z).image Subtype.val =
          insert x ((G.neighborFinset z.1).erase v) := by
        ext u
        simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨⟨w, hwv⟩, hzw, rfl⟩
          rcases hzw with hG | hpair
          · exact Or.inr ⟨hwv, hG⟩
          · rw [hzy] at hpair
            rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 hxy.symm
            · exact Or.inl h2
        · rintro (hux | ⟨huv, hG⟩)
          · rw [hux]; refine ⟨⟨x, hvx.ne.symm⟩, Or.inr ?_, rfl⟩
            rw [hzy, Sym2.eq_swap]
          · exact ⟨⟨u, huv⟩, Or.inl hG, rfl⟩
      rw [himg, Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
      · have hpos : 0 < (G.neighborFinset z.1).card := Finset.card_pos.mpr
          ⟨v, (mem_neighborFinset G z.1 v).mpr (hzy ▸ hvy.symm)⟩
        omega
      · exact (mem_neighborFinset G z.1 v).mpr (hzy ▸ hvy.symm)
      · intro hmem
        have hG := (mem_neighborFinset G z.1 x).mp (Finset.mem_erase.mp hmem).2
        exact hnadj (hzy ▸ hG).symm
    · have himg : ((bpC1Graph G v x y hxy).neighborFinset z).image Subtype.val =
          G.neighborFinset z.1 := by
        ext u
        simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨⟨w, _⟩, hzw, rfl⟩
          rcases hzw with hG | hpair
          · exact hG
          · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hzx
            · exact absurd h1 hzy
        · intro hG
          have huv : u ≠ v := by
            intro huv_eq
            have hz_in : z.1 ∈ ({x, y} : Finset V) :=
              hNv' ▸ (mem_neighborFinset G v z.1).mpr (huv_eq ▸ hG).symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
            rcases hz_in with h1 | h2
            · exact hzx h1
            · exact hzy h2
          exact ⟨⟨u, huv⟩, Or.inl hG, rfl⟩
      rw [himg]

/-- Helper for `C1` when `G' ≅ K₃` (`G ≅ C₄`): clean 2-path decomp with `evenSupport = {v, w}`. -/
private lemma c1_exc_k3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x y : V} (hdeg : G.degree v = 2) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    [DecidableRel (bpC1Graph G v x y hxy).Adj]
    (hK3 : IsK3 (bpC1Graph G v x y hxy)) :
    ∃ (L : List (PathPiece G)) (w : V), IsCleanDecomp G L ∧
      w ≠ v ∧ w ≠ x ∧ w ≠ y ∧
      ∀ z : V, endCount L z = if z = v ∨ z = w then 2 else 0 := by
  have hNv : G.neighborFinset v = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu2
      · rw [hu1]; exact (mem_neighborFinset G v x).mpr hvx
      · rw [hu2]; exact (mem_neighborFinset G v y).mpr hvy
    · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  let x' : {z : V // z ≠ v} := ⟨x, hvx.ne.symm⟩
  let y' : {z : V // z ≠ v} := ⟨y, hvy.ne.symm⟩
  have hx'y' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hcard_rem : ((Finset.univ.erase x').erase y').card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'y'.symm, Finset.mem_univ y'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x'), Finset.card_univ, hK3.1]
  obtain ⟨w', hw'eq⟩ := Finset.card_eq_one.mp hcard_rem
  let w : V := w'.1
  have hwv : w ≠ v := w'.2
  have hw'mem : w' ∈ (Finset.univ.erase x').erase y' := hw'eq ▸ Finset.mem_singleton_self w'
  have hwx : w ≠ x := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hw'mem).2).1 (Subtype.ext h)
  have hwy : w ≠ y := fun h => (Finset.mem_erase.mp hw'mem).1 (Subtype.ext h)
  have hall : ∀ z : V, z = v ∨ z = x ∨ z = y ∨ z = w := by
    intro z
    by_cases hzv : z = v
    · exact Or.inl hzv
    · by_cases hzx : z = x
      · exact Or.inr (Or.inl hzx)
      · by_cases hzy : z = y
        · exact Or.inr (Or.inr (Or.inl hzy))
        · have hz' : (⟨z, hzv⟩ : {z : V // z ≠ v}) ∈ ({w'} : Finset _) :=
            hw'eq ▸ Finset.mem_erase.mpr ⟨fun h => hzy (congrArg Subtype.val h),
              Finset.mem_erase.mpr ⟨fun h => hzx (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
          exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hz'))))
  have hxw : G.Adj x w := by
    rcases hK3.2 x' w' (fun h => hwx (congrArg Subtype.val h).symm) with hG | hpair
    · exact hG
    · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 hwy
      · exact absurd h1 hxy
  have hyw : G.Adj y w := by
    rcases hK3.2 y' w' (fun h => hwy (congrArg Subtype.val h).symm) with hG | hpair
    · exact hG
    · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hxy.symm
      · exact absurd h2 hwx
  have hnv_w : ¬ G.Adj v w := by
    intro h
    have hm : w ∈ ({x, y} : Finset V) := hNv ▸ (mem_neighborFinset G v w).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hwx h1
    · exact hwy h2
  let w1 : G.Walk v w := Walk.cons hvx (Walk.cons hxw Walk.nil)
  let w2 : G.Walk v w := Walk.cons hvy (Walk.cons hyw Walk.nil)
  have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hvx.ne, hwv.symm, hwx.symm]
  have hp2 : w2.IsPath := by rw [Walk.isPath_def]; simp [w2, hvy.ne, hwv.symm, hwy.symm]
  let P1 : PathPiece G := ⟨v, w, w1, hp1, hwv.symm⟩
  let P2 : PathPiece G := ⟨v, w, w2, hp2, hwv.symm⟩
  have hE1 : P1.walk.toSubgraph.edgeSet = {s(v, x), s(x, w)} := by
    ext e; simp only [P1, w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE2 : P2.walk.toSubgraph.edgeSet = {s(v, y), s(y, w)} := by
    ext e; simp only [P2, w2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [hE1, hE2, Set.disjoint_left]
    intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩ <;> grind
  have hdisj : PairwiseEdgeDisj [P1, P2] := by
    refine List.Pairwise.cons (fun Q hQ => ?_)
      (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
    rcases List.mem_singleton.mp hQ with rfl; exact hdisj12
  have hunion : edgeUnion [P1, P2] = G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, hE1, hE2, Set.mem_insert_iff, Set.mem_singleton_iff,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h1 | h2)
      · exact P1.walk.toSubgraph.edgeSet_subset (by rw [hE1]; exact h1)
      · exact P2.walk.toSubgraph.edgeSet_subset (by rw [hE2]; exact h2)
    · intro hab
      rcases hall a with ha | ha | ha | ha <;> rcases hall b with hb | hb | hb | hb <;>
        rw [ha, hb] at hab ⊢
      · exact absurd rfl hab.ne
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact absurd hab hnv_w
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact absurd rfl hab.ne
      · exact absurd hab hnadj
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact absurd hab.symm hnadj
      · exact absurd rfl hab.ne
      · exact Or.inr (Or.inr rfl)
      · exact absurd hab.symm hnv_w
      · exact Or.inl (Or.inr Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact absurd rfl hab.ne
  have hend : ∀ z : V, endCount [P1, P2] z = if z = v ∨ z = w then 2 else 0 := by
    intro z
    rcases hall z with hz | hz | hz | hz <;> rw [hz]
    · simp [P1, P2, endCount]
    · simp [P1, P2, endCount, hvx.ne.symm, hwx.symm]
    · simp [P1, P2, endCount, hvy.ne.symm, hwy.symm]
    · simp [P1, P2, endCount, hwv]
  have hcl : IsCleanDecomp G [P1, P2] := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro z hz
      have hev : Even (G.degree z) := by
        by_cases hzv : z = v
        · rw [hzv, hdeg]; exact ⟨1, rfl⟩
        · rw [← bpC1Graph_degree_eq hdeg hvx hvy hxy hnadj ⟨z, hzv⟩, isK3_degree hK3]; exact ⟨1, rfl⟩
      exact absurd hev (Nat.not_even_iff_odd.mpr hz)
    · intro z _
      rw [hend z]; split_ifs <;> [right; left] <;> rfl
  exact ⟨[P1, P2], w, hcl, hwv, hwx, hwy, hend⟩

/-- Helper for `C1` when `G' ≅ K₅` (`G` = subdivided `K₅`, 6 vertices): clean 3-path decomp
with `evenSupport = {v, a, b}` (so only 2 vertices in `V \ {v}` are in `evenSupport`). -/
private lemma c1_exc_k5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x y : V} (hdeg : G.degree v = 2) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    [DecidableRel (bpC1Graph G v x y hxy).Adj]
    (hK5 : IsK5 (bpC1Graph G v x y hxy)) :
    ∃ (L : List (PathPiece G)) (a b : V), IsCleanDecomp G L ∧
      ∀ z : V, endCount L z = if z = v ∨ z = a ∨ z = b then 2 else 0 := by
  have hNv : G.neighborFinset v = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu2
      · rw [hu1]; exact (mem_neighborFinset G v x).mpr hvx
      · rw [hu2]; exact (mem_neighborFinset G v y).mpr hvy
    · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  let x' : {z : V // z ≠ v} := ⟨x, hvx.ne.symm⟩
  let y' : {z : V // z ≠ v} := ⟨y, hvy.ne.symm⟩
  have hx'y' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hcard_rem : ((Finset.univ.erase x').erase y').card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'y'.symm, Finset.mem_univ y'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x'), Finset.card_univ, hK5.1]
  obtain ⟨a', b', c', ha'b', ha'c', hb'c', hS⟩ := exists_three_of_card_eq_three hcard_rem
  let a := a'.1; let b := b'.1; let c := c'.1
  have hab : a ≠ b := fun h => ha'b' (Subtype.ext h)
  have hac : a ≠ c := fun h => ha'c' (Subtype.ext h)
  have hbc : b ≠ c := fun h => hb'c' (Subtype.ext h)
  have hav : a ≠ v := a'.2; have hbv : b ≠ v := b'.2; have hcv : c ≠ v := c'.2
  have hmemS : ∀ z' ∈ ({a', b', c'} : Finset _), z'.1 ≠ x ∧ z'.1 ≠ y := by
    intro z' hz'
    rw [← hS, Finset.mem_erase, Finset.mem_erase] at hz'
    exact ⟨fun h => hz'.2.1 (Subtype.ext h), fun h => hz'.1 (Subtype.ext h)⟩
  have ⟨hax, hay⟩ := hmemS a' (by simp)
  have ⟨hbx, hby⟩ := hmemS b' (by simp)
  have ⟨hcx, hcy⟩ := hmemS c' (by simp)
  have hall : ∀ z : V, z = v ∨ z = x ∨ z = y ∨ z = a ∨ z = b ∨ z = c := by
    intro z
    by_cases hzv : z = v; · exact Or.inl hzv
    by_cases hzx : z = x; · exact Or.inr (Or.inl hzx)
    by_cases hzy : z = y; · exact Or.inr (Or.inr (Or.inl hzy))
    have hz' : (⟨z, hzv⟩ : {z : V // z ≠ v}) ∈ ({a', b', c'} : Finset _) :=
      hS ▸ Finset.mem_erase.mpr ⟨fun h => hzy (congrArg Subtype.val h),
        Finset.mem_erase.mpr ⟨fun h => hzx (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))))
  have hadj_other : ∀ (p q : {z : V // z ≠ v}), p ≠ q → s(p.1, q.1) ≠ s(x, y) → G.Adj p.1 q.1 := by
    intro p q hpq hne
    rcases hK5.2 p q hpq with hG | hpair
    · exact hG
    · exact absurd hpair hne
  have hnv : ∀ z : V, z ≠ x → z ≠ y → ¬ G.Adj v z := by
    intro z hzx hzy h
    have hm : z ∈ ({x, y} : Finset V) := hNv ▸ (mem_neighborFinset G v z).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hzx h1
    · exact hzy h2
  have hxb_adj : G.Adj x b := hadj_other x' b' (fun h => hbx (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> grind)
  have hby_adj : G.Adj b y := hadj_other b' y' (fun h => hby (congrArg Subtype.val h)) (by intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> grind)
  have hya_adj : G.Adj y a := hadj_other y' a' (fun h => hay (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> grind)
  have hyc_adj : G.Adj y c := hadj_other y' c' (fun h => hcy (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> grind)
  have hcx_adj : G.Adj c x := hadj_other c' x' (fun h => hcx (congrArg Subtype.val h)) (by intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> grind)
  have hxa_adj : G.Adj x a := hadj_other x' a' (fun h => hax (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> grind)
  have hab_adj : G.Adj a b := hadj_other a' b' ha'b' (by intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> grind)
  have hac_adj : G.Adj a c := hadj_other a' c' ha'c' (by intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> grind)
  have hcb_adj : G.Adj c b := hadj_other c' b' hb'c'.symm (by intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> grind)
  -- P1: v - x - b - y - a
  let w1 : G.Walk v a := Walk.cons hvx (Walk.cons hxb_adj (Walk.cons hby_adj (Walk.cons hya_adj Walk.nil)))
  -- P2: v - y - c - x - a - b
  let w2 : G.Walk v b := Walk.cons hvy (Walk.cons hyc_adj (Walk.cons hcx_adj (Walk.cons hxa_adj (Walk.cons hab_adj Walk.nil))))
  -- P3: a - c - b
  let w3 : G.Walk a b := Walk.cons hac_adj (Walk.cons hcb_adj Walk.nil)
  have hp1 : w1.IsPath := by
    rw [Walk.isPath_def]
    simp only [w1, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    grind
  have hp2 : w2.IsPath := by
    rw [Walk.isPath_def]
    simp only [w2, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    grind
  have hp3 : w3.IsPath := by
    rw [Walk.isPath_def]; simp [w3, hac, hab, hbc.symm]
  let P1 : PathPiece G := ⟨v, a, w1, hp1, hav.symm⟩
  let P2 : PathPiece G := ⟨v, b, w2, hp2, hbv.symm⟩
  let P3 : PathPiece G := ⟨a, b, w3, hp3, hab⟩
  have hE1 : P1.walk.toSubgraph.edgeSet = {s(v, x), s(x, b), s(b, y), s(y, a)} := by
    ext e; simp only [P1, w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE2 : P2.walk.toSubgraph.edgeSet = {s(v, y), s(y, c), s(c, x), s(x, a), s(a, b)} := by
    ext e; simp only [P2, w2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hE3 : P3.walk.toSubgraph.edgeSet = {s(a, c), s(c, b)} := by
    ext e; simp only [P3, w3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [hE1, hE2, Set.disjoint_left]; intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
  have hdisj13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [hE1, hE3, Set.disjoint_left]; intro e h1 h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h3
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h3 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
  have hdisj23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
    rw [hE2, hE3, Set.disjoint_left]; intro e h2 h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 h3
    rcases h2 with rfl | rfl | rfl | rfl | rfl <;> rcases h3 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
  have hdisj : PairwiseEdgeDisj [P1, P2, P3] := by
    refine List.Pairwise.cons (fun Q hQ => ?_)
      (List.Pairwise.cons (fun Q hQ => ?_)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
    · rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hdisj12
      · rcases List.mem_singleton.mp hQ' with rfl; exact hdisj13
    · rcases List.mem_singleton.mp hQ with rfl; exact hdisj23
  have hunion : edgeUnion [P1, P2, P3] = G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ p q =>
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, hE1, hE2, hE3, Set.mem_insert_iff, Set.mem_singleton_iff,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h1 | h2 | h3)
      · exact P1.walk.toSubgraph.edgeSet_subset (by rw [hE1]; exact h1)
      · exact P2.walk.toSubgraph.edgeSet_subset (by rw [hE2]; exact h2)
      · exact P3.walk.toSubgraph.edgeSet_subset (by rw [hE3]; exact h3)
    · intro hpq
      rcases hall p with hp | hp | hp | hp | hp | hp <;>
        rcases hall q with hq | hq | hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
      · exact absurd rfl hpq.ne
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact absurd hpq (hnv a hax hay)
      · exact absurd hpq (hnv b hbx hby)
      · exact absurd hpq (hnv c hcx hcy)
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact absurd rfl hpq.ne
      · exact absurd hpq hnadj
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact absurd hpq.symm hnadj
      · exact absurd rfl hpq.ne
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact absurd hpq.symm (hnv a hax hay)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact absurd rfl hpq.ne
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hpq.symm (hnv b hbx hby)
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))
      · exact absurd rfl hpq.ne
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact absurd hpq.symm (hnv c hcx hcy)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl hpq.ne
  have hend : ∀ z : V, endCount [P1, P2, P3] z = if z = v ∨ z = a ∨ z = b then 2 else 0 := by
    intro z
    rcases hall z with hz | hz | hz | hz | hz | hz <;> rw [hz]
    · simp [P1, P2, P3, endCount, hav.symm, hbv.symm]
    · simp [P1, P2, P3, endCount, a, b, hvx.ne.symm, hax.symm, hbx.symm]
    · simp [P1, P2, P3, endCount, a, b, hvy.ne.symm, hay.symm, hby.symm]
    · simp [P1, P2, P3, endCount, hav, hab]
    · simp [P1, P2, P3, endCount, hbv, hab.symm]
    · simp [P1, P2, P3, endCount, hcv, hac.symm, hbc.symm]
  have hcl : IsCleanDecomp G [P1, P2, P3] := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro z hz
      have hev : Even (G.degree z) := by
        by_cases hzv : z = v
        · rw [hzv, hdeg]; exact ⟨1, rfl⟩
        · rw [← bpC1Graph_degree_eq hdeg hvx hvy hxy hnadj ⟨z, hzv⟩, isK5_degree hK5]; exact ⟨2, rfl⟩
      exact absurd hev (Nat.not_even_iff_odd.mpr hz)
    · intro z _
      rw [hend z]; split_ifs <;> [right; left] <;> rfl
  exact ⟨[P1, P2, P3], a, b, hcl, hend⟩

/-- Helper for `C1` when `G' ≅ K₅ - e`: clean 3-path decomp with ONLY 1 vertex of `V_E(G')`
in `evenSupport G L`! -/
private lemma c1_exc_k5MinusE {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x y : V} (hdeg : G.degree v = 2) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    [DecidableRel (bpC1Graph G v x y hxy).Adj]
    (hK5e : IsK5MinusE (bpC1Graph G v x y hxy)) :
    ∃ (L : List (PathPiece G)) (e₃ : V), IsCleanDecomp G L ∧
      ∀ z : V, z ≠ v → Even (G.degree z) → endCount L z = 2 → z = e₃ := by
  obtain ⟨hcard, a', b', ha'b', hadj'⟩ := hK5e
  have hNv : G.neighborFinset v = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu2
      · rw [hu1]; exact (mem_neighborFinset G v x).mpr hvx
      · rw [hu2]; exact (mem_neighborFinset G v y).mpr hvy
    · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  have hnv : ∀ z : V, z ≠ x → z ≠ y → ¬ G.Adj v z := by
    intro z hzx hzy h
    have hm : z ∈ ({x, y} : Finset V) := hNv ▸ (mem_neighborFinset G v z).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hzx h1
    · exact hzy h2
  let x' : {z : V // z ≠ v} := ⟨x, hvx.ne.symm⟩
  let y' : {z : V // z ≠ v} := ⟨y, hvy.ne.symm⟩
  have hx'y' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hxy_ne_ab : s(x', y') ≠ s(a', b') := (hadj' x' y' hx'y').mp (Or.inr rfl)
  have hS3_card : ((Finset.univ.erase a').erase b').card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha'b'.symm, Finset.mem_univ b'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a'), Finset.card_univ, hcard]
  have hadj_G : ∀ p q : {z : V // z ≠ v}, p ≠ q → s(p, q) ≠ s(a', b') → s(p.1, q.1) ≠ s(x, y) →
      G.Adj p.1 q.1 := by
    intro p q hpq h1 h2
    rcases (hadj' p q hpq).mpr h1 with hG | hp
    · exact hG
    · exact absurd hp h2
  have hnot_ab : ¬ G.Adj a'.1 b'.1 := by
    intro hG
    exact ((hadj' a' b' ha'b').mp (Or.inl hG)) rfl
  -- Two subcases: either `{x', y'}` is disjoint from `{a', b'}` (even-even), or hits `{a', b'}` once (odd-even).
  by_cases hxy_ev : (x' ≠ a' ∧ x' ≠ b') ∧ (y' ≠ a' ∧ y' ≠ b')
  · -- Subcase 3a: `{x', y'} = {e1, e2}` are both even!
    have hrem1 : ((((Finset.univ.erase a').erase b').erase x').erase y').card = 1 := by
      have hx_in : x' ∈ (Finset.univ.erase a').erase b' :=
        Finset.mem_erase.mpr ⟨hxy_ev.1.2, Finset.mem_erase.mpr ⟨hxy_ev.1.1, Finset.mem_univ _⟩⟩
      have hy_in : y' ∈ ((Finset.univ.erase a').erase b').erase x' :=
        Finset.mem_erase.mpr ⟨hx'y'.symm,
          Finset.mem_erase.mpr ⟨hxy_ev.2.2, Finset.mem_erase.mpr ⟨hxy_ev.2.1, Finset.mem_univ _⟩⟩⟩
      rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem hx_in, hS3_card]
    obtain ⟨e₃', he3eq⟩ := Finset.card_eq_one.mp hrem1
    let o₁ := a'.1; let o₂ := b'.1; let e₁ := x; let e₂ := y; let e₃ := e₃'.1
    have he3mem : e₃' ∈ (((Finset.univ.erase a').erase b').erase x').erase y' :=
      he3eq ▸ Finset.mem_singleton_self e₃'
    have ho12 : o₁ ≠ o₂ := fun h => ha'b' (Subtype.ext h)
    have ho1v : o₁ ≠ v := a'.2; have ho2v : o₂ ≠ v := b'.2; have he3v : e₃ ≠ v := e₃'.2
    have he1v : e₁ ≠ v := hvx.ne.symm; have he2v : e₂ ≠ v := hvy.ne.symm
    have he1o1 : e₁ ≠ o₁ := fun h => hxy_ev.1.1 (Subtype.ext h)
    have he1o2 : e₁ ≠ o₂ := fun h => hxy_ev.1.2 (Subtype.ext h)
    have he2o1 : e₂ ≠ o₁ := fun h => hxy_ev.2.1 (Subtype.ext h)
    have he2o2 : e₂ ≠ o₂ := fun h => hxy_ev.2.2 (Subtype.ext h)
    have he3e2 : e₃ ≠ e₂ := fun h => (Finset.mem_erase.mp he3mem).1 (Subtype.ext h)
    have he3e1 : e₃ ≠ e₁ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp he3mem).2).1 (Subtype.ext h)
    have he3o2 : e₃ ≠ o₂ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he3mem).2).2).1 (Subtype.ext h)
    have he3o1 : e₃ ≠ o₁ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he3mem).2).2).2).1 (Subtype.ext h)
    have hall : ∀ z : V, z = v ∨ z = o₁ ∨ z = o₂ ∨ z = e₁ ∨ z = e₂ ∨ z = e₃ := by
      intro z
      by_cases h0 : z = v; · exact Or.inl h0
      by_cases h1 : z = o₁; · exact Or.inr (Or.inl h1)
      by_cases h2 : z = o₂; · exact Or.inr (Or.inr (Or.inl h2))
      by_cases h3 : z = e₁; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      by_cases h4 : z = e₂; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      have hz' : (⟨z, h0⟩ : {z : V // z ≠ v}) ∈ ({e₃'} : Finset _) :=
        he3eq ▸ Finset.mem_erase.mpr ⟨fun h => h4 (congrArg Subtype.val h),
          Finset.mem_erase.mpr ⟨fun h => h3 (congrArg Subtype.val h),
            Finset.mem_erase.mpr ⟨fun h => h2 (congrArg Subtype.val h),
              Finset.mem_erase.mpr ⟨fun h => h1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩⟩⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hz'))))))
    have he1o1_a : G.Adj e₁ o₁ := hadj_G x' a' hxy_ev.1.1 (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have ho1e2_a : G.Adj o₁ e₂ := hadj_G a' y' hxy_ev.2.1.symm (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have he2e3_a : G.Adj e₂ e₃ := hadj_G y' e₃' (fun h => he3e2 (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have he2o2_a : G.Adj e₂ o₂ := hadj_G y' b' hxy_ev.2.2 (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have ho2e1_a : G.Adj o₂ e₁ := hadj_G b' x' hxy_ev.1.2.symm (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have he1e3_a : G.Adj e₁ e₃ := hadj_G x' e₃' (fun h => he3e1 (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have ho1e3_a : G.Adj o₁ e₃ := hadj_G a' e₃' (fun h => he3o1 (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have he3o2_a : G.Adj e₃ o₂ := hadj_G e₃' b' (fun h => he3o2 (congrArg Subtype.val h)) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    -- P1: v - e1 - o1 - e2 - e3
    let w1 : G.Walk v e₃ := Walk.cons hvx (Walk.cons he1o1_a (Walk.cons ho1e2_a (Walk.cons he2e3_a Walk.nil)))
    -- P2: v - e2 - o2 - e1 - e3
    let w2 : G.Walk v e₃ := Walk.cons hvy (Walk.cons he2o2_a (Walk.cons ho2e1_a (Walk.cons he1e3_a Walk.nil)))
    -- P3: o1 - e3 - o2
    let w3 : G.Walk o₁ o₂ := Walk.cons ho1e3_a (Walk.cons he3o2_a Walk.nil)
    have hp1 : w1.IsPath := by
      rw [Walk.isPath_def]
      simp only [w1, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      grind
    have hp2 : w2.IsPath := by
      rw [Walk.isPath_def]
      simp only [w2, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      grind
    have hp3 : w3.IsPath := by
      rw [Walk.isPath_def]
      simp only [w3, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      grind
    let P1 : PathPiece G := ⟨v, e₃, w1, hp1, he3v.symm⟩
    let P2 : PathPiece G := ⟨v, e₃, w2, hp2, he3v.symm⟩
    let P3 : PathPiece G := ⟨o₁, o₂, w3, hp3, ho12⟩
    have hE1 : P1.walk.toSubgraph.edgeSet = {s(v, e₁), s(e₁, o₁), s(o₁, e₂), s(e₂, e₃)} := by
      ext e; simp only [P1, w1, e₁, e₂, o₁, e₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hE2 : P2.walk.toSubgraph.edgeSet = {s(v, e₂), s(e₂, o₂), s(o₂, e₁), s(e₁, e₃)} := by
      ext e; simp only [P2, w2, e₁, e₂, o₂, e₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hE3 : P3.walk.toSubgraph.edgeSet = {s(o₁, e₃), s(e₃, o₂)} := by
      ext e; simp only [P3, w3, o₁, o₂, e₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hdisj12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
      rw [hE1, hE2, Set.disjoint_left]; intro e h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
    have hdisj13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
      rw [hE1, hE3, Set.disjoint_left]; intro e h1 h3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h3
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h3 with h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
    have hdisj23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
      rw [hE2, hE3, Set.disjoint_left]; intro e h2 h3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 h3
      rcases h2 with rfl | rfl | rfl | rfl <;> rcases h3 with h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
    have hdisj : PairwiseEdgeDisj [P1, P2, P3] := by
      refine List.Pairwise.cons (fun Q hQ => ?_)
        (List.Pairwise.cons (fun Q hQ => ?_)
          (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hdisj12
        · rcases List.mem_singleton.mp hQ' with rfl; exact hdisj13
      · rcases List.mem_singleton.mp hQ with rfl; exact hdisj23
    have hunion : edgeUnion [P1, P2, P3] = G.edgeSet := by
      ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, hE1, hE2, hE3, Set.mem_insert_iff, Set.mem_singleton_iff,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro (h1 | h2 | h3)
        · exact P1.walk.toSubgraph.edgeSet_subset (by rw [hE1]; exact h1)
        · exact P2.walk.toSubgraph.edgeSet_subset (by rw [hE2]; exact h2)
        · exact P3.walk.toSubgraph.edgeSet_subset (by rw [hE3]; exact h3)
      · intro hpq
        rcases hall p with hp | hp | hp | hp | hp | hp <;>
          rcases hall q with hq | hq | hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
        · exact absurd rfl hpq.ne
        · exact absurd hpq (hnv o₁ he1o1.symm he2o1.symm)
        · exact absurd hpq (hnv o₂ he1o2.symm he2o2.symm)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact absurd hpq (hnv e₃ he3e1 he3e2)
        · exact absurd hpq.symm (hnv o₁ he1o1.symm he2o1.symm)
        · exact absurd rfl hpq.ne
        · exact absurd hpq hnot_ab
        · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hpq.symm (hnv o₂ he1o2.symm he2o2.symm)
        · exact absurd hpq.symm hnot_ab
        · exact absurd rfl hpq.ne
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact absurd rfl hpq.ne
        · exact absurd hpq hnadj
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · exact absurd hpq.symm hnadj
        · exact absurd rfl hpq.ne
        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
        · exact absurd hpq.symm (hnv e₃ he3e1 he3e2)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
        · exact absurd rfl hpq.ne
    have hend : ∀ z : V, endCount [P1, P2, P3] z =
        if z = o₁ ∨ z = o₂ then 1 else if z = v ∨ z = e₃ then 2 else 0 := by
      intro z
      rcases hall z with hz | hz | hz | hz | hz | hz <;> rw [hz]
      · simp [P1, P2, P3, endCount, ho1v.symm, ho2v.symm, he3v.symm]
      · simp [P1, P2, P3, endCount, ho1v, he3o1.symm, ho12]
      · simp [P1, P2, P3, endCount, ho2v, he3o2.symm, ho12.symm]
      · simp [P1, P2, P3, endCount, he1v, he1o1, he1o2, he3e1.symm]
      · simp [P1, P2, P3, endCount, he2v, he2o1, he2o2, he3e2.symm]
      · simp [P1, P2, P3, endCount, he3v, he3o1, he3o2]
    have hcl : IsCleanDecomp G [P1, P2, P3] := by
      refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
      · intro z hz
        rw [hend z]
        by_cases hzv : z = v
        · rw [hzv, hdeg] at hz; exact absurd ⟨1, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
        · have hdz := bpC1Graph_degree_eq hdeg hvx hvy hxy hnadj ⟨z, hzv⟩
          rw [isK5MinusE_degree hcard ha'b' hadj'] at hdz
          by_cases h : z = o₁ ∨ z = o₂
          · rw [if_pos h]
          · have h' : ¬ ((⟨z, hzv⟩ : {z : V // z ≠ v}) = a' ∨ ⟨z, hzv⟩ = b') := by
              rintro (h1 | h2)
              · exact h (Or.inl (congrArg Subtype.val h1))
              · exact h (Or.inr (congrArg Subtype.val h2))
            rw [if_neg h'] at hdz
            exact absurd (by rw [← hdz]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hz)
      · intro z hz
        rw [hend z]
        by_cases hzv : z = v
        · rw [if_neg (by rintro (h | h); exact ho1v (h.symm.trans hzv); exact ho2v (h.symm.trans hzv)),
            if_pos (Or.inl hzv)]
          exact Or.inr rfl
        · have hdz := bpC1Graph_degree_eq hdeg hvx hvy hxy hnadj ⟨z, hzv⟩
          rw [isK5MinusE_degree hcard ha'b' hadj'] at hdz
          by_cases h : z = o₁ ∨ z = o₂
          · have h' : (⟨z, hzv⟩ : {z : V // z ≠ v}) = a' ∨ ⟨z, hzv⟩ = b' := by
              rcases h with h1 | h2
              · exact Or.inl (Subtype.ext h1)
              · exact Or.inr (Subtype.ext h2)
            rw [if_pos h'] at hdz
            exact absurd hz (by rw [← hdz]; decide)
          · rw [if_neg h]; split_ifs <;> [right; left] <;> rfl
    refine ⟨[P1, P2, P3], e₃, hcl, ?_⟩
    intro z hzv _ he2
    rw [hend z] at he2
    by_cases h1 : z = o₁ ∨ z = o₂
    · rw [if_pos h1] at he2; omega
    · rw [if_neg h1] at he2
      by_cases h2 : z = v ∨ z = e₃
      · rcases h2 with h | h
        · exact absurd h hzv
        · exact h
      · rw [if_neg h2] at he2; omega
  · -- Subcase 3b: one of `{x', y'}` is in `{a', b'}` and the other is even!
    -- Extract oriented `(o1', o2', e1')` such that `{x', y'} = {o1', e1'}` and `{o1', o2'} = {a', b'}`.
    have hodd_even : ∃ (o₁' o₂' e₁' : {z : V // z ≠ v}),
        o₁' ≠ o₂' ∧ e₁' ≠ o₁' ∧ e₁' ≠ o₂' ∧
        s(o₁', o₂') = s(a', b') ∧ s(o₁'.1, e₁'.1) = s(x, y) := by
      by_cases hxa : x' = a'
      · exact ⟨a', b', y', ha'b', by grind, by grind, rfl, by rw [← hxa]⟩
      · by_cases hxb : x' = b'
        · exact ⟨b', a', y', ha'b'.symm, by grind, by grind, Sym2.eq_swap, by rw [← hxb]⟩
        · by_cases hya : y' = a'
          · exact ⟨a', b', x', ha'b', by grind, by grind, rfl, by rw [← hya, Sym2.eq_swap]⟩
          · have hyb : y' = b' := by tauto
            exact ⟨b', a', x', ha'b'.symm, by grind, by grind, Sym2.eq_swap, by rw [← hyb, Sym2.eq_swap]⟩
    obtain ⟨o₁', o₂', e₁', ho12', he1o1', he1o2', hs_ab, hs_xy⟩ := hodd_even
    have hrem2 : (((Finset.univ.erase o₁').erase o₂').erase e₁').card = 2 := by
      have he1_in : e₁' ∈ (Finset.univ.erase o₁').erase o₂' :=
        Finset.mem_erase.mpr ⟨he1o2', Finset.mem_erase.mpr ⟨he1o1', Finset.mem_univ _⟩⟩
      rw [Finset.card_erase_of_mem he1_in,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12'.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    obtain ⟨e₂', e₃', he23', hS2⟩ := exists_two_of_card_eq_two hrem2
    let o₁ := o₁'.1; let o₂ := o₂'.1; let e₁ := e₁'.1; let e₂ := e₂'.1; let e₃ := e₃'.1
    have ho12 : o₁ ≠ o₂ := fun h => ho12' (Subtype.ext h)
    have he1o1 : e₁ ≠ o₁ := fun h => he1o1' (Subtype.ext h)
    have he1o2 : e₁ ≠ o₂ := fun h => he1o2' (Subtype.ext h)
    have he23 : e₂ ≠ e₃ := fun h => he23' (Subtype.ext h)
    have ho1v : o₁ ≠ v := o₁'.2; have ho2v : o₂ ≠ v := o₂'.2
    have he1v : e₁ ≠ v := e₁'.2; have he2v : e₂ ≠ v := e₂'.2; have he3v : e₃ ≠ v := e₃'.2
    have hmem2 : ∀ z' ∈ ({e₂', e₃'} : Finset _), z'.1 ≠ o₁ ∧ z'.1 ≠ o₂ ∧ z'.1 ≠ e₁ := by
      intro z' hz'
      rw [← hS2, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hz'
      exact ⟨fun h => hz'.2.2.1 (Subtype.ext h), fun h => hz'.2.1 (Subtype.ext h), fun h => hz'.1 (Subtype.ext h)⟩
    have ⟨he2o1, he2o2, he2e1⟩ := hmem2 e₂' (by simp)
    have ⟨he3o1, he3o2, he3e1⟩ := hmem2 e₃' (by simp)
    have hall : ∀ z : V, z = v ∨ z = o₁ ∨ z = o₂ ∨ z = e₁ ∨ z = e₂ ∨ z = e₃ := by
      intro z
      by_cases h0 : z = v; · exact Or.inl h0
      by_cases h1 : z = o₁; · exact Or.inr (Or.inl h1)
      by_cases h2 : z = o₂; · exact Or.inr (Or.inr (Or.inl h2))
      by_cases h3 : z = e₁; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      have hz' : (⟨z, h0⟩ : {z : V // z ≠ v}) ∈ ({e₂', e₃'} : Finset _) :=
        hS2 ▸ Finset.mem_erase.mpr ⟨fun h => h3 (congrArg Subtype.val h),
          Finset.mem_erase.mpr ⟨fun h => h2 (congrArg Subtype.val h),
            Finset.mem_erase.mpr ⟨fun h => h1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))))
    have hvo1 : G.Adj v o₁ := by
      show G.Adj v o₁'.1
      rcases Sym2.eq_iff.mp hs_xy with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact hvx
      · rw [h1]; exact hvy
    have hve1 : G.Adj v e₁ := by
      show G.Adj v e₁'.1
      rcases Sym2.eq_iff.mp hs_xy with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact hvy
      · rw [h2]; exact hvx
    have hnot_o1e1 : ¬ G.Adj o₁ e₁ := by
      show ¬ G.Adj o₁'.1 e₁'.1
      rcases Sym2.eq_iff.mp hs_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hnadj
      · rw [h1, h2]; exact fun h => hnadj h.symm
    have hnot_o1o2 : ¬ G.Adj o₁ o₂ := by
      show ¬ G.Adj o₁'.1 o₂'.1
      rcases Sym2.eq_iff.mp hs_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hnot_ab
      · rw [h1, h2]; exact fun h => hnot_ab h.symm
    have hnv' : ∀ z : V, z ≠ o₁ → z ≠ e₁ → ¬ G.Adj v z := by
      intro z h1 h2
      rcases Sym2.eq_iff.mp hs_xy with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
      · exact hnv z (hx1 ▸ h1) (hy1 ▸ h2)
      · exact hnv z (hy1 ▸ h2) (hx1 ▸ h1)
    have hadj_G' : ∀ p q : {z : V // z ≠ v}, p ≠ q → s(p, q) ≠ s(o₁', o₂') →
        s(p.1, q.1) ≠ s(o₁, e₁) → G.Adj p.1 q.1 := fun p q hpq h1 h2 =>
      hadj_G p q hpq (hs_ab ▸ h1) (hs_xy ▸ h2)
    have he1e2_a : G.Adj e₁ e₂ := hadj_G' e₁' e₂' (fun h => he2e1 (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have he2o2_a : G.Adj e₂ o₂ := hadj_G' e₂' o₂' (fun h => he2o2 (congrArg Subtype.val h)) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have ho2e3_a : G.Adj o₂ e₃ := hadj_G' o₂' e₃' (fun h => he3o2 (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have he3o1_a : G.Adj e₃ o₁ := hadj_G' e₃' o₁' (fun h => he3o1 (congrArg Subtype.val h)) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have ho1e2_a : G.Adj o₁ e₂ := hadj_G' o₁' e₂' (fun h => he2o1 (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have he2e3_a : G.Adj e₂ e₃ := hadj_G' e₂' e₃' he23' (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have ho2e1_a : G.Adj o₂ e₁ := hadj_G' o₂' e₁' he1o2'.symm (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    have he1e3_a : G.Adj e₁ e₃ := hadj_G' e₁' e₃' (fun h => he3e1 (congrArg Subtype.val h).symm) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind) (by intro h; rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind)
    -- P1: v - e1 - e2 - o2 - e3 - o1
    let w1 : G.Walk v o₁ := Walk.cons hve1 (Walk.cons he1e2_a (Walk.cons he2o2_a (Walk.cons ho2e3_a (Walk.cons he3o1_a Walk.nil))))
    -- P2: v - o1 - e2 - e3
    let w2 : G.Walk v e₃ := Walk.cons hvo1 (Walk.cons ho1e2_a (Walk.cons he2e3_a Walk.nil))
    -- P3: o2 - e1 - e3
    let w3 : G.Walk o₂ e₃ := Walk.cons ho2e1_a (Walk.cons he1e3_a Walk.nil)
    have hp1 : w1.IsPath := by
      rw [Walk.isPath_def]
      simp only [w1, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      grind
    have hp2 : w2.IsPath := by
      rw [Walk.isPath_def]
      simp only [w2, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      grind
    have hp3 : w3.IsPath := by
      rw [Walk.isPath_def]
      simp only [w3, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      grind
    let P1 : PathPiece G := ⟨v, o₁, w1, hp1, ho1v.symm⟩
    let P2 : PathPiece G := ⟨v, e₃, w2, hp2, he3v.symm⟩
    let P3 : PathPiece G := ⟨o₂, e₃, w3, hp3, he3o2.symm⟩
    have hE1 : P1.walk.toSubgraph.edgeSet = {s(v, e₁), s(e₁, e₂), s(e₂, o₂), s(o₂, e₃), s(e₃, o₁)} := by
      ext e; simp only [P1, w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hE2 : P2.walk.toSubgraph.edgeSet = {s(v, o₁), s(o₁, e₂), s(e₂, e₃)} := by
      ext e; simp only [P2, w2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hE3 : P3.walk.toSubgraph.edgeSet = {s(o₂, e₁), s(e₁, e₃)} := by
      ext e; simp only [P3, w3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hdisj12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
      rw [hE1, hE2, Set.disjoint_left]; intro e h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      clear hE1 hE2 hE3 P1 P2 P3 w1 w2 w3 hp1 hp2 hp3 hadj_G hadj_G' hadj' hnv hnv'
        he1e2_a he2o2_a ho2e3_a he3o1_a ho1e2_a he2e3_a ho2e1_a he1e3_a hvo1 hve1 hnot_o1e1 hnot_o1o2
        hall hmem2 hS2 hrem2 hS3_card hNv hnot_ab hs_ab hs_xy hxy_ne_ab hxy_ev
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
    have hdisj13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
      rw [hE1, hE3, Set.disjoint_left]; intro e h1 h3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h3
      clear hE1 hE2 hE3 P1 P2 P3 w1 w2 w3 hp1 hp2 hp3 hadj_G hadj_G' hadj' hnv hnv'
        he1e2_a he2o2_a ho2e3_a he3o1_a ho1e2_a he2e3_a ho2e1_a he1e3_a hvo1 hve1 hnot_o1e1 hnot_o1o2
        hall hmem2 hS2 hrem2 hS3_card hNv hnot_ab hs_ab hs_xy hxy_ne_ab hxy_ev hdisj12
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h3 with h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
    have hdisj23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet := by
      rw [hE2, hE3, Set.disjoint_left]; intro e h2 h3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 h3
      clear hE1 hE2 hE3 P1 P2 P3 w1 w2 w3 hp1 hp2 hp3 hadj_G hadj_G' hadj' hnv hnv'
        he1e2_a he2o2_a ho2e3_a he3o1_a ho1e2_a he2e3_a ho2e1_a he1e3_a hvo1 hve1 hnot_o1e1 hnot_o1o2
        hall hmem2 hS2 hrem2 hS3_card hNv hnot_ab hs_ab hs_xy hxy_ne_ab hxy_ev hdisj12 hdisj13
      rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
    have hdisj : PairwiseEdgeDisj [P1, P2, P3] := by
      refine List.Pairwise.cons (fun Q hQ => ?_)
        (List.Pairwise.cons (fun Q hQ => ?_)
          (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hdisj12
        · rcases List.mem_singleton.mp hQ' with rfl; exact hdisj13
      · rcases List.mem_singleton.mp hQ with rfl; exact hdisj23
    have hunion : edgeUnion [P1, P2, P3] = G.edgeSet := by
      ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, hE1, hE2, hE3, Set.mem_insert_iff, Set.mem_singleton_iff,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro (h1 | h2 | h3)
        · exact P1.walk.toSubgraph.edgeSet_subset (by rw [hE1]; exact h1)
        · exact P2.walk.toSubgraph.edgeSet_subset (by rw [hE2]; exact h2)
        · exact P3.walk.toSubgraph.edgeSet_subset (by rw [hE3]; exact h3)
      · intro hpq
        rcases hall p with hp | hp | hp | hp | hp | hp <;>
          rcases hall q with hq | hq | hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
        · exact absurd rfl hpq.ne
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact absurd hpq (hnv' o₂ ho12.symm he1o2.symm)
        · exact Or.inl (Or.inl rfl)
        · exact absurd hpq (hnv' e₂ he2o1 he2e1)
        · exact absurd hpq (hnv' e₃ he3o1 he3e1)
        · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
        · exact absurd rfl hpq.ne
        · exact absurd hpq hnot_o1o2
        · exact absurd hpq hnot_o1e1
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
        · exact absurd hpq.symm (hnv' o₂ ho12.symm he1o2.symm)
        · exact absurd hpq.symm hnot_o1o2
        · exact absurd rfl hpq.ne
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact absurd hpq.symm hnot_o1e1
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact absurd rfl hpq.ne
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hpq.symm (hnv' e₂ he2o1 he2e1)
        · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
        · exact absurd rfl hpq.ne
        · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
        · exact absurd hpq.symm (hnv' e₃ he3o1 he3e1)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
        · exact Or.inr (Or.inl (Or.inr (Or.inr Sym2.eq_swap)))
        · exact absurd rfl hpq.ne
    have hend : ∀ z : V, endCount [P1, P2, P3] z =
        if z = o₁ ∨ z = o₂ then 1 else if z = v ∨ z = e₃ then 2 else 0 := by
      intro z
      rcases hall z with hz | hz | hz | hz | hz | hz <;> rw [hz]
      · simp [P1, P2, P3, endCount, ho1v.symm, ho2v.symm, he3v.symm]
      · simp [P1, P2, P3, endCount, o₁, e₃, ho1v, ho12, he3o1.symm]
      · simp [P1, P2, P3, endCount, o₂, e₃, ho2v, ho12.symm, he3o2.symm]
      · simp [P1, P2, P3, endCount, e₁, e₃, he1v, he1o1, he1o2, he3e1.symm]
      · simp [P1, P2, P3, endCount, e₂, e₃, he2v, he2o1, he2o2, he23]
      · simp [P1, P2, P3, endCount, e₃, he3v, he3o1, he3o2]
    have hcl : IsCleanDecomp G [P1, P2, P3] := by
      refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
      · intro z hz
        rw [hend z]
        by_cases hzv : z = v
        · rw [hzv, hdeg] at hz; exact absurd ⟨1, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
        · have hdz := bpC1Graph_degree_eq hdeg hvx hvy hxy hnadj ⟨z, hzv⟩
          rw [isK5MinusE_degree hcard ha'b' hadj'] at hdz
          by_cases h : z = o₁ ∨ z = o₂
          · rw [if_pos h]
          · have h' : ¬ ((⟨z, hzv⟩ : {z : V // z ≠ v}) = a' ∨ ⟨z, hzv⟩ = b') := by
              rintro (h1 | h2)
              · rcases Sym2.eq_iff.mp hs_ab with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact h (Or.inl (congrArg Subtype.val (h1.trans ha.symm)))
                · exact h (Or.inr (congrArg Subtype.val (h1.trans hb.symm)))
              · rcases Sym2.eq_iff.mp hs_ab with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact h (Or.inr (congrArg Subtype.val (h2.trans hb.symm)))
                · exact h (Or.inl (congrArg Subtype.val (h2.trans ha.symm)))
            rw [if_neg h'] at hdz
            exact absurd (by rw [← hdz]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hz)
      · intro z hz
        rw [hend z]
        by_cases hzv : z = v
        · rw [if_neg (by rintro (h | h); exact ho1v (h.symm.trans hzv); exact ho2v (h.symm.trans hzv)),
            if_pos (Or.inl hzv)]
          exact Or.inr rfl
        · have hdz := bpC1Graph_degree_eq hdeg hvx hvy hxy hnadj ⟨z, hzv⟩
          rw [isK5MinusE_degree hcard ha'b' hadj'] at hdz
          by_cases h : z = o₁ ∨ z = o₂
          · have h' : (⟨z, hzv⟩ : {z : V // z ≠ v}) = a' ∨ ⟨z, hzv⟩ = b' := by
              rcases h with h1 | h2 <;> rcases Sym2.eq_iff.mp hs_ab with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inl (Subtype.ext (h1.trans (congrArg Subtype.val ha)))
              · exact Or.inr (Subtype.ext (h1.trans (congrArg Subtype.val ha)))
              · exact Or.inr (Subtype.ext (h2.trans (congrArg Subtype.val hb)))
              · exact Or.inl (Subtype.ext (h2.trans (congrArg Subtype.val hb)))
            rw [if_pos h'] at hdz
            exact absurd hz (by rw [← hdz]; decide)
          · rw [if_neg h]; split_ifs <;> [right; left] <;> rfl
    refine ⟨[P1, P2, P3], e₃, hcl, ?_⟩
    intro z hzv _ he2
    rw [hend z] at he2
    by_cases h1 : z = o₁ ∨ z = o₂
    · rw [if_pos h1] at he2; omega
    · rw [if_neg h1] at he2
      by_cases h2 : z = v ∨ z = e₃
      · rcases h2 with h | h
        · exact absurd h hzv
        · exact h
      · rw [if_neg h2] at he2; omega

/-- **Unconditional `C1` Series Lift (`halfClean_C1_series`):**
If `v` is a degree-2 vertex with non-adjacent neighbors `x ≠ y` and `G' = bpC1Graph G v x y hxy`
satisfies `HalfCleanExc G'`, then `G` satisfies **FULL `HalfClean G`** (zero exceptions!). -/
theorem halfClean_C1_series {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x y : V} (hdeg : G.degree v = 2) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    [DecidableRel (bpC1Graph G v x y hxy).Adj]
    (hhc' : HalfCleanExc (bpC1Graph G v x y hxy)) :
    HalfClean G := by
  let G' := bpC1Graph G v x y hxy
  have hdeg_eq := bpC1Graph_degree_eq hdeg hvx hvy hxy hnadj
  have hNv : G.neighborFinset v = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu2
      · rw [hu1]; exact (mem_neighborFinset G v x).mpr hvx
      · rw [hu2]; exact (mem_neighborFinset G v y).mpr hvy
    · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  intro B₀ hB₀
  let B₀' : Finset {z : V // z ≠ v} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := by
    intro z hz
    rw [hdeg_eq z]
    exact hB₀ z.1 (Finset.mem_filter.mp hz).2
  have hB0_card : B₀.card = B₀'.card + (if v ∈ B₀ then 1 else 0) := by
    have himg : B₀'.image Subtype.val = B₀.erase v := by
      ext z
      simp only [B₀', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      exact ⟨fun ⟨w, hw, h⟩ => ⟨h ▸ w.2, h ▸ hw⟩, fun ⟨hzv, hz⟩ => ⟨⟨z, hzv⟩, hz, rfl⟩⟩
    have hc : B₀'.card = (B₀.erase v).card := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    by_cases hv : v ∈ B₀
    · rw [if_pos hv, hc, Finset.card_erase_of_mem hv]
      have := Finset.card_pos.mpr ⟨v, hv⟩; omega
    · rw [if_neg hv, hc, Finset.erase_eq_of_notMem hv]; omega
  by_cases hef : v ∉ B₀ ∧ IsExcGraph G' ∧ B₀' = evenVerts G'
  · rcases hef with ⟨hv_not, hexc, hBeq⟩
    rcases hexc with hK3 | hK5 | hK5e
    · obtain ⟨L, w, hcl, hwv, _, _, hend⟩ := c1_exc_k3 hdeg hvx hvy hxy hnadj hK3
      refine ⟨L, hcl, ?_⟩
      have hB0'_card : B₀'.card = 3 := by
        rw [hBeq]
        have heq : evenVerts G' = Finset.univ := by
          ext z; simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [isK3_degree hK3 z]; exact ⟨1, rfl⟩
        rw [heq, Finset.card_univ, hK3.1]
      have hsub : B₀ ∩ evenSupport G L ⊆ {w} := by
        intro z hz
        rw [Finset.mem_inter] at hz
        have h2 := (mem_evenSupport.mp hz.2).2
        rw [hend z] at h2
        by_cases h : z = v ∨ z = w
        · rcases h with h1 | h2
          · exact absurd (h1 ▸ hz.1) hv_not
          · exact Finset.mem_singleton.mpr h2
        · rw [if_neg h] at h2; omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      rw [hB0_card, if_neg hv_not, hB0'_card]
      omega
    · obtain ⟨L, a, b, hcl, hend⟩ := c1_exc_k5 hdeg hvx hvy hxy hnadj hK5
      refine ⟨L, hcl, ?_⟩
      have hB0'_card : B₀'.card = 5 := by
        rw [hBeq]
        have heq : evenVerts G' = Finset.univ := by
          ext z; simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [isK5_degree hK5 z]; exact ⟨2, rfl⟩
        rw [heq, Finset.card_univ, hK5.1]
      have hsub : B₀ ∩ evenSupport G L ⊆ {a, b} := by
        intro z hz
        rw [Finset.mem_inter] at hz
        have h2 := (mem_evenSupport.mp hz.2).2
        rw [hend z] at h2
        by_cases h : z = v ∨ z = a ∨ z = b
        · rcases h with h1 | h2 | h3
          · exact absurd (h1 ▸ hz.1) hv_not
          · rw [h2]; exact Finset.mem_insert_self a {b}
          · rw [h3]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        · rw [if_neg h] at h2; omega
      have hle : (B₀ ∩ evenSupport G L).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) Finset.card_le_two
      rw [hB0_card, if_neg hv_not, hB0'_card]
      omega
    · obtain ⟨L, e₃, hcl, honly⟩ := c1_exc_k5MinusE hdeg hvx hvy hxy hnadj hK5e
      refine ⟨L, hcl, ?_⟩
      obtain ⟨hcard5, a', b', ha'b', hadj'⟩ := hK5e
      have hB0'_card : B₀'.card = 3 := by
        rw [hBeq]
        have heq : evenVerts G' = (Finset.univ.erase a').erase b' := by
          ext z; simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          rw [isK5MinusE_degree hcard5 ha'b' hadj' z]
          by_cases h : z = a' ∨ z = b'
          · rw [if_pos h]; exact ⟨fun hev => absurd hev (by decide), fun ⟨h1, h2⟩ => by tauto⟩
          · rw [if_neg h]; push Not at h; exact ⟨fun _ => ⟨h.2, h.1, trivial⟩, fun _ => ⟨2, rfl⟩⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha'b'.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
      have hsub : B₀ ∩ evenSupport G L ⊆ {e₃} := by
        intro z hz
        rw [Finset.mem_inter] at hz
        have hzv : z ≠ v := fun h => hv_not (h ▸ hz.1)
        have hmem := mem_evenSupport.mp hz.2
        exact Finset.mem_singleton.mpr (honly z hzv hmem.1 hmem.2)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      rw [hB0_card, if_neg hv_not, hB0'_card]
      omega
  · -- Non-`exc_full` OR `v ∈ B₀`: direct 1-line lift via `single_subdivide_pathList`!
    obtain ⟨L', hcl', hle'⟩ := hhc' B₀' hB0'_ev
    have hxy_in : s(x, y) ∈ Sym2.map Subtype.val '' edgeUnion L' := by
      rw [hcl'.1.2]
      refine ⟨s(⟨x, hvx.ne.symm⟩, ⟨y, hvy.ne.symm⟩), ?_, rfl⟩
      show G'.Adj ⟨x, hvx.ne.symm⟩ ⟨y, hvy.ne.symm⟩
      exact Or.inr rfl
    obtain ⟨L, _, hdisj, hunion_eq, hend_in, hend_out⟩ :=
      single_subdivide_pathList (G := G) (G' := G') Subtype.val Subtype.val_injective
        v x y (fun w => w.2) hvx hvy
        (fun a b hab hne => by rcases hab with hG | hp; exact hG; exact absurd hp hne)
        hcl'.1.1 hxy_in
    have hunion : edgeUnion L = G.edgeSet := by
      rw [hunion_eq, hcl'.1.2]
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff,
        Set.mem_insert_iff, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨⟨e', he', heq⟩, hne⟩ | (h1 | h2))
        · induction e' using Sym2.ind with | _ p q =>
          have hpair : s(p.1, q.1) = s(a, b) := heq
          rcases he' with hG | hp
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hG
            · exact hG.symm
          · exact absurd (hpair.symm.trans hp) hne
        · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvx.symm
          · exact hvx
        · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvy
          · exact hvy.symm
      · intro hab
        by_cases ha : a = v
        · rw [ha] at hab ⊢
          have hb : b ∈ ({x, y} : Finset V) := hNv ▸ (mem_neighborFinset G v b).mpr hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with hb1 | hb2
          · rw [hb1]; exact Or.inr (Or.inl Sym2.eq_swap)
          · rw [hb2]; exact Or.inr (Or.inr rfl)
        · by_cases hb : b = v
          · rw [hb] at hab ⊢
            have ha' : a ∈ ({x, y} : Finset V) := hNv ▸ (mem_neighborFinset G v a).mpr hab.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
            rcases ha' with ha1 | ha2
            · rw [ha1]; exact Or.inr (Or.inl rfl)
            · rw [ha2]; exact Or.inr (Or.inr Sym2.eq_swap)
          · refine Or.inl ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), Or.inl hab, rfl⟩, ?_⟩
            intro hpair
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnadj hab
            · exact hnadj hab.symm
    have hend_v : endCount L v = 0 := hend_out v (fun z => z.2)
    have hcl : IsCleanDecomp G L := by
      refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
      · intro z hz
        by_cases hzv : z = v
        · rw [hzv, hdeg] at hz; exact absurd ⟨1, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
        · rw [show z = (⟨z, hzv⟩ : {z : V // z ≠ v}).1 from rfl, hend_in]
          exact hcl'.2.1 ⟨z, hzv⟩ (by rw [hdeg_eq]; exact hz)
      · intro z hz
        by_cases hzv : z = v
        · rw [hzv, hend_v]; exact Or.inl rfl
        · rw [show z = (⟨z, hzv⟩ : {z : V // z ≠ v}).1 from rfl, hend_in]
          exact hcl'.2.2 ⟨z, hzv⟩ (by rw [hdeg_eq]; exact hz)
    have hcard_eq : (B₀ ∩ evenSupport G L).card = (B₀' ∩ evenSupport G' L').card := by
      have himg : (B₀' ∩ evenSupport G' L').image Subtype.val = B₀ ∩ evenSupport G L := by
        ext z
        simp only [Finset.mem_image, Finset.mem_inter, B₀', Finset.mem_filter, Finset.mem_univ,
          true_and, mem_evenSupport]
        constructor
        · rintro ⟨w, ⟨hwB, hwev, hw2⟩, rfl⟩
          exact ⟨hwB, hdeg_eq w ▸ hwev, by rw [hend_in w]; exact hw2⟩
        · rintro ⟨hzB, hzev, hz2⟩
          have hzv : z ≠ v := fun h => by rw [h, hend_v] at hz2; omega
          refine ⟨⟨z, hzv⟩, ⟨hzB, ?_, ?_⟩, rfl⟩
          · rw [hdeg_eq]; exact hzev
          · rw [← hend_in ⟨z, hzv⟩]; exact hz2
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    refine ⟨L, hcl, ?_⟩
    rw [hcard_eq]
    change 2 * (B₀' ∩ evenSupport G' L').card ≤ B₀'.card +
      (by classical exact if IsExcGraph G' ∧ B₀' = evenVerts G' then 1 else 0) at hle'
    by_cases hv : v ∈ B₀
    · rw [hB0_card, if_pos hv]
      have hite : (by classical exact if IsExcGraph G' ∧ B₀' = evenVerts G' then 1 else 0) ≤ 1 := by
        classical split_ifs <;> omega
      omega
    · have hnot_ef : ¬ (IsExcGraph G' ∧ B₀' = evenVerts G') := fun h => hef ⟨hv, h⟩
      have hzero : (by classical exact if IsExcGraph G' ∧ B₀' = evenVerts G' then 1 else 0) = 0 := by
        classical exact if_neg hnot_ef
      rw [hB0_card, if_neg hv]
      omega

/- ## Section 4: Unconditional `C2` Even-Even Bridge Lift (`halfClean_C2_bridge`) -/

/-- Side-decomposition helper for `C2`: on a bridge side `G₁` where `u` is odd, either
- `IsK5MinusE G₁ ∧ B₀₁ = evenVerts G₁ ∧ u ∉ B₀` ⇒ use `k5MinusE_decomp_ec3` (`ec(u) = 3`,
  `2 * |B₀₁ ∩ {ec = 2}| ≤ |B₀₁|`), OR
- use `HalfCleanExc G₁` (`ec(u) = 1`, `2 * |B₀₁ ∩ {ec = 2}| ≤ |B₀₁| + 1_{u ∈ B₀}`). -/
private lemma c2_side_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ : SimpleGraph V} [DecidableRel G₁.Adj]
    (u : V) (hu_odd : Odd (G₁.degree u)) (hu_in_B0 : Prop) [Decidable hu_in_B0]
    (hhc : HalfCleanExc G₁)
    (B₀₁ : Finset V) (hB0₁ : ∀ x ∈ B₀₁, Even (G₁.degree x)) :
    ∃ L₁ : List (PathPiece G₁),
      IsPathListDecomp G₁ L₁ ∧
      (endCount L₁ u = 1 ∨ (¬ hu_in_B0 ∧ endCount L₁ u = 3)) ∧
      (∀ x : V, x ≠ u → Odd (G₁.degree x) → endCount L₁ x = 1) ∧
      (∀ x : V, Even (G₁.degree x) → endCount L₁ x = 0 ∨ endCount L₁ x = 2) ∧
      2 * (B₀₁.filter (fun x => endCount L₁ x = 2)).card ≤
        B₀₁.card + (if hu_in_B0 then 1 else 0) := by
  by_cases hcase : IsK5MinusE G₁ ∧ B₀₁ = evenVerts G₁ ∧ ¬ hu_in_B0
  · obtain ⟨⟨hcard, a, b, hab, hadj⟩, hBeq, hnotB⟩ := hcase
    have hu_ab : u = a ∨ u = b := by
      have hdeg := isK5MinusE_degree hcard hab hadj u
      by_contra h
      rw [if_neg h] at hdeg
      exact absurd (by rw [hdeg]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hu_odd)
    have hpair : ∃ o₂ : V, u ≠ o₂ ∧ ∀ p q : V, p ≠ q → (G₁.Adj p q ↔ s(p, q) ≠ s(u, o₂)) := by
      rcases hu_ab with hua | hub
      · rw [hua]; exact ⟨b, hab, hadj⟩
      · rw [hub]; exact ⟨a, hab.symm, fun p q hpq => by rw [Sym2.eq_swap (a := b) (b := a)]; exact hadj p q hpq⟩
    obtain ⟨o₂, huo2, hadj'⟩ := hpair
    obtain ⟨P1, P2, P3, e₁, e₂, e₃, hdec, _, _, he1u, he1o2, he2u, he2o2, he3u, he3o2,
      he12, he13, he23, heu, heo2, hee1, hee2, hee3, hall⟩ :=
      k5MinusE_decomp_ec3 hcard huo2 hadj'
    refine ⟨[P1, P2, P3], hdec, Or.inr ⟨hnotB, heu⟩, ?_, ?_, ?_⟩
    · intro x hxu hxodd
      have hdeg := isK5MinusE_degree hcard huo2 hadj' x
      by_cases h : x = u ∨ x = o₂
      · rcases h with rfl | rfl
        · exact absurd rfl hxu
        · exact heo2
      · rw [if_neg h] at hdeg
        exact absurd (by rw [hdeg]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hxodd)
    · intro x hxev
      rcases hall x with hx | hx | hx | hx | hx <;> rw [hx] at hxev ⊢
      · exact absurd hxev (Nat.not_even_iff_odd.mpr hu_odd)
      · have hdeg := isK5MinusE_degree hcard huo2 hadj' o₂
        rw [if_pos (Or.inr rfl)] at hdeg
        exact absurd hxev (by rw [hdeg]; decide)
      · exact Or.inr hee1
      · exact Or.inl hee2
      · exact Or.inl hee3
    · have hB0₁_card : B₀₁.card = 3 := by
        rw [hBeq]
        have heq : evenVerts G₁ = (Finset.univ.erase u).erase o₂ := by
          ext x; simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          rw [isK5MinusE_degree hcard huo2 hadj' x]
          by_cases h : x = u ∨ x = o₂
          · rw [if_pos h]; exact ⟨fun hev => absurd hev (by decide), fun ⟨h1, h2⟩ => by tauto⟩
          · rw [if_neg h]; push Not at h; exact ⟨fun _ => ⟨h.2, h.1, trivial⟩, fun _ => ⟨2, rfl⟩⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huo2.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      have hsub : B₀₁.filter (fun x => endCount [P1, P2, P3] x = 2) ⊆ {e₁} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases hall x with h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hx ⊢
        · omega
        · omega
        · exact Finset.mem_singleton_self e₁
        · omega
        · omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
  · obtain ⟨L₁, hcl₁, hle₁⟩ := hhc B₀₁ hB0₁
    have hnot_k3 : ¬ IsK3 G₁ := fun h =>
      Nat.not_even_iff_odd.mpr hu_odd (by rw [isK3_degree h u]; exact ⟨1, rfl⟩)
    have hnot_k5 : ¬ IsK5 G₁ := fun h =>
      Nat.not_even_iff_odd.mpr hu_odd (by rw [isK5_degree h u]; exact ⟨2, rfl⟩)
    have hfilter_eq : B₀₁.filter (fun x => endCount L₁ x = 2) = B₀₁ ∩ evenSupport G₁ L₁ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter, mem_evenSupport]
      exact ⟨fun ⟨hx, h2⟩ => ⟨hx, hB0₁ x hx, h2⟩, fun ⟨hx, _, h2⟩ => ⟨hx, h2⟩⟩
    refine ⟨L₁, hcl₁.1, Or.inl (hcl₁.2.1 u hu_odd), fun x _ hx => hcl₁.2.1 x hx, hcl₁.2.2, ?_⟩
    rw [hfilter_eq]
    by_cases huB : hu_in_B0
    · rw [if_pos huB]
      have hite : (by classical exact if IsExcGraph G₁ ∧ B₀₁ = evenVerts G₁ then 1 else 0) ≤ 1 := by
        classical split_ifs <;> omega
      omega
    · have hnot_ef : ¬ (IsExcGraph G₁ ∧ B₀₁ = evenVerts G₁) := by
        rintro ⟨h3 | h5 | h5e, hBeq⟩
        · exact hnot_k3 h3
        · exact hnot_k5 h5
        · exact hcase ⟨h5e, hBeq, huB⟩
      have hzero : (by classical exact if IsExcGraph G₁ ∧ B₀₁ = evenVerts G₁ then 1 else 0) = 0 := by
        classical exact if_neg hnot_ef
      omega

/-- **Unconditional `C2` Even-Even Bridge Lift (`halfClean_C2_bridge`):**
Given an even-even bridge `s(u, v)` partitioning `V` into `P` (`G₁`) and `¬ P` (`G₂`),
`HalfCleanExc G₁ ∧ HalfCleanExc G₂` implies **FULL `HalfClean G`** (zero exceptions!). -/
theorem halfClean_C2_bridge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hbr : IsEvenBridge G u v)
    (P : V → Prop) [DecidablePred P]
    (hu : P u) (hv : ¬ P v)
    (hsep : ∀ x y : V, G.Adj x y → P x → ¬ P y → x = u ∧ y = v)
    (hhc₁ : HalfCleanExc (G.induce {x : V | P x}))
    (hhc₂ : HalfCleanExc (G.induce {x : V | ¬ P x})) :
    HalfClean G := by
  let G₁ := G.induce {x : V | P x}
  let G₂ := G.induce {x : V | ¬ P x}
  have hdeg₁ : G₁.degree ⟨u, hu⟩ + 1 = G.degree u ∧
      ∀ x : {x : V // P x}, x.1 ≠ u → G₁.degree x = G.degree x.1 := by
    have h1 : G₁.degree ⟨u, hu⟩ + 1 = G.degree u := by
      have himg : (G₁.neighborFinset ⟨u, hu⟩).image Subtype.val = (G.neighborFinset u).erase v := by
        ext w
        simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨⟨z, hz⟩, hzu, rfl⟩
          exact ⟨fun h => hv (h.symm ▸ hz), hzu⟩
        · rintro ⟨hwv, huw⟩
          have hPw : P w := by
            by_contra hnw
            exact hwv (hsep u w huw hu hnw).2
          exact ⟨⟨w, hPw⟩, huw, rfl⟩
      rw [← G₁.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective,
        himg, Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr hbr.1),
        G.card_neighborFinset_eq_degree]
      have hpos : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hbr.1⟩
      omega
    refine ⟨h1, fun x hxu => ?_⟩
    have himg : (G₁.neighborFinset x).image Subtype.val = G.neighborFinset x.1 := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨⟨z, _⟩, hxz, rfl⟩; exact hxz
      · intro hxw
        have hPw : P w := by
          by_contra hnw
          exact hxu (hsep x.1 w hxw x.2 hnw).1
        exact ⟨⟨w, hPw⟩, hxw, rfl⟩
    rw [← G₁.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective,
      himg, G.card_neighborFinset_eq_degree]
  have hdeg₂ : G₂.degree ⟨v, hv⟩ + 1 = G.degree v ∧
      ∀ x : {x : V // ¬ P x}, x.1 ≠ v → G₂.degree x = G.degree x.1 := by
    have h2 : G₂.degree ⟨v, hv⟩ + 1 = G.degree v := by
      have himg : (G₂.neighborFinset ⟨v, hv⟩).image Subtype.val = (G.neighborFinset v).erase u := by
        ext w
        simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨⟨z, hz⟩, hzv, rfl⟩
          exact ⟨fun h => hz (by change z = u at h; rw [h]; exact hu), hzv⟩
        · rintro ⟨hwu, hvw⟩
          have hnw : ¬ P w := by
            intro hPw
            exact hwu (hsep w v hvw.symm hPw hv).1
          exact ⟨⟨w, hnw⟩, hvw, rfl⟩
      rw [← G₂.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective,
        himg, Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr hbr.1.symm),
        G.card_neighborFinset_eq_degree]
      have hpos : 0 < G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hbr.1.symm⟩
      omega
    refine ⟨h2, fun x hxv => ?_⟩
    have himg : (G₂.neighborFinset x).image Subtype.val = G.neighborFinset x.1 := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨⟨z, _⟩, hxz, rfl⟩; exact hxz
      · intro hxw
        have hnw : ¬ P w := by
          intro hPw
          exact hxv (hsep w x.1 hxw.symm hPw x.2).2
        exact ⟨⟨w, hnw⟩, hxw, rfl⟩
    rw [← G₂.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective,
      himg, G.card_neighborFinset_eq_degree]
  have hu_odd : Odd (G₁.degree ⟨u, hu⟩) := by
    obtain ⟨k, hk⟩ := hbr.2.1; exact ⟨k - 1, by omega⟩
  have hv_odd : Odd (G₂.degree ⟨v, hv⟩) := by
    obtain ⟨k, hk⟩ := hbr.2.2.1; exact ⟨k - 1, by omega⟩
  intro B₀ hB₀
  let B₀₁ : Finset {x : V // P x} := Finset.univ.filter (fun x => x.1 ∈ B₀ ∧ x.1 ≠ u)
  let B₀₂ : Finset {x : V // ¬ P x} := Finset.univ.filter (fun x => x.1 ∈ B₀ ∧ x.1 ≠ v)
  have hB0₁_ev : ∀ x ∈ B₀₁, Even (G₁.degree x) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rw [hdeg₁.2 x hx'.2]; exact hB₀ x.1 hx'.1
  have hB0₂_ev : ∀ x ∈ B₀₂, Even (G₂.degree x) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rw [hdeg₂.2 x hx'.2]; exact hB₀ x.1 hx'.1
  obtain ⟨L₁, hL₁, hu_ec, hL₁_odd, hL₁_ev, hL₁_bnd⟩ :=
    c2_side_decomp ⟨u, hu⟩ hu_odd (u ∈ B₀) hhc₁ B₀₁ hB0₁_ev
  obtain ⟨L₂, hL₂, hv_ec, hL₂_odd, hL₂_ev, hL₂_bnd⟩ :=
    c2_side_decomp ⟨v, hv⟩ hv_odd (v ∈ B₀) hhc₂ B₀₂ hB0₂_ev
  obtain ⟨L, hL_dec, _, hLu, hLv, hL_left, hL_right⟩ :=
    bp_C2_bridge_lift hbr P hu hv hsep hL₁ hL₂
  have hcl : IsCleanDecomp G L := by
    refine ⟨hL_dec, ?_, ?_⟩
    · intro x hxodd
      have hxu : x ≠ u := fun h => Nat.not_even_iff_odd.mpr (h ▸ hxodd) hbr.2.1
      have hxv : x ≠ v := fun h => Nat.not_even_iff_odd.mpr (h ▸ hxodd) hbr.2.2.1
      by_cases hPx : P x
      · rw [hL_left ⟨x, hPx⟩ hxu]
        exact hL₁_odd ⟨x, hPx⟩ (fun h => hxu (congrArg Subtype.val h)) (by rw [hdeg₁.2 ⟨x, hPx⟩ hxu]; exact hxodd)
      · rw [hL_right ⟨x, hPx⟩ hxv]
        exact hL₂_odd ⟨x, hPx⟩ (fun h => hxv (congrArg Subtype.val h)) (by rw [hdeg₂.2 ⟨x, hPx⟩ hxv]; exact hxodd)
    · intro x hxev
      by_cases hxu : x = u
      · rw [hxu]; rcases hu_ec with h1 | ⟨_, h3⟩ <;> [left; right] <;> omega
      · by_cases hxv : x = v
        · rw [hxv]; rcases hv_ec with h1 | ⟨_, h3⟩ <;> [left; right] <;> omega
        · by_cases hPx : P x
          · rw [hL_left ⟨x, hPx⟩ hxu]
            exact hL₁_ev ⟨x, hPx⟩ (by rw [hdeg₁.2 ⟨x, hPx⟩ hxu]; exact hxev)
          · rw [hL_right ⟨x, hPx⟩ hxv]
            exact hL₂_ev ⟨x, hPx⟩ (by rw [hdeg₂.2 ⟨x, hPx⟩ hxv]; exact hxev)
  have hB0_split : B₀.card = B₀₁.card + B₀₂.card +
      (if u ∈ B₀ then 1 else 0) + (if v ∈ B₀ then 1 else 0) := by
    have hdisj12 : Disjoint (B₀₁.image Subtype.val) (B₀₂.image Subtype.val) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
      exact b.2 (hab ▸ a.2)
    have hun : (B₀₁.image Subtype.val) ∪ (B₀₂.image Subtype.val) = (B₀.erase u).erase v := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, B₀₁, B₀₂, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase]
      constructor
      · rintro (⟨a, ⟨haB, hau⟩, rfl⟩ | ⟨b, ⟨hbB, hbv⟩, rfl⟩)
        · exact ⟨fun h => hv (h ▸ a.2), hau, haB⟩
        · exact ⟨hbv, fun h => b.2 (h ▸ hu), hbB⟩
      · rintro ⟨hxv, hxu, hxB⟩
        by_cases hPx : P x
        · exact Or.inl ⟨⟨x, hPx⟩, ⟨hxB, hxu⟩, rfl⟩
        · exact Or.inr ⟨⟨x, hPx⟩, ⟨hxB, hxv⟩, rfl⟩
    have hc_un : ((B₀.erase u).erase v).card = B₀₁.card + B₀₂.card := by
      rw [← hun, Finset.card_union_of_disjoint hdisj12,
        Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective]
    have huv_ne : u ≠ v := hbr.1.ne
    by_cases huB : u ∈ B₀ <;> by_cases hvB : v ∈ B₀
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, hvB⟩),
        Finset.card_erase_of_mem huB] at hc_un
      have h2 : 2 ≤ B₀.card := Finset.one_lt_card.mpr ⟨u, huB, v, hvB, huv_ne⟩
      simp only [huB, hvB, ↓reduceIte]; omega
    · rw [Finset.erase_eq_of_notMem (fun h => hvB (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem huB] at hc_un
      have h1 : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨u, huB⟩
      simp only [huB, hvB, ↓reduceIte]; omega
    · rw [Finset.erase_eq_of_notMem huB, Finset.card_erase_of_mem hvB] at hc_un
      have h1 : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨v, hvB⟩
      simp only [huB, hvB, ↓reduceIte]; omega
    · rw [Finset.erase_eq_of_notMem huB, Finset.erase_eq_of_notMem hvB] at hc_un
      simp only [huB, hvB, ↓reduceIte]; omega
  have hS_split : (B₀ ∩ evenSupport G L).card =
      (B₀₁.filter (fun x => endCount L₁ x = 2)).card +
      (B₀₂.filter (fun x => endCount L₂ x = 2)).card := by
    let F1 := (B₀₁.filter (fun x => endCount L₁ x = 2)).image Subtype.val
    let F2 := (B₀₂.filter (fun x => endCount L₂ x = 2)).image Subtype.val
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
      exact b.2 (hab ▸ a.2)
    have hun : F1 ∪ F2 = B₀ ∩ evenSupport G L := by
      ext x
      simp only [F1, F2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, B₀₁, B₀₂,
        Finset.mem_univ, true_and, Finset.mem_inter, mem_evenSupport]
      constructor
      · rintro (⟨a, ⟨⟨haB, hau⟩, ha2⟩, rfl⟩ | ⟨b, ⟨⟨hbB, hbv⟩, hb2⟩, rfl⟩)
        · exact ⟨haB, hB₀ a.1 haB, by rw [hL_left a hau]; exact ha2⟩
        · exact ⟨hbB, hB₀ b.1 hbB, by rw [hL_right b hbv]; exact hb2⟩
      · rintro ⟨hxB, _, hx2⟩
        have hxu : x ≠ u := by
          rintro rfl
          rcases hu_ec with h1 | ⟨hnotB, _⟩
          · omega
          · exact hnotB hxB
        have hxv : x ≠ v := by
          rintro rfl
          rcases hv_ec with h1 | ⟨hnotB, _⟩
          · omega
          · exact hnotB hxB
        by_cases hPx : P x
        · exact Or.inl ⟨⟨x, hPx⟩, ⟨⟨hxB, hxu⟩, by rw [← hL_left ⟨x, hPx⟩ hxu]; exact hx2⟩, rfl⟩
        · exact Or.inr ⟨⟨x, hPx⟩, ⟨⟨hxB, hxv⟩, by rw [← hL_right ⟨x, hPx⟩ hxv]; exact hx2⟩, rfl⟩
    rw [← hun, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨L, hcl, ?_⟩
  omega

/- ## Section 5: `C4` Deg-4 Non-Adjacent Edge Lift & `exc_full` `Q`-Merge -/

/-- Helper: given a pairwise edge-disjoint path list `L` with `endCount L w = 2`, `endCount L u = 0`,
`L.countP (u ∈ ·.walk.support) ≤ 1`, and a fresh edge `s(w, u) ∉ edgeUnion L`, there exists a piece
ending at `w` that avoids `u`; extending it along `w - u` preserves disjointness, adds `s(w, u)` to
`edgeUnion`, changes `endCount` by `w: -1, u: +1`, and preserves `countP (v ∈ ·.walk.support)` for `v ≠ u`. -/
private lemma extend_one_avoiding {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hdisj : PairwiseEdgeDisj L)
    {w u : V} (hwu : G.Adj w u)
    (hnot_edge : s(w, u) ∉ edgeUnion L)
    (hend_w : endCount L w = 2)
    (hcnt_u : L.countP (fun P => decide (u ∈ P.walk.support)) ≤ 1) :
    ∃ L' : List (PathPiece G),
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(w, u) (edgeUnion L) ∧
      (∀ z : V, endCount L' z + (if z = w then 1 else 0) =
        endCount L z + (if z = u then 1 else 0)) ∧
      (∀ v : V, v ≠ u →
        L'.countP (fun P => decide (v ∈ P.walk.support)) =
          L.countP (fun P => decide (v ∈ P.walk.support))) := by
  have hex : ∃ P ∈ L, (P.fst = w ∨ P.snd = w) ∧ u ∉ P.walk.support := by
    by_contra hnone
    push Not at hnone
    have hle : L.countP (fun P => decide (w = P.fst ∨ w = P.snd)) ≤
        L.countP (fun P => decide (u ∈ P.walk.support)) := by
      have hsub : ∀ {M : List (PathPiece G)},
          (∀ P ∈ M, (P.fst = w ∨ P.snd = w) → u ∈ P.walk.support) →
          M.countP (fun P => decide (w = P.fst ∨ w = P.snd)) ≤
            M.countP (fun P => decide (u ∈ P.walk.support)) := by
        intro M hM
        induction M with
        | nil => simp
        | cons P rest ih =>
          rw [List.countP_cons, List.countP_cons]
          have hih := ih (fun Q hQ => hM Q (List.mem_cons_of_mem P hQ))
          by_cases hwP : w = P.fst ∨ w = P.snd
          · have huP : u ∈ P.walk.support :=
              hM P List.mem_cons_self (hwP.imp Eq.symm Eq.symm)
            simp only [hwP, huP, decide_true, ↓reduceIte]
            omega
          · simp only [hwP, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
      exact hsub hnone
    change endCount L w ≤ _ at hle
    omega
  obtain ⟨P, hP_mem, hP_end, hu_not⟩ := hex
  obtain ⟨A, B, hL_eq⟩ := List.append_of_mem hP_mem
  let P' := extendPieceAt P hP_end hu_not hwu
  let L' := P' :: (A ++ B)
  have hAB_disj : PairwiseEdgeDisj (A ++ B) := by
    rw [hL_eq] at hdisj
    have h1 := List.pairwise_append.mp hdisj
    have h2 := List.pairwise_cons.mp h1.2.1
    exact List.pairwise_append.mpr ⟨h1.1, h2.2, fun a ha b hb => h1.2.2 a ha b (List.mem_cons_of_mem P hb)⟩
  have hP_disj_AB : ∀ R ∈ A ++ B, Disjoint P.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    rw [hL_eq] at hdisj
    have h1 := List.pairwise_append.mp hdisj
    have h2 := List.pairwise_cons.mp h1.2.1
    intro R hR
    rcases List.mem_append.mp hR with hA | hB
    · exact (h1.2.2 R hA P List.mem_cons_self).symm
    · exact h2.1 R hB
  have hL'_disj : PairwiseEdgeDisj L' := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun R hR => ?_, hAB_disj⟩
    rw [extendPieceAt_edgeSet, Set.disjoint_insert_left]
    refine ⟨?_, hP_disj_AB R hR⟩
    intro hmem
    apply hnot_edge
    rw [hL_eq]
    refine Set.mem_iUnion₂.mpr ⟨R, ?_, hmem⟩
    rcases List.mem_append.mp hR with hA | hB
    · exact List.mem_append_left _ hA
    · exact List.mem_append_right _ (List.mem_cons_of_mem P hB)
  have hL'_union : edgeUnion L' = insert s(w, u) (edgeUnion L) := by
    ext e
    simp only [L', edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.mem_append,
      hL_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨R, rfl | hA | hB, he⟩
      · rw [extendPieceAt_edgeSet] at he
        rcases he with rfl | heP
        · exact Or.inl rfl
        · exact Or.inr ⟨P, Or.inr (Or.inl rfl), heP⟩
      · exact Or.inr ⟨R, Or.inl hA, he⟩
      · exact Or.inr ⟨R, Or.inr (Or.inr hB), he⟩
    · rintro (rfl | ⟨R, hA | rfl | hB, he⟩)
      · exact ⟨P', Or.inl rfl, by rw [extendPieceAt_edgeSet]; exact Set.mem_insert _ _⟩
      · exact ⟨R, Or.inr (Or.inl hA), he⟩
      · exact ⟨P', Or.inl rfl, by rw [extendPieceAt_edgeSet]; exact Set.mem_insert_of_mem _ he⟩
      · exact ⟨R, Or.inr (Or.inr hB), he⟩
  have hL'_end : ∀ z : V, endCount L' z + (if z = w then 1 else 0) =
      endCount L z + (if z = u then 1 else 0) := by
    intro z
    have hL_e : endCount L z = endCount (A ++ B) z +
        ((if P.fst = z then 1 else 0) + (if P.snd = z then 1 else 0)) := by
      rw [hL_eq, endCount_append, endCount_cons_add, endCount_append]; omega
    have hL'_e : endCount L' z =
        ((if P'.fst = z then 1 else 0) + (if P'.snd = z then 1 else 0)) + endCount (A ++ B) z :=
      endCount_cons_add P' (A ++ B) z
    have hc := extendPieceAt_endContrib P hP_end hu_not hwu z
    dsimp only [P'] at hL'_e
    omega
  have hL'_cnt : ∀ v : V, v ≠ u →
      L'.countP (fun R => decide (v ∈ R.walk.support)) =
        L.countP (fun R => decide (v ∈ R.walk.support)) := by
    intro v hvu
    rw [hL_eq]
    simp only [L', List.countP_cons, List.countP_append]
    have heq : (v ∈ P'.walk.support) ↔ (v ∈ P.walk.support) := by
      rw [extendPieceAt_mem_support]
      exact ⟨fun h => h.resolve_left hvu, Or.inr⟩
    simp only [heq]
    omega
  exact ⟨L', hL'_disj, hL'_union, hL'_end, hL'_cnt⟩

/-- Pure set identity for `C4` edge-union assembly across the 4 `(ext_t3, ext_w3)` branches. -/
private lemma set_union_toggle {α : Type*} (p q : Prop) [Decidable p] [Decidable q]
    (a b c : α) (S : Set α) :
    ({a} ∪ (if p then ∅ else {b}) ∪ (if q then ∅ else {c})) ∪
      (if q then insert c (if p then insert b S else S) else if p then insert b S else S) =
    {b, a, c} ∪ S := by
  by_cases hp : p <;> by_cases hq : q <;>
  · ext e; simp only [hp, hq, ↓reduceIte, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]; tauto

/-- Construct the connector path `Q` for `C4` across the 4 `(p, q)` extension branches. -/
private lemma c4_build_Q {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v t₃ w₃ : V} (p q : Prop) [Decidable p] [Decidable q]
    (huv : G.Adj u v) (hut₃ : G.Adj u t₃) (hvw₃ : G.Adj v w₃)
    (ht3_ne : t₃ ≠ u ∧ t₃ ≠ v) (hw3_ne : w₃ ≠ u ∧ w₃ ≠ v) (htw : t₃ ≠ w₃) :
    ∃ Q : PathPiece G,
      Q.fst = (if p then u else t₃) ∧
      Q.snd = (if q then v else w₃) ∧
      (∀ z ∈ Q.walk.support, z = t₃ ∨ z = u ∨ z = v ∨ z = w₃) ∧
      Q.walk.toSubgraph.edgeSet =
        {s(u, v)} ∪ (if p then ∅ else {s(t₃, u)}) ∪ (if q then ∅ else {s(w₃, v)}) := by
  by_cases h1 : p
  · by_cases h2 : q
    · let wQ : G.Walk u v := Walk.cons huv Walk.nil
      have hpQ : wQ.IsPath := by rw [Walk.isPath_def]; simp [wQ, huv.ne]
      refine ⟨⟨u, v, wQ, hpQ, huv.ne⟩, (if_pos h1).symm, (if_pos h2).symm, ?_, ?_⟩
      · intro z hz; simp only [wQ, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
      · rw [if_pos h1, if_pos h2, Set.union_empty, Set.union_empty]
        ext e; simp only [wQ, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]
    · let wQ : G.Walk u w₃ := Walk.cons huv (Walk.cons hvw₃ Walk.nil)
      have hpQ : wQ.IsPath := by rw [Walk.isPath_def]; simp [wQ, huv.ne, hw3_ne.1.symm, hvw₃.ne]
      refine ⟨⟨u, w₃, wQ, hpQ, hw3_ne.1.symm⟩, (if_pos h1).symm, (if_neg h2).symm, ?_, ?_⟩
      · intro z hz; simp only [wQ, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [if_pos h1, if_neg h2, Set.union_empty]
        ext e; simp only [wQ, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_singleton_iff]
        rw [Sym2.eq_swap (a := v) (b := w₃)]
  · by_cases h2 : q
    · let wQ : G.Walk t₃ v := Walk.cons hut₃.symm (Walk.cons huv Walk.nil)
      have hpQ : wQ.IsPath := by rw [Walk.isPath_def]; simp [wQ, hut₃.ne.symm, ht3_ne.2, huv.ne]
      refine ⟨⟨t₃, v, wQ, hpQ, ht3_ne.2⟩, (if_neg h1).symm, (if_pos h2).symm, ?_, ?_⟩
      · intro z hz; simp only [wQ, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [if_neg h1, if_pos h2, Set.union_empty]
        ext e; simp only [wQ, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_singleton_iff]
        exact or_comm
    · let wQ : G.Walk t₃ w₃ := Walk.cons hut₃.symm (Walk.cons huv (Walk.cons hvw₃ Walk.nil))
      have hpQ : wQ.IsPath := by
        rw [Walk.isPath_def]; simp [wQ, hut₃.ne.symm, ht3_ne.2, htw, huv.ne, hw3_ne.1.symm, hvw₃.ne]
      refine ⟨⟨t₃, w₃, wQ, hpQ, htw⟩, (if_neg h1).symm, (if_neg h2).symm, ?_, ?_⟩
      · intro z hz; simp only [wQ, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [if_neg h1, if_neg h2]
        ext e; simp only [wQ, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_singleton_iff]
        rw [Sym2.eq_swap (a := v) (b := w₃)]
        tauto

/-- Edge-set union identity for `C4`. -/
private lemma c4_edgeSet_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂) :
    ({s(t₃, u), s(u, v), s(v, w₃)} : Set (Sym2 V)) ∪
      (((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) \ {s(t₁, t₂), s(w₁, w₂)}) ∪
        {s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)}) = G.edgeSet := by
  have hu_adj : ∀ z ∈ ({v, t₁, t₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, w₁, w₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hut₁ : G.Adj u t₁ := hu_adj t₁ (by simp)
  have hut₂ : G.Adj u t₂ := hu_adj t₂ (by simp)
  have hut₃ : G.Adj u t₃ := hu_adj t₃ (by simp)
  have hvw₁ : G.Adj v w₁ := hv_adj w₁ (by simp)
  have hvw₂ : G.Adj v w₂ := hv_adj w₂ (by simp)
  have hvw₃ : G.Adj v w₃ := hv_adj w₃ (by simp)
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
    Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ((h | h | h) | (⟨⟨heG, _⟩, _⟩ | (h | h | h | h)))
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₃.symm; exact hut₃
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₃; exact hvw₃.symm
    · exact heG
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₁.symm; exact hut₁
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut₂; exact hut₂.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₁.symm; exact hvw₁
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw₂; exact hvw₂.symm
  · intro hab
    by_cases huv_in : u ∈ s(a, b) ∨ v ∈ s(a, b)
    · rcases huv_in with hu_in | hv_in
      · have hinc : ∀ y, G.Adj u y →
            (s(u, y) = s(t₃, u) ∨ s(u, y) = s(u, v) ∨ s(u, y) = s(v, w₃)) ∨
            (s(u, y) = s(t₁, u) ∨ s(u, y) = s(u, t₂) ∨ s(u, y) = s(w₁, v) ∨ s(u, y) = s(v, w₂)) := by
          intro y hxy
          have hy : y ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (mem_neighborFinset G u y).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy1 | hy2 | hy3 | hy4
          · rw [hy1]; exact Or.inl (Or.inr (Or.inl rfl))
          · rw [hy2]; exact Or.inr (Or.inl Sym2.eq_swap)
          · rw [hy3]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [hy4]; exact Or.inl (Or.inl Sym2.eq_swap)
        rcases Sym2.mem_iff.mp hu_in with ha | hb
        · rw [← ha] at hab ⊢
          rcases hinc b hab with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
        · rw [← hb] at hab ⊢
          rw [Sym2.eq_swap (a := a) (b := u)]
          rcases hinc a hab.symm with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · have hinc : ∀ y, G.Adj v y →
            (s(v, y) = s(t₃, u) ∨ s(v, y) = s(u, v) ∨ s(v, y) = s(v, w₃)) ∨
            (s(v, y) = s(t₁, u) ∨ s(v, y) = s(u, t₂) ∨ s(v, y) = s(w₁, v) ∨ s(v, y) = s(v, w₂)) := by
          intro y hxy
          have hy : y ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (mem_neighborFinset G v y).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy1 | hy2 | hy3 | hy4
          · rw [hy1]; exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · rw [hy2]; exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · rw [hy3]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · rw [hy4]; exact Or.inl (Or.inr (Or.inr rfl))
        rcases Sym2.mem_iff.mp hv_in with ha | hb
        · rw [← ha] at hab ⊢
          rcases hinc b hab with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
        · rw [← hb] at hab ⊢
          rw [Sym2.eq_swap (a := a) (b := v)]
          rcases hinc a hab.symm with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
    · refine Or.inr (Or.inl ⟨⟨hab, huv_in⟩, ?_⟩)
      rintro (h | h)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnt hab
        · exact hnt hab.symm
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnw hab
        · exact hnw hab.symm

/-- **`bp_C4_clean_lift`:**
Given a `C4` configuration and ANY clean decomposition `L'` of `G' = bpC4Graph G u v t₁ t₂ w₁ w₂`,
lifts `L'` to a clean decomposition `Q :: L₂` of `G` with:
- `Q` starting at `u` (if `Odd (deg t₃) ∧ ec'(t₃) = 2`) or `t₃`, and ending at `v` (if `Odd (deg w₃) ∧ ec'(w₃) = 2`) or `w₃`,
- `∀ z ∈ Q.walk.support, z = t₃ ∨ z = u ∨ z = v ∨ z = w₃`,
- exact `endCount (Q :: L₂)` at EVERY vertex `z : V`! -/
theorem bp_C4_clean_lift {V : Type*} [Fintype V] [DecidableEq V]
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
    {L' : List (PathPiece (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂))}
    (hcl' : IsCleanDecomp (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L') :
    ∃ (Q : PathPiece G) (L₂ : List (PathPiece G)),
      IsCleanDecomp G (Q :: L₂) ∧
      (∀ z ∈ Q.walk.support, z = t₃ ∨ z = u ∨ z = v ∨ z = w₃) ∧
      (∃ ht3 : t₃ ≠ u ∧ t₃ ≠ v,
        Q.fst = if Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 then u else t₃) ∧
      (∃ hw3 : w₃ ≠ u ∧ w₃ ≠ v,
        Q.snd = if Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 then v else w₃) ∧
      (∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v,
        endCount (Q :: L₂) u = if Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 then 2 else 0) ∧
      (∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v,
        endCount (Q :: L₂) v = if Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 then 2 else 0) ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount (Q :: L₂) z.1 =
          if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
          else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
          else endCount L' z) := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have hcard4_ne : ∀ {a b c d : V}, ({a, b, c, d} : Finset V).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d h
    have h1 : a ∉ ({b, c, d} : Finset V) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at h
      have := Finset.card_le_three (a := b) (b := c) (c := d); omega
    rw [Finset.card_insert_of_notMem h1] at h
    have h2 : b ∉ ({c, d} : Finset V) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at h
      have := Finset.card_le_two (a := c) (b := d); omega
    rw [Finset.card_insert_of_notMem h2] at h
    have h3 : c ≠ d := by
      intro heq; subst heq; simp at h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩
  have hdu := hcard4_ne hNu_card
  have hdv := hcard4_ne hNv_card
  rcases hdu with ⟨hvt1, hvt2, hvt3, _, ht13, ht23⟩
  rcases hdv with ⟨huw1, huw2, huw3, _, hw13, hw23⟩
  have hu_adj : ∀ z ∈ ({v, t₁, t₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, w₁, w₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hut₁ : G.Adj u t₁ := hu_adj t₁ (by simp)
  have hut₂ : G.Adj u t₂ := hu_adj t₂ (by simp)
  have hut₃ : G.Adj u t₃ := hu_adj t₃ (by simp)
  have hvw₁ : G.Adj v w₁ := hv_adj w₁ (by simp)
  have hvw₂ : G.Adj v w₂ := hv_adj w₂ (by simp)
  have hvw₃ : G.Adj v w₃ := hv_adj w₃ (by simp)
  have ht3_ne : t₃ ≠ u ∧ t₃ ≠ v := ⟨hut₃.ne.symm, hvt3.symm⟩
  have hw3_ne : w₃ ≠ u ∧ w₃ ≠ v := ⟨huw3.symm, hvw₃.ne.symm⟩
  obtain ⟨L_sub, _, hL_disj, hL_union, hL_end, hL_u0, hL_v0⟩ :=
    double_subdivide_pathList huv.ne hut₁ hut₂ hvw₁ hvw₂ ht₁₂ hw₁₂ he12
      ⟨hut₁.ne.symm, hvt1.symm⟩ ⟨hut₂.ne.symm, hvt2.symm⟩
      ⟨huw1.symm, hvw₁.ne.symm⟩ ⟨huw2.symm, hvw₂.ne.symm⟩
      G' (fun _ _ => Iff.rfl) hcl'.1
  -- Incident edge count at `u` and `v` in `L_sub` is at most 2, so `countP ≤ 1`!
  let E_sub : Finset (Sym2 V) :=
    (G.edgeFinset.filter (fun e => u ∉ e ∧ v ∉ e)) ∪ {s(t₁, u), s(u, t₂), s(w₁, v), s(v, w₂)}
  have hE_sub : ∀ P ∈ L_sub, ∀ e ∈ P.walk.edges, e ∈ E_sub := by
    intro P hP e he
    have he_un : e ∈ edgeUnion L_sub := Set.mem_iUnion₂.mpr ⟨P, hP, (Walk.mem_edges_toSubgraph _).mpr he⟩
    rw [hL_union] at he_un
    simp only [E_sub, Finset.mem_union, Finset.mem_filter, G.mem_edgeFinset,
      Finset.mem_insert, Finset.mem_singleton]
    rcases he_un with ⟨⟨heG, hnotuv⟩, _⟩ | (rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨heG, not_or.mp hnotuv⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hcnt_u : L_sub.countP (fun P => decide (u ∈ P.walk.support)) ≤ 1 := by
    have h1 := two_mul_countP_mem_support_le hL_disj E_sub hE_sub u
    have hsub_u : E_sub.filter (fun e => u ∈ e) ⊆ {s(t₁, u), s(u, t₂)} := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases Finset.mem_union.mp he.1 with h1 | h2
      · exact absurd he.2 (Finset.mem_filter.mp h1).2.1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
        rcases h2 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; rcases Sym2.mem_iff.mp he.2 with h | h
          · exact huw1 h
          · exact huv.ne h
        · exfalso; rcases Sym2.mem_iff.mp he.2 with h | h
          · exact huv.ne h
          · exact huw2 h
    have hcard_u : (E_sub.filter (fun e => u ∈ e)).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub_u) Finset.card_le_two
    omega
  have hcnt_v : L_sub.countP (fun P => decide (v ∈ P.walk.support)) ≤ 1 := by
    have h1 := two_mul_countP_mem_support_le hL_disj E_sub hE_sub v
    have hsub_v : E_sub.filter (fun e => v ∈ e) ⊆ {s(w₁, v), s(v, w₂)} := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases Finset.mem_union.mp he.1 with h1 | h2
      · exact absurd he.2 (Finset.mem_filter.mp h1).2.2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
        rcases h2 with rfl | rfl | rfl | rfl
        · exfalso; rcases Sym2.mem_iff.mp he.2 with h | h
          · exact hvt1 h
          · exact huv.ne.symm h
        · exfalso; rcases Sym2.mem_iff.mp he.2 with h | h
          · exact huv.ne.symm h
          · exact hvt2 h
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hcard_v : (E_sub.filter (fun e => v ∈ e)).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub_v) Finset.card_le_two
    omega
  have hnot_t3u : s(t₃, u) ∉ edgeUnion L_sub := by
    rw [hL_union]; rintro (⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h))
    · exact hnotuv (Or.inl (Sym2.mem_mk_right t₃ u))
    · rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨p, _⟩
      · exact ht13 p.symm
      · exact hut₃.ne.symm p
    · rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨p, _⟩
      · exact hut₃.ne.symm p
      · exact ht23 p.symm
    · rcases Sym2.eq_iff.mp h with ⟨_, q⟩ | ⟨_, q⟩
      · exact huv.ne q
      · exact huw1 q
    · rcases Sym2.eq_iff.mp h with ⟨_, q⟩ | ⟨_, q⟩
      · exact huw2 q
      · exact huv.ne q
  have hnot_w3v : s(w₃, v) ∉ edgeUnion L_sub := by
    rw [hL_union]; rintro (⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h))
    · exact hnotuv (Or.inr (Sym2.mem_mk_right w₃ v))
    · rcases Sym2.eq_iff.mp h with ⟨_, q⟩ | ⟨_, q⟩
      · exact huv.ne.symm q
      · exact hvt1 q
    · rcases Sym2.eq_iff.mp h with ⟨_, q⟩ | ⟨_, q⟩
      · exact hvt2 q
      · exact huv.ne.symm q
    · rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨p, _⟩
      · exact hw13 p.symm
      · exact hvw₃.ne.symm p
    · rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨p, _⟩
      · exact hvw₃.ne.symm p
      · exact hw23 p.symm
  have hnot_uv : s(u, v) ∉ edgeUnion L_sub := by
    rw [hL_union]; rintro (⟨⟨_, hnotuv⟩, _⟩ | (h | h | h | h))
    · exact hnotuv (Or.inl (Sym2.mem_mk_left u v))
    · rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨_, q⟩
      · exact hut₁.ne p
      · exact hvt1 q
    · rcases Sym2.eq_iff.mp h with ⟨_, q⟩ | ⟨p, _⟩
      · exact hvt2 q
      · exact hut₂.ne p
    · rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨_, q⟩
      · exact huw1 p
      · exact hvw₁.ne q
    · rcases Sym2.eq_iff.mp h with ⟨_, q⟩ | ⟨p, _⟩
      · exact hvw₂.ne q
      · exact huw2 p
  -- Step 1: optionally extend a `u`-avoiding piece at `t₃` along `t₃ - u`.
  let ext_t3 : Prop := Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3_ne⟩ = 2
  let ext_w3 : Prop := Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3_ne⟩ = 2
  have hstep1 : ∃ L₁ : List (PathPiece G),
      PairwiseEdgeDisj L₁ ∧
      edgeUnion L₁ = (if ext_t3 then insert s(t₃, u) (edgeUnion L_sub) else edgeUnion L_sub) ∧
      (∀ z : V, endCount L₁ z + (if ext_t3 ∧ z = t₃ then 1 else 0) =
        endCount L_sub z + (if ext_t3 ∧ z = u then 1 else 0)) ∧
      L₁.countP (fun P => decide (v ∈ P.walk.support)) ≤ 1 := by
    by_cases h1 : ext_t3
    · have ht3_ec2 : endCount L_sub t₃ = 2 := by rw [hL_end ⟨t₃, ht3_ne⟩]; exact h1.2
      obtain ⟨L₁, h1d, h1u, h1e, h1c⟩ := extend_one_avoiding hL_disj hut₃.symm hnot_t3u ht3_ec2 hcnt_u
      refine ⟨L₁, h1d, by rw [if_pos h1, h1u], fun z => ?_, by rw [h1c v huv.ne.symm]; exact hcnt_v⟩
      simpa [h1] using h1e z
    · exact ⟨L_sub, hL_disj, by rw [if_neg h1], fun z => by simp [h1], hcnt_v⟩
  obtain ⟨L₁, hL₁_disj, hL₁_union, hL₁_end, hL₁_cntv⟩ := hstep1
  -- Step 2: optionally extend a `v`-avoiding piece at `w₃` along `w₃ - v`.
  have hnot_w3v_L1 : s(w₃, v) ∉ edgeUnion L₁ := by
    rw [hL₁_union]
    split_ifs with h1
    · rintro (heq | hm)
      · rcases Sym2.eq_iff.mp heq with ⟨p, q⟩ | ⟨p, q⟩ <;> grind
      · exact hnot_w3v hm
    · exact hnot_w3v
  have hstep2 : ∃ L₂ : List (PathPiece G),
      PairwiseEdgeDisj L₂ ∧
      edgeUnion L₂ = (if ext_w3 then insert s(w₃, v) (edgeUnion L₁) else edgeUnion L₁) ∧
      (∀ z : V, endCount L₂ z + (if ext_w3 ∧ z = w₃ then 1 else 0) =
        endCount L₁ z + (if ext_w3 ∧ z = v then 1 else 0)) := by
    by_cases h2 : ext_w3
    · have hw3_ec2 : endCount L₁ w₃ = 2 := by
        have := hL₁_end w₃
        simp only [htw.symm, hw3_ne.1, and_false, ↓reduceIte, Nat.add_zero] at this
        rw [this, hL_end ⟨w₃, hw3_ne⟩]
        exact h2.2
      obtain ⟨L₂, h2d, h2u, h2e, _⟩ := extend_one_avoiding hL₁_disj hvw₃.symm hnot_w3v_L1 hw3_ec2 hL₁_cntv
      refine ⟨L₂, h2d, by rw [if_pos h2, h2u], fun z => ?_⟩
      simpa [h2] using h2e z
    · exact ⟨L₁, hL₁_disj, by rw [if_neg h2], fun z => by simp [h2]⟩
  obtain ⟨L₂, hL₂_disj, hL₂_union, hL₂_end⟩ := hstep2
  -- Step 3: construct `Q` depending on `(ext_t3, ext_w3)`.
  obtain ⟨Q, hQ_fst, hQ_snd, hQ_supp, hQ_edge⟩ :=
    c4_build_Q ext_t3 ext_w3 huv hut₃ hvw₃ ht3_ne hw3_ne htw
  have hQ_disj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L₂) := by
    rw [hQ_edge, hL₂_union, hL₁_union, Set.disjoint_left]
    intro e heQ heL
    have he_ne1 : s(u, v) ≠ s(t₃, u) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨_, q⟩
      · exact ht3_ne.1 p.symm
      · exact ht3_ne.2 q.symm
    have he_ne2 : s(u, v) ≠ s(w₃, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨p, _⟩
      · exact hw3_ne.1 p.symm
      · exact huv.ne p
    have he_ne3 : s(t₃, u) ≠ s(w₃, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨p, _⟩ | ⟨_, q⟩
      · exact htw p
      · exact hw3_ne.1 q.symm
    by_cases h1 : ext_t3 <;> by_cases h2 : ext_w3 <;>
      simp only [h1, h2, ↓reduceIte, Set.union_empty, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_insert_iff] at heQ heL
    · rcases heL with h | h | h
      · exact he_ne2 (heQ.symm.trans h)
      · exact he_ne1 (heQ.symm.trans h)
      · exact hnot_uv (heQ ▸ h)
    · rcases heQ with rfl | rfl
      · rcases heL with h | h
        · exact he_ne1 h
        · exact hnot_uv h
      · rcases heL with h | h
        · exact he_ne3 h.symm
        · exact hnot_w3v h
    · rcases heQ with rfl | rfl
      · rcases heL with h | h
        · exact he_ne2 h
        · exact hnot_uv h
      · rcases heL with h | h
        · exact he_ne3 h
        · exact hnot_t3u h
    · rcases heQ with (rfl | rfl) | rfl
      · exact hnot_uv heL
      · exact hnot_t3u heL
      · exact hnot_w3v heL
  have hQL₂_disj : PairwiseEdgeDisj (Q :: L₂) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => Set.disjoint_of_subset_right
      (Set.subset_biUnion_of_mem (u := fun R : PathPiece G => R.walk.toSubgraph.edgeSet) hP)
      hQ_disj, hL₂_disj⟩
  have hQL₂_union : edgeUnion (Q :: L₂) = G.edgeSet := by
    have hcons : edgeUnion (Q :: L₂) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L₂ := by
      ext e; simp [edgeUnion]
    have hall_eq : Q.walk.toSubgraph.edgeSet ∪ edgeUnion L₂ =
        {s(t₃, u), s(u, v), s(v, w₃)} ∪ edgeUnion L_sub := by
      rw [hQ_edge, hL₂_union, hL₁_union, Sym2.eq_swap (a := v) (b := w₃)]
      exact set_union_toggle ext_t3 ext_w3 s(u, v) s(t₃, u) s(w₃, v) (edgeUnion L_sub)
    rw [hcons, hall_eq, hL_union]
    exact c4_edgeSet_union huv hNu hNv hnt hnw
  -- Exact `endCount (Q :: L₂)` formulas
  have hdegG' : ∀ x : {z : V // z ≠ u ∧ z ≠ v},
      G'.degree x + (if x.1 = t₃ then 1 else 0) + (if x.1 = w₃ then 1 else 0) = G.degree x.1 :=
    bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  have hend_u : endCount (Q :: L₂) u = if ext_t3 then 2 else 0 := by
    rw [endCount_cons_add, hQ_fst, hQ_snd]
    have h2 := hL₂_end u
    have h1 := hL₁_end u
    have h1' : endCount L₁ u = if ext_t3 then 1 else 0 := by
      have : u ≠ t₃ := ht3_ne.1.symm
      by_cases he1 : ext_t3
      · simp only [he1, this, and_true, and_false, ↓reduceIte, hL_u0] at h1 ⊢; omega
      · simp only [he1, false_and, ↓reduceIte, hL_u0] at h1 ⊢; omega
    have h2' : endCount L₂ u = endCount L₁ u := by
      have huw : u ≠ w₃ := hw3_ne.1.symm
      have huv' : u ≠ v := huv.ne
      by_cases he2 : ext_w3
      · simp only [he2, huw, huv', and_false, ↓reduceIte] at h2; omega
      · simp only [he2, false_and, ↓reduceIte] at h2; omega
    have hu_ne_v : v ≠ u := huv.ne.symm
    have ht_ne_u : t₃ ≠ u := ht3_ne.1
    have hw_ne_u : w₃ ≠ u := hw3_ne.1
    by_cases he1 : ext_t3 <;> by_cases he2 : ext_w3 <;>
      simp only [he1, he2, ↓reduceIte, hu_ne_v, ht_ne_u, hw_ne_u] at h1' ⊢ <;> omega
  have hend_v : endCount (Q :: L₂) v = if ext_w3 then 2 else 0 := by
    rw [endCount_cons_add, hQ_fst, hQ_snd]
    have h2 := hL₂_end v
    have h1 := hL₁_end v
    have h1' : endCount L₁ v = 0 := by
      have hvt : v ≠ t₃ := ht3_ne.2.symm
      have hvu : v ≠ u := huv.ne.symm
      by_cases he1 : ext_t3
      · simp only [he1, hvt, hvu, and_false, ↓reduceIte, hL_v0] at h1; omega
      · simp only [he1, false_and, ↓reduceIte, hL_v0] at h1; omega
    have h2' : endCount L₂ v = if ext_w3 then 1 else 0 := by
      have hvw : v ≠ w₃ := hw3_ne.2.symm
      by_cases he2 : ext_w3
      · simp only [he2, hvw, and_true, and_false, ↓reduceIte, h1'] at h2 ⊢; omega
      · simp only [he2, false_and, ↓reduceIte, h1'] at h2 ⊢; omega
    have hu_ne_v : u ≠ v := huv.ne
    have ht_ne_v : t₃ ≠ v := ht3_ne.2
    have hw_ne_v : w₃ ≠ v := hw3_ne.2
    by_cases he1 : ext_t3 <;> by_cases he2 : ext_w3 <;>
      simp only [he1, he2, ↓reduceIte, hu_ne_v, ht_ne_v, hw_ne_v] at h2' ⊢ <;> omega
  have hend_z : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount (Q :: L₂) z.1 =
        if z.1 = t₃ then (if Odd (G.degree t₃) then 1 else endCount L' z + 1)
        else if z.1 = w₃ then (if Odd (G.degree w₃) then 1 else endCount L' z + 1)
        else endCount L' z := by
    intro z
    rw [endCount_cons_add, hQ_fst, hQ_snd]
    have h2 := hL₂_end z.1
    have h1 := hL₁_end z.1
    have hs := hL_end z
    have hzu : z.1 ≠ u := z.2.1
    have hzv : z.1 ≠ v := z.2.2
    have huz : u ≠ z.1 := hzu.symm
    have hvz : v ≠ z.1 := hzv.symm
    have hL1_z : endCount L₁ z.1 + (if ext_t3 ∧ z.1 = t₃ then 1 else 0) = endCount L' z := by
      rw [← hs]
      have hif : (if ext_t3 ∧ z.1 = u then 1 else 0) = 0 := if_neg (fun h => hzu h.2)
      omega
    have hL2_z : endCount L₂ z.1 + (if ext_w3 ∧ z.1 = w₃ then 1 else 0) = endCount L₁ z.1 := by
      have hif : (if ext_w3 ∧ z.1 = v then 1 else 0) = 0 := if_neg (fun h => hzv h.2)
      omega
    by_cases hzt : z.1 = t₃
    · have hz_eq : z = ⟨t₃, ht3_ne⟩ := Subtype.ext hzt
      rw [if_pos hzt]
      have hne_w : z.1 ≠ w₃ := hzt ▸ htw
      have hne_w' : w₃ ≠ z.1 := hne_w.symm
      have hL2_eq : endCount L₂ z.1 = endCount L₁ z.1 := by
        simp only [hne_w, and_false, ↓reduceIte] at hL2_z; omega
      have hif_snd : (if (if ext_w3 then v else w₃) = z.1 then 1 else 0) = 0 := by
        by_cases he2 : ext_w3
        · rw [if_pos he2, if_neg hvz]
        · rw [if_neg he2, if_neg hne_w']
      by_cases hod : Odd (G.degree t₃)
      · rw [if_pos hod]
        have hev' : Even (G'.degree z) := by
          have hd := hdegG' z
          rw [if_pos hzt, if_neg hne_w, hzt] at hd
          obtain ⟨k, hk⟩ := hod; exact ⟨k, by omega⟩
        rcases hcl'.2.2 z hev' with h0 | h2'
        · have hnot1 : ¬ ext_t3 := fun h => by
            have h' : endCount L' ⟨t₃, ht3_ne⟩ = 2 := h.2
            rw [← hz_eq] at h'; omega
          have hif_fst : (if (if ext_t3 then u else t₃) = z.1 then 1 else 0) = 1 := by
            rw [if_neg hnot1, if_pos hzt.symm]
          have hif1 : (if ext_t3 ∧ z.1 = t₃ then 1 else 0) = 0 := if_neg (fun h => hnot1 h.1)
          omega
        · have hyes1 : ext_t3 := ⟨hod, by rw [← hz_eq]; exact h2'⟩
          have hif_fst : (if (if ext_t3 then u else t₃) = z.1 then 1 else 0) = 0 := by
            rw [if_pos hyes1, if_neg huz]
          have hif1 : (if ext_t3 ∧ z.1 = t₃ then 1 else 0) = 1 := if_pos ⟨hyes1, hzt⟩
          omega
      · rw [if_neg hod]
        have hnot1 : ¬ ext_t3 := fun h => hod h.1
        have hif_fst : (if (if ext_t3 then u else t₃) = z.1 then 1 else 0) = 1 := by
          rw [if_neg hnot1, if_pos hzt.symm]
        have hif1 : (if ext_t3 ∧ z.1 = t₃ then 1 else 0) = 0 := if_neg (fun h => hnot1 h.1)
        omega
    · rw [if_neg hzt]
      have hzt' : t₃ ≠ z.1 := Ne.symm hzt
      have hL1_eq : endCount L₁ z.1 = endCount L' z := by
        simp only [hzt, and_false, ↓reduceIte] at hL1_z; omega
      have hif_fst : (if (if ext_t3 then u else t₃) = z.1 then 1 else 0) = 0 := by
        by_cases he1 : ext_t3
        · rw [if_pos he1, if_neg huz]
        · rw [if_neg he1, if_neg hzt']
      by_cases hzw : z.1 = w₃
      · have hz_eq : z = ⟨w₃, hw3_ne⟩ := Subtype.ext hzw
        rw [if_pos hzw]
        by_cases hod : Odd (G.degree w₃)
        · rw [if_pos hod]
          have hev' : Even (G'.degree z) := by
            have hd := hdegG' z
            rw [if_neg hzt, if_pos hzw, hzw] at hd
            obtain ⟨k, hk⟩ := hod; exact ⟨k, by omega⟩
          rcases hcl'.2.2 z hev' with h0 | h2'
          · have hnot2 : ¬ ext_w3 := fun h => by
              have h' : endCount L' ⟨w₃, hw3_ne⟩ = 2 := h.2
              rw [← hz_eq] at h'; omega
            have hif_snd : (if (if ext_w3 then v else w₃) = z.1 then 1 else 0) = 1 := by
              rw [if_neg hnot2, if_pos hzw.symm]
            have hif2 : (if ext_w3 ∧ z.1 = w₃ then 1 else 0) = 0 := if_neg (fun h => hnot2 h.1)
            omega
          · have hyes2 : ext_w3 := ⟨hod, by rw [← hz_eq]; exact h2'⟩
            have hif_snd : (if (if ext_w3 then v else w₃) = z.1 then 1 else 0) = 0 := by
              rw [if_pos hyes2, if_neg hvz]
            have hif2 : (if ext_w3 ∧ z.1 = w₃ then 1 else 0) = 1 := if_pos ⟨hyes2, hzw⟩
            omega
        · rw [if_neg hod]
          have hnot2 : ¬ ext_w3 := fun h => hod h.1
          have hif_snd : (if (if ext_w3 then v else w₃) = z.1 then 1 else 0) = 1 := by
            rw [if_neg hnot2, if_pos hzw.symm]
          have hif2 : (if ext_w3 ∧ z.1 = w₃ then 1 else 0) = 0 := if_neg (fun h => hnot2 h.1)
          omega
      · rw [if_neg hzw]
        have hzw' : w₃ ≠ z.1 := Ne.symm hzw
        have hL2_eq : endCount L₂ z.1 = endCount L₁ z.1 := by
          simp only [hzw, and_false, ↓reduceIte] at hL2_z; omega
        have hif_snd : (if (if ext_w3 then v else w₃) = z.1 then 1 else 0) = 0 := by
          by_cases he2 : ext_w3
          · rw [if_pos he2, if_neg hvz]
          · rw [if_neg he2, if_neg hzw']
        omega
  have hcl : IsCleanDecomp G (Q :: L₂) := by
    refine ⟨⟨hQL₂_disj, hQL₂_union⟩, ?_, ?_⟩
    · intro x hxodd
      by_cases hxu : x = u
      · rw [hxu, hdeg_u] at hxodd; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hxodd)
      · by_cases hxv : x = v
        · rw [hxv, hdeg_v] at hxodd; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hxodd)
        · let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
          have hz := hend_z z
          by_cases hzt : x = t₃
          · rw [show x = z.1 from rfl, hz, if_pos hzt, if_pos (hzt ▸ hxodd)]
          · by_cases hzw : x = w₃
            · rw [show x = z.1 from rfl, hz, if_neg hzt, if_pos hzw, if_pos (hzw ▸ hxodd)]
            · rw [show x = z.1 from rfl, hz, if_neg hzt, if_neg hzw]
              have hd := hdegG' z
              simp only [z, hzt, hzw, ↓reduceIte] at hd
              exact hcl'.2.1 z (by rw [show G'.degree z = G.degree x by omega]; exact hxodd)
    · intro x hxev
      by_cases hxu : x = u
      · rw [hxu, hend_u]; split_ifs <;> [right; left] <;> rfl
      · by_cases hxv : x = v
        · rw [hxv, hend_v]; split_ifs <;> [right; left] <;> rfl
        · let z : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
          have hz := hend_z z
          by_cases hzt : x = t₃
          · rw [show x = z.1 from rfl, hz, if_pos hzt,
              if_neg (Nat.not_odd_iff_even.mpr (hzt ▸ hxev))]
            have hd := hdegG' z
            change G'.degree z + (if x = t₃ then 1 else 0) + (if x = w₃ then 1 else 0) = G.degree x at hd
            have hne_w : x ≠ w₃ := hzt ▸ htw
            rw [if_pos hzt, if_neg hne_w] at hd
            have hpos : 0 < G.degree x := by
              rw [hzt, ← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G t₃ u).mpr hut₃.symm⟩
            have hodd' : Odd (G'.degree z) := by
              obtain ⟨k, hk⟩ := hxev; exact ⟨k - 1, by omega⟩
            rw [hcl'.2.1 z hodd']; exact Or.inr rfl
          · by_cases hzw : x = w₃
            · rw [show x = z.1 from rfl, hz, if_neg hzt, if_pos hzw,
                if_neg (Nat.not_odd_iff_even.mpr (hzw ▸ hxev))]
              have hd := hdegG' z
              change G'.degree z + (if x = t₃ then 1 else 0) + (if x = w₃ then 1 else 0) = G.degree x at hd
              rw [if_neg hzt, if_pos hzw] at hd
              have hpos : 0 < G.degree x := by
                rw [hzw, ← G.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G w₃ v).mpr hvw₃.symm⟩
              have hodd' : Odd (G'.degree z) := by
                obtain ⟨k, hk⟩ := hxev; exact ⟨k - 1, by omega⟩
              rw [hcl'.2.1 z hodd']; exact Or.inr rfl
            · rw [show x = z.1 from rfl, hz, if_neg hzt, if_neg hzw]
              have hd := hdegG' z
              simp only [z, hzt, hzw, ↓reduceIte] at hd
              exact hcl'.2.2 z (by rw [show G'.degree z = G.degree x by omega]; exact hxev)
  exact ⟨Q, L₂, hcl, hQ_supp, ⟨ht3_ne, hQ_fst⟩, ⟨hw3_ne, hQ_snd⟩,
    fun _ => hend_u, fun _ => hend_v, hend_z⟩

/-- Budget inequality for `C4` under Universal Rule #2 (`¬(u ∉ B₀ ∧ Even (deg t₃))` and
`¬(v ∉ B₀ ∧ Even (deg w₃))`):
`2 * |B₀ ∩ S(Q :: L₂)| + |B₀'| ≤ 2 * |B₀' ∩ S'(L')| + |B₀|`. -/
theorem halfClean_C4_budget_le {V : Type*} [Fintype V] [DecidableEq V]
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
    {Q : PathPiece G} {L₂ : List (PathPiece G)}
    (hu_ec : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v,
      endCount (Q :: L₂) u = if Odd (G.degree t₃) ∧ endCount L' ⟨t₃, ht3⟩ = 2 then 2 else 0)
    (hv_ec : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v,
      endCount (Q :: L₂) v = if Odd (G.degree w₃) ∧ endCount L' ⟨w₃, hw3⟩ = 2 then 2 else 0)
    (hz_ec : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      endCount (Q :: L₂) z.1 =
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
    2 * (B₀ ∩ evenSupport G (Q :: L₂)).card + B₀'.card ≤
      2 * (B₀' ∩ evenSupport G' L').card + B₀.card := by
  intro G' B₀'
  have hNu_card : ({v, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdeg_u]
  have hNv_card : ({u, w₁, w₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdeg_v]
  have ht3_ne : t₃ ≠ u ∧ t₃ ≠ v := by
    have hut₃ : G.Adj u t₃ := (mem_neighborFinset G u t₃).mp (hNu ▸ by simp)
    have hvt₃ : t₃ ≠ v := by
      intro h; subst h
      have h1 : ({t₃, t₁, t₂, t₃} : Finset V) = {t₁, t₂, t₃} := by ext x; simp
      rw [h1] at hNu_card
      have := Finset.card_le_three (a := t₁) (b := t₂) (c := t₃); omega
    exact ⟨hut₃.ne.symm, hvt₃⟩
  have hw3_ne : w₃ ≠ u ∧ w₃ ≠ v := by
    have hvw₃ : G.Adj v w₃ := (mem_neighborFinset G v w₃).mp (hNv ▸ by simp)
    have huw₃ : w₃ ≠ u := by
      intro h; subst h
      have h1 : ({w₃, w₁, w₂, w₃} : Finset V) = {w₁, w₂, w₃} := by ext x; simp
      rw [h1] at hNv_card
      have := Finset.card_le_three (a := w₁) (b := w₂) (c := w₃); omega
    exact ⟨huw₃, hvw₃.ne.symm⟩
  have hdegG' : ∀ x : {z : V // z ≠ u ∧ z ≠ v},
      G'.degree x + (if x.1 = t₃ then 1 else 0) + (if x.1 = w₃ then 1 else 0) = G.degree x.1 :=
    bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := by
    intro z hz
    have hf := (Finset.mem_filter.mp hz).2
    have hd := hdegG' z
    by_cases hzt : z.1 = t₃
    · rw [if_pos hzt] at hf
      rw [hzt] at hd
      simp only [htw, ↓reduceIte] at hd
      obtain ⟨k, hk⟩ := hf.1; exact ⟨k, by omega⟩
    · rw [if_neg hzt] at hf
      by_cases hzw : z.1 = w₃
      · rw [if_pos hzw] at hf
        rw [hzw] at hd
        simp only [htw.symm, ↓reduceIte] at hd
        obtain ⟨k, hk⟩ := hf.1; exact ⟨k, by omega⟩
      · rw [if_neg hzw] at hf
        simp only [hzt, hzw, ↓reduceIte] at hd
        rw [show G'.degree z = G.degree z.1 by omega]; exact hB₀ z.1 hf
  refine ⟨hB0'_ev, ?_⟩
  -- Split both `B₀` and `B₀'` into `rest` (`∉ {u, v, t₃, w₃}`) and the two pairs `{u, t₃}`, `{v, w₃}`!
  let R : Finset {z : V // z ≠ u ∧ z ≠ v} :=
    Finset.univ.filter (fun z => z.1 ≠ t₃ ∧ z.1 ≠ w₃ ∧ z.1 ∈ B₀)
  let R_S : Finset {z : V // z ≠ u ∧ z ≠ v} := R.filter (fun z => endCount L' z = 2)
  have hB0_sum : B₀.card = R.card + (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) +
      (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
    have hdisj : (B₀.filter (fun x => x ∉ ({u, v, t₃, w₃} : Finset V))).card +
        (B₀.filter (fun x => x ∈ ({u, v, t₃, w₃} : Finset V))).card = B₀.card := by
      have := Finset.card_filter_add_card_filter_not (s := B₀)
        (p := fun x => x ∈ ({u, v, t₃, w₃} : Finset V))
      omega
    have hR_eq : R.card = (B₀.filter (fun x => x ∉ ({u, v, t₃, w₃} : Finset V))).card := by
      have himg : R.image Subtype.val = B₀.filter (fun x => x ∉ ({u, v, t₃, w₃} : Finset V)) := by
        ext x
        simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨h3, z.2.1, z.2.2, h1, h2⟩
        · rintro ⟨hB, h1, h2, h3, h4⟩; exact ⟨⟨x, h1, h2⟩, ⟨h3, h4, hB⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have h4 : (B₀.filter (fun x => x ∈ ({u, v, t₃, w₃} : Finset V))).card =
        (if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0) +
        (if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0) := by
      have heq : B₀.filter (fun x => x ∈ ({u, v, t₃, w₃} : Finset V)) =
          ({u, v, t₃, w₃} : Finset V).filter (fun x => x ∈ B₀) := by
        ext x; simp [and_comm]
      rw [heq, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      by_cases huB : u ∈ B₀ <;> by_cases hvB : v ∈ B₀ <;> by_cases ht : t₃ ∈ B₀ <;> by_cases hw : w₃ ∈ B₀ <;>
        simp [huB, hvB, ht, hw, huv.ne, htw, ht3_ne.1.symm, ht3_ne.2.symm, hw3_ne.1.symm, hw3_ne.2.symm]
    omega
  have hB0'_sum : B₀'.card = R.card +
      (if Odd (G.degree t₃) ∧ u ∈ B₀ then 1 else 0) +
      (if Odd (G.degree w₃) ∧ v ∈ B₀ then 1 else 0) := by
    let zt : {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃, ht3_ne⟩
    let zw : {z : V // z ≠ u ∧ z ≠ v} := ⟨w₃, hw3_ne⟩
    have hztw : zt ≠ zw := fun h => htw (congrArg Subtype.val h)
    have hpart : (B₀'.filter (fun z => z ≠ zt ∧ z ≠ zw)).card +
        (B₀'.filter (fun z => ¬(z ≠ zt ∧ z ≠ zw))).card = B₀'.card :=
      Finset.card_filter_add_card_filter_not _
    have h1 : B₀'.filter (fun z => z ≠ zt ∧ z ≠ zw) = R := by
      ext z
      simp only [B₀', R, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne1 : z ≠ zt ↔ z.1 ≠ t₃ := ⟨fun h h1 => h (Subtype.ext h1), fun h h1 => h (congrArg Subtype.val h1)⟩
      have hne2 : z ≠ zw ↔ z.1 ≠ w₃ := ⟨fun h h1 => h (Subtype.ext h1), fun h h1 => h (congrArg Subtype.val h1)⟩
      rw [hne1, hne2]
      by_cases ht : z.1 = t₃ <;> by_cases hw : z.1 = w₃ <;> simp [ht, hw]
    have h2 : (B₀'.filter (fun z => ¬(z ≠ zt ∧ z ≠ zw))).card =
        (if Odd (G.degree t₃) ∧ u ∈ B₀ then 1 else 0) +
        (if Odd (G.degree w₃) ∧ v ∈ B₀ then 1 else 0) := by
      have heq : B₀'.filter (fun z => ¬(z ≠ zt ∧ z ≠ zw)) =
          ({zt, zw} : Finset _).filter (fun z => z ∈ B₀') := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq, Finset.filter_insert, Finset.filter_singleton]
      have hzt_mem : zt ∈ B₀' ↔ Odd (G.degree t₃) ∧ u ∈ B₀ := by simp [B₀', zt]
      have hzw_mem : zw ∈ B₀' ↔ Odd (G.degree w₃) ∧ v ∈ B₀ := by simp [B₀', zw, htw.symm]
      by_cases h1' : Odd (G.degree t₃) ∧ u ∈ B₀ <;> by_cases h2' : Odd (G.degree w₃) ∧ v ∈ B₀ <;>
        simp [hzt_mem, hzw_mem, h1', h2', hztw]
    rw [h1, h2] at hpart
    omega
  -- Now split `(B₀ ∩ evenSupport G (Q :: L₂)).card` and `(B₀' ∩ evenSupport G' L').card`!
  let S := B₀ ∩ evenSupport G (Q :: L₂)
  let S' := B₀' ∩ evenSupport G' L'
  have hS_sum : S.card = R_S.card +
      (if u ∈ S then 1 else 0) + (if t₃ ∈ S then 1 else 0) +
      (if v ∈ S then 1 else 0) + (if w₃ ∈ S then 1 else 0) := by
    have hdisj : (S.filter (fun x => x ∉ ({u, v, t₃, w₃} : Finset V))).card +
        (S.filter (fun x => x ∈ ({u, v, t₃, w₃} : Finset V))).card = S.card := by
      have := Finset.card_filter_add_card_filter_not (s := S)
        (p := fun x => x ∈ ({u, v, t₃, w₃} : Finset V))
      omega
    have hR_eq : R_S.card = (S.filter (fun x => x ∉ ({u, v, t₃, w₃} : Finset V))).card := by
      have himg : R_S.image Subtype.val = S.filter (fun x => x ∉ ({u, v, t₃, w₃} : Finset V)) := by
        ext x
        simp only [R_S, R, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, mem_evenSupport, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨z, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
          refine ⟨⟨h3, hB₀ z.1 h3, ?_⟩, z.2.1, z.2.2, h1, h2⟩
          rw [hz_ec z, if_neg h1, if_neg h2]; exact h4
        · rintro ⟨⟨hB, _, he2⟩, h1, h2, h3, h4⟩
          refine ⟨⟨x, h1, h2⟩, ⟨⟨h3, h4, hB⟩, ?_⟩, rfl⟩
          have hz := hz_ec ⟨x, h1, h2⟩
          simp only [h3, h4, ↓reduceIte] at hz
          omega
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have h4 : (S.filter (fun x => x ∈ ({u, v, t₃, w₃} : Finset V))).card =
        (if u ∈ S then 1 else 0) + (if t₃ ∈ S then 1 else 0) +
        (if v ∈ S then 1 else 0) + (if w₃ ∈ S then 1 else 0) := by
      have heq : S.filter (fun x => x ∈ ({u, v, t₃, w₃} : Finset V)) =
          ({u, v, t₃, w₃} : Finset V).filter (fun x => x ∈ S) := by
        ext x; simp [and_comm]
      rw [heq, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> by_cases htS : t₃ ∈ S <;> by_cases hwS : w₃ ∈ S <;>
        simp [huS, hvS, htS, hwS, huv.ne, htw, ht3_ne.1.symm, ht3_ne.2.symm, hw3_ne.1.symm, hw3_ne.2.symm]
    omega
  have hS'_sum : S'.card = R_S.card +
      (if (⟨t₃, ht3_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S' then 1 else 0) +
      (if (⟨w₃, hw3_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S' then 1 else 0) := by
    let zt : {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃, ht3_ne⟩
    let zw : {z : V // z ≠ u ∧ z ≠ v} := ⟨w₃, hw3_ne⟩
    have hztw : zt ≠ zw := fun h => htw (congrArg Subtype.val h)
    have hpart := Finset.card_filter_add_card_filter_not (s := S')
      (p := fun z => z ≠ zt ∧ z ≠ zw)
    have h1 : S'.filter (fun z => z ≠ zt ∧ z ≠ zw) = R_S := by
      ext z
      simp only [S', R_S, R, B₀', Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and,
        mem_evenSupport]
      have hne1 : z ≠ zt ↔ z.1 ≠ t₃ := ⟨fun h h1 => h (Subtype.ext h1), fun h h1 => h (congrArg Subtype.val h1)⟩
      have hne2 : z ≠ zw ↔ z.1 ≠ w₃ := ⟨fun h h1 => h (Subtype.ext h1), fun h h1 => h (congrArg Subtype.val h1)⟩
      rw [hne1, hne2]
      by_cases ht : z.1 = t₃
      · simp [ht]
      · by_cases hw : z.1 = w₃
        · simp [hw]
        · simp only [ht, hw, ↓reduceIte, ne_eq, not_false_eq_true, true_and, and_true]
          have hd := hdegG' z
          simp only [ht, hw, ↓reduceIte] at hd
          constructor
          · rintro ⟨hB, _, h2⟩; exact ⟨hB, h2⟩
          · rintro ⟨hB, h2⟩; exact ⟨hB, by rw [show G'.degree z = G.degree z.1 by omega]; exact hB₀ z.1 hB, h2⟩
    have h2 : (S'.filter (fun z => ¬(z ≠ zt ∧ z ≠ zw))).card =
        (if zt ∈ S' then 1 else 0) + (if zw ∈ S' then 1 else 0) := by
      have heq : S'.filter (fun z => ¬(z ≠ zt ∧ z ≠ zw)) =
          ({zt, zw} : Finset _).filter (fun z => z ∈ S') := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hnot⟩
          by_cases h1 : z = zt
          · exact ⟨Or.inl h1, hz⟩
          · by_cases h2 : z = zw
            · exact ⟨Or.inr h2, hz⟩
            · exact absurd ⟨h1, h2⟩ hnot
        · rintro ⟨h1 | h2, hz⟩
          · exact ⟨hz, fun ⟨hn, _⟩ => hn h1⟩
          · exact ⟨hz, fun ⟨_, hn⟩ => hn h2⟩
      rw [heq, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1' : zt ∈ S' <;> by_cases h2' : zw ∈ S' <;> simp [h1', h2', hztw]
    rw [h1, h2] at hpart
    dsimp only [zt, zw] at hpart
    omega
  -- Check pair `(u, t₃)` and pair `(v, w₃)` independently!
  have hpair_u :
      2 * ((if u ∈ S then 1 else 0) + (if t₃ ∈ S then 1 else 0)) +
        (if Odd (G.degree t₃) ∧ u ∈ B₀ then 1 else 0) ≤
      2 * (if (⟨t₃, ht3_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S' then 1 else 0) +
        ((if u ∈ B₀ then 1 else 0) + (if t₃ ∈ B₀ then 1 else 0)) := by
    by_cases hod : Odd (G.degree t₃)
    · have ht3_notB : t₃ ∉ B₀ := fun h => Nat.not_even_iff_odd.mpr hod (hB₀ t₃ h)
      have ht3_notS : t₃ ∉ S := fun h => ht3_notB (Finset.mem_inter.mp h).1
      have hu_iff : u ∈ S ↔ (⟨t₃, ht3_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S' := by
        simp only [S, S', B₀', Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_evenSupport, ↓reduceIte, hu_ec ht3_ne, hod, true_and]
        have hev_u : Even (G.degree u) := by rw [hdeg_u]; exact ⟨2, rfl⟩
        have hev_t3' : Even (G'.degree ⟨t₃, ht3_ne⟩) := by
          have hd := hdegG' ⟨t₃, ht3_ne⟩
          simp only [htw, ↓reduceIte] at hd
          obtain ⟨k, hk⟩ := hod; exact ⟨k, by omega⟩
        constructor
        · rintro ⟨huB, _, h2⟩
          by_cases h : endCount L' ⟨t₃, ht3_ne⟩ = 2
          · exact ⟨huB, hev_t3', h⟩
          · rw [if_neg h] at h2; omega
        · rintro ⟨huB, _, h2⟩
          exact ⟨huB, hev_u, by rw [if_pos h2]⟩
      simp only [ht3_notB, ht3_notS, ↓reduceIte, hod, true_and, hu_iff]
      split_ifs <;> omega
    · have hev : Even (G.degree t₃) := Nat.not_odd_iff_even.mp hod
      have huB : u ∈ B₀ := by by_contra h; exact hR2_u ⟨h, hev⟩
      have hu_notS : u ∉ S := by
        intro h
        have h2 := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2
        rw [hu_ec ht3_ne, if_neg (fun hp => hod hp.1)] at h2
        omega
      simp only [hod, false_and, huB, hu_notS, ↓reduceIte]
      by_cases htS : t₃ ∈ S <;> by_cases htB : t₃ ∈ B₀
      · simp only [htS, htB, ↓reduceIte]; omega
      · exact absurd (Finset.mem_inter.mp htS).1 htB
      · simp only [htS, htB, ↓reduceIte]; omega
      · simp only [htS, htB, ↓reduceIte]; omega
  have hpair_v :
      2 * ((if v ∈ S then 1 else 0) + (if w₃ ∈ S then 1 else 0)) +
        (if Odd (G.degree w₃) ∧ v ∈ B₀ then 1 else 0) ≤
      2 * (if (⟨w₃, hw3_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S' then 1 else 0) +
        ((if v ∈ B₀ then 1 else 0) + (if w₃ ∈ B₀ then 1 else 0)) := by
    by_cases hod : Odd (G.degree w₃)
    · have hw3_notB : w₃ ∉ B₀ := fun h => Nat.not_even_iff_odd.mpr hod (hB₀ w₃ h)
      have hw3_notS : w₃ ∉ S := fun h => hw3_notB (Finset.mem_inter.mp h).1
      have hv_iff : v ∈ S ↔ (⟨w₃, hw3_ne⟩ : {z : V // z ≠ u ∧ z ≠ v}) ∈ S' := by
        simp only [S, S', B₀', Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_evenSupport, htw.symm, ↓reduceIte, hv_ec hw3_ne, hod, true_and]
        have hev_v : Even (G.degree v) := by rw [hdeg_v]; exact ⟨2, rfl⟩
        have hev_w3' : Even (G'.degree ⟨w₃, hw3_ne⟩) := by
          have hd := hdegG' ⟨w₃, hw3_ne⟩
          simp only [htw.symm, ↓reduceIte] at hd
          obtain ⟨k, hk⟩ := hod; exact ⟨k, by omega⟩
        constructor
        · rintro ⟨hvB, _, h2⟩
          by_cases h : endCount L' ⟨w₃, hw3_ne⟩ = 2
          · exact ⟨hvB, hev_w3', h⟩
          · rw [if_neg h] at h2; omega
        · rintro ⟨hvB, _, h2⟩
          exact ⟨hvB, hev_v, by rw [if_pos h2]⟩
      simp only [hw3_notB, hw3_notS, ↓reduceIte, hod, true_and, hv_iff]
      split_ifs <;> omega
    · have hev : Even (G.degree w₃) := Nat.not_odd_iff_even.mp hod
      have hvB : v ∈ B₀ := by by_contra h; exact hR2_v ⟨h, hev⟩
      have hv_notS : v ∉ S := by
        intro h
        have h2 := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2
        rw [hv_ec hw3_ne, if_neg (fun hp => hod hp.1)] at h2
        omega
      simp only [hod, false_and, hvB, hv_notS, ↓reduceIte]
      by_cases hwS : w₃ ∈ S <;> by_cases hwB : w₃ ∈ B₀
      · simp only [hwS, hwB, ↓reduceIte]; omega
      · exact absurd (Finset.mem_inter.mp hwS).1 hwB
      · simp only [hwS, hwB, ↓reduceIte]; omega
      · simp only [hwS, hwB, ↓reduceIte]; omega
  dsimp only [S, S'] at hS_sum hS'_sum hpair_u hpair_v
  omega

/-- **`halfClean_C4_lift` (Non-`exc_full` `C4` Lift):**
Under Universal Rule #2 (`¬(u ∉ B₀ ∧ Even (deg t₃))` and `¬(v ∉ B₀ ∧ Even (deg w₃))`),
any clean decomposition `L'` of `G' = bpC4Graph ...` satisfying `2 * |B₀' ∩ S'| ≤ |B₀'|`
lifts directly to a clean decomposition `L` of `G` with `2 * |B₀ ∩ S| ≤ |B₀|`! -/
theorem halfClean_C4_lift {V : Type*} [Fintype V] [DecidableEq V]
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
    (hhalf' : 2 * ((Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)) ∩
        evenSupport (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂) L').card ≤
      (Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} =>
        if z.1 = t₃ then Odd (G.degree t₃) ∧ u ∈ B₀
        else if z.1 = w₃ then Odd (G.degree w₃) ∧ v ∈ B₀
        else z.1 ∈ B₀)).card) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  obtain ⟨Q, L₂, hcl, _, _, _, hu_ec, hv_ec, hz_ec⟩ :=
    bp_C4_clean_lift huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ hcl'
  have ⟨_, hbud⟩ :=
    halfClean_C4_budget_le huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂
      hB₀ hR2_u hR2_v hcl' hu_ec hv_ec hz_ec
  exact ⟨Q :: L₂, hcl, by omega⟩

/-- **`halfClean_C4_exc_merge` (`Q`-Merge for `exc_full` in `C4`):**
Given a clean decomposition `Q :: L₂` with `2 * |B₀ ∩ S(Q :: L₂)| ≤ |B₀| + 2` (for example from
`bp_C4_clean_lift` + `halfClean_C4_budget_le` on an `exc_full` `G'`!), if there exists an endpoint
`q_end ∈ B₀` of `Q` and a piece `P ∈ L₂` ending at `q_end` whose support intersects `Q.walk.support`
ONLY at `q_end`, then merging `P` and `Q` via `merge_piece_at_endpoint` drops `2 * |B₀ ∩ S|` by `2`,
closing `2 * |B₀ ∩ S| ≤ |B₀|`! -/
theorem halfClean_C4_exc_merge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {B₀ : Finset V} {Q : PathPiece G} {L₂ : List (PathPiece G)}
    (hcl : IsCleanDecomp G (Q :: L₂))
    (hplus2 : 2 * (B₀ ∩ evenSupport G (Q :: L₂)).card ≤ B₀.card + 2)
    {q_end : V} (hq_B0 : q_end ∈ B₀) (hq_ev : Even (G.degree q_end))
    (hq_end : Q.fst = q_end ∨ Q.snd = q_end)
    {P : PathPiece G} (hP_mem : P ∈ L₂)
    (hP_end : P.fst = q_end ∨ P.snd = q_end)
    (hinter : ∀ z, z ∈ P.walk.support → z ∈ Q.walk.support → z = q_end) :
    ∃ L_m : List (PathPiece G), IsCleanDecomp G L_m ∧
      2 * (B₀ ∩ evenSupport G L_m).card ≤ B₀.card := by
  obtain ⟨L_m, hcl_m, hq_drop, hother⟩ :=
    merge_piece_at_endpoint hcl hq_end hP_mem hP_end hinter
  have hq_in : q_end ∈ B₀ ∩ evenSupport G (Q :: L₂) := by
    rw [Finset.mem_inter, mem_evenSupport]
    refine ⟨hq_B0, hq_ev, ?_⟩
    rcases hcl.2.2 q_end hq_ev with h0 | h2
    · omega
    · exact h2
  have hsub : B₀ ∩ evenSupport G L_m ⊆ (B₀ ∩ evenSupport G (Q :: L₂)).erase q_end := by
    intro z hz
    rw [Finset.mem_inter, mem_evenSupport] at hz
    rw [Finset.mem_erase, Finset.mem_inter, mem_evenSupport]
    have hzq : z ≠ q_end := by
      intro h
      rw [h] at hz
      rcases hcl.2.2 q_end hq_ev with h0 | h2 <;> omega
    exact ⟨hzq, hz.1, hz.2.1, by rw [← hother z hzq]; exact hz.2.2⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hq_in] at hcard_le
  have hpos : 1 ≤ (B₀ ∩ evenSupport G (Q :: L₂)).card := Finset.card_pos.mpr ⟨q_end, hq_in⟩
  exact ⟨L_m, hcl_m, by omega⟩

/- ## Section 2: Universal Rule #2 (`halfClean_deg4_notB0_universal`) -/

/-- Helper: in a connected graph `G`, every connected component `c` of `G - v` contains at least
one neighbor of `v` in `G`. -/
private lemma exists_adj_in_del_component {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V)
    (c : (G.induce {z : V | z ≠ v}).ConnectedComponent) :
    ∃ w : {z : V // z ≠ v}, (G.induce {z : V | z ≠ v}).connectedComponentMk w = c ∧ G.Adj v w.1 := by
  let H := G.induce {z : V | z ≠ v}
  obtain ⟨u₀, hu₀⟩ := c.exists_rep
  -- Walk in `G` from `v` to `u₀.1`; take the last step leaving `v`!
  obtain ⟨p⟩ := hconn v u₀.1
  have hlift : ∀ {p₁ p₂ : V} (w' : G.Walk p₁ p₂), v ∉ w'.support →
      ∀ (hp₁ : p₁ ≠ v) (hp₂ : p₂ ≠ v), H.Reachable ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ := by
    intro p₁ p₂ w'
    induction w' with
    | nil => intro _ _ _; exact Reachable.refl _
    | @cons s t u' hst w'' ihw =>
      intro hnot hs hu'
      have ht : t ≠ v := fun h => hnot (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr (h ▸ w''.start_mem_support))
      have hnot'' : v ∉ w''.support := fun h => hnot (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr h)
      exact (Adj.reachable (show H.Adj ⟨s, hs⟩ ⟨t, ht⟩ from hst)).trans (ihw hnot'' ht hu')
  have hsub : ∀ {a' b' : V} (r' : G.Walk a' b'), v ∈ r'.support → ∀ (hne : b' ≠ v),
      ∃ w : {z : V // z ≠ v}, G.Adj v w.1 ∧ H.Reachable w ⟨b', hne⟩ := by
    intro a' b' r'
    induction r' with
    | nil => intro hm hne; simp at hm; exact absurd hm.symm hne
    | @cons x' y' z' hx'y' r'' ih' =>
      intro hm hne
      by_cases hmem' : v ∈ r''.support
      · exact ih' hmem' hne
      · have hxv' : x' = v := by
          rw [Walk.support_cons, List.mem_cons] at hm
          rcases hm with h | h
          · exact h.symm
          · exact absurd h hmem'
        have hyv' : y' ≠ v := fun h => hmem' (h ▸ r''.start_mem_support)
        exact ⟨⟨y', hyv'⟩, hxv' ▸ hx'y', hlift r'' hmem' hyv' hne⟩
  obtain ⟨w, hvw, hreach⟩ := hsub p p.start_mem_support u₀.2
  refine ⟨w, ?_, hvw⟩
  rw [← hu₀]
  exact ConnectedComponent.sound hreach

/-- Degree relation between `G`, `H = G - v`, and a connected component `H_c` of `H`. -/
private lemma del_comp_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V)
    (c : (G.induce {z : V | z ≠ v}).ConnectedComponent)
    [DecidablePred (fun w : {z : V // z ≠ v} => (G.induce {z : V | z ≠ v}).connectedComponentMk w = c)]
    (x : {w : {z : V // z ≠ v} // (G.induce {z : V | z ≠ v}).connectedComponentMk w = c}) :
    ((G.induce {z : V | z ≠ v}).induce {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c}).degree x +
      (if G.Adj v x.1.1 then 1 else 0) = G.degree x.1.1 := by
  let H := G.induce {z : V | z ≠ v}
  let Hc := H.induce {w : {z : V // z ≠ v} | H.connectedComponentMk w = c}
  have hf_inj : Function.Injective (fun y : {w : {z : V // z ≠ v} // H.connectedComponentMk w = c} => y.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have himg : (Hc.neighborFinset x).image (fun y => y.1.1) = (G.neighborFinset x.1.1).erase v := by
    ext z
    simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
    constructor
    · rintro ⟨y, hxy, rfl⟩
      exact ⟨y.1.2, hxy⟩
    · rintro ⟨hzv, hxz⟩
      have hreach : H.Reachable x.1 ⟨z, hzv⟩ := Adj.reachable (show H.Adj x.1 ⟨z, hzv⟩ from hxz)
      have hcomp : H.connectedComponentMk ⟨z, hzv⟩ = c := (ConnectedComponent.sound hreach).symm.trans x.2
      exact ⟨⟨⟨z, hzv⟩, hcomp⟩, hxz, rfl⟩
  have hc_eq : Hc.degree x = ((G.neighborFinset x.1.1).erase v).card := by
    rw [← Hc.card_neighborFinset_eq_degree]
    exact (Finset.card_image_of_injective (Hc.neighborFinset x) hf_inj).symm.trans (congrArg Finset.card himg)
  change Hc.degree x + (if G.Adj v x.1.1 then 1 else 0) = G.degree x.1.1
  rw [hc_eq, ← G.card_neighborFinset_eq_degree]
  by_cases hadj : G.Adj v x.1.1
  · rw [if_pos hadj, Finset.card_erase_of_mem ((mem_neighborFinset G x.1.1 v).mpr hadj.symm)]
    have hpos : 0 < (G.neighborFinset x.1.1).card :=
      Finset.card_pos.mpr ⟨v, (mem_neighborFinset G x.1.1 v).mpr hadj.symm⟩
    omega
  · rw [if_neg hadj, Finset.erase_eq_of_notMem (fun h => hadj ((mem_neighborFinset G x.1.1 v).mp h).symm)]
    omega

/-- Lift a `PathPiece` from a connected component `H_c` of `H = G - v` into `G`. -/
private def liftCompPiece {V : Type*} {G : SimpleGraph V} {v : V}
    {c : (G.induce {z : V | z ≠ v}).ConnectedComponent}
    (P : PathPiece ((G.induce {z : V | z ≠ v}).induce
      {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c})) : PathPiece G :=
  let f : ((G.induce {z : V | z ≠ v}).induce
      {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c}) →g G :=
    ⟨fun x => x.1.1, fun h => h⟩
  have hf_inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  ⟨P.fst.1.1, P.snd.1.1, P.walk.map f, P.isPath.map hf_inj, fun h => P.ne_ends (hf_inj h)⟩

private lemma liftCompPiece_mem_support {V : Type*} {G : SimpleGraph V} {v : V}
    {c : (G.induce {z : V | z ≠ v}).ConnectedComponent}
    (P : PathPiece ((G.induce {z : V | z ≠ v}).induce
      {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c})) (z : V) :
    z ∈ (liftCompPiece P).walk.support ↔ ∃ x ∈ P.walk.support, x.1.1 = z := by
  simp only [liftCompPiece, Walk.support_map, List.mem_map]
  rfl

private lemma liftCompPiece_edgeSet {V : Type*} {G : SimpleGraph V} {v : V}
    {c : (G.induce {z : V | z ≠ v}).ConnectedComponent}
    (P : PathPiece ((G.induce {z : V | z ≠ v}).induce
      {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c})) :
    (liftCompPiece P).walk.toSubgraph.edgeSet =
      Sym2.map (fun x : {w : {z : V // z ≠ v} //
        (G.induce {z : V | z ≠ v}).connectedComponentMk w = c} => x.1.1) '' P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [liftCompPiece, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]
  rfl

/-- **Lemma 2.1 (`rule2_component_decomp`):**
On any connected component `c` of `H = G - v`, either `c` is normal (`fo = none`, clean decomp
with `2 * |B₀_c ∩ S| ≤ |B₀_c|`), OR `c` is `exc_full` (`H_c ≅ K₅ - e`, `fo = some o₁` with
`o₁ ∈ e_nbrs`, `ec(o₁) = 3`, forced piece `P_f` ending at `o₁` and a non-neighbor of `v`,
`-1` credit `2 * |B₀_c ∩ {ec = 2}| + 1 ≤ |B₀_c|`, and ALL neighbors of `v` in `c` are odd in `H_c`
— at most 2 vertices!). -/
private lemma rule2_component_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (v : V) {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (c : (G.induce {z : V | z ≠ v}).ConnectedComponent)
    [DecidablePred (fun w : {z : V // z ≠ v} => (G.induce {z : V | z ≠ v}).connectedComponentMk w = c)]
    (hhc_c : HalfCleanExc ((G.induce {z : V | z ≠ v}).induce
      {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c})) :
    let H := G.induce {z : V | z ≠ v}
    let Vc := {w : {z : V // z ≠ v} // H.connectedComponentMk w = c}
    let Hc := H.induce {w : {z : V // z ≠ v} | H.connectedComponentMk w = c}
    let B₀c : Finset Vc := Finset.univ.filter (fun x => x.1.1 ∈ B₀ ∧ ¬ G.Adj v x.1.1)
    ∃ (L_c : List (PathPiece Hc)) (fo : Option (Vc × PathPiece Hc)),
      IsPathListDecomp Hc L_c ∧
      (∀ x : Vc, ¬ (∃ p, fo = some p ∧ p.1 = x) → Odd (Hc.degree x) → endCount L_c x = 1) ∧
      (∀ x : Vc, Even (Hc.degree x) → endCount L_c x = 0 ∨ endCount L_c x = 2) ∧
      2 * (B₀c.filter (fun x => endCount L_c x = 2)).card + (if fo.isSome then 1 else 0) ≤ B₀c.card ∧
      (∀ p, fo = some p →
        G.Adj v p.1.1.1 ∧ Even (G.degree p.1.1.1) ∧
        p.2 ∈ L_c ∧ p.2.fst = p.1 ∧ ¬ G.Adj v p.2.snd.1.1 ∧
        endCount L_c p.1 = 3 ∧
        (Finset.univ.filter (fun x : Vc => G.Adj v x.1.1)).card ≤ 2) := by
  intro H Vc Hc B₀c
  have hdeg_c := del_comp_degree_eq v c
  have hB0c_ev : ∀ x ∈ B₀c, Even (Hc.degree x) := by
    intro x hx
    have hxf := (Finset.mem_filter.mp hx).2
    have hd : Hc.degree x + (if G.Adj v x.1.1 then 1 else 0) = G.degree x.1.1 := hdeg_c x
    rw [if_neg hxf.2] at hd
    rw [show Hc.degree x = G.degree x.1.1 by omega]
    exact hB₀ x.1.1 hxf.1
  by_cases hef : IsExcGraph Hc ∧ B₀c = evenVerts Hc
  · obtain ⟨hexc, hBeq⟩ := hef
    -- Every neighbor of `v` in `c` MUST be odd in `Hc` (else it lies in `evenVerts Hc = B₀c`, contradicting `¬ G.Adj v`)!
    have hnbr_odd : ∀ x : Vc, G.Adj v x.1.1 → Odd (Hc.degree x) := by
      intro x hxv
      by_contra hnot
      have hev : Even (Hc.degree x) := Nat.not_odd_iff_even.mp hnot
      have hmem : x ∈ evenVerts Hc := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hev⟩
      rw [← hBeq] at hmem
      exact (Finset.mem_filter.mp hmem).2.2 hxv
    obtain ⟨w₀, hw₀c, hvw₀⟩ := exists_adj_in_del_component hconn v c
    let o₁ : Vc := ⟨w₀, hw₀c⟩
    have ho₁_odd : Odd (Hc.degree o₁) := hnbr_odd o₁ hvw₀
    have hnot_k3 : ¬ IsK3 Hc := fun h =>
      Nat.not_even_iff_odd.mpr ho₁_odd (by rw [isK3_degree h o₁]; exact ⟨1, rfl⟩)
    have hnot_k5 : ¬ IsK5 Hc := fun h =>
      Nat.not_even_iff_odd.mpr ho₁_odd (by rw [isK5_degree h o₁]; exact ⟨2, rfl⟩)
    have hK5e : IsK5MinusE Hc := by
      rcases hexc with h3 | h5 | h5e
      · exact absurd h3 hnot_k3
      · exact absurd h5 hnot_k5
      · exact h5e
    obtain ⟨hcard5, a, b, hab, hadj⟩ := hK5e
    have ho1_ab : o₁ = a ∨ o₁ = b := by
      have hd := isK5MinusE_degree hcard5 hab hadj o₁
      by_contra h
      rw [if_neg h] at hd
      exact absurd (by rw [hd]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr ho₁_odd)
    have hpair : ∃ o₂ : Vc, o₁ ≠ o₂ ∧ ∀ p q : Vc, p ≠ q → (Hc.Adj p q ↔ s(p, q) ≠ s(o₁, o₂)) := by
      rcases ho1_ab with h1 | h2
      · rw [h1]; exact ⟨b, hab, hadj⟩
      · rw [h2]; exact ⟨a, hab.symm, fun p q hpq => by have := hadj p q hpq; rwa [Sym2.eq_swap (a := a) (b := b)] at this⟩
    obtain ⟨o₂, ho12, hadj'⟩ := hpair
    obtain ⟨P1, P2, P3, e₁, e₂, e₃, hdec, hP2f, hP2s, he1o1, he1o2, he2o1, he2o2, he3o1, he3o2,
      he12, he13, he23, heo1, heo2, hee1, hee2, hee3, hall⟩ :=
      k5MinusE_decomp_ec3 hcard5 ho12 hadj'
    have hcard5' : Fintype.card Vc = 5 := hcard5
    have hB0c_card : B₀c.card = 3 := by
      rw [hBeq]
      have heq : evenVerts Hc = (Finset.univ.erase o₁).erase o₂ := by
        ext x; simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        rw [isK5MinusE_degree hcard5 ho12 hadj' x]
        by_cases h : x = o₁ ∨ x = o₂
        · rw [if_pos h]; exact ⟨fun hev => absurd hev (by decide), fun ⟨h1, h2⟩ => by tauto⟩
        · rw [if_neg h]; push Not at h; exact ⟨fun _ => ⟨h.2, h.1, trivial⟩, fun _ => ⟨2, rfl⟩⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5']
    have he₁_not_adj : ¬ G.Adj v e₁.1.1 := by
      intro h
      have hodd := hnbr_odd e₁ h
      have hd := isK5MinusE_degree hcard5 ho12 hadj' e₁
      rw [if_neg (by rintro (h1 | h2); exact he1o1 h1; exact he1o2 h2)] at hd
      exact absurd (by rw [hd]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hodd)
    have ho₁_evG : Even (G.degree o₁.1.1) := by
      have hd : Hc.degree o₁ + (if G.Adj v o₁.1.1 then 1 else 0) = G.degree o₁.1.1 := hdeg_c o₁
      rw [if_pos hvw₀] at hd
      obtain ⟨k, hk⟩ := ho₁_odd
      exact ⟨k + 1, by omega⟩
    have hnbr_le2 : (Finset.univ.filter (fun x : Vc => G.Adj v x.1.1)).card ≤ 2 := by
      have hsub : Finset.univ.filter (fun x : Vc => G.Adj v x.1.1) ⊆ {o₁, o₂} := by
        intro x hx
        have hodd := hnbr_odd x (Finset.mem_filter.mp hx).2
        have hd := isK5MinusE_degree hcard5 ho12 hadj' x
        by_cases h : x = o₁ ∨ x = o₂
        · simp only [Finset.mem_insert, Finset.mem_singleton]; exact h
        · rw [if_neg h] at hd
          exact absurd (by rw [hd]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hodd)
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    refine ⟨[P1, P2, P3], some (o₁, P2), hdec, ?_, ?_, ?_, ?_⟩
    · intro x hnot hxodd
      have hxo1 : x ≠ o₁ := fun h => hnot ⟨(o₁, P2), rfl, h.symm⟩
      have hd := isK5MinusE_degree hcard5 ho12 hadj' x
      by_cases h : x = o₁ ∨ x = o₂
      · rcases h with h1 | h2
        · exact absurd h1 hxo1
        · rw [h2]; exact heo2
      · rw [if_neg h] at hd
        exact absurd (by rw [hd]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hxodd)
    · intro x hxev
      rcases hall x with hx | hx | hx | hx | hx <;> rw [hx] at hxev ⊢
      · exact absurd hxev (Nat.not_even_iff_odd.mpr ho₁_odd)
      · have hd := isK5MinusE_degree hcard5 ho12 hadj' o₂
        rw [if_pos (Or.inr rfl)] at hd
        exact absurd hxev (by rw [hd]; decide)
      · exact Or.inr hee1
      · exact Or.inl hee2
      · exact Or.inl hee3
    · have hsub : B₀c.filter (fun x => endCount [P1, P2, P3] x = 2) ⊆ {e₁} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases hall x with h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hx ⊢
        · omega
        · omega
        · exact Finset.mem_singleton_self e₁
        · omega
        · omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      simp only [Option.isSome_some, ↓reduceIte]
      omega
    · intro p hp
      have hpeq : p = (o₁, P2) := Option.some.inj hp.symm
      rw [hpeq]
      exact ⟨hvw₀, ho₁_evG, List.mem_cons_of_mem P1 List.mem_cons_self, hP2f, hP2s.symm ▸ he₁_not_adj,
        heo1, hnbr_le2⟩
  · obtain ⟨L_c, hcl_c, hle_c⟩ := hhc_c B₀c hB0c_ev
    refine ⟨L_c, none, hcl_c.1, fun x _ hx => hcl_c.2.1 x hx, hcl_c.2.2, ?_, fun p hp => nomatch hp⟩
    dsimp only [Hc, H] at hef
    split_ifs at hle_c with hif
    · exact absurd hif hef
    · simp only [Nat.add_zero] at hle_c
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hcard_le : (B₀c.filter (fun x => endCount L_c x = 2)).card ≤
          (B₀c ∩ evenSupport ((G.induce {z : V | z ≠ v}).induce
            {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c}) L_c).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_inter, mem_evenSupport]
        exact ⟨hx.1, hB0c_ev x hx.1, hx.2⟩
      exact le_trans (Nat.mul_le_mul_left 2 hcard_le) hle_c

/- ### Permutation Preservation Helpers for Path Lists -/

private lemma pairwiseEdgeDisj_of_perm {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) (h : PairwiseEdgeDisj L₁) :
    PairwiseEdgeDisj L₂ :=
  (hp.pairwise_iff (fun hd => Disjoint.symm hd)).mp h

private lemma edgeUnion_of_perm {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) :
    edgeUnion L₁ = edgeUnion L₂ := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨P, hP, he⟩ => ⟨P, hp.subset hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P, hp.symm.subset hP, he⟩⟩

private lemma endCount_of_perm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) (z : V) :
    endCount L₁ z = endCount L₂ z :=
  hp.countP_eq _

/-- Extract one piece ending at `w` from `L` as a permutation `L ~ P :: rest`. -/
private lemma extract_ending_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {w : V} (hpos : 0 < endCount L w) :
    ∃ (P : PathPiece G) (rest : List (PathPiece G)),
      (P.fst = w ∨ P.snd = w) ∧ L.Perm (P :: rest) := by
  have hex : ∃ P ∈ L, decide (w = P.fst ∨ w = P.snd) = true :=
    List.countP_pos_iff.mp hpos
  obtain ⟨P, hP_mem, hP_end⟩ := hex
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hP_mem
  have hperm : (A ++ P :: B).Perm (P :: (A ++ B)) := List.perm_middle
  exact ⟨P, A ++ B, (of_decide_eq_true hP_end).imp Eq.symm Eq.symm, hperm⟩

open scoped Classical in
/-- **Lemma 2.2 (`rule2_assemble_H`):**
Assembles per-component decompositions of `H = G - v` into `forced : List (V × PathPiece G)` and
`L_rem : List (PathPiece G)` (with `L_H := forced.map Prod.snd ++ L_rem`) satisfying ALL invariants
of Universal Rule #2, including vertex-disjointness across distinct components of `H`! -/
private lemma rule2_assemble_H {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (v : V) {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hcomp : ∀ c : (G.induce {z : V | z ≠ v}).ConnectedComponent,
      HalfCleanExc ((G.induce {z : V | z ≠ v}).induce
        {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c})) :
    let H := G.induce {z : V | z ≠ v}
    ∃ (forced : List (V × PathPiece G)) (L_rem : List (PathPiece G)),
      let L_H := forced.map Prod.snd ++ L_rem
      PairwiseEdgeDisj L_H ∧
      edgeUnion L_H = {e ∈ G.edgeSet | v ∉ e} ∧
      (∀ P ∈ L_H, v ∉ P.walk.support) ∧
      (∀ P ∈ L_H, ∃ c : H.ConnectedComponent, ∀ z ∈ P.walk.support,
        ∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
      (forced.map Prod.fst).Nodup ∧
      (∀ p ∈ forced, G.Adj v p.1 ∧ Even (G.degree p.1) ∧ p.2.fst = p.1 ∧ ¬ G.Adj v p.2.snd ∧
        endCount L_H p.1 = 3 ∧
        ∃ hpv : p.1 ≠ v,
          ((G.neighborFinset v).filter (fun w =>
            ∃ hwv : w ≠ v, H.connectedComponentMk ⟨w, hwv⟩ = H.connectedComponentMk ⟨p.1, hpv⟩)).card ≤ 2) ∧
      (∀ w ∈ G.neighborFinset v, w ∉ forced.map Prod.fst →
        (Even (G.degree w) → endCount L_H w = 1) ∧
        (Odd (G.degree w) → endCount L_H w = 0 ∨ endCount L_H w = 2)) ∧
      (∀ z : V, z ≠ v → ¬ G.Adj v z →
        (Odd (G.degree z) → endCount L_H z = 1) ∧
        (Even (G.degree z) → endCount L_H z = 0 ∨ endCount L_H z = 2)) ∧
      2 * ((B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ endCount L_H z = 2)).card) + forced.length ≤
        (B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z)).card := by
  classical
  let H := G.induce {z : V | z ≠ v}
  -- Choose `(L_c, fo_c)` on every connected component `c` via `rule2_component_decomp`.
  have hchoice : ∀ c : H.ConnectedComponent,
      ∃ (f_c : List (V × PathPiece G)) (r_c : List (PathPiece G)),
        PairwiseEdgeDisj (f_c.map Prod.snd ++ r_c) ∧
        edgeUnion (f_c.map Prod.snd ++ r_c) =
          {e ∈ G.edgeSet | ∀ z ∈ e, ∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c} ∧
        (∀ P ∈ f_c.map Prod.snd ++ r_c, ∀ z ∈ P.walk.support,
          ∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
        f_c.length ≤ 1 ∧
        (∀ p ∈ f_c, G.Adj v p.1 ∧ Even (G.degree p.1) ∧ p.2.fst = p.1 ∧ ¬ G.Adj v p.2.snd ∧
          endCount (f_c.map Prod.snd ++ r_c) p.1 = 3 ∧
          (∃ hpv : p.1 ≠ v, H.connectedComponentMk ⟨p.1, hpv⟩ = c) ∧
          ((G.neighborFinset v).filter (fun w =>
            ∃ hwv : w ≠ v, H.connectedComponentMk ⟨w, hwv⟩ = c)).card ≤ 2) ∧
        (∀ w : V, ∀ hwv : w ≠ v, H.connectedComponentMk ⟨w, hwv⟩ = c →
          (∀ p ∈ f_c, p.1 ≠ w) →
          (G.Adj v w → Even (G.degree w) → endCount (f_c.map Prod.snd ++ r_c) w = 1) ∧
          (G.Adj v w → Odd (G.degree w) →
            endCount (f_c.map Prod.snd ++ r_c) w = 0 ∨ endCount (f_c.map Prod.snd ++ r_c) w = 2) ∧
          (¬ G.Adj v w → Odd (G.degree w) → endCount (f_c.map Prod.snd ++ r_c) w = 1) ∧
          (¬ G.Adj v w → Even (G.degree w) →
            endCount (f_c.map Prod.snd ++ r_c) w = 0 ∨ endCount (f_c.map Prod.snd ++ r_c) w = 2)) ∧
        (∀ z : V, (∀ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ ≠ c) →
          endCount (f_c.map Prod.snd ++ r_c) z = 0) ∧
        2 * (B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
            ¬ G.Adj v z ∧ endCount (f_c.map Prod.snd ++ r_c) z = 2)).card + f_c.length ≤
          (B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
            ¬ G.Adj v z)).card := by
    intro c
    let Vc := {w : {z : V // z ≠ v} // H.connectedComponentMk w = c}
    let Hc := H.induce {w : {z : V // z ≠ v} | H.connectedComponentMk w = c}
    obtain ⟨L_c, fo, hdec, hodd_c, hev_c, hbud_c, hfo⟩ :=
      rule2_component_decomp hconn v hB₀ c (hcomp c)
    -- Split `L_c` into `(f_c, r_c)` depending on `fo`!
    have hsplit : ∃ (f_c : List (V × PathPiece G)) (r_c : List (PathPiece G)),
        (f_c.map Prod.snd ++ r_c).Perm (L_c.map liftCompPiece) ∧
        f_c.length = (if fo.isSome then 1 else 0) ∧
        (∀ p ∈ f_c, ∃ q : Vc × PathPiece Hc, fo = some q ∧ p.1 = q.1.1.1 ∧ p.2 = liftCompPiece q.2) := by
      cases hfo_eq : fo with
      | none => exact ⟨[], L_c.map liftCompPiece, List.Perm.refl _, rfl, fun _ h => nomatch h⟩
      | some q =>
        have hq := hfo q hfo_eq
        obtain ⟨A, B, hLc_eq⟩ := List.append_of_mem hq.2.2.1
        refine ⟨[(q.1.1.1, liftCompPiece q.2)], (A ++ B).map liftCompPiece, ?_, rfl, ?_⟩
        · rw [hLc_eq, List.map_append, List.map_cons, List.map_append]
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          exact (List.perm_middle (l₁ := A.map liftCompPiece) (a := liftCompPiece q.2)
            (l₂ := B.map liftCompPiece)).symm
        · intro p hp
          rcases List.mem_singleton.mp hp with rfl
          exact ⟨q, rfl, rfl, rfl⟩
    obtain ⟨f_c, r_c, hperm_c, hflen, hfmem⟩ := hsplit
    let L_lift := L_c.map liftCompPiece
    have hf_inj : Function.Injective (fun x : Vc => x.1.1) := fun _ _ h => Subtype.ext (Subtype.ext h)
    have hdisj_lift : PairwiseEdgeDisj L_lift := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine hdec.1.imp_of_mem ?_
      intro P Q _ _ hPQ
      rw [liftCompPiece_edgeSet, liftCompPiece_edgeSet, Set.disjoint_left]
      rintro e ⟨e1, he1, rfl⟩ ⟨e2, he2, heq⟩
      have he12 : e1 = e2 := Sym2.map.injective hf_inj heq.symm
      exact Set.disjoint_left.mp hPQ he1 (he12 ▸ he2)
    have hunion_lift : edgeUnion L_lift =
        {e ∈ G.edgeSet | ∀ z ∈ e, ∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c} := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [L_lift, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_map, Set.mem_ofPred_eq,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, he⟩
        rw [liftCompPiece_edgeSet] at he
        rcases he with ⟨e', he', heq⟩
        induction e' using Sym2.ind with | _ p q =>
        have hpq : G.Adj p.1.1 q.1.1 := P.walk.toSubgraph.edgeSet_subset he'
        have hpair : s(p.1.1, q.1.1) = s(a, b) := heq
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hpq, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact ⟨p.1.2, p.2⟩
          · exact ⟨q.1.2, q.2⟩
        · refine ⟨hpq.symm, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact ⟨q.1.2, q.2⟩
          · exact ⟨p.1.2, p.2⟩
      · rintro ⟨hab, hall_c⟩
        obtain ⟨hav, hac⟩ := hall_c a (Sym2.mem_mk_left a b)
        obtain ⟨hbv, hbc⟩ := hall_c b (Sym2.mem_mk_right a b)
        have hHc_e : s(⟨⟨a, hav⟩, hac⟩, ⟨⟨b, hbv⟩, hbc⟩) ∈ edgeUnion L_c := by
          rw [hdec.2]; exact hab
        rcases Set.mem_iUnion₂.mp hHc_e with ⟨P, hP, heP⟩
        refine ⟨liftCompPiece P, ⟨P, hP, rfl⟩, ?_⟩
        rw [liftCompPiece_edgeSet]
        exact ⟨s(⟨⟨a, hav⟩, hac⟩, ⟨⟨b, hbv⟩, hbc⟩), heP, rfl⟩
    have hend_in : ∀ x : Vc, endCount L_lift x.1.1 = endCount L_c x := by
      intro x
      simp only [L_lift, endCount, List.countP_map]
      congr 1; funext P
      simp only [Function.comp_apply, liftCompPiece]
      by_cases h : x = P.fst ∨ x = P.snd
      · have h' : x.1.1 = P.fst.1.1 ∨ x.1.1 = P.snd.1.1 :=
          h.imp (congrArg (fun y : Vc => y.1.1)) (congrArg (fun y : Vc => y.1.1))
        simp [h, h']
      · have h' : ¬ (x.1.1 = P.fst.1.1 ∨ x.1.1 = P.snd.1.1) := by
          rintro (h1 | h2); exact h (Or.inl (hf_inj h1)); exact h (Or.inr (hf_inj h2))
        simp [h, h']
    have hend_out : ∀ z : V, (∀ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ ≠ c) →
        endCount L_lift z = 0 := by
      intro z hz
      rw [endCount, List.countP_eq_zero]
      intro P hP
      rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
      simp only [liftCompPiece]
      intro h
      rcases of_decide_eq_true h with h1 | h2
      · subst h1; exact hz Q.fst.1.2 Q.fst.2
      · subst h2; exact hz Q.snd.1.2 Q.snd.2
    have hdeg_c := del_comp_degree_eq v c
    have hflen_le1 : f_c.length ≤ 1 := by
      rw [hflen]; split_ifs <;> omega
    refine ⟨f_c, r_c,
      pairwiseEdgeDisj_of_perm hperm_c.symm hdisj_lift,
      (edgeUnion_of_perm hperm_c).trans hunion_lift,
      ?_, hflen_le1, ?_, ?_, ?_, ?_⟩
    · intro P hP z hz
      have hP' : P ∈ L_lift := hperm_c.subset hP
      rcases List.mem_map.mp hP' with ⟨Q, _, rfl⟩
      rcases (liftCompPiece_mem_support Q z).mp hz with ⟨x, _, rfl⟩
      exact ⟨x.1.2, x.2⟩
    · intro p hp
      obtain ⟨q, hfo_eq, hp1, hp2⟩ := hfmem p hp
      have hq := hfo q hfo_eq
      refine ⟨hp1 ▸ hq.1, hp1 ▸ hq.2.1, ?_, ?_, ?_, ⟨hp1 ▸ q.1.1.2, by convert q.1.2⟩, ?_⟩
      · rw [hp2, hp1]; exact congrArg (fun x : Vc => x.1.1) hq.2.2.2.1
      · rw [hp2]; exact hq.2.2.2.2.1
      · rw [endCount_of_perm hperm_c, hp1, hend_in q.1]; exact hq.2.2.2.2.2.1
      · have hmap : ((Finset.univ : Finset Vc).filter (fun x => G.Adj v x.1.1)).image (fun x => x.1.1) =
            (G.neighborFinset v).filter (fun w => ∃ hwv : w ≠ v, H.connectedComponentMk ⟨w, hwv⟩ = c) := by
          ext w
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
          constructor
          · rintro ⟨x, hxv, rfl⟩; exact ⟨hxv, x.1.2, x.2⟩
          · rintro ⟨hwv_adj, hwv, hwc⟩; exact ⟨⟨⟨w, hwv⟩, hwc⟩, hwv_adj, rfl⟩
        rw [← hmap, Finset.card_image_of_injective _ hf_inj]
        exact hq.2.2.2.2.2.2
    · intro w hwv hwc hnotf
      let x : Vc := ⟨⟨w, hwv⟩, hwc⟩
      rw [endCount_of_perm hperm_c, show w = x.1.1 from rfl, hend_in x]
      have hd : Hc.degree x + (if G.Adj v x.1.1 then 1 else 0) = G.degree x.1.1 := hdeg_c x
      have hnot_fo : ¬ (∃ q, fo = some q ∧ q.1 = x) := by
        rintro ⟨q, hfo_eq, hqx⟩
        have hlen1 : f_c.length = 1 := by rw [hflen, hfo_eq]; rfl
        obtain ⟨p, hp_eq⟩ := List.length_eq_one_iff.mp hlen1
        have hp_mem : p ∈ f_c := hp_eq ▸ List.mem_cons_self
        obtain ⟨q', hfo_eq', hp1, _⟩ := hfmem p hp_mem
        have hqq' : q = q' := Option.some.inj (hfo_eq.symm.trans hfo_eq')
        exact hnotf p hp_mem (hp1.trans (by rw [← hqq', hqx]))
      refine ⟨fun hadj hev => ?_, fun hadj hodd => ?_, fun hnadj hodd => ?_, fun hnadj hev => ?_⟩
      · rw [if_pos hadj] at hd
        have hpos : 0 < G.degree x.1.1 := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G x.1.1 v).mpr hadj.symm⟩
        have hodd_c' : Odd (Hc.degree x) := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
        exact hodd_c x hnot_fo hodd_c'
      · rw [if_pos hadj] at hd
        have hev_c' : Even (Hc.degree x) := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
        exact hev_c x hev_c'
      · rw [if_neg hnadj] at hd
        exact hodd_c x hnot_fo (by rw [show Hc.degree x = G.degree x.1.1 by omega]; exact hodd)
      · rw [if_neg hnadj] at hd
        exact hev_c x (by rw [show Hc.degree x = G.degree x.1.1 by omega]; exact hev)
    · intro z hz
      rw [endCount_of_perm hperm_c]
      exact hend_out z hz
    · -- Budget on component `c`
      have hB_img : (Finset.univ.filter (fun x : Vc => x.1.1 ∈ B₀ ∧ ¬ G.Adj v x.1.1)).image (fun x => x.1.1) =
          B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧ ¬ G.Adj v z) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, ⟨hB, hn⟩, rfl⟩; exact ⟨hB, ⟨x.1.2, x.2⟩, hn⟩
        · rintro ⟨hB, ⟨hzv, hzc⟩, hn⟩; exact ⟨⟨⟨z, hzv⟩, hzc⟩, ⟨hB, hn⟩, rfl⟩
      have hS_img : ((Finset.univ.filter (fun x : Vc => x.1.1 ∈ B₀ ∧ ¬ G.Adj v x.1.1)).filter
            (fun x => endCount L_c x = 2)).image (fun x => x.1.1) =
          B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
            ¬ G.Adj v z ∧ endCount (f_c.map Prod.snd ++ r_c) z = 2) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, ⟨⟨hB, hn⟩, h2⟩, rfl⟩
          exact ⟨hB, ⟨x.1.2, x.2⟩, hn, by rw [endCount_of_perm hperm_c, hend_in x]; exact h2⟩
        · rintro ⟨hB, ⟨hzv, hzc⟩, hn, h2⟩
          refine ⟨⟨⟨z, hzv⟩, hzc⟩, ⟨⟨hB, hn⟩, ?_⟩, rfl⟩
          rw [endCount_of_perm hperm_c, show z = (⟨⟨z, hzv⟩, hzc⟩ : Vc).1.1 from rfl, hend_in] at h2
          exact h2
      have hBc_eq : (B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧ ¬ G.Adj v z)).card =
          (Finset.univ.filter (fun x : Vc => x.1.1 ∈ B₀ ∧ ¬ G.Adj v x.1.1)).card := by
        rw [← hB_img, Finset.card_image_of_injective _ hf_inj]
      have hSc_eq : (B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
            ¬ G.Adj v z ∧ endCount (f_c.map Prod.snd ++ r_c) z = 2)).card =
          ((Finset.univ.filter (fun x : Vc => x.1.1 ∈ B₀ ∧ ¬ G.Adj v x.1.1)).filter
            (fun x => endCount L_c x = 2)).card :=
        (congrArg Finset.card hS_img.symm).trans (Finset.card_image_of_injective _ hf_inj)
      rw [hBc_eq, hSc_eq, hflen]
      exact hbud_c
  choose f_comp r_comp hdisj_c hunion_c hsupp_c hflen_c hfo_c hmid_c hout_c hbud_c using hchoice
  let comps : List H.ConnectedComponent := (Finset.univ : Finset H.ConnectedComponent).toList
  have hcomps_nodup : comps.Nodup := Finset.nodup_toList _
  have hcomps_mem : ∀ c : H.ConnectedComponent, c ∈ comps := fun c => Finset.mem_toList.mpr (Finset.mem_univ c)
  let forced := comps.flatMap f_comp
  let L_rem := comps.flatMap r_comp
  -- `forced.map Prod.snd ++ L_rem` is a permutation of `comps.flatMap (fun c => (f_comp c).map Prod.snd ++ r_comp c)`!
  have hperm_all : ∀ cs : List H.ConnectedComponent,
      ((cs.flatMap f_comp).map Prod.snd ++ cs.flatMap r_comp).Perm
        (cs.flatMap (fun c => (f_comp c).map Prod.snd ++ r_comp c)) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.append_assoc]
      have h1 : ((f_comp c).map Prod.snd ++ ((rest.flatMap f_comp).map Prod.snd ++ (r_comp c ++ rest.flatMap r_comp))).Perm
          ((f_comp c).map Prod.snd ++ (r_comp c ++ ((rest.flatMap f_comp).map Prod.snd ++ rest.flatMap r_comp))) :=
        List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
      exact h1.trans (List.Perm.append_left _ (List.Perm.append_left _ ih))
  have hperm_H := hperm_all comps
  let L_flat := comps.flatMap (fun c => (f_comp c).map Prod.snd ++ r_comp c)
  have hdisj_flat : PairwiseEdgeDisj L_flat := by
    have haux : ∀ cs : List H.ConnectedComponent, cs.Nodup →
        PairwiseEdgeDisj (cs.flatMap (fun c => (f_comp c).map Prod.snd ++ r_comp c)) := by
      intro cs hnd
      induction cs with
      | nil => simp [PairwiseEdgeDisj]
      | cons c rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, PairwiseEdgeDisj, List.pairwise_append]
        refine ⟨hdisj_c c, ih hnd.2, ?_⟩
        intro P hP Q hQ
        rcases List.mem_flatMap.mp hQ with ⟨c', hc', hQc'⟩
        have hcc' : c ≠ c' := fun h => hnd.1 (h ▸ hc')
        rw [Set.disjoint_left]
        intro e heP heQ
        have he1 : e ∈ edgeUnion ((f_comp c).map Prod.snd ++ r_comp c) :=
          Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
        have he2 : e ∈ edgeUnion ((f_comp c').map Prod.snd ++ r_comp c') :=
          Set.mem_iUnion₂.mpr ⟨Q, hQc', heQ⟩
        rw [hunion_c c] at he1
        rw [hunion_c c'] at he2
        induction e using Sym2.ind with | _ a b =>
        obtain ⟨hav, hac⟩ := he1.2 a (Sym2.mem_mk_left a b)
        obtain ⟨_, hac'⟩ := he2.2 a (Sym2.mem_mk_left a b)
        exact hcc' (hac.symm.trans hac')
    exact haux comps hcomps_nodup
  have hunion_flat : edgeUnion L_flat = {e ∈ G.edgeSet | v ∉ e} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [L_flat, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_flatMap,
      Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨P, ⟨c, _, hPc⟩, heP⟩
      have he : s(a, b) ∈ edgeUnion ((f_comp c).map Prod.snd ++ r_comp c) :=
        Set.mem_iUnion₂.mpr ⟨P, hPc, heP⟩
      rw [hunion_c c] at he
      refine ⟨he.1, fun hv => ?_⟩
      obtain ⟨hvv, _⟩ := he.2 v hv
      exact hvv rfl
    · rintro ⟨hab, hnv⟩
      have hav : a ≠ v := fun h => hnv (h ▸ Sym2.mem_mk_left a b)
      have hbv : b ≠ v := fun h => hnv (h ▸ Sym2.mem_mk_right a b)
      let c := H.connectedComponentMk ⟨a, hav⟩
      have hbc : H.connectedComponentMk ⟨b, hbv⟩ = c :=
        (ConnectedComponent.sound (Adj.reachable (show H.Adj ⟨a, hav⟩ ⟨b, hbv⟩ from hab))).symm
      have he_c : s(a, b) ∈ edgeUnion ((f_comp c).map Prod.snd ++ r_comp c) := by
        rw [hunion_c c]
        refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact ⟨hav, rfl⟩
        · exact ⟨hbv, hbc⟩
      rcases Set.mem_iUnion₂.mp he_c with ⟨P, hP, heP⟩
      exact ⟨P, ⟨c, hcomps_mem c, hP⟩, heP⟩
  have hend_flat : ∀ (z : V) (hzv : z ≠ v),
      endCount L_flat z =
        endCount ((f_comp (H.connectedComponentMk ⟨z, hzv⟩)).map Prod.snd ++
          r_comp (H.connectedComponentMk ⟨z, hzv⟩)) z := by
    intro z hzv
    let c₀ := H.connectedComponentMk ⟨z, hzv⟩
    have haux : ∀ cs : List H.ConnectedComponent, cs.Nodup →
        endCount (cs.flatMap (fun c => (f_comp c).map Prod.snd ++ r_comp c)) z =
          if c₀ ∈ cs then endCount ((f_comp c₀).map Prod.snd ++ r_comp c₀) z else 0 := by
      intro cs hnd
      induction cs with
      | nil => simp
      | cons c rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, endCount_append, ih hnd.2]
        by_cases hcc0 : c = c₀
        · subst hcc0
          rw [if_pos List.mem_cons_self, if_neg hnd.1, Nat.add_zero]
        · have hzero : endCount ((f_comp c).map Prod.snd ++ r_comp c) z = 0 :=
            hout_c c z (fun _ => Ne.symm hcc0)
          rw [hzero, Nat.zero_add]
          by_cases hm : c₀ ∈ rest
          · rw [if_pos (List.mem_cons_of_mem c hm), if_pos hm]
          · rw [if_neg hm, if_neg (by intro h; rcases List.mem_cons.mp h with h1 | h2; exact hcc0 h1.symm; exact hm h2)]
    have h1 := haux comps hcomps_nodup
    rw [if_pos (hcomps_mem c₀)] at h1
    exact h1
  have hforced_nodup : (forced.map Prod.fst).Nodup := by
    have haux : ∀ cs : List H.ConnectedComponent, cs.Nodup →
        ((cs.flatMap f_comp).map Prod.fst).Nodup := by
      intro cs hnd
      induction cs with
      | nil => simp
      | cons c rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨?_, ih hnd.2, ?_⟩
        · have hlen := hflen_c c
          cases hf_eq : f_comp c with
          | nil => simp
          | cons a t =>
            rw [hf_eq] at hlen
            cases t with
            | nil => simp
            | cons _ _ => simp at hlen
        · intro x hx y hy hxy
          subst hxy
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hy with ⟨q, hq, hqp⟩
          rcases List.mem_flatMap.mp hq with ⟨c', hc', hqc'⟩
          obtain ⟨hpv, hpc⟩ := (hfo_c c p hp).2.2.2.2.2.1
          obtain ⟨hqv, hqc⟩ := (hfo_c c' q hqc').2.2.2.2.2.1
          have heq : (⟨p.1, hpv⟩ : {z : V // z ≠ v}) = ⟨q.1, hqv⟩ := Subtype.ext hqp.symm
          have hcc' : c = c' := hpc.symm.trans (by rw [heq]; exact hqc)
          exact hnd.1 (hcc' ▸ hc')
    exact haux comps hcomps_nodup
  -- Assemble all conclusions for `L_H = forced.map Prod.snd ++ L_rem`!
  refine ⟨forced, L_rem,
    pairwiseEdgeDisj_of_perm hperm_H.symm hdisj_flat,
    (edgeUnion_of_perm hperm_H).trans hunion_flat,
    ?_, ?_, hforced_nodup, ?_, ?_, ?_, ?_⟩
  · intro P hP hvP
    have hP' : P ∈ L_flat := hperm_H.subset hP
    rcases List.mem_flatMap.mp hP' with ⟨c, _, hPc⟩
    obtain ⟨hvv, _⟩ := hsupp_c c P hPc v hvP
    exact hvv rfl
  · intro P hP
    have hP' : P ∈ L_flat := hperm_H.subset hP
    rcases List.mem_flatMap.mp hP' with ⟨c, _, hPc⟩
    exact ⟨c, hsupp_c c P hPc⟩
  · intro p hp
    rcases List.mem_flatMap.mp hp with ⟨c, _, hpc⟩
    have h := hfo_c c p hpc
    obtain ⟨hpv, hpc_eq⟩ := h.2.2.2.2.2.1
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, hpv, ?_⟩
    · rw [endCount_of_perm hperm_H, hend_flat p.1 hpv]
      convert h.2.2.2.2.1
    · convert h.2.2.2.2.2.2
  · intro w hw hnotf
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
    have hwv : w ≠ v := hvw.ne.symm
    let c := H.connectedComponentMk ⟨w, hwv⟩
    have hnot_fc : ∀ p ∈ f_comp c, p.1 ≠ w := fun p hp hpw =>
      hnotf (List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨c, hcomps_mem c, hp⟩, hpw⟩)
    have hm := hmid_c c w hwv rfl hnot_fc
    rw [endCount_of_perm hperm_H, hend_flat w hwv]
    exact ⟨hm.1 hvw, hm.2.1 hvw⟩
  · intro z hzv hnvz
    let c := H.connectedComponentMk ⟨z, hzv⟩
    have hnot_fc : ∀ p ∈ f_comp c, p.1 ≠ z := fun p hp hpz =>
      hnvz (hpz ▸ (hfo_c c p hp).1)
    have hm := hmid_c c z hzv rfl hnot_fc
    rw [endCount_of_perm hperm_H, hend_flat z hzv]
    exact ⟨hm.2.2.1 hnvz, hm.2.2.2 hnvz⟩
  · -- Global far-budget = sum over all components `c`!
    have hsum_ineq :
        ∑ c : H.ConnectedComponent,
          (2 * (B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
              ¬ G.Adj v z ∧ endCount ((f_comp c).map Prod.snd ++ r_comp c) z = 2)).card +
            (f_comp c).length) ≤
        ∑ c : H.ConnectedComponent,
          (B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
            ¬ G.Adj v z)).card :=
      Finset.sum_le_sum (fun c _ => hbud_c c)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ineq
    have hflen_sum : forced.length = ∑ c : H.ConnectedComponent, (f_comp c).length := by
      simp only [forced, List.length_flatMap, comps]
      rw [Finset.sum_eq_multiset_sum]
      change (Finset.univ.toList.map (fun c => (f_comp c).length)).sum = _
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    have hB_part : (B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z)).card =
        ∑ c : H.ConnectedComponent,
          (B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
            ¬ G.Adj v z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext z
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hB, hzv, hn⟩ => ⟨H.connectedComponentMk ⟨z, hzv⟩, hB, ⟨hzv, rfl⟩, hn⟩,
          fun ⟨_, hB, ⟨hzv, _⟩, hn⟩ => ⟨hB, hzv, hn⟩⟩
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨_, ⟨hzv, h1⟩, _⟩ := Finset.mem_filter.mp hz1
        obtain ⟨_, ⟨_, h2⟩, _⟩ := Finset.mem_filter.mp hz2
        exact hne (h1.symm.trans h2)
    have hS_part : (B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧
          endCount (forced.map Prod.snd ++ L_rem) z = 2)).card =
        ∑ c : H.ConnectedComponent,
          (B₀.filter (fun z => (∃ hzv : z ≠ v, H.connectedComponentMk ⟨z, hzv⟩ = c) ∧
            ¬ G.Adj v z ∧ endCount ((f_comp c).map Prod.snd ++ r_comp c) z = 2)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext z
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hB, hzv, hn, h2⟩
          rw [endCount_of_perm hperm_H, hend_flat z hzv] at h2
          exact ⟨H.connectedComponentMk ⟨z, hzv⟩, hB, ⟨hzv, rfl⟩, hn, h2⟩
        · rintro ⟨c, hB, ⟨hzv, hzc⟩, hn, h2⟩
          refine ⟨hB, hzv, hn, ?_⟩
          rw [endCount_of_perm hperm_H, hend_flat z hzv]
          convert h2
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨_, ⟨hzv, h1⟩, _, _⟩ := Finset.mem_filter.mp hz1
        obtain ⟨_, ⟨_, h2⟩, _, _⟩ := Finset.mem_filter.mp hz2
        exact hne (h1.symm.trans h2)
    rw [hB_part, hS_part, hflen_sum]
    exact hsum_ineq

/-- Helper: extract 1 distinct piece from `L` for a vertex `w` with `endCount L w ≥ 1`
(already proved as `extract_ending_at`), plus a 2-piece extraction when `endCount L w = 2`. -/
private lemma exists_ending_not_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {w : V} (h2 : 2 ≤ endCount L w) (Q : PathPiece G) (L' : List (PathPiece G))
    (hperm : L.Perm (Q :: L')) :
    ∃ (P : PathPiece G) (rest : List (PathPiece G)),
      (P.fst = w ∨ P.snd = w) ∧ L'.Perm (P :: rest) := by
  have heq := endCount_of_perm hperm w
  rw [endCount_cons] at heq
  have hpos : 0 < endCount L' w := by split_ifs at heq <;> omega
  exact extract_ending_at hpos

/-- Helper: among 3 distinct vertices `x₁, x₂, x₃` each with `endCount L = 1`, we can pick 2 of
them assigned to 2 DISTINCT pieces of `L` (`L ~ P₁ :: P₂ :: rest`)! -/
private lemma pick_two_of_three_ec1 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {x₁ x₂ x₃ : V}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (he1 : endCount L x₁ = 1) (he2 : endCount L x₂ = 1) (he3 : endCount L x₃ = 1) :
    ∃ (a b : V) (P₁ P₂ : PathPiece G) (rest : List (PathPiece G)),
      a ∈ ({x₁, x₂, x₃} : Finset V) ∧ b ∈ ({x₁, x₂, x₃} : Finset V) ∧ a ≠ b ∧
      (P₁.fst = a ∨ P₁.snd = a) ∧ (P₂.fst = b ∨ P₂.snd = b) ∧
      L.Perm (P₁ :: P₂ :: rest) := by
  obtain ⟨P₁, rest₁, hP1_end, hperm1⟩ := extract_ending_at (by omega : 0 < endCount L x₁)
  -- `P₁` has only 2 endpoints, one of which is `x₁`; so `P₁` cannot also have BOTH `x₂` and `x₃` as endpoints!
  by_cases h2_on : x₂ = P₁.fst ∨ x₂ = P₁.snd
  · -- Then `x₃` CANNOT be an endpoint of `P₁`!
    have h3_not : ¬ (x₃ = P₁.fst ∨ x₃ = P₁.snd) := by
      rcases hP1_end with h1 | h1 <;> rcases h2_on with h2 | h2 <;>
        rintro (h3 | h3) <;> grind
    have he3' : endCount rest₁ x₃ = 1 := by
      have h := endCount_of_perm hperm1 x₃
      rw [endCount_cons, if_neg h3_not] at h; omega
    obtain ⟨P₂, rest₂, hP2_end, hperm2⟩ := extract_ending_at (by omega : 0 < endCount rest₁ x₃)
    exact ⟨x₁, x₃, P₁, P₂, rest₂, by simp, by simp, h13, hP1_end, hP2_end,
      hperm1.trans (List.Perm.cons P₁ hperm2)⟩
  · have he2' : endCount rest₁ x₂ = 1 := by
      have h := endCount_of_perm hperm1 x₂
      rw [endCount_cons, if_neg h2_on] at h; omega
    obtain ⟨P₂, rest₂, hP2_end, hperm2⟩ := extract_ending_at (by omega : 0 < endCount rest₁ x₂)
    exact ⟨x₁, x₂, P₁, P₂, rest₂, by simp, by simp, h12, hP1_end, hP2_end,
      hperm1.trans (List.Perm.cons P₁ hperm2)⟩

/-- **Lemma 2.3 (`rule2_hall_matching`):**
Pure finite matching lemma on `L_rem` for `o2` (`|o2| ≤ 2`, each `ec = 2`) and `in_b` (disjoint from
`o2`, each `ec = 1`, `|o2| + |in_b| ≤ 4`): ALWAYS finds `eb_sub ⊆ in_b` with `2 * eb_sub.card ≥ in_b.card`,
`o2.card + eb_sub.card ≤ 3`, and a list `chosen_rem : List (V × PathPiece G)` pairing every
`w ∈ o2 ∪ eb_sub` with a distinct piece of `L_rem` (`L_rem ~ chosen_rem.map Prod.snd ++ L_unused`)! -/
private lemma rule2_hall_matching {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L_rem : List (PathPiece G))
    (o2 in_b : Finset V)
    (hdisj_sets : Disjoint o2 in_b)
    (ho2_le2 : o2.card ≤ 2)
    (hsum_le4 : o2.card + in_b.card ≤ 4)
    (ho2_ec : ∀ w ∈ o2, endCount L_rem w = 2)
    (hinb_ec : ∀ w ∈ in_b, endCount L_rem w = 1) :
    ∃ (eb_sub : Finset V) (chosen_rem : List (V × PathPiece G)) (L_unused : List (PathPiece G)),
      eb_sub ⊆ in_b ∧
      in_b.card ≤ 2 * eb_sub.card ∧
      o2.card + eb_sub.card ≤ 3 ∧
      (chosen_rem.map Prod.fst).Nodup ∧
      (chosen_rem.map Prod.fst).toFinset = o2 ∪ eb_sub ∧
      (∀ p ∈ chosen_rem, p.2.fst = p.1 ∨ p.2.snd = p.1) ∧
      L_rem.Perm (chosen_rem.map Prod.snd ++ L_unused) := by
  -- Helper to extract one vertex from `in_b` when `in_b.Nonempty`
  have hdisj_ne : ∀ {a b : V}, a ∈ o2 → b ∈ in_b → a ≠ b :=
    fun ha hb h => Finset.disjoint_left.mp hdisj_sets ha (h ▸ hb)
  -- Case split on `o2.card ∈ {0, 1, 2}`!
  have ho2_cases : o2.card = 0 ∨ o2.card = 1 ∨ o2.card = 2 := by omega
  rcases ho2_cases with ho0 | ho1 | ho2
  · -- Case `|o2| = 0` (`o2 = ∅`)
    have ho_emp : o2 = ∅ := Finset.card_eq_zero.mp ho0
    subst ho_emp
    by_cases h0 : in_b.card = 0
    · exact ⟨∅, [], L_rem, Finset.empty_subset _, by omega, by simp, by simp, by simp,
        fun _ h => absurd h List.not_mem_nil, List.Perm.refl _⟩
    · by_cases hle2 : in_b.card ≤ 2
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < in_b.card)
        obtain ⟨P, rest, hPend, hperm⟩ := extract_ending_at (by have := hinb_ec x hx; omega : 0 < endCount L_rem x)
        refine ⟨{x}, [(x, P)], rest, Finset.singleton_subset_iff.mpr hx, by simp; omega, by simp,
          by simp, by simp, ?_, by simpa using hperm⟩
        intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hPend
      · -- `in_b.card ∈ {3, 4}`: pick 3 distinct vertices from `in_b` and apply `pick_two_of_three_ec1`!
        obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < in_b.card)
        have hrem_pos : 0 < ((in_b.erase x₁).erase x₂).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hx₂⟩),
            Finset.card_erase_of_mem hx₁]; omega
        obtain ⟨x₃, hx₃m⟩ := Finset.card_pos.mp hrem_pos
        have h23 : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₃m).1.symm
        have h13 : x₁ ≠ x₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃m).2).1.symm
        have hx₃ : x₃ ∈ in_b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃m).2).2
        obtain ⟨a, b, P₁, P₂, rest, ha, hb, hab, hP1, hP2, hperm⟩ :=
          pick_two_of_three_ec1 h12 h13 h23 (hinb_ec x₁ hx₁) (hinb_ec x₂ hx₂) (hinb_ec x₃ hx₃)
        have ha_in : a ∈ in_b := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
        have hb_in : b ∈ in_b := by simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl | rfl <;> assumption
        refine ⟨{a, b}, [(a, P₁), (b, P₂)], rest,
          by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
          by rw [Finset.card_pair hab]; omega,
          by rw [Finset.card_pair hab]; simp,
          by simp [hab], by ext z; simp, ?_, by simpa using hperm⟩
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact hP1
        · rcases List.mem_singleton.mp hp' with rfl; exact hP2
  · -- Case `|o2| = 1` (`o2 = {y₀}`, `in_b.card ≤ 3`)
    obtain ⟨y₀, rfl⟩ := Finset.card_eq_one.mp ho1
    have hy0_ec : endCount L_rem y₀ = 2 := ho2_ec y₀ (Finset.mem_singleton_self y₀)
    by_cases h0 : in_b.card = 0
    · obtain ⟨P, rest, hPend, hperm⟩ := extract_ending_at (by omega : 0 < endCount L_rem y₀)
      refine ⟨∅, [(y₀, P)], rest, Finset.empty_subset _, by omega, by simp,
        by simp, by simp, ?_, by simpa using hperm⟩
      intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hPend
    · by_cases hle2 : in_b.card ≤ 2
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < in_b.card)
        have hxy : x ≠ y₀ := (hdisj_ne (Finset.mem_singleton_self y₀) hx).symm
        obtain ⟨P₁, rest₁, hP1, hperm1⟩ := extract_ending_at (by have := hinb_ec x hx; omega : 0 < endCount L_rem x)
        obtain ⟨P₂, rest₂, hP2, hperm2⟩ := exists_ending_not_eq (by omega : 2 ≤ endCount L_rem y₀) P₁ rest₁ hperm1
        refine ⟨{x}, [(x, P₁), (y₀, P₂)], rest₂, Finset.singleton_subset_iff.mpr hx,
          by simp; omega, by simp, by simp [hxy], by ext z; simp [or_comm], ?_,
          by simpa using hperm1.trans (List.Perm.cons P₁ hperm2)⟩
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact hP1
        · rcases List.mem_singleton.mp hp' with rfl; exact hP2
      · -- `in_b.card = 3` (`in_b = {x₁, x₂, x₃}`): pick 2 of `{x₁, x₂, x₃}` so at least 1 piece of `y₀` survives!
        have h3 : in_b.card = 3 := by simp at hsum_le4; omega
        obtain ⟨x₁, x₂, x₃, h12, h13, h23, hinb_eq⟩ := exists_three_of_card_eq_three h3
        have hx1 : x₁ ∈ in_b := hinb_eq ▸ by simp
        have hx2 : x₂ ∈ in_b := hinb_eq ▸ by simp
        have hx3 : x₃ ∈ in_b := hinb_eq ▸ by simp
        have hy1 : y₀ ≠ x₁ := hdisj_ne (Finset.mem_singleton_self y₀) hx1
        have hy2 : y₀ ≠ x₂ := hdisj_ne (Finset.mem_singleton_self y₀) hx2
        have hy3 : y₀ ≠ x₃ := hdisj_ne (Finset.mem_singleton_self y₀) hx3
        -- Extract `y₀`'s TWO distinct pieces `Q_A, Q_B` from `L_rem`!
        obtain ⟨Q_A, rA, hQA, hpA⟩ := extract_ending_at (by omega : 0 < endCount L_rem y₀)
        obtain ⟨Q_B, rAB, hQB, hpB⟩ := exists_ending_not_eq (by omega : 2 ≤ endCount L_rem y₀) Q_A rA hpA
        have hperm_y : L_rem.Perm (Q_A :: Q_B :: rAB) := hpA.trans (List.Perm.cons Q_A hpB)
        -- `Q_A` has at most 1 other endpoint (besides `y₀`), `Q_B` has at most 1 other endpoint (besides `y₀`).
        -- So AT LEAST ONE of `{x₁, x₂, x₃}` is NOT an endpoint of `Q_A` OR `Q_B` — i.e., its piece is in `rAB`!
        have hex_in_rAB : ∃ c ∈ ({x₁, x₂, x₃} : Finset V), 0 < endCount rAB c := by
          by_contra hnone; push Not at hnone
          have hzero : ∀ c ∈ ({x₁, x₂, x₃} : Finset V),
              (c = Q_A.fst ∨ c = Q_A.snd) ∨ (c = Q_B.fst ∨ c = Q_B.snd) := by
            intro c hc
            have h0 : endCount rAB c = 0 := Nat.eq_zero_of_le_zero (hnone c hc)
            have hec : endCount L_rem c = 1 := hinb_ec c (hinb_eq ▸ hc)
            have hp := endCount_of_perm hperm_y c
            rw [endCount_cons, endCount_cons, h0] at hp
            by_cases h1 : c = Q_A.fst ∨ c = Q_A.snd
            · exact Or.inl h1
            · by_cases h2 : c = Q_B.fst ∨ c = Q_B.snd
              · exact Or.inr h2
              · rw [if_neg h1, if_neg h2] at hp; omega
          -- Each of `Q_A` and `Q_B` has `y₀` as one endpoint, so each has only ONE other endpoint!
          have hsub : ({x₁, x₂, x₃} : Finset V) ⊆
              {if Q_A.fst = y₀ then Q_A.snd else Q_A.fst,
               if Q_B.fst = y₀ then Q_B.snd else Q_B.fst} := by
            intro c hc
            have hcy : c ≠ y₀ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl | rfl <;> exact Ne.symm ‹_›
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hzero c hc with (h1 | h1) | (h2 | h2)
            · left; split_ifs with hf
              · exact absurd (h1.trans hf) hcy
              · exact h1
            · left; split_ifs with hf
              · exact h1
              · rcases hQA with hq | hq
                · exact absurd hq hf
                · exact absurd (h1.trans hq) hcy
            · right; split_ifs with hf
              · exact absurd (h2.trans hf) hcy
              · exact h2
            · right; split_ifs with hf
              · exact h2
              · rcases hQB with hq | hq
                · exact absurd hq hf
                · exact absurd (h2.trans hq) hcy
          have hcard3 : ({x₁, x₂, x₃} : Finset V).card = 3 := by rw [← hinb_eq]; exact h3
          have hle2' := le_trans (Finset.card_le_card hsub) Finset.card_le_two
          omega
        obtain ⟨c, hc_mem, hc_pos⟩ := hex_in_rAB
        obtain ⟨P_c, rest_c, hPc_end, hperm_c⟩ := extract_ending_at hc_pos
        have hperm_full : L_rem.Perm (P_c :: Q_A :: Q_B :: rest_c) :=
          (hperm_y.trans (List.Perm.cons Q_A (List.Perm.cons Q_B hperm_c))).trans
            ((List.Perm.cons Q_A (List.Perm.swap P_c Q_B rest_c)).trans
              (List.Perm.swap P_c Q_A (Q_B :: rest_c)))
        -- Now let `{a, b}` be the OTHER two vertices of `{x₁, x₂, x₃} \ {c}`!
        have hrem2 : (({x₁, x₂, x₃} : Finset V).erase c).card = 2 := by
          rw [Finset.card_erase_of_mem hc_mem, ← hinb_eq, h3]
        obtain ⟨a, b, hab, hab_eq⟩ := exists_two_of_card_eq_two hrem2
        have ha_mem : a ∈ ({x₁, x₂, x₃} : Finset V) := (Finset.mem_erase.mp (hab_eq ▸ Finset.mem_insert_self a {b})).2
        have hac : a ≠ c := (Finset.mem_erase.mp (hab_eq ▸ Finset.mem_insert_self a {b})).1
        have hb_mem : b ∈ ({x₁, x₂, x₃} : Finset V) :=
          (Finset.mem_erase.mp (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
        have hbc : b ≠ c :=
          (Finset.mem_erase.mp (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
        -- `P_c` has `c` as one endpoint, so at most ONE of `{a, b}` can be the other endpoint of `P_c`!
        have hpick_ab : ∃ d ∈ ({a, b} : Finset V), ¬ (d = P_c.fst ∨ d = P_c.snd) := by
          by_cases haP : a = P_c.fst ∨ a = P_c.snd
          · refine ⟨b, by simp, ?_⟩
            rcases hPc_end with hc1 | hc1 <;> rcases haP with ha1 | ha1 <;> rintro (hb1 | hb1) <;> grind
          · exact ⟨a, by simp, haP⟩
        obtain ⟨d, hd_ab, hd_notPc⟩ := hpick_ab
        have hd_mem : d ∈ in_b := by
          rw [hinb_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hd_ab
          rcases hd_ab with rfl | rfl <;> assumption
        have hdc : d ≠ c := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd_ab
          rcases hd_ab with rfl | rfl <;> assumption
        have hdy : d ≠ y₀ := (hdisj_ne (Finset.mem_singleton_self y₀) hd_mem).symm
        have hcy : c ≠ y₀ := (hdisj_ne (Finset.mem_singleton_self y₀) (hinb_eq ▸ hc_mem)).symm
        -- Since `d` is NOT an endpoint of `P_c`, `d`'s unique piece is in `Q_A :: Q_B :: rest_c`!
        have hd_pos : 0 < endCount (Q_A :: Q_B :: rest_c) d := by
          have hp := endCount_of_perm hperm_full d
          rw [endCount_cons, if_neg hd_notPc] at hp
          have := hinb_ec d hd_mem; omega
        -- Either `d` is an endpoint of `Q_A` (then assign `Q_A` to `d` and `Q_B` to `y₀`!),
        -- or `d` is an endpoint of `Q_B` (assign `Q_B` to `d` and `Q_A` to `y₀`!),
        -- or `d` ends a piece in `rest_c` (assign that piece to `d` and `Q_A` to `y₀`!).
        by_cases hdQA : d = Q_A.fst ∨ d = Q_A.snd
        · refine ⟨{c, d}, [(c, P_c), (d, Q_A), (y₀, Q_B)], rest_c,
            by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hinb_eq ▸ hc_mem; exact hd_mem,
            by rw [Finset.card_pair hdc.symm]; omega,
            by rw [Finset.card_pair hdc.symm]; simp,
            by simp [hdc.symm, hcy, hdy],
            ?_, ?_, by simpa using hperm_full⟩
          · ext z
            simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
              fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hPc_end
            · rcases List.mem_cons.mp hp' with rfl | hp''
              · exact hdQA.imp Eq.symm Eq.symm
              · rcases List.mem_singleton.mp hp'' with rfl; exact hQB
        · by_cases hdQB : d = Q_B.fst ∨ d = Q_B.snd
          · refine ⟨{c, d}, [(c, P_c), (d, Q_B), (y₀, Q_A)], rest_c,
              by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hinb_eq ▸ hc_mem; exact hd_mem,
              by rw [Finset.card_pair hdc.symm]; omega,
              by rw [Finset.card_pair hdc.symm]; simp,
              by simp [hdc.symm, hcy, hdy],
              ?_, ?_, by simpa using hperm_full.trans (List.Perm.cons P_c (List.Perm.swap Q_B Q_A rest_c))⟩
            · ext z
              simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hPc_end
              · rcases List.mem_cons.mp hp' with rfl | hp''
                · exact hdQB.imp Eq.symm Eq.symm
                · rcases List.mem_singleton.mp hp'' with rfl; exact hQA
          · have hd_rest : 0 < endCount rest_c d := by
              rw [endCount_cons, if_neg hdQA, endCount_cons, if_neg hdQB] at hd_pos; omega
            obtain ⟨P_d, rest_d, hPd_end, hperm_d⟩ := extract_ending_at hd_rest
            have hperm_fin : L_rem.Perm (P_c :: P_d :: Q_A :: Q_B :: rest_d) :=
              (hperm_full.trans (List.Perm.cons P_c (List.Perm.cons Q_A (List.Perm.cons Q_B hperm_d)))).trans
                (List.Perm.cons P_c ((List.Perm.cons Q_A (List.Perm.swap P_d Q_B rest_d)).trans
                  (List.Perm.swap P_d Q_A (Q_B :: rest_d))))
            refine ⟨{c, d}, [(c, P_c), (d, P_d), (y₀, Q_A)], Q_B :: rest_d,
              by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hinb_eq ▸ hc_mem; exact hd_mem,
              by rw [Finset.card_pair hdc.symm]; omega,
              by rw [Finset.card_pair hdc.symm]; simp,
              by simp [hdc.symm, hcy, hdy],
              ?_, ?_, by simpa using hperm_fin⟩
            · ext z
              simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hPc_end
              · rcases List.mem_cons.mp hp' with rfl | hp''
                · exact hPd_end
                · rcases List.mem_singleton.mp hp'' with rfl; exact hQA
  · -- Case `|o2| = 2` (`o2 = {y₀, y₁}`, `in_b.card ≤ 2`)
    obtain ⟨y₀, y₁, hy01, rfl⟩ := exists_two_of_card_eq_two ho2
    have hy0_ec : endCount L_rem y₀ = 2 := ho2_ec y₀ (by simp)
    have hy1_ec : endCount L_rem y₁ = 2 := ho2_ec y₁ (by simp)
    by_cases h0 : in_b.card = 0
    · obtain ⟨P₀, r₀, hP0, hp0⟩ := extract_ending_at (by omega : 0 < endCount L_rem y₀)
      obtain ⟨P₁, r₁, hP1, hp1⟩ := exists_ending_not_eq (by omega : 2 ≤ endCount L_rem y₁) P₀ r₀ hp0
      refine ⟨∅, [(y₀, P₀), (y₁, P₁)], r₁, Finset.empty_subset _, by omega,
        by rw [Finset.card_pair hy01]; simp,
        by simp [hy01], by ext z; simp, ?_,
        by simpa using hp0.trans (List.Perm.cons P₀ hp1)⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hP0
      · rcases List.mem_singleton.mp hp' with rfl; exact hP1
    · -- `in_b.card ∈ {1, 2}`: pick ONE vertex `x ∈ in_b`!
      have hle2 : in_b.card ≤ 2 := by rw [Finset.card_pair hy01] at hsum_le4; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < in_b.card)
      have hxy0 : x ≠ y₀ := (hdisj_ne (by simp) hx).symm
      have hxy1 : x ≠ y₁ := (hdisj_ne (by simp) hx).symm
      obtain ⟨P_x, r_x, hPx, hpx⟩ := extract_ending_at (by have := hinb_ec x hx; omega : 0 < endCount L_rem x)
      -- `P_x` has `x` as one endpoint, so `P_x` CANNOT have BOTH `y₀` and `y₁` as endpoints!
      -- WLOG `P_x` avoids `y₁` (or avoids `y₀`), so that vertex STILL has `ec = 2` in `r_x` while the other has `ec ≥ 1`!
      by_cases hy0_on : y₀ = P_x.fst ∨ y₀ = P_x.snd
      · -- Then `y₁` is NOT an endpoint of `P_x`, so `endCount r_x y₁ = 2` and `endCount r_x y₀ = 1`!
        have hy1_not : ¬ (y₁ = P_x.fst ∨ y₁ = P_x.snd) := by
          rcases hPx with hx1 | hx1 <;> rcases hy0_on with hy | hy <;> rintro (h | h) <;> grind
        have he0 : endCount r_x y₀ = 1 := by
          have h := endCount_of_perm hpx y₀; rw [endCount_cons, if_pos hy0_on] at h; omega
        have he1 : endCount r_x y₁ = 2 := by
          have h := endCount_of_perm hpx y₁; rw [endCount_cons, if_neg hy1_not] at h; omega
        obtain ⟨P₀, r₀, hP0, hp0⟩ := extract_ending_at (by omega : 0 < endCount r_x y₀)
        obtain ⟨P₁, r₁, hP1, hp1⟩ := exists_ending_not_eq (by omega : 2 ≤ endCount r_x y₁) P₀ r₀ hp0
        refine ⟨{x}, [(x, P_x), (y₀, P₀), (y₁, P₁)], r₁, Finset.singleton_subset_iff.mpr hx,
          by simp; omega, by rw [Finset.card_pair hy01]; simp,
          by simp [hxy0, hxy1, hy01], ?_, ?_,
          by simpa using hpx.trans (List.Perm.cons P_x (hp0.trans (List.Perm.cons P₀ hp1)))⟩
        · ext z
          simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
            fun h => by rcases h with (rfl | rfl) | rfl <;> simp⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hPx
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · exact hP0
            · rcases List.mem_singleton.mp hp'' with rfl; exact hP1
      · -- `y₀` is NOT an endpoint of `P_x`, so `endCount r_x y₀ = 2` and `endCount r_x y₁ ≥ 1`!
        have he0 : endCount r_x y₀ = 2 := by
          have h := endCount_of_perm hpx y₀; rw [endCount_cons, if_neg hy0_on] at h; omega
        have he1 : 1 ≤ endCount r_x y₁ := by
          have h := endCount_of_perm hpx y₁; rw [endCount_cons] at h; split_ifs at h <;> omega
        obtain ⟨P₁, r₁, hP1, hp1⟩ := extract_ending_at (by omega : 0 < endCount r_x y₁)
        obtain ⟨P₀, r₀, hP0, hp0⟩ := exists_ending_not_eq (by omega : 2 ≤ endCount r_x y₀) P₁ r₁ hp1
        refine ⟨{x}, [(x, P_x), (y₁, P₁), (y₀, P₀)], r₀, Finset.singleton_subset_iff.mpr hx,
          by simp; omega, by rw [Finset.card_pair hy01]; simp,
          by simp [hxy1, hxy0, hy01.symm], ?_, ?_,
          by simpa using hpx.trans (List.Perm.cons P_x (hp1.trans (List.Perm.cons P₁ hp0)))⟩
        · ext z
          simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
            fun h => by rcases h with (rfl | rfl) | rfl <;> simp⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hPx
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · exact hP1
            · rcases List.mem_singleton.mp hp'' with rfl; exact hP0

/-- Helper: build a 2-edge path `a → v → b` in `G`. -/
private def twoEdgePiece {V : Type*} {G : SimpleGraph V} {a v b : V}
    (hav : G.Adj a v) (hvb : G.Adj v b) (hab : a ≠ b) : PathPiece G :=
  let w : G.Walk a b := Walk.cons hav (Walk.cons hvb Walk.nil)
  have hp : w.IsPath := by rw [Walk.isPath_def]; simp [w, hav.ne, hab, hvb.ne]
  ⟨a, b, w, hp, hab⟩

private lemma twoEdgePiece_edgeSet {V : Type*} {G : SimpleGraph V} {a v b : V}
    (hav : G.Adj a v) (hvb : G.Adj v b) (hab : a ≠ b) :
    (twoEdgePiece hav hvb hab).walk.toSubgraph.edgeSet = {s(a, v), s(v, b)} := by
  ext e
  simp only [twoEdgePiece, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Helper: build a 1-edge path `v → b` in `G`. -/
private def oneEdgePiece {V : Type*} {G : SimpleGraph V} {v b : V} (hvb : G.Adj v b) : PathPiece G :=
  let w : G.Walk v b := Walk.cons hvb Walk.nil
  have hp : w.IsPath := by rw [Walk.isPath_def]; simp [w, hvb.ne]
  ⟨v, b, w, hp, hvb.ne⟩

private lemma oneEdgePiece_edgeSet {V : Type*} {G : SimpleGraph V} {v b : V} (hvb : G.Adj v b) :
    (oneEdgePiece hvb).walk.toSubgraph.edgeSet = {s(v, b)} := by
  ext e
  simp only [oneEdgePiece, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]

/-- **Lemma 2.4 (`rule2_glue_at_v`):**
Glues the 4 edges incident to a degree-4 vertex `v` onto `L_H ~ chosen.map Prod.snd ++ L_unused`
for ALL `chosen.length ∈ {0, 1, 2, 3, 4}`, yielding a valid path-list decomposition `L` of `G` with:
- `endCount L v = if chosen.length = 0 then 0 else 2`,
- `w ∈ chosen.map Prod.fst ⇒ endCount L w + 1 = endCount L_H w`,
- `w ∈ N(v) \ chosen.map Prod.fst ⇒ endCount L w = endCount L_H w + 1`,
- `z ∉ insert v (N(v)) ⇒ endCount L z = endCount L_H z`! -/
private lemma rule2_glue_at_v {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdeg_v : G.degree v = 4)
    {L_H L_unused : List (PathPiece G)}
    (hdisj_H : PairwiseEdgeDisj L_H)
    (hunion_H : edgeUnion L_H = {e ∈ G.edgeSet | v ∉ e})
    (hnotv_H : ∀ P ∈ L_H, v ∉ P.walk.support)
    (chosen : List (V × PathPiece G))
    (hchosen_nd : (chosen.map Prod.fst).Nodup)
    (hchosen_sub : ∀ p ∈ chosen, p.1 ∈ G.neighborFinset v)
    (hchosen_end : ∀ p ∈ chosen, p.2.fst = p.1 ∨ p.2.snd = p.1)
    (hperm : L_H.Perm (chosen.map Prod.snd ++ L_unused))
    (hcase3 : chosen.length = 3 → ∀ x₁ ∈ G.neighborFinset v, x₁ ∉ chosen.map Prod.fst →
      L_H.countP (fun P => decide (x₁ ∈ P.walk.support)) ≤ 2)
    (hcase4 : chosen.length = 4 → ∃ p ∈ chosen, ∃ q ∈ chosen, p ≠ q ∧
      ∀ z, z ∈ p.2.walk.support → z ∉ q.2.walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L v = (if chosen.length = 0 then 0 else 2) ∧
      (∀ w ∈ G.neighborFinset v,
        if w ∈ chosen.map Prod.fst then endCount L w + 1 = endCount L_H w
        else endCount L w = endCount L_H w + 1) ∧
      (∀ z : V, z ≠ v → ¬ G.Adj v z → endCount L z = endCount L_H z) := by
  have hNv_card : (G.neighborFinset v).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdeg_v]
  have hlen_le4 : chosen.length ≤ 4 := by
    have hsub : (chosen.map Prod.fst).toFinset ⊆ G.neighborFinset v := by
      intro w hw
      rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨p, hp, rfl⟩
      exact hchosen_sub p hp
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hchosen_nd, List.length_map, hNv_card] at h1
    exact h1
  have hdisj_split : PairwiseEdgeDisj (chosen.map Prod.snd ++ L_unused) :=
    pairwiseEdgeDisj_of_perm hperm hdisj_H
  have hunion_split : edgeUnion (chosen.map Prod.snd ++ L_unused) = {e ∈ G.edgeSet | v ∉ e} :=
    (edgeUnion_of_perm hperm.symm).trans hunion_H
  have hnotv_split : ∀ P ∈ chosen.map Prod.snd ++ L_unused, v ∉ P.walk.support :=
    fun P hP => hnotv_H P (hperm.symm.subset hP)
  -- Helper: any edge `s(v, w)` is NOT in `edgeUnion (chosen.map Prod.snd ++ L_unused)`!
  have hnot_v_edge : ∀ w : V, ∀ P ∈ chosen.map Prod.snd ++ L_unused, s(v, w) ∉ P.walk.toSubgraph.edgeSet := by
    intro w P hP he
    have hun : s(v, w) ∈ edgeUnion (chosen.map Prod.snd ++ L_unused) := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
    rw [hunion_split] at hun
    exact hun.2 (Sym2.mem_mk_left v w)
  have hnot_v_edge' : ∀ w : V, ∀ P ∈ chosen.map Prod.snd ++ L_unused, s(w, v) ∉ P.walk.toSubgraph.edgeSet := by
    intro w P hP; rw [Sym2.eq_swap]; exact hnot_v_edge w P hP
  -- Helper: union of all 4 incident edges of `v` with `{e ∈ G.edgeSet | v ∉ e}` is `G.edgeSet`!
  have hunion_4 : ∀ {r₀ r₁ r₂ r₃ : V}, G.neighborFinset v = {r₀, r₁, r₂, r₃} →
      ({s(v, r₀), s(v, r₁), s(v, r₂), s(v, r₃)} : Set (Sym2 V)) ∪ {e ∈ G.edgeSet | v ∉ e} = G.edgeSet := by
    intro r₀ r₁ r₂ r₃ hN
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ((h | h | h | h) | ⟨he, _⟩)
      · have h0 : G.Adj v r₀ := (mem_neighborFinset G v r₀).mp (hN ▸ by simp)
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h0; exact h0.symm
      · have h1 : G.Adj v r₁ := (mem_neighborFinset G v r₁).mp (hN ▸ by simp)
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact h1.symm
      · have h2 : G.Adj v r₂ := (mem_neighborFinset G v r₂).mp (hN ▸ by simp)
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2; exact h2.symm
      · have h3 : G.Adj v r₃ := (mem_neighborFinset G v r₃).mp (hN ▸ by simp)
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h3; exact h3.symm
      · exact he
    · intro hab
      by_cases hv : v ∈ s(a, b)
      · left
        rcases Sym2.mem_iff.mp hv with ha | hb
        · rw [← ha] at hab ⊢
          have hb_in : b ∈ ({r₀, r₁, r₂, r₃} : Finset V) := hN ▸ (mem_neighborFinset G v b).mpr hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
          rcases hb_in with rfl | rfl | rfl | rfl <;> simp
        · rw [← hb] at hab ⊢
          have ha_in : a ∈ ({r₀, r₁, r₂, r₃} : Finset V) := hN ▸ (mem_neighborFinset G v a).mpr hab.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      · exact Or.inr ⟨hab, hv⟩
  -- Helper: `s(v, a) ≠ s(v, b)` for `a ≠ b`.
  have hve_ne : ∀ {a b : V}, a ≠ b → s(v, a) ≠ s(v, b) := by
    intro a b hab h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact hab h2
    · exact hab (h2.trans h1)
  -- Case split on `chosen.length ∈ {0, 1, 2, 3, 4}`!
  match hlen : chosen with
  | [] =>
    -- `a_cnt = 0`: split `N(v)` into 4 distinct vertices `{r₀, r₁, r₂, r₃}`!
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
    have hc3 : ((G.neighborFinset v).erase r₀).card = 3 := by
      rw [Finset.card_erase_of_mem hr₀, hNv_card]
    obtain ⟨r₁, r₂, r₃, h12, h13, h23, hS3⟩ := exists_three_of_card_eq_three hc3
    have hr1_m : r₁ ∈ (G.neighborFinset v).erase r₀ := hS3 ▸ by simp
    have hr2_m : r₂ ∈ (G.neighborFinset v).erase r₀ := hS3 ▸ by simp
    have hr3_m : r₃ ∈ (G.neighborFinset v).erase r₀ := hS3 ▸ by simp
    have h01 : r₀ ≠ r₁ := (Finset.mem_erase.mp hr1_m).1.symm
    have h02 : r₀ ≠ r₂ := (Finset.mem_erase.mp hr2_m).1.symm
    have h03 : r₀ ≠ r₃ := (Finset.mem_erase.mp hr3_m).1.symm
    have hN : G.neighborFinset v = {r₀, r₁, r₂, r₃} := by
      rw [← Finset.insert_erase hr₀, hS3]
    have ha0 : G.Adj v r₀ := (mem_neighborFinset G v r₀).mp (hN ▸ by simp)
    have ha1 : G.Adj v r₁ := (mem_neighborFinset G v r₁).mp (hN ▸ by simp)
    have ha2 : G.Adj v r₂ := (mem_neighborFinset G v r₂).mp (hN ▸ by simp)
    have ha3 : G.Adj v r₃ := (mem_neighborFinset G v r₃).mp (hN ▸ by simp)
    let Q₁ := twoEdgePiece ha0.symm ha1 h01
    let Q₂ := twoEdgePiece ha2.symm ha3 h23
    let L := Q₁ :: Q₂ :: L_unused
    have hE1 : Q₁.walk.toSubgraph.edgeSet = {s(v, r₀), s(v, r₁)} := by
      rw [twoEdgePiece_edgeSet, Sym2.eq_swap (a := r₀) (b := v)]
    have hE2 : Q₂.walk.toSubgraph.edgeSet = {s(v, r₂), s(v, r₃)} := by
      rw [twoEdgePiece_edgeSet, Sym2.eq_swap (a := r₂) (b := v)]
    have hdisj12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
      rw [hE1, hE2, Set.disjoint_left]; intro e h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hve_ne h02 h
      · exact hve_ne h03 h
      · exact hve_ne h12 h
      · exact hve_ne h13 h
    have hdisj_L : PairwiseEdgeDisj L := by
      simp only [List.map_nil, List.nil_append] at hdisj_split
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun P hP => ?_, fun P hP => ?_, hdisj_split⟩
      · rcases List.mem_cons.mp hP with rfl | hPu
        · exact hdisj12
        · rw [hE1, Set.disjoint_left]; rintro e (rfl | rfl) he
          · exact hnot_v_edge r₀ P (by simp [hPu]) he
          · exact hnot_v_edge r₁ P (by simp [hPu]) he
      · rw [hE2, Set.disjoint_left]; rintro e (rfl | rfl) he
        · exact hnot_v_edge r₂ P (by simp [hP]) he
        · exact hnot_v_edge r₃ P (by simp [hP]) he
    have hunion_L : edgeUnion L = G.edgeSet := by
      have hu : edgeUnion L = (Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet) ∪ edgeUnion L_unused := by
        ext e
        simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_union]
        constructor
        · rintro ⟨R, rfl | rfl | hRu, he⟩
          · exact Or.inl (Or.inl he)
          · exact Or.inl (Or.inr he)
          · exact Or.inr ⟨R, hRu, he⟩
        · rintro ((h1 | h2) | ⟨R, hRu, he⟩)
          · exact ⟨Q₁, Or.inl rfl, h1⟩
          · exact ⟨Q₂, Or.inr (Or.inl rfl), h2⟩
          · exact ⟨R, Or.inr (Or.inr hRu), he⟩
      rw [hu, hE1, hE2]
      simp only [List.map_nil, List.nil_append] at hunion_split
      rw [hunion_split]
      have hset : ({s(v, r₀), s(v, r₁)} : Set (Sym2 V)) ∪ {s(v, r₂), s(v, r₃)} =
          {s(v, r₀), s(v, r₁), s(v, r₂), s(v, r₃)} := by
        ext e
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl) | (rfl | rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      rw [hset]; exact hunion_4 hN
    have hLu_end : ∀ z, endCount L_unused z = endCount L_H z := fun z => by
      have := endCount_of_perm hperm z; simp at this; exact this.symm
    refine ⟨L, ⟨hdisj_L, hunion_L⟩, ?_, ?_, ?_⟩
    · have hv0 : endCount L_H v = 0 := by
        rw [endCount, List.countP_eq_zero]; intro P hP
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun h => hnotv_H P hP (h ▸ P.walk.start_mem_support),
          fun h => hnotv_H P hP (h ▸ P.walk.end_mem_support)⟩
      rw [endCount_cons_add, endCount_cons_add, hLu_end v, hv0]
      simp [Q₁, Q₂, twoEdgePiece, ha0.ne.symm, ha1.ne.symm, ha2.ne.symm, ha3.ne.symm]
    · intro w hw
      simp only [List.map_nil, List.not_mem_nil, ↓reduceIte]
      rw [endCount_cons_add, endCount_cons_add, hLu_end w]
      rw [hN] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · simp [Q₁, Q₂, twoEdgePiece, h01.symm, h02.symm, h03.symm]; omega
      · simp [Q₁, Q₂, twoEdgePiece, h01, h12.symm, h13.symm]; omega
      · simp [Q₁, Q₂, twoEdgePiece, h02, h12, h23.symm]; omega
      · simp [Q₁, Q₂, twoEdgePiece, h03, h13, h23]; omega
    · intro z _ hnvz
      rw [endCount_cons_add, endCount_cons_add, hLu_end z]
      have hne0 : r₀ ≠ z := fun h => hnvz (h ▸ ha0)
      have hne1 : r₁ ≠ z := fun h => hnvz (h ▸ ha1)
      have hne2 : r₂ ≠ z := fun h => hnvz (h ▸ ha2)
      have hne3 : r₃ ≠ z := fun h => hnvz (h ▸ ha3)
      simp [Q₁, Q₂, twoEdgePiece, hne0, hne1, hne2, hne3]
  | [(w₁, P₁)] =>
    -- `a_cnt = 1`: extend `P₁` by `w₁ → v`, add `(r₀ → v → r₁)` and `(v → r₂)`!
    have hw1_in : w₁ ∈ G.neighborFinset v := hchosen_sub (w₁, P₁) (by simp)
    have hc3 : ((G.neighborFinset v).erase w₁).card = 3 := by
      rw [Finset.card_erase_of_mem hw1_in, hNv_card]
    obtain ⟨r₀, r₁, r₂, h01, h02, h12, hS3⟩ := exists_three_of_card_eq_three hc3
    have hr0_m : r₀ ∈ (G.neighborFinset v).erase w₁ := hS3 ▸ by simp
    have hr1_m : r₁ ∈ (G.neighborFinset v).erase w₁ := hS3 ▸ by simp
    have hr2_m : r₂ ∈ (G.neighborFinset v).erase w₁ := hS3 ▸ by simp
    have hw0 : w₁ ≠ r₀ := (Finset.mem_erase.mp hr0_m).1.symm
    have hw1r : w₁ ≠ r₁ := (Finset.mem_erase.mp hr1_m).1.symm
    have hw2 : w₁ ≠ r₂ := (Finset.mem_erase.mp hr2_m).1.symm
    have hN : G.neighborFinset v = {w₁, r₀, r₁, r₂} := by
      rw [← Finset.insert_erase hw1_in, hS3]
    have haw : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (hN ▸ by simp)
    have ha0 : G.Adj v r₀ := (mem_neighborFinset G v r₀).mp (hN ▸ by simp)
    have ha1 : G.Adj v r₁ := (mem_neighborFinset G v r₁).mp (hN ▸ by simp)
    have ha2 : G.Adj v r₂ := (mem_neighborFinset G v r₂).mp (hN ▸ by simp)
    have hP1_end : P₁.fst = w₁ ∨ P₁.snd = w₁ := hchosen_end (w₁, P₁) (by simp)
    have hP1_notv : v ∉ P₁.walk.support := hnotv_split P₁ (by simp)
    let P₁' := extendPieceAt P₁ hP1_end hP1_notv haw.symm
    let Q₁ := twoEdgePiece ha0.symm ha1 h01
    let Q₂ := oneEdgePiece ha2
    let L := P₁' :: Q₁ :: Q₂ :: L_unused
    have hEP1 : P₁'.walk.toSubgraph.edgeSet = insert s(v, w₁) P₁.walk.toSubgraph.edgeSet := by
      rw [extendPieceAt_edgeSet, Sym2.eq_swap]
    have hEQ1 : Q₁.walk.toSubgraph.edgeSet = {s(v, r₀), s(v, r₁)} := by
      rw [twoEdgePiece_edgeSet, Sym2.eq_swap (a := r₀) (b := v)]
    have hEQ2 : Q₂.walk.toSubgraph.edgeSet = {s(v, r₂)} := oneEdgePiece_edgeSet ha2
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hdisj_split
    have hP1_disj_u := (List.pairwise_cons.mp hdisj_split).1
    have hu_disj : PairwiseEdgeDisj L_unused := (List.pairwise_cons.mp hdisj_split).2
    have hdisj_L : PairwiseEdgeDisj L := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, hu_disj⟩
      · rcases List.mem_cons.mp hP with rfl | hP'
        · rw [hEP1, hEQ1, Set.disjoint_left]; rintro e (rfl | heP1) (h | h)
          · exact hve_ne hw0 h
          · exact hve_ne hw1r h
          · exact hnot_v_edge r₀ P₁ (by simp) (h ▸ heP1)
          · exact hnot_v_edge r₁ P₁ (by simp) (h ▸ heP1)
        · rcases List.mem_cons.mp hP' with rfl | hPu
          · rw [hEP1, hEQ2, Set.disjoint_left]; rintro e (rfl | heP1) h
            · exact hve_ne hw2 h
            · exact hnot_v_edge r₂ P₁ (by simp) (h ▸ heP1)
          · rw [hEP1, Set.disjoint_insert_left]
            exact ⟨hnot_v_edge w₁ P (by simp [hPu]), hP1_disj_u P hPu⟩
      · rcases List.mem_cons.mp hP with rfl | hPu
        · rw [hEQ1, hEQ2, Set.disjoint_left]; rintro e (rfl | rfl) h
          · exact hve_ne h02 h
          · exact hve_ne h12 h
        · rw [hEQ1, Set.disjoint_left]; rintro e (rfl | rfl) he
          · exact hnot_v_edge r₀ P (by simp [hPu]) he
          · exact hnot_v_edge r₁ P (by simp [hPu]) he
      · rw [hEQ2, Set.disjoint_singleton_left]; exact hnot_v_edge r₂ P (by simp [hP])
    have hunion_L : edgeUnion L = G.edgeSet := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hunion_split
      have h1 : edgeUnion L = {s(v, w₁), s(v, r₀), s(v, r₁), s(v, r₂)} ∪ edgeUnion (P₁ :: L_unused) := by
        ext e
        simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨R, rfl | rfl | rfl | hRu, he⟩
          · rw [hEP1] at he; rcases he with rfl | he1
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨P₁, Or.inl rfl, he1⟩
          · rw [hEQ1] at he; rcases he with rfl | rfl
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · rw [hEQ2] at he; exact Or.inl (Or.inr (Or.inr (Or.inr he)))
          · exact Or.inr ⟨R, Or.inr hRu, he⟩
        · rintro ((rfl | rfl | rfl | rfl) | ⟨R, rfl | hRu, he⟩)
          · exact ⟨P₁', Or.inl rfl, by rw [hEP1]; exact Set.mem_insert _ _⟩
          · exact ⟨Q₁, Or.inr (Or.inl rfl), by rw [hEQ1]; exact Set.mem_insert _ _⟩
          · exact ⟨Q₁, Or.inr (Or.inl rfl), by rw [hEQ1]; exact Or.inr rfl⟩
          · exact ⟨Q₂, Or.inr (Or.inr (Or.inl rfl)), by rw [hEQ2]; exact rfl⟩
          · exact ⟨P₁', Or.inl rfl, by rw [hEP1]; exact Set.mem_insert_of_mem _ he⟩
          · exact ⟨R, Or.inr (Or.inr (Or.inr hRu)), he⟩
      rw [h1, hunion_split]; exact hunion_4 hN
    have hend_rel : ∀ z : V, endCount L z + (if z = w₁ then 1 else 0) =
        endCount L_H z + (if z = v then 2 else 0) +
          (if z = r₀ then 1 else 0) + (if z = r₁ then 1 else 0) + (if z = r₂ then 1 else 0) := by
      intro z
      have hH_e : endCount L_H z = ((if P₁.fst = z then 1 else 0) + (if P₁.snd = z then 1 else 0)) +
          endCount L_unused z := by
        rw [endCount_of_perm hperm]; simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        exact endCount_cons_add P₁ L_unused z
      have hL_e : endCount L z =
          ((if P₁'.fst = z then 1 else 0) + (if P₁'.snd = z then 1 else 0)) +
          ((if r₀ = z then 1 else 0) + (if r₁ = z then 1 else 0)) +
          ((if v = z then 1 else 0) + (if r₂ = z then 1 else 0)) + endCount L_unused z := by
        simp only [L, endCount_cons_add, Q₁, Q₂, twoEdgePiece, oneEdgePiece]; omega
      have hc := extendPieceAt_endContrib P₁ hP1_end hP1_notv haw.symm z
      dsimp only [P₁'] at hL_e
      have hsw : ∀ a : V, (if a = z then 1 else 0) = (if z = a then 1 else 0) := fun a => by
        by_cases h : a = z; rw [if_pos h, if_pos h.symm]; rw [if_neg h, if_neg (Ne.symm h)]
      have h2v : (if z = v then 2 else 0) = (if z = v then 1 else 0) + (if z = v then 1 else 0) := by
        split_ifs <;> omega
      rw [hsw r₀, hsw r₁, hsw v, hsw r₂] at hL_e
      rw [h2v]
      omega
    refine ⟨L, ⟨hdisj_L, hunion_L⟩, ?_, ?_, ?_⟩
    · have hv0 : endCount L_H v = 0 := by
        rw [endCount, List.countP_eq_zero]; intro P hP
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun h => hnotv_H P hP (h ▸ P.walk.start_mem_support),
          fun h => hnotv_H P hP (h ▸ P.walk.end_mem_support)⟩
      have h := hend_rel v
      change endCount L v = 2
      simp only [eq_self, haw.ne, ha0.ne, ha1.ne, ha2.ne, ↓reduceIte, hv0] at h; omega
    · intro w hw
      have h := hend_rel w
      rw [hN] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, eq_self, ↓reduceIte,
          haw.ne.symm, hw0, hw1r, hw2] at h ⊢; omega
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, eq_self, hw0.symm, ↓reduceIte,
          ha0.ne.symm, h01, h02] at h ⊢; omega
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, eq_self, hw1r.symm, ↓reduceIte,
          ha1.ne.symm, h01.symm, h12] at h ⊢; omega
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, eq_self, hw2.symm, ↓reduceIte,
          ha2.ne.symm, h02.symm, h12.symm] at h ⊢; omega
    · intro z hzv hnvz
      have h := hend_rel z
      have hne_w : z ≠ w₁ := fun h1 => hnvz (h1 ▸ haw)
      have hne_0 : z ≠ r₀ := fun h1 => hnvz (h1 ▸ ha0)
      have hne_1 : z ≠ r₁ := fun h1 => hnvz (h1 ▸ ha1)
      have hne_2 : z ≠ r₂ := fun h1 => hnvz (h1 ▸ ha2)
      simp only [hzv, hne_w, hne_0, hne_1, hne_2, ↓reduceIte] at h; omega
  | [(w₁, P₁), (w₂, P₂)] =>
    -- `a_cnt = 2`: extend `P₁, P₂` by `w₁ → v, w₂ → v`, add `(r₀ → v → r₁)`!
    have hw12 : w₁ ≠ w₂ := by simp at hchosen_nd; exact hchosen_nd
    have hw1_in : w₁ ∈ G.neighborFinset v := hchosen_sub (w₁, P₁) (by simp)
    have hw2_in : w₂ ∈ G.neighborFinset v := hchosen_sub (w₂, P₂) (by simp)
    have hc2 : (((G.neighborFinset v).erase w₁).erase w₂).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, hw2_in⟩),
        Finset.card_erase_of_mem hw1_in, hNv_card]
    obtain ⟨r₀, r₁, h01, hS2⟩ := exists_two_of_card_eq_two hc2
    have hr0_m : r₀ ∈ ((G.neighborFinset v).erase w₁).erase w₂ := hS2 ▸ by simp
    have hr1_m : r₁ ∈ ((G.neighborFinset v).erase w₁).erase w₂ := hS2 ▸ by simp
    have hw10 : w₁ ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr0_m).2).1.symm
    have hw20 : w₂ ≠ r₀ := (Finset.mem_erase.mp hr0_m).1.symm
    have hw11 : w₁ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1_m).2).1.symm
    have hw21 : w₂ ≠ r₁ := (Finset.mem_erase.mp hr1_m).1.symm
    have hN : G.neighborFinset v = {w₁, w₂, r₀, r₁} := by
      rw [← Finset.insert_erase hw1_in, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hw12.symm, hw2_in⟩), hS2]
    have haw1 : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (hN ▸ by simp)
    have haw2 : G.Adj v w₂ := (mem_neighborFinset G v w₂).mp (hN ▸ by simp)
    have ha0 : G.Adj v r₀ := (mem_neighborFinset G v r₀).mp (hN ▸ by simp)
    have ha1 : G.Adj v r₁ := (mem_neighborFinset G v r₁).mp (hN ▸ by simp)
    have hP1_end : P₁.fst = w₁ ∨ P₁.snd = w₁ := hchosen_end (w₁, P₁) (by simp)
    have hP2_end : P₂.fst = w₂ ∨ P₂.snd = w₂ := hchosen_end (w₂, P₂) (by simp)
    have hP1_notv : v ∉ P₁.walk.support := hnotv_split P₁ (by simp)
    have hP2_notv : v ∉ P₂.walk.support := hnotv_split P₂ (by simp)
    let P₁' := extendPieceAt P₁ hP1_end hP1_notv haw1.symm
    let P₂' := extendPieceAt P₂ hP2_end hP2_notv haw2.symm
    let Q₁ := twoEdgePiece ha0.symm ha1 h01
    let L := P₁' :: P₂' :: Q₁ :: L_unused
    have hEP1 : P₁'.walk.toSubgraph.edgeSet = insert s(v, w₁) P₁.walk.toSubgraph.edgeSet := by
      rw [extendPieceAt_edgeSet, Sym2.eq_swap]
    have hEP2 : P₂'.walk.toSubgraph.edgeSet = insert s(v, w₂) P₂.walk.toSubgraph.edgeSet := by
      rw [extendPieceAt_edgeSet, Sym2.eq_swap]
    have hEQ1 : Q₁.walk.toSubgraph.edgeSet = {s(v, r₀), s(v, r₁)} := by
      rw [twoEdgePiece_edgeSet, Sym2.eq_swap (a := r₀) (b := v)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hdisj_split
    have hd1 := List.pairwise_cons.mp hdisj_split
    have hd2 := List.pairwise_cons.mp hd1.2
    have hdisj_L : PairwiseEdgeDisj L := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, hd2.2⟩
      · rcases List.mem_cons.mp hP with rfl | hP'
        · rw [hEP1, hEP2, Set.disjoint_left]; rintro e (rfl | h1) (h2 | h2)
          · exact hve_ne hw12 h2
          · exact hnot_v_edge w₁ P₂ (by simp) h2
          · exact hnot_v_edge w₂ P₁ (by simp) (h2 ▸ h1)
          · exact Set.disjoint_left.mp (hd1.1 P₂ List.mem_cons_self) h1 h2
        · rcases List.mem_cons.mp hP' with rfl | hPu
          · rw [hEP1, hEQ1, Set.disjoint_left]; rintro e (rfl | h1) (h2 | h2)
            · exact hve_ne hw10 h2
            · exact hve_ne hw11 h2
            · exact hnot_v_edge r₀ P₁ (by simp) (h2 ▸ h1)
            · exact hnot_v_edge r₁ P₁ (by simp) (h2 ▸ h1)
          · rw [hEP1, Set.disjoint_insert_left]
            exact ⟨hnot_v_edge w₁ P (by simp [hPu]), hd1.1 P (List.mem_cons_of_mem P₂ hPu)⟩
      · rcases List.mem_cons.mp hP with rfl | hPu
        · rw [hEP2, hEQ1, Set.disjoint_left]; rintro e (rfl | h1) (h2 | h2)
          · exact hve_ne hw20 h2
          · exact hve_ne hw21 h2
          · exact hnot_v_edge r₀ P₂ (by simp) (h2 ▸ h1)
          · exact hnot_v_edge r₁ P₂ (by simp) (h2 ▸ h1)
        · rw [hEP2, Set.disjoint_insert_left]
          exact ⟨hnot_v_edge w₂ P (by simp [hPu]), hd2.1 P hPu⟩
      · rw [hEQ1, Set.disjoint_left]; rintro e (rfl | rfl) he
        · exact hnot_v_edge r₀ P (by simp [hP]) he
        · exact hnot_v_edge r₁ P (by simp [hP]) he
    have hunion_L : edgeUnion L = G.edgeSet := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hunion_split
      have h1 : edgeUnion L = {s(v, w₁), s(v, w₂), s(v, r₀), s(v, r₁)} ∪ edgeUnion (P₁ :: P₂ :: L_unused) := by
        ext e
        simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨R, rfl | rfl | rfl | hRu, he⟩
          · rw [hEP1] at he; rcases he with rfl | h; exact Or.inl (Or.inl rfl); exact Or.inr ⟨P₁, Or.inl rfl, h⟩
          · rw [hEP2] at he; rcases he with rfl | h; exact Or.inl (Or.inr (Or.inl rfl)); exact Or.inr ⟨P₂, Or.inr (Or.inl rfl), h⟩
          · rw [hEQ1] at he; rcases he with rfl | rfl; exact Or.inl (Or.inr (Or.inr (Or.inl rfl))); exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inr ⟨R, Or.inr (Or.inr hRu), he⟩
        · rintro ((rfl | rfl | rfl | rfl) | ⟨R, rfl | rfl | hRu, he⟩)
          · exact ⟨P₁', Or.inl rfl, by rw [hEP1]; exact Set.mem_insert _ _⟩
          · exact ⟨P₂', Or.inr (Or.inl rfl), by rw [hEP2]; exact Set.mem_insert _ _⟩
          · exact ⟨Q₁, Or.inr (Or.inr (Or.inl rfl)), by rw [hEQ1]; exact Set.mem_insert _ _⟩
          · exact ⟨Q₁, Or.inr (Or.inr (Or.inl rfl)), by rw [hEQ1]; exact Or.inr rfl⟩
          · exact ⟨P₁', Or.inl rfl, by rw [hEP1]; exact Set.mem_insert_of_mem _ he⟩
          · exact ⟨P₂', Or.inr (Or.inl rfl), by rw [hEP2]; exact Set.mem_insert_of_mem _ he⟩
          · exact ⟨R, Or.inr (Or.inr (Or.inr hRu)), he⟩
      rw [h1, hunion_split]; exact hunion_4 hN
    have hend_rel : ∀ z : V, endCount L z + (if z = w₁ then 1 else 0) + (if z = w₂ then 1 else 0) =
        endCount L_H z + (if z = v then 2 else 0) + (if z = r₀ then 1 else 0) + (if z = r₁ then 1 else 0) := by
      intro z
      have hH_e : endCount L_H z =
          ((if P₁.fst = z then 1 else 0) + (if P₁.snd = z then 1 else 0)) +
          ((if P₂.fst = z then 1 else 0) + (if P₂.snd = z then 1 else 0)) + endCount L_unused z := by
        rw [endCount_of_perm hperm]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, endCount_cons_add]
        omega
      have hL_e : endCount L z =
          ((if P₁'.fst = z then 1 else 0) + (if P₁'.snd = z then 1 else 0)) +
          ((if P₂'.fst = z then 1 else 0) + (if P₂'.snd = z then 1 else 0)) +
          ((if r₀ = z then 1 else 0) + (if r₁ = z then 1 else 0)) + endCount L_unused z := by
        simp only [L, endCount_cons_add, Q₁, twoEdgePiece]; omega
      have hc1 := extendPieceAt_endContrib P₁ hP1_end hP1_notv haw1.symm z
      have hc2 := extendPieceAt_endContrib P₂ hP2_end hP2_notv haw2.symm z
      dsimp only [P₁', P₂'] at hL_e
      have hsw : ∀ a : V, (if a = z then 1 else 0) = (if z = a then 1 else 0) := fun a => by
        by_cases h : a = z; rw [if_pos h, if_pos h.symm]; rw [if_neg h, if_neg (Ne.symm h)]
      have h2v : (if z = v then 2 else 0) = (if z = v then 1 else 0) + (if z = v then 1 else 0) := by
        split_ifs <;> omega
      rw [hsw r₀, hsw r₁] at hL_e
      rw [h2v]
      omega
    refine ⟨L, ⟨hdisj_L, hunion_L⟩, ?_, ?_, ?_⟩
    · have hv0 : endCount L_H v = 0 := by
        rw [endCount, List.countP_eq_zero]; intro P hP
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun h => hnotv_H P hP (h ▸ P.walk.start_mem_support),
          fun h => hnotv_H P hP (h ▸ P.walk.end_mem_support)⟩
      have h := hend_rel v
      change endCount L v = 2
      simp only [eq_self, haw1.ne, haw2.ne, ha0.ne, ha1.ne, ↓reduceIte, hv0] at h; omega
    · intro w hw
      have h := hend_rel w
      rw [hN] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · simp only [List.map_cons, List.map_nil, List.mem_cons, eq_self, true_or, ↓reduceIte,
          haw1.ne.symm, hw12, hw10, hw11] at h ⊢; omega
      · simp only [List.map_cons, List.map_nil, List.mem_cons, eq_self, true_or, false_or,
          ↓reduceIte, haw2.ne.symm, hw12.symm, hw20, hw21] at h ⊢; omega
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, eq_self, or_false,
          hw10.symm, hw20.symm, ↓reduceIte, ha0.ne.symm, h01] at h ⊢; omega
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, eq_self, or_false,
          hw11.symm, hw21.symm, ↓reduceIte, ha1.ne.symm, h01.symm] at h ⊢; omega
    · intro z hzv hnvz
      have h := hend_rel z
      have hne1 : z ≠ w₁ := fun h1 => hnvz (h1 ▸ haw1)
      have hne2 : z ≠ w₂ := fun h1 => hnvz (h1 ▸ haw2)
      have hne3 : z ≠ r₀ := fun h1 => hnvz (h1 ▸ ha0)
      have hne4 : z ≠ r₁ := fun h1 => hnvz (h1 ▸ ha1)
      simp only [hzv, hne1, hne2, hne3, hne4, ↓reduceIte] at h; omega
  | [(w₁, P₁), (w₂, P₂), (w₃, P₃)] =>
    -- `a_cnt = 3`: 1 remaining neighbor `x₁`, at least 1 of `P₁, P₂, P₃` avoids `x₁`!
    have hnd3 : w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ := by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hchosen_nd
      exact ⟨hchosen_nd.1.1, hchosen_nd.1.2, hchosen_nd.2⟩
    have hw1_in : w₁ ∈ G.neighborFinset v := hchosen_sub (w₁, P₁) (by simp)
    have hw2_in : w₂ ∈ G.neighborFinset v := hchosen_sub (w₂, P₂) (by simp)
    have hw3_in : w₃ ∈ G.neighborFinset v := hchosen_sub (w₃, P₃) (by simp)
    have hc1 : ((((G.neighborFinset v).erase w₁).erase w₂).erase w₃).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hnd3.2.2.symm, Finset.mem_erase.mpr ⟨hnd3.2.1.symm, hw3_in⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hnd3.1.symm, hw2_in⟩),
        Finset.card_erase_of_mem hw1_in, hNv_card]
    obtain ⟨x₁, hx1_eq⟩ := Finset.card_eq_one.mp hc1
    have hx1_m : x₁ ∈ (((G.neighborFinset v).erase w₁).erase w₂).erase w₃ := hx1_eq ▸ Finset.mem_singleton_self x₁
    have hx1_in : x₁ ∈ G.neighborFinset v := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx1_m).2).2).2
    have hx1w3 : x₁ ≠ w₃ := (Finset.mem_erase.mp hx1_m).1
    have hx1w2 : x₁ ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx1_m).2).1
    have hx1w1 : x₁ ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx1_m).2).2).1
    have hN : G.neighborFinset v = {w₁, w₂, w₃, x₁} := by
      rw [← Finset.insert_erase hw1_in,
        ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hnd3.1.symm, hw2_in⟩),
        ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hnd3.2.2.symm, Finset.mem_erase.mpr ⟨hnd3.2.1.symm, hw3_in⟩⟩),
        hx1_eq]
    have hx1_not : x₁ ∉ ([(w₁, P₁), (w₂, P₂), (w₃, P₃)] : List (V × PathPiece G)).map Prod.fst := by
      simp [hx1w1, hx1w2, hx1w3]
    have hcnt2 : L_H.countP (fun P => decide (x₁ ∈ P.walk.support)) ≤ 2 :=
      hcase3 rfl x₁ hx1_in hx1_not
    have hcnt2' : (P₁ :: P₂ :: P₃ :: L_unused).countP (fun P => decide (x₁ ∈ P.walk.support)) ≤ 2 := by
      have hp := hperm.countP_eq (fun P => decide (x₁ ∈ P.walk.support))
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hp
      omega
    -- Therefore at least ONE of `P₁, P₂, P₃` avoids `x₁`! Reorder `(a, Pa), (b, Pb), (c, Pc)` so `x₁ ∉ Pa.walk.support`!
    have hreorder : ∃ (a b c : V) (Pa Pb Pc : PathPiece G),
        [(a, Pa), (b, Pb), (c, Pc)].Perm [(w₁, P₁), (w₂, P₂), (w₃, P₃)] ∧
        x₁ ∉ Pa.walk.support := by
      by_cases h1 : x₁ ∈ P₁.walk.support
      · by_cases h2 : x₁ ∈ P₂.walk.support
        · by_cases h3 : x₁ ∈ P₃.walk.support
          · simp only [List.countP_cons, h1, h2, h3, decide_true, ↓reduceIte] at hcnt2'; omega
          · exact ⟨w₃, w₁, w₂, P₃, P₁, P₂,
              (List.Perm.swap (w₁, P₁) (w₃, P₃) [(w₂, P₂)]).trans
                (List.Perm.cons (w₁, P₁) (List.Perm.swap (w₂, P₂) (w₃, P₃) [])), h3⟩
        · exact ⟨w₂, w₁, w₃, P₂, P₁, P₃, List.Perm.swap (w₁, P₁) (w₂, P₂) [(w₃, P₃)], h2⟩
      · exact ⟨w₁, w₂, w₃, P₁, P₂, P₃, List.Perm.refl _, h1⟩
    obtain ⟨a, b, c, Pa, Pb, Pc, hperm3, hx1_notPa⟩ := hreorder
    have hperm_all : L_H.Perm (Pa :: Pb :: Pc :: L_unused) := by
      have h1 : ([(a, Pa), (b, Pb), (c, Pc)].map Prod.snd ++ L_unused).Perm
          (([(w₁, P₁), (w₂, P₂), (w₃, P₃)].map Prod.snd) ++ L_unused) :=
        (hperm3.map Prod.snd).append_right L_unused
      exact hperm.trans h1.symm
    have hnd_abc : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have hnd' := (hperm3.map Prod.fst).symm.nodup_iff.mp hchosen_nd
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd'
      exact ⟨hnd'.1.1, hnd'.1.2, hnd'.2⟩
    have hN_abc : G.neighborFinset v = {a, b, c, x₁} := by
      rw [hN]; ext z
      have hm := (hperm3.map Prod.fst).mem_iff (a := z)
      simp only [Finset.mem_insert, Finset.mem_singleton, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      constructor
      · rintro (h | h | h | h)
        · rcases hm.mpr (Or.inl h) with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · rcases hm.mpr (Or.inr (Or.inl h)) with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · rcases hm.mpr (Or.inr (Or.inr h)) with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · rcases hm.mp (Or.inl h) with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · rcases hm.mp (Or.inr (Or.inl h)) with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · rcases hm.mp (Or.inr (Or.inr h)) with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h))
    have ha_adj : G.Adj v a := (mem_neighborFinset G v a).mp (hN_abc ▸ by simp)
    have hb_adj : G.Adj v b := (mem_neighborFinset G v b).mp (hN_abc ▸ by simp)
    have hc_adj : G.Adj v c := (mem_neighborFinset G v c).mp (hN_abc ▸ by simp)
    have hx_adj : G.Adj v x₁ := (mem_neighborFinset G v x₁).mp (hN_abc ▸ by simp)
    have hx_ne : x₁ ≠ a ∧ x₁ ≠ b ∧ x₁ ≠ c := by
      have h1 : x₁ ∉ ([a, b, c] : List V) := fun h =>
        hx1_not ((hperm3.map Prod.fst).subset (by simpa using h))
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2⟩
    have hPa_end : Pa.fst = a ∨ Pa.snd = a := hchosen_end (a, Pa) (hperm3.subset (by simp))
    have hPb_end : Pb.fst = b ∨ Pb.snd = b := hchosen_end (b, Pb) (hperm3.subset (by simp))
    have hPc_end : Pc.fst = c ∨ Pc.snd = c := hchosen_end (c, Pc) (hperm3.subset (by simp))
    have hPa_notv : v ∉ Pa.walk.support := hnotv_H Pa (hperm_all.symm.subset (by simp))
    have hPb_notv : v ∉ Pb.walk.support := hnotv_H Pb (hperm_all.symm.subset (by simp))
    have hPc_notv : v ∉ Pc.walk.support := hnotv_H Pc (hperm_all.symm.subset (by simp))
    -- Extend `Pa` TWICE: `a → v → x₁`! Extend `Pb` by `b → v` and `Pc` by `c → v`!
    let Pa1 := extendPieceAt Pa hPa_end hPa_notv ha_adj.symm
    have hx1_notPa1 : x₁ ∉ Pa1.walk.support := by
      rw [extendPieceAt_mem_support]
      rintro (h | h)
      · exact hx_adj.ne.symm h
      · exact hx1_notPa h
    let Pa' := extendPieceAt Pa1 (w := v) (Or.inl (extendPieceAt_fst _ _ _ _)) hx1_notPa1 hx_adj
    let Pb' := extendPieceAt Pb hPb_end hPb_notv hb_adj.symm
    let Pc' := extendPieceAt Pc hPc_end hPc_notv hc_adj.symm
    let L := Pa' :: Pb' :: Pc' :: L_unused
    have hEPa : Pa'.walk.toSubgraph.edgeSet = insert s(v, x₁) (insert s(v, a) Pa.walk.toSubgraph.edgeSet) := by
      dsimp only [Pa', Pa1]
      rw [extendPieceAt_edgeSet, extendPieceAt_edgeSet, Sym2.eq_swap (a := a) (b := v)]
    have hEPb : Pb'.walk.toSubgraph.edgeSet = insert s(v, b) Pb.walk.toSubgraph.edgeSet := by
      rw [extendPieceAt_edgeSet, Sym2.eq_swap]
    have hEPc : Pc'.walk.toSubgraph.edgeSet = insert s(v, c) Pc.walk.toSubgraph.edgeSet := by
      rw [extendPieceAt_edgeSet, Sym2.eq_swap]
    have hdisj_all := pairwiseEdgeDisj_of_perm hperm_all hdisj_H
    have hd1 := List.pairwise_cons.mp hdisj_all
    have hd2 := List.pairwise_cons.mp hd1.2
    have hd3 := List.pairwise_cons.mp hd2.2
    have hnotv_e : ∀ w : V, ∀ R ∈ Pa :: Pb :: Pc :: L_unused, s(v, w) ∉ R.walk.toSubgraph.edgeSet := by
      intro w R hR he
      have hun : s(v, w) ∈ edgeUnion L_H := Set.mem_iUnion₂.mpr ⟨R, hperm_all.symm.subset hR, he⟩
      rw [hunion_H] at hun; exact hun.2 (Sym2.mem_mk_left v w)
    have hdisj_L : PairwiseEdgeDisj L := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, hd3.2⟩
      · rcases List.mem_cons.mp hP with rfl | hP'
        · rw [hEPa, hEPb, Set.disjoint_left]; rintro e (rfl | rfl | h1) (h2 | h2)
          · exact hve_ne hx_ne.2.1 h2
          · exact hnotv_e x₁ Pb (by simp) h2
          · exact hve_ne hnd_abc.1 h2
          · exact hnotv_e a Pb (by simp) h2
          · exact hnotv_e b Pa (by simp) (h2 ▸ h1)
          · exact Set.disjoint_left.mp (hd1.1 Pb (by simp)) h1 h2
        · rcases List.mem_cons.mp hP' with rfl | hPu
          · rw [hEPa, hEPc, Set.disjoint_left]; rintro e (rfl | rfl | h1) (h2 | h2)
            · exact hve_ne hx_ne.2.2 h2
            · exact hnotv_e x₁ Pc (by simp) h2
            · exact hve_ne hnd_abc.2.1 h2
            · exact hnotv_e a Pc (by simp) h2
            · exact hnotv_e c Pa (by simp) (h2 ▸ h1)
            · exact Set.disjoint_left.mp (hd1.1 Pc (by simp)) h1 h2
          · rw [hEPa, Set.disjoint_insert_left, Set.disjoint_insert_left]
            exact ⟨hnotv_e x₁ P (by simp [hPu]), hnotv_e a P (by simp [hPu]),
              hd1.1 P (by simp [hPu])⟩
      · rcases List.mem_cons.mp hP with rfl | hPu
        · rw [hEPb, hEPc, Set.disjoint_left]; rintro e (rfl | h1) (h2 | h2)
          · exact hve_ne hnd_abc.2.2 h2
          · exact hnotv_e b Pc (by simp) h2
          · exact hnotv_e c Pb (by simp) (h2 ▸ h1)
          · exact Set.disjoint_left.mp (hd2.1 Pc (by simp)) h1 h2
        · rw [hEPb, Set.disjoint_insert_left]
          exact ⟨hnotv_e b P (by simp [hPu]), hd2.1 P (by simp [hPu])⟩
      · rw [hEPc, Set.disjoint_insert_left]
        exact ⟨hnotv_e c P (by simp [hP]), hd3.1 P hP⟩
    have hunion_L : edgeUnion L = G.edgeSet := by
      have h1 : edgeUnion L = {s(v, a), s(v, b), s(v, c), s(v, x₁)} ∪ edgeUnion (Pa :: Pb :: Pc :: L_unused) := by
        ext e
        simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨R, rfl | rfl | rfl | hRu, he⟩
          · rw [hEPa] at he; rcases he with rfl | rfl | h
            · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨Pa, Or.inl rfl, h⟩
          · rw [hEPb] at he; rcases he with rfl | h
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr ⟨Pb, Or.inr (Or.inl rfl), h⟩
          · rw [hEPc] at he; rcases he with rfl | h
            · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr ⟨Pc, Or.inr (Or.inr (Or.inl rfl)), h⟩
          · exact Or.inr ⟨R, Or.inr (Or.inr (Or.inr hRu)), he⟩
        · rintro ((rfl | rfl | rfl | rfl) | ⟨R, rfl | rfl | rfl | hRu, he⟩)
          · exact ⟨Pa', Or.inl rfl, by rw [hEPa]; exact Or.inr (Or.inl rfl)⟩
          · exact ⟨Pb', Or.inr (Or.inl rfl), by rw [hEPb]; exact Or.inl rfl⟩
          · exact ⟨Pc', Or.inr (Or.inr (Or.inl rfl)), by rw [hEPc]; exact Or.inl rfl⟩
          · exact ⟨Pa', Or.inl rfl, by rw [hEPa]; exact Or.inl rfl⟩
          · exact ⟨Pa', Or.inl rfl, by rw [hEPa]; exact Or.inr (Or.inr he)⟩
          · exact ⟨Pb', Or.inr (Or.inl rfl), by rw [hEPb]; exact Or.inr he⟩
          · exact ⟨Pc', Or.inr (Or.inr (Or.inl rfl)), by rw [hEPc]; exact Or.inr he⟩
          · exact ⟨R, Or.inr (Or.inr (Or.inr hRu)), he⟩
      rw [h1, ← edgeUnion_of_perm hperm_all, hunion_H]
      exact hunion_4 hN_abc
    have hend_rel : ∀ z : V,
        endCount L z + (if z = a then 1 else 0) + (if z = b then 1 else 0) + (if z = c then 1 else 0) =
        endCount L_H z + (if z = v then 2 else 0) + (if z = x₁ then 1 else 0) := by
      intro z
      have hH_e : endCount L_H z =
          ((if Pa.fst = z then 1 else 0) + (if Pa.snd = z then 1 else 0)) +
          ((if Pb.fst = z then 1 else 0) + (if Pb.snd = z then 1 else 0)) +
          ((if Pc.fst = z then 1 else 0) + (if Pc.snd = z then 1 else 0)) + endCount L_unused z := by
        rw [endCount_of_perm hperm_all]
        simp only [endCount_cons_add]; omega
      have hL_e : endCount L z =
          ((if Pa'.fst = z then 1 else 0) + (if Pa'.snd = z then 1 else 0)) +
          ((if Pb'.fst = z then 1 else 0) + (if Pb'.snd = z then 1 else 0)) +
          ((if Pc'.fst = z then 1 else 0) + (if Pc'.snd = z then 1 else 0)) + endCount L_unused z := by
        simp only [L, endCount_cons_add]; omega
      have hc1 := extendPieceAt_endContrib Pa hPa_end hPa_notv ha_adj.symm z
      have hc1' := extendPieceAt_endContrib Pa1 (w := v) (Or.inl (extendPieceAt_fst _ _ _ _)) hx1_notPa1 hx_adj z
      have hc2 := extendPieceAt_endContrib Pb hPb_end hPb_notv hb_adj.symm z
      have hc3 := extendPieceAt_endContrib Pc hPc_end hPc_notv hc_adj.symm z
      dsimp only [Pa', Pa1, Pb', Pc'] at hL_e hc1'
      have h2v : (if z = v then 2 else 0) = (if z = v then 1 else 0) + (if z = v then 1 else 0) := by
        split_ifs <;> omega
      rw [h2v]
      omega
    refine ⟨L, ⟨hdisj_L, hunion_L⟩, ?_, ?_, ?_⟩
    · have hv0 : endCount L_H v = 0 := by
        rw [endCount, List.countP_eq_zero]; intro P hP
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun h => hnotv_H P hP (h ▸ P.walk.start_mem_support),
          fun h => hnotv_H P hP (h ▸ P.walk.end_mem_support)⟩
      have h := hend_rel v
      change endCount L v = 2
      simp only [eq_self, ha_adj.ne, hb_adj.ne, hc_adj.ne, hx_adj.ne, ↓reduceIte, hv0] at h; omega
    · intro w hw
      have h := hend_rel w
      have hw_mem_iff : w ∈ ([(w₁, P₁), (w₂, P₂), (w₃, P₃)] : List (V × PathPiece G)).map Prod.fst ↔
          w = a ∨ w = b ∨ w = c := by
        have hm := (hperm3.map Prod.fst).mem_iff (a := w)
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        exact hm.symm
      rw [hN_abc] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [if_pos (hw_mem_iff.mpr (Or.inl rfl))]
        simp only [eq_self, ha_adj.ne.symm, hnd_abc.1, hnd_abc.2.1, hx_ne.1.symm, ↓reduceIte] at h; omega
      · rw [if_pos (hw_mem_iff.mpr (Or.inr (Or.inl rfl)))]
        simp only [eq_self, hb_adj.ne.symm, hnd_abc.1.symm, hnd_abc.2.2, hx_ne.2.1.symm, ↓reduceIte] at h; omega
      · rw [if_pos (hw_mem_iff.mpr (Or.inr (Or.inr rfl)))]
        simp only [eq_self, hc_adj.ne.symm, hnd_abc.2.1.symm, hnd_abc.2.2.symm, hx_ne.2.2.symm, ↓reduceIte] at h; omega
      · rw [if_neg (by rw [hw_mem_iff]; simp [hx_ne.1, hx_ne.2.1, hx_ne.2.2])]
        simp only [eq_self, hx_adj.ne.symm, hx_ne.1, hx_ne.2.1, hx_ne.2.2, ↓reduceIte] at h; omega
    · intro z hzv hnvz
      have h := hend_rel z
      have hnea : z ≠ a := fun h1 => hnvz (h1 ▸ ha_adj)
      have hneb : z ≠ b := fun h1 => hnvz (h1 ▸ hb_adj)
      have hnec : z ≠ c := fun h1 => hnvz (h1 ▸ hc_adj)
      have hnex : z ≠ x₁ := fun h1 => hnvz (h1 ▸ hx_adj)
      simp only [hzv, hnea, hneb, hnec, hnex, ↓reduceIte] at h; omega
  | [(w₁, P₁), (w₂, P₂), (w₃, P₃), (w₄, P₄)] =>
    -- `a_cnt = 4`: find two vertex-disjoint pieces in `chosen`, merge them through `v`, extend the other two!
    obtain ⟨p, hp, q, hq, hpq, hdisj_supp⟩ := hcase4 rfl
    -- Extract `(p, q)` to the front of `chosen` via permutation!
    obtain ⟨A, B, hch1⟩ := List.append_of_mem hp
    have hq_in_AB : q ∈ A ++ B := by
      rw [hch1] at hq
      rcases List.mem_append.mp hq with hA | hB
      · exact List.mem_append_left _ hA
      · rcases List.mem_cons.mp hB with rfl | hB'
        · exact absurd rfl hpq
        · exact List.mem_append_right _ hB'
    obtain ⟨C, D, hAB⟩ := List.append_of_mem hq_in_AB
    have hperm_pq : ([(w₁, P₁), (w₂, P₂), (w₃, P₃), (w₄, P₄)] : List (V × PathPiece G)).Perm
        (p :: q :: (C ++ D)) := by
      have h1 : ([(w₁, P₁), (w₂, P₂), (w₃, P₃), (w₄, P₄)] : List (V × PathPiece G)).Perm (p :: (A ++ B)) := by
        rw [hch1]; exact List.perm_middle
      have h2 : (A ++ B).Perm (q :: (C ++ D)) := by rw [hAB]; exact List.perm_middle
      exact h1.trans (List.Perm.cons p h2)
    have hCD_len : (C ++ D).length = 2 := by
      have := hperm_pq.length_eq; simp only [List.length_cons, List.length_nil] at this; omega
    rcases hCD_eq : C ++ D with _ | ⟨r, _ | ⟨s, _ | _⟩⟩ <;> simp [hCD_eq] at hCD_len
    rw [hCD_eq] at hperm_pq
    -- Now `chosen.Perm [p, q, r, s]`!
    let a := p.1; let Pa := p.2
    let b := q.1; let Pb := q.2
    let c := r.1; let Pc := r.2
    let d := s.1; let Pd := s.2
    have hperm_all : L_H.Perm (Pa :: Pb :: Pc :: Pd :: L_unused) :=
      hperm.trans ((hperm_pq.map Prod.snd).append_right L_unused)
    have hnd4 : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      have hnd' := (hperm_pq.map Prod.fst).nodup_iff.mp hchosen_nd
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd'
      exact ⟨hnd'.1.1, hnd'.1.2.1, hnd'.1.2.2, hnd'.2.1.1, hnd'.2.1.2, hnd'.2.2⟩
    have hN_abcd : G.neighborFinset v = {a, b, c, d} := by
      have hsub : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset v := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hchosen_sub p (hperm_pq.symm.subset (by simp))
        · exact hchosen_sub q (hperm_pq.symm.subset (by simp))
        · exact hchosen_sub r (hperm_pq.symm.subset (by simp))
        · exact hchosen_sub s (hperm_pq.symm.subset (by simp))
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [hNv_card]
      have h1 : a ∉ ({b, c, d} : Finset V) := by simp [hnd4.1, hnd4.2.1, hnd4.2.2.1]
      have h2 : b ∉ ({c, d} : Finset V) := by simp [hnd4.2.2.2.1, hnd4.2.2.2.2.1]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_pair hnd4.2.2.2.2.2]
    have ha_adj : G.Adj v a := (mem_neighborFinset G v a).mp (hN_abcd ▸ by simp)
    have hb_adj : G.Adj v b := (mem_neighborFinset G v b).mp (hN_abcd ▸ by simp)
    have hc_adj : G.Adj v c := (mem_neighborFinset G v c).mp (hN_abcd ▸ by simp)
    have hd_adj : G.Adj v d := (mem_neighborFinset G v d).mp (hN_abcd ▸ by simp)
    have hPa_end : Pa.fst = a ∨ Pa.snd = a := hchosen_end p (hperm_pq.symm.subset (by simp))
    have hPb_end : Pb.fst = b ∨ Pb.snd = b := hchosen_end q (hperm_pq.symm.subset (by simp))
    have hPc_end : Pc.fst = c ∨ Pc.snd = c := hchosen_end r (hperm_pq.symm.subset (by simp))
    have hPd_end : Pd.fst = d ∨ Pd.snd = d := hchosen_end s (hperm_pq.symm.subset (by simp))
    have hPa_notv : v ∉ Pa.walk.support := hnotv_H Pa (hperm_all.symm.subset (by simp))
    have hPb_notv : v ∉ Pb.walk.support := hnotv_H Pb (hperm_all.symm.subset (by simp))
    have hPc_notv : v ∉ Pc.walk.support := hnotv_H Pc (hperm_all.symm.subset (by simp))
    have hPd_notv : v ∉ Pd.walk.support := hnotv_H Pd (hperm_all.symm.subset (by simp))
    let Pa1 := extendPieceAt Pa hPa_end hPa_notv ha_adj.symm
    let Pb1 := extendPieceAt Pb hPb_end hPb_notv hb_adj.symm
    have hinter_ab : ∀ z, z ∈ Pa1.walk.support → z ∈ Pb1.walk.support → z = v := by
      intro z h1 h2
      rw [extendPieceAt_mem_support] at h1 h2
      rcases h1 with rfl | h1'
      · rfl
      · rcases h2 with rfl | h2'
        · rfl
        · exact absurd h2' (hdisj_supp z h1')
    let Pab := concatPiecesAt Pa1 Pb1 (w := v) (Or.inl (extendPieceAt_fst _ _ _ _))
      (Or.inl (extendPieceAt_fst _ _ _ _)) hinter_ab
    let Pc' := extendPieceAt Pc hPc_end hPc_notv hc_adj.symm
    let Pd' := extendPieceAt Pd hPd_end hPd_notv hd_adj.symm
    let L := Pab :: Pc' :: Pd' :: L_unused
    have hEPab : Pab.walk.toSubgraph.edgeSet =
        insert s(v, a) Pa.walk.toSubgraph.edgeSet ∪ insert s(v, b) Pb.walk.toSubgraph.edgeSet := by
      dsimp only [Pab, Pa1, Pb1]
      rw [concatPiecesAt_edgeSet, extendPieceAt_edgeSet, extendPieceAt_edgeSet,
        Sym2.eq_swap (a := a) (b := v), Sym2.eq_swap (a := b) (b := v)]
    have hEPc : Pc'.walk.toSubgraph.edgeSet = insert s(v, c) Pc.walk.toSubgraph.edgeSet := by
      rw [extendPieceAt_edgeSet, Sym2.eq_swap]
    have hEPd : Pd'.walk.toSubgraph.edgeSet = insert s(v, d) Pd.walk.toSubgraph.edgeSet := by
      rw [extendPieceAt_edgeSet, Sym2.eq_swap]
    have hdisj_all := pairwiseEdgeDisj_of_perm hperm_all hdisj_H
    have hd1 := List.pairwise_cons.mp hdisj_all
    have hd2 := List.pairwise_cons.mp hd1.2
    have hd3 := List.pairwise_cons.mp hd2.2
    have hd4 := List.pairwise_cons.mp hd3.2
    have hnotv_e : ∀ w : V, ∀ R ∈ Pa :: Pb :: Pc :: Pd :: L_unused, s(v, w) ∉ R.walk.toSubgraph.edgeSet := by
      intro w R hR he
      have hun : s(v, w) ∈ edgeUnion L_H := Set.mem_iUnion₂.mpr ⟨R, hperm_all.symm.subset hR, he⟩
      rw [hunion_H] at hun; exact hun.2 (Sym2.mem_mk_left v w)
    have hdisj_L : PairwiseEdgeDisj L := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, hd4.2⟩
      · rcases List.mem_cons.mp hP with rfl | hP'
        · rw [hEPab, hEPc, Set.disjoint_left]
          rintro e ((rfl | h1) | (rfl | h1)) (h2 | h2)
          · exact hve_ne hnd4.2.1 h2
          · exact hnotv_e a Pc (by simp) h2
          · exact hnotv_e c Pa (by simp) (h2 ▸ h1)
          · exact Set.disjoint_left.mp (hd1.1 Pc (by simp)) h1 h2
          · exact hve_ne hnd4.2.2.2.1 h2
          · exact hnotv_e b Pc (by simp) h2
          · exact hnotv_e c Pb (by simp) (h2 ▸ h1)
          · exact Set.disjoint_left.mp (hd2.1 Pc (by simp)) h1 h2
        · rcases List.mem_cons.mp hP' with rfl | hPu
          · rw [hEPab, hEPd, Set.disjoint_left]
            rintro e ((rfl | h1) | (rfl | h1)) (h2 | h2)
            · exact hve_ne hnd4.2.2.1 h2
            · exact hnotv_e a Pd (by simp) h2
            · exact hnotv_e d Pa (by simp) (h2 ▸ h1)
            · exact Set.disjoint_left.mp (hd1.1 Pd (by simp)) h1 h2
            · exact hve_ne hnd4.2.2.2.2.1 h2
            · exact hnotv_e b Pd (by simp) h2
            · exact hnotv_e d Pb (by simp) (h2 ▸ h1)
            · exact Set.disjoint_left.mp (hd2.1 Pd (by simp)) h1 h2
          · rw [hEPab, Set.disjoint_union_left, Set.disjoint_insert_left, Set.disjoint_insert_left]
            exact ⟨⟨hnotv_e a P (by simp [hPu]), hd1.1 P (by simp [hPu])⟩,
              ⟨hnotv_e b P (by simp [hPu]), hd2.1 P (by simp [hPu])⟩⟩
      · rcases List.mem_cons.mp hP with rfl | hPu
        · rw [hEPc, hEPd, Set.disjoint_left]; rintro e (rfl | h1) (h2 | h2)
          · exact hve_ne hnd4.2.2.2.2.2 h2
          · exact hnotv_e c Pd (by simp) h2
          · exact hnotv_e d Pc (by simp) (h2 ▸ h1)
          · exact Set.disjoint_left.mp (hd3.1 Pd (by simp)) h1 h2
        · rw [hEPc, Set.disjoint_insert_left]
          exact ⟨hnotv_e c P (by simp [hPu]), hd3.1 P (by simp [hPu])⟩
      · rw [hEPd, Set.disjoint_insert_left]
        exact ⟨hnotv_e d P (by simp [hP]), hd4.1 P hP⟩
    have hunion_L : edgeUnion L = G.edgeSet := by
      have h1 : edgeUnion L = {s(v, a), s(v, b), s(v, c), s(v, d)} ∪ edgeUnion (Pa :: Pb :: Pc :: Pd :: L_unused) := by
        ext e
        simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨R, rfl | rfl | rfl | hRu, he⟩
          · rw [hEPab] at he; rcases he with (rfl | h) | (rfl | h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨Pa, Or.inl rfl, h⟩
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr ⟨Pb, Or.inr (Or.inl rfl), h⟩
          · rw [hEPc] at he; rcases he with rfl | h
            · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr ⟨Pc, Or.inr (Or.inr (Or.inl rfl)), h⟩
          · rw [hEPd] at he; rcases he with rfl | h
            · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inr ⟨Pd, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
          · exact Or.inr ⟨R, Or.inr (Or.inr (Or.inr (Or.inr hRu))), he⟩
        · rintro ((rfl | rfl | rfl | rfl) | ⟨R, rfl | rfl | rfl | rfl | hRu, he⟩)
          · exact ⟨Pab, Or.inl rfl, by rw [hEPab]; exact Or.inl (Or.inl rfl)⟩
          · exact ⟨Pab, Or.inl rfl, by rw [hEPab]; exact Or.inr (Or.inl rfl)⟩
          · exact ⟨Pc', Or.inr (Or.inl rfl), by rw [hEPc]; exact Or.inl rfl⟩
          · exact ⟨Pd', Or.inr (Or.inr (Or.inl rfl)), by rw [hEPd]; exact Or.inl rfl⟩
          · exact ⟨Pab, Or.inl rfl, by rw [hEPab]; exact Or.inl (Or.inr he)⟩
          · exact ⟨Pab, Or.inl rfl, by rw [hEPab]; exact Or.inr (Or.inr he)⟩
          · exact ⟨Pc', Or.inr (Or.inl rfl), by rw [hEPc]; exact Or.inr he⟩
          · exact ⟨Pd', Or.inr (Or.inr (Or.inl rfl)), by rw [hEPd]; exact Or.inr he⟩
          · exact ⟨R, Or.inr (Or.inr (Or.inr hRu)), he⟩
      rw [h1, ← edgeUnion_of_perm hperm_all, hunion_H]
      exact hunion_4 hN_abcd
    have hend_rel : ∀ z : V,
        endCount L z + (if z = a then 1 else 0) + (if z = b then 1 else 0) +
          (if z = c then 1 else 0) + (if z = d then 1 else 0) =
        endCount L_H z + (if z = v then 2 else 0) := by
      intro z
      have hH_e : endCount L_H z =
          ((if Pa.fst = z then 1 else 0) + (if Pa.snd = z then 1 else 0)) +
          ((if Pb.fst = z then 1 else 0) + (if Pb.snd = z then 1 else 0)) +
          ((if Pc.fst = z then 1 else 0) + (if Pc.snd = z then 1 else 0)) +
          ((if Pd.fst = z then 1 else 0) + (if Pd.snd = z then 1 else 0)) + endCount L_unused z := by
        rw [endCount_of_perm hperm_all]; simp only [endCount_cons_add]; omega
      have hL_e : endCount L z =
          ((if Pab.fst = z then 1 else 0) + (if Pab.snd = z then 1 else 0)) +
          ((if Pc'.fst = z then 1 else 0) + (if Pc'.snd = z then 1 else 0)) +
          ((if Pd'.fst = z then 1 else 0) + (if Pd'.snd = z then 1 else 0)) + endCount L_unused z := by
        simp only [L, endCount_cons_add]; omega
      have hcat := concatPiecesAt_endContrib Pa1 Pb1 (w := v) (Or.inl (extendPieceAt_fst _ _ _ _))
        (Or.inl (extendPieceAt_fst _ _ _ _)) hinter_ab z
      have hc1 := extendPieceAt_endContrib Pa hPa_end hPa_notv ha_adj.symm z
      have hc2 := extendPieceAt_endContrib Pb hPb_end hPb_notv hb_adj.symm z
      have hc3 := extendPieceAt_endContrib Pc hPc_end hPc_notv hc_adj.symm z
      have hc4 := extendPieceAt_endContrib Pd hPd_end hPd_notv hd_adj.symm z
      dsimp only [Pab, Pa1, Pb1, Pc', Pd'] at hL_e hcat
      have h2v : (if z = v then 2 else 0) = (if z = v then 1 else 0) + (if z = v then 1 else 0) := by
        split_ifs <;> omega
      rw [h2v] at hcat ⊢
      omega
    refine ⟨L, ⟨hdisj_L, hunion_L⟩, ?_, ?_, ?_⟩
    · have hv0 : endCount L_H v = 0 := by
        rw [endCount, List.countP_eq_zero]; intro P hP
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun h => hnotv_H P hP (h ▸ P.walk.start_mem_support),
          fun h => hnotv_H P hP (h ▸ P.walk.end_mem_support)⟩
      have h := hend_rel v
      change endCount L v = 2
      simp only [eq_self, ha_adj.ne, hb_adj.ne, hc_adj.ne, hd_adj.ne, ↓reduceIte, hv0] at h; omega
    · intro w hw
      have h := hend_rel w
      have hw_mem_iff : w ∈ ([(w₁, P₁), (w₂, P₂), (w₃, P₃), (w₄, P₄)] : List (V × PathPiece G)).map Prod.fst ↔
          w = a ∨ w = b ∨ w = c ∨ w = d := by
        have hm := (hperm_pq.map Prod.fst).mem_iff (a := w)
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        exact hm
      rw [hN_abcd] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [if_pos (hw_mem_iff.mpr (Or.inl rfl))]
        simp only [eq_self, ha_adj.ne.symm, hnd4.1, hnd4.2.1, hnd4.2.2.1, ↓reduceIte] at h; omega
      · rw [if_pos (hw_mem_iff.mpr (Or.inr (Or.inl rfl)))]
        simp only [eq_self, hb_adj.ne.symm, hnd4.1.symm, hnd4.2.2.2.1, hnd4.2.2.2.2.1, ↓reduceIte] at h; omega
      · rw [if_pos (hw_mem_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))]
        simp only [eq_self, hc_adj.ne.symm, hnd4.2.1.symm, hnd4.2.2.2.1.symm, hnd4.2.2.2.2.2, ↓reduceIte] at h; omega
      · rw [if_pos (hw_mem_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))]
        simp only [eq_self, hd_adj.ne.symm, hnd4.2.2.1.symm, hnd4.2.2.2.2.1.symm, hnd4.2.2.2.2.2.symm, ↓reduceIte] at h; omega
    · intro z hzv hnvz
      have h := hend_rel z
      have hnea : z ≠ a := fun h1 => hnvz (h1 ▸ ha_adj)
      have hneb : z ≠ b := fun h1 => hnvz (h1 ▸ hb_adj)
      have hnec : z ≠ c := fun h1 => hnvz (h1 ▸ hc_adj)
      have hned : z ≠ d := fun h1 => hnvz (h1 ▸ hd_adj)
      simp only [hzv, hnea, hneb, hnec, hned, ↓reduceIte] at h; omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen_le4; omega

open scoped Classical in
/-- **Theorem 2.5 — Universal Rule #2 (`halfClean_deg4_notB0_universal`):**
For ANY connected graph `G` with `Δ(G) ≤ 5`, ANY subset `B₀ ⊆ V_E(G)`, and ANY vertex `v ∉ B₀`
with `G.degree v = 4` and at least `2` even-degree neighbors, if every connected component of
`G - v` satisfies `HalfCleanExc`, then there exists a clean path decomposition `L` of `G` with
`2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card`! -/
theorem halfClean_deg4_notB0_universal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmax : ∀ z : V, G.degree z ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    {v : V} (hv_notB : v ∉ B₀)
    (hdeg_v : G.degree v = 4)
    (he_nbrs : 2 ≤ ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card)
    (hcomp : ∀ c : (G.induce {z : V | z ≠ v}).ConnectedComponent,
      HalfCleanExc ((G.induce {z : V | z ≠ v}).induce
        {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c})) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let H := G.induce {z : V | z ≠ v}
  obtain ⟨forced, L_rem, hdisj_H, hunion_H, hnotv_H, hsupp_comp, hforced_nd,
    hforced_prop, hnbr_prop, hfar_prop, hfar_bud⟩ :=
    rule2_assemble_H hconn v hB₀ hcomp
  let L_H := forced.map Prod.snd ++ L_rem
  let fverts : Finset V := (forced.map Prod.fst).toFinset
  have hfverts_card : fverts.card = forced.length := by
    rw [List.toFinset_card_of_nodup hforced_nd, List.length_map]
  have hfverts_sub : fverts ⊆ (G.neighborFinset v).filter (fun w => Even (G.degree w)) := by
    intro w hw
    rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨p, hp, rfl⟩
    exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G v p.1).mpr (hforced_prop p hp).1,
      (hforced_prop p hp).2.1⟩
  -- For any `w ∈ N(v) \ fverts`, `endCount L_rem w = endCount L_H w` (since no forced piece ends at `w`)!
  have hend_rem_eq : ∀ w ∈ G.neighborFinset v, w ∉ fverts → endCount L_rem w = endCount L_H w := by
    intro w hw hnotf
    have hzero : endCount (forced.map Prod.snd) w = 0 := by
      rw [endCount, List.countP_eq_zero]
      intro P hP
      rcases List.mem_map.mp hP with ⟨p, hp, rfl⟩
      have hp_pr := hforced_prop p hp
      simp only [decide_eq_true_eq, not_or]
      refine ⟨fun h => hnotf (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, (h.trans hp_pr.2.2.1).symm⟩)),
        fun h => hp_pr.2.2.2.1 (h ▸ (mem_neighborFinset G v w).mp hw)⟩
    have : endCount L_H w = endCount (forced.map Prod.snd) w + endCount L_rem w :=
      endCount_append _ _ w
    omega
  let o2 : Finset V := (G.neighborFinset v).filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
  let in_b : Finset V := (G.neighborFinset v).filter (fun w => Even (G.degree w) ∧ w ∈ B₀ ∧ w ∉ fverts)
  have ho2_notf : ∀ w ∈ o2, w ∉ fverts := fun w hw hf =>
    Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp (hfverts_sub hf)).2
  have hdisj_o2_inb : Disjoint o2 in_b := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have ho2_le2 : o2.card ≤ 2 := by
    have hdisj_eo : Disjoint ((G.neighborFinset v).filter (fun w => Even (G.degree w))) o2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hsub : ((G.neighborFinset v).filter (fun w => Even (G.degree w))) ∪ o2 ⊆ G.neighborFinset v :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_eo, G.card_neighborFinset_eq_degree, hdeg_v] at hle
    omega
  have hsum_le4 : o2.card + in_b.card ≤ 4 := by
    have hsub : o2 ∪ in_b ⊆ G.neighborFinset v :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_o2_inb, G.card_neighborFinset_eq_degree, hdeg_v] at hle
    exact hle
  have ho2_ec : ∀ w ∈ o2, endCount L_rem w = 2 := by
    intro w hw
    rw [hend_rem_eq w (Finset.mem_filter.mp hw).1 (ho2_notf w hw)]
    exact (Finset.mem_filter.mp hw).2.2
  have hinb_ec : ∀ w ∈ in_b, endCount L_rem w = 1 := by
    intro w hw
    have hwf := Finset.mem_filter.mp hw
    rw [hend_rem_eq w hwf.1 hwf.2.2.2]
    exact (hnbr_prop w hwf.1 (fun h => hwf.2.2.2 (List.mem_toFinset.mpr h))).1 hwf.2.1
  -- Apply Hall matching on `L_rem`!
  obtain ⟨eb_sub, chosen_rem, L_unused, heb_sub, heb_half, hrem_le3, hcrem_nd, hcrem_set,
    hcrem_end, hperm_rem⟩ :=
    rule2_hall_matching L_rem o2 in_b hdisj_o2_inb ho2_le2 hsum_le4 ho2_ec hinb_ec
  let chosen := forced ++ chosen_rem
  have hchosen_nd : (chosen.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hforced_nd, hcrem_nd, ?_⟩
    intro x hx y hy hxy; subst hxy
    have hy' : x ∈ o2 ∪ eb_sub := by rw [← hcrem_set, List.mem_toFinset]; exact hy
    have hxf : x ∈ fverts := List.mem_toFinset.mpr hx
    rcases Finset.mem_union.mp hy' with ho | he
    · exact ho2_notf x ho hxf
    · exact (Finset.mem_filter.mp (heb_sub he)).2.2.2 hxf
  have hchosen_sub : ∀ p ∈ chosen, p.1 ∈ G.neighborFinset v := by
    intro p hp
    rcases List.mem_append.mp hp with hf | hr
    · exact (mem_neighborFinset G v p.1).mpr (hforced_prop p hf).1
    · have hp1 : p.1 ∈ o2 ∪ eb_sub := by
        rw [← hcrem_set, List.mem_toFinset]; exact List.mem_map.mpr ⟨p, hr, rfl⟩
      rcases Finset.mem_union.mp hp1 with ho | he
      · exact (Finset.mem_filter.mp ho).1
      · exact (Finset.mem_filter.mp (heb_sub he)).1
  have hchosen_end : ∀ p ∈ chosen, p.2.fst = p.1 ∨ p.2.snd = p.1 := by
    intro p hp
    rcases List.mem_append.mp hp with hf | hr
    · exact Or.inl (hforced_prop p hf).2.2.1
    · exact hcrem_end p hr
  have hperm_chosen : L_H.Perm (chosen.map Prod.snd ++ L_unused) := by
    simp only [L_H, chosen, List.map_append, List.append_assoc]
    exact List.Perm.append_left _ hperm_rem
  -- Verify `hcase3` (via Master Path-Incidence Lemma + `Δ(G) ≤ 5`!)
  have hcase3 : chosen.length = 3 → ∀ x₁ ∈ G.neighborFinset v, x₁ ∉ chosen.map Prod.fst →
      L_H.countP (fun P => decide (x₁ ∈ P.walk.support)) ≤ 2 := by
    intro _ x₁ hx1 hx1_not
    have hnotf : x₁ ∉ forced.map Prod.fst := fun h =>
      hx1_not (by rw [List.map_append]; exact List.mem_append_left _ h)
    -- Incident edges of `x₁` in `L_H` is `(G.edgeFinset.filter (v ∉ ·)).filter (x₁ ∈ ·)`, card = `G.degree x₁ - 1`!
    let E_H : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∉ e)
    have hE_H : ∀ P ∈ L_H, ∀ e ∈ P.walk.edges, e ∈ E_H := by
      intro P hP e he
      have hun : e ∈ edgeUnion L_H := Set.mem_iUnion₂.mpr ⟨P, hP, (Walk.mem_edges_toSubgraph _).mpr he⟩
      rw [hunion_H] at hun
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hun.1, hun.2⟩
    have hcnt := two_mul_countP_mem_support_le hdisj_H E_H hE_H x₁
    have hinc_card : (E_H.filter (fun e => x₁ ∈ e)).card + 1 = G.degree x₁ := by
      have hvx1 : G.Adj v x₁ := (mem_neighborFinset G v x₁).mp hx1
      have hinc_eq : E_H.filter (fun e => x₁ ∈ e) = (G.incidenceFinset x₁).erase s(v, x₁) := by
        ext e
        simp only [E_H, Finset.mem_filter, G.mem_edgeFinset, Finset.mem_erase, G.mem_incidenceFinset,
          SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨he, hnv⟩, hx⟩
          exact ⟨fun h => hnv (h ▸ Sym2.mem_mk_left v x₁), he, hx⟩
        · rintro ⟨hne, he, hx⟩
          refine ⟨⟨he, fun hv => hne ?_⟩, hx⟩
          induction e using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rcases Sym2.mem_iff.mp hx with h | h
          · exact absurd h.symm hvx1.ne
          · rw [← h]
          · rw [← h, Sym2.eq_swap]
          · exact absurd h.symm hvx1.ne
      rw [hinc_eq, Finset.card_erase_of_mem, G.card_incidenceFinset_eq_degree]
      · have hpos : 0 < G.degree x₁ := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G x₁ v).mpr hvx1.symm⟩
        omega
      · rw [G.mem_incidenceFinset]; exact ⟨hvx1, Sym2.mem_mk_right v x₁⟩
    have hdeg5 : G.degree x₁ ≤ 5 := hmax x₁
    dsimp only [L_H] at hcnt ⊢
    by_cases hev : Even (G.degree x₁)
    · have he1 : endCount (forced.map Prod.snd ++ L_rem) x₁ = 1 := (hnbr_prop x₁ hx1 hnotf).1 hev
      have hdeg4 : G.degree x₁ ≤ 4 := by obtain ⟨k, hk⟩ := hev; omega
      omega
    · have hodd : Odd (G.degree x₁) := Nat.not_even_iff_odd.mp hev
      have hx1_not_o2 : x₁ ∉ o2 := fun h => by
        have hm : x₁ ∈ chosen_rem.map Prod.fst := by
          rw [← List.mem_toFinset, hcrem_set]; exact Finset.mem_union_left _ h
        exact hx1_not (by rw [List.map_append]; exact List.mem_append_right _ hm)
      have he0 : endCount (forced.map Prod.snd ++ L_rem) x₁ = 0 := by
        rcases (hnbr_prop x₁ hx1 hnotf).2 hodd with h0 | h2
        · exact h0
        · exact absurd (Finset.mem_filter.mpr ⟨hx1, hodd, h2⟩) hx1_not_o2
      omega
  -- Verify `hcase4`: when `chosen.length = 4`, `forced` is nonempty (since `chosen_rem.length ≤ 3`!),
  -- and any `p ∈ forced` lies in a component containing `≤ 2` neighbors of `v`, so some `q ∈ chosen`
  -- lies in a DIFFERENT component of `H` → `p.2` and `q.2` are 100% vertex-disjoint!
  have hcase4 : chosen.length = 4 → ∃ p ∈ chosen, ∃ q ∈ chosen, p ≠ q ∧
      ∀ z, z ∈ p.2.walk.support → z ∉ q.2.walk.support := by
    intro h4
    have hcrem_len : chosen_rem.length ≤ 3 := by
      have h1 : chosen_rem.length = (o2 ∪ eb_sub).card := by
        rw [← hcrem_set, List.toFinset_card_of_nodup hcrem_nd, List.length_map]
      have hdisj_eb : Disjoint o2 eb_sub := Finset.disjoint_of_subset_right heb_sub hdisj_o2_inb
      rw [h1, Finset.card_union_of_disjoint hdisj_eb]
      exact hrem_le3
    have hf_pos : 0 < forced.length := by
      have : chosen.length = forced.length + chosen_rem.length := List.length_append
      omega
    obtain ⟨p, hp_f⟩ := List.exists_mem_of_length_pos hf_pos
    obtain ⟨hp_adj, _, hp_fst, _, _, hpv, hcomp_le2⟩ := hforced_prop p hp_f
    let c₀ := H.connectedComponentMk ⟨p.1, hpv⟩
    -- Since `(chosen.map Prod.fst).toFinset = G.neighborFinset v` (card 4) and at most 2 neighbors of `v`
    -- lie in `c₀`, there exists `q ∈ chosen` whose vertex `q.1` lies in a component `≠ c₀`!
    have hex_q : ∃ q ∈ chosen, ∃ hqv : q.1 ≠ v, H.connectedComponentMk ⟨q.1, hqv⟩ ≠ c₀ := by
      by_contra hnone; push Not at hnone
      have hsub : (chosen.map Prod.fst).toFinset ⊆
          (G.neighborFinset v).filter (fun w => ∃ hwv : w ≠ v, H.connectedComponentMk ⟨w, hwv⟩ = c₀) := by
        intro w hw
        rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨q, hq, rfl⟩
        have hq_in := hchosen_sub q hq
        have hqv : q.1 ≠ v := ((mem_neighborFinset G v q.1).mp hq_in).ne.symm
        exact Finset.mem_filter.mpr ⟨hq_in, hqv, hnone q hq hqv⟩
      have hcard4 : (chosen.map Prod.fst).toFinset.card = 4 := by
        rw [List.toFinset_card_of_nodup hchosen_nd, List.length_map, h4]
      have hle2 := Finset.card_le_card hsub
      dsimp only [c₀, H] at hle2
      omega
    obtain ⟨q, hq_ch, hqv, hqc_ne⟩ := hex_q
    have hp_ch : p ∈ chosen := List.mem_append_left _ hp_f
    have hpq : p ≠ q := fun h => hqc_ne (by subst h; rfl)
    obtain ⟨cp, hcp⟩ := hsupp_comp p.2 (hperm_chosen.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp_ch, rfl⟩)))
    obtain ⟨cq, hcq⟩ := hsupp_comp q.2 (hperm_chosen.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq_ch, rfl⟩)))
    have hcp_eq : cp = c₀ := by
      obtain ⟨_, hc⟩ := hcp p.1 (hp_fst ▸ p.2.walk.start_mem_support)
      exact hc.symm
    have hcq_ne : cq ≠ c₀ := by
      have hq1_mem : q.1 ∈ q.2.walk.support := by
        rcases hchosen_end q hq_ch with h1 | h2
        · exact h1 ▸ q.2.walk.start_mem_support
        · exact h2 ▸ q.2.walk.end_mem_support
      obtain ⟨_, hc⟩ := hcq q.1 hq1_mem
      intro heq; exact hqc_ne (hc.trans heq)
    refine ⟨p, hp_ch, q, hq_ch, hpq, fun z hzp hzq => ?_⟩
    obtain ⟨hzv, h1⟩ := hcp z hzp
    obtain ⟨_, h2⟩ := hcq z hzq
    exact hcq_ne ((h2.symm.trans h1).trans hcp_eq)
  -- Glue at `v` via `rule2_glue_at_v`!
  obtain ⟨L, hL_dec, hLv, hL_nbr, hL_far⟩ :=
    rule2_glue_at_v hdeg_v hdisj_H hunion_H hnotv_H chosen hchosen_nd hchosen_sub
      hchosen_end hperm_chosen hcase3 hcase4
  -- Verify `IsCleanDecomp G L`!
  have hcl : IsCleanDecomp G L := by
    refine ⟨hL_dec, ?_, ?_⟩
    · intro z hzodd
      by_cases hzv : z = v
      · rw [hzv, hdeg_v] at hzodd; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hzodd)
      · by_cases hadj : G.Adj v z
        · have hz_in : z ∈ G.neighborFinset v := (mem_neighborFinset G v z).mpr hadj
          have hnotf : z ∉ forced.map Prod.fst := fun h =>
            Nat.not_even_iff_odd.mpr hzodd (Finset.mem_filter.mp (hfverts_sub (List.mem_toFinset.mpr h))).2
          have hrel := hL_nbr z hz_in
          rcases (hnbr_prop z hz_in hnotf).2 hzodd with h0 | h2
          · have hnot_ch : z ∉ chosen.map Prod.fst := by
              rw [List.map_append]; intro h
              rcases List.mem_append.mp h with h1 | h2
              · exact hnotf h1
              · have hm : z ∈ o2 ∪ eb_sub := by rw [← hcrem_set, List.mem_toFinset]; exact h2
                rcases Finset.mem_union.mp hm with ho | he
                · have h2' : endCount (forced.map Prod.snd ++ L_rem) z = 2 := (Finset.mem_filter.mp ho).2.2
                  omega
                · exact Nat.not_even_iff_odd.mpr hzodd (Finset.mem_filter.mp (heb_sub he)).2.1
            rw [if_neg hnot_ch] at hrel; omega
          · have hin_ch : z ∈ chosen.map Prod.fst := by
              rw [List.map_append]; apply List.mem_append_right
              rw [← List.mem_toFinset, hcrem_set]
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz_in, hzodd, h2⟩)
            rw [if_pos hin_ch] at hrel; omega
        · rw [hL_far z hzv hadj]
          exact (hfar_prop z hzv hadj).1 hzodd
    · intro z hzev
      by_cases hzv : z = v
      · rw [hzv, hLv]; split_ifs <;> [left; right] <;> rfl
      · by_cases hadj : G.Adj v z
        · have hz_in : z ∈ G.neighborFinset v := (mem_neighborFinset G v z).mpr hadj
          have hrel := hL_nbr z hz_in
          by_cases hf : z ∈ forced.map Prod.fst
          · have hin_ch : z ∈ chosen.map Prod.fst := by
              rw [List.map_append]; exact List.mem_append_left _ hf
            rw [if_pos hin_ch] at hrel
            rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
            have h3 := (hforced_prop p hp).2.2.2.2.1
            right; omega
          · have h1 := (hnbr_prop z hz_in hf).1 hzev
            split_ifs at hrel <;> [left; right] <;> omega
        · rw [hL_far z hzv hadj]
          exact (hfar_prop z hzv hadj).2 hzev
  -- Verify `2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card`!
  let B₀_far := B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z)
  let B₀_f := B₀ ∩ fverts
  have hB0_part : B₀.card = B₀_far.card + B₀_f.card + in_b.card := by
    have hdisj1 : Disjoint B₀_far B₀_f := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h1).2.2
        ((mem_neighborFinset G v z).mp (Finset.mem_filter.mp (hfverts_sub (Finset.mem_inter.mp h2).2)).1)
    have hdisj2 : Disjoint (B₀_far ∪ B₀_f) in_b := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have h2f := Finset.mem_filter.mp h2
      rcases Finset.mem_union.mp h1 with hf1 | hf2
      · exact (Finset.mem_filter.mp hf1).2.2 ((mem_neighborFinset G v z).mp h2f.1)
      · exact h2f.2.2.2 (Finset.mem_inter.mp hf2).2
    have hun : (B₀_far ∪ B₀_f) ∪ in_b = B₀ := by
      ext z
      simp only [B₀_far, B₀_f, in_b, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        mem_neighborFinset]
      constructor
      · rintro ((⟨hB, _⟩ | ⟨hB, _⟩) | ⟨_, _, hB, _⟩) <;> exact hB
      · intro hB
        have hzv : z ≠ v := fun h => hv_notB (h ▸ hB)
        by_cases hadj : G.Adj v z
        · by_cases hf : z ∈ fverts
          · exact Or.inl (Or.inr ⟨hB, hf⟩)
          · exact Or.inr ⟨hadj, hB₀ z hB, hB, hf⟩
        · exact Or.inl (Or.inl ⟨hB, hzv, hadj⟩)
    rw [← hun, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hS_sub : B₀ ∩ evenSupport G L ⊆
      (B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ endCount L_H z = 2)) ∪ B₀_f ∪ (in_b \ eb_sub) := by
    intro z hz
    rw [Finset.mem_inter, mem_evenSupport] at hz
    rcases hz with ⟨hB, hzev, h2⟩
    have hzv : z ≠ v := fun h => hv_notB (h ▸ hB)
    simp only [Finset.mem_union, Finset.mem_filter, B₀_f, Finset.mem_inter, Finset.mem_sdiff, in_b,
      mem_neighborFinset]
    by_cases hadj : G.Adj v z
    · by_cases hf : z ∈ fverts
      · exact Or.inl (Or.inr ⟨hB, hf⟩)
      · right
        refine ⟨⟨hadj, hzev, hB, hf⟩, fun heb => ?_⟩
        have hin_ch : z ∈ chosen.map Prod.fst := by
          rw [List.map_append]; apply List.mem_append_right
          rw [← List.mem_toFinset, hcrem_set]; exact Finset.mem_union_right _ heb
        have hrel := hL_nbr z ((mem_neighborFinset G v z).mpr hadj)
        rw [if_pos hin_ch] at hrel
        have h1 := (hnbr_prop z ((mem_neighborFinset G v z).mpr hadj)
          (fun h => hf (List.mem_toFinset.mpr h))).1 hzev
        omega
    · left; left
      exact ⟨hB, hzv, hadj, by rw [← hL_far z hzv hadj]; exact h2⟩
  have hS_le : (B₀ ∩ evenSupport G L).card ≤
      (B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ endCount L_H z = 2)).card +
      B₀_f.card + (in_b \ eb_sub).card := by
    calc (B₀ ∩ evenSupport G L).card
        ≤ ((B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ endCount L_H z = 2)) ∪ B₀_f ∪
            (in_b \ eb_sub)).card := Finset.card_le_card hS_sub
      _ ≤ ((B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ endCount L_H z = 2)) ∪ B₀_f).card +
            (in_b \ eb_sub).card := Finset.card_union_le _ _
      _ ≤ (B₀.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ endCount L_H z = 2)).card +
            B₀_f.card + (in_b \ eb_sub).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hBf_le : B₀_f.card ≤ forced.length := by
    rw [← hfverts_card]; exact Finset.card_le_card Finset.inter_subset_right
  have hsdiff_card : (in_b \ eb_sub).card + eb_sub.card = in_b.card :=
    Finset.card_sdiff_add_card_eq_card heb_sub
  dsimp only [B₀_far, L_H] at hB0_part hS_le
  exact ⟨L, hcl, by omega⟩

open scoped Classical in
/-- **Corollary (`halfClean_four_regular_of_del`):**
For ANY connected 4-regular graph `G` and ANY proper subset `B₀ ⊂ V` (`v ∉ B₀`), if every
connected component of `G - v` satisfies `HalfCleanExc`, then `G` admits a clean decomposition
hitting at most half of `B₀`! -/
theorem halfClean_four_regular_of_del {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (h4reg : ∀ z : V, G.degree z = 4)
    {B₀ : Finset V} {v : V} (hv_notB : v ∉ B₀)
    (hcomp : ∀ c : (G.induce {z : V | z ≠ v}).ConnectedComponent,
      HalfCleanExc ((G.induce {z : V | z ≠ v}).induce
        {w | (G.induce {z : V | z ≠ v}).connectedComponentMk w = c})) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  refine halfClean_deg4_notB0_universal hconn (fun z => by rw [h4reg z]; omega)
    (fun z _ => by rw [h4reg z]; exact ⟨2, rfl⟩) hv_notB (h4reg v) ?_ hcomp
  have hfilt : (G.neighborFinset v).filter (fun w => Even (G.degree w)) = G.neighborFinset v := by
    ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; rw [h4reg w]; exact ⟨2, rfl⟩
  rw [hfilt, G.card_neighborFinset_eq_degree, h4reg v]; omega

open scoped Classical in
/-- **Corollary (`pTree_of_four_regular_of_del`):**
For ANY 2-connected 4-regular block `B`, if for every `y : W` every connected component of `B - y`
satisfies `HalfCleanExc`, then `B` satisfies **FULL `PTree B`**! -/
theorem pTree_of_four_regular_of_del {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (h4reg : ∀ z : W, B.degree z = 4)
    (hcomp : ∀ (y : W) (c : (B.induce {z : W | z ≠ y}).ConnectedComponent),
      HalfCleanExc ((B.induce {z : W | z ≠ y}).induce
        {w | (B.induce {z : W | z ≠ y}).connectedComponentMk w = c})) :
    PTree B := by
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := by
    intro v _
    have hpos : 0 < (B.neighborFinset v).card := by
      rw [B.card_neighborFinset_eq_degree, h4reg v]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  intro y t ht
  set B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0) with hB0_def
  have hy_notB : y ∉ B₀ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  obtain ⟨L₀, hclean, hhalf⟩ := halfClean_four_regular_of_del h2c.2.1 h4reg hy_notB (hcomp y)
  obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
  rw [← hB0_def] at hbound
  have herase : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  have hey_le2 : endCount L₀ y ≤ 2 := by
    rcases hclean.2.2 y (by rw [h4reg y]; exact ⟨2, rfl⟩) with h0 | h2 <;> omega
  refine ⟨L, hL, ?_, ?_⟩ <;> omega

end Erdos583.C5HalfCleanCore
