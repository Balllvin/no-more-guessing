import C3BPComponentAssembly
import C2BPBase
import C5TriFreeCactusPTree
import C6K5

/-!
# Erdős Problem 583 — Unconditional `C3SingleExcHyp` (`n = 7`) & `HalfCleanExc` Master Skeleton for `R2.H1` (`C3HalfCleanMasterSkeleton`)

Delivers two high-leverage, zero-overlap components:

1. **Unconditional `c3SingleExcHyp_proved : C3SingleExcHyp`:**
   Discharges the final remaining `n = 7` `HasC3` contract of `C3BPComponentAssembly`
   (`∀ G : SimpleGraph (Fin 7), G.Connected → (∀ v, G.degree v ≤ 5) → HasC3 G → StrongBP G`)
   using pure kernel-checked `decide` (ZERO `native_decide`) on the 40 canonical hard masks
   (16 connected `G' ∈ {K₅, K₅ - e}` + 24 disconnected `G'`) combined with
   `C2BPBase.hasPathListDecomp_card_le_five_of_not_exc` + `bp_C3_deg4_edge_two_common_lift` on all
   other `n = 7` graphs!
2. **`HalfCleanExc` Master Induction Skeleton for `Erdos583.erdos_583.R2.H1` (`∀ B, IsTwoConnected B → Δ(B) ≤ 5 → PTree B`):**
   - `evenVerts`, `IsExcFull`, `HalfCleanExc`, `halfCleanExc_of_iso`, `halfCleanExc_of_evenForest`,
     `halfClean_of_halfCleanExc_of_card_ge_six`.
   - `halfCleanExc_of_components`: component-wise clean decomposition tracking exact `endCount`,
     `evenSupport`, and `2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card + (# exc_full components)`.
   - Exact deadlock-free priority chain (`n ≤ 5` → `IsEvenForest` → `Rule #2` → `C1` → `C2` →
     `C5_deg2` → `C3` → `C4` → `C5_444`) matching Book Proof #6 (`c4_h1_complete_verify.py`).
   - `halfCleanExc_master_of_steps`: full strong induction on `Fin n` transported to arbitrary
     `[Fintype V]`.
   - `erdos_583_R2_H1_of_halfCleanExc` & `erdos_583_R2_H1_of_steps`: closes `PTree B` across ALL
     2-connected blocks `|V| ≥ 3` (`|V| = 3` via `C5BlockExt.pTree_of_card_three`, `|V| = 4` via
     `C5K4.pTree_of_card_four`, `|V| = 5` via `C6K5.pTree_of_card_five`, `|V| ≥ 6` via
     `C5TriFreeCactusPTree.halfClean_implies_pTree_of_twoConnected`)!
-/

namespace Erdos583.C3HalfCleanMasterSkeleton

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5PyberClean
open Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly

/- ## Part 1: Unconditional Proof of `C3SingleExcHyp` (`n = 7`) -/

/-- The 10 unordered pairs inside `{2, 3, 4, 5, 6} ⊂ Fin 7`, indexed by bit position `0..9`. -/
private def remPairs7 : List (Fin 7 × Fin 7) :=
  [(2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

/-- Decidable symmetric adjacency for the canonical `HasC3` graph on `Fin 7` (`u=0, v=1, c₁=2, c₂=3,
t₃=4, w₃=5, z=6`) determined by the 10-bit mask `m` on `{2, 3, 4, 5, 6}`. -/
private def canonC3Adj (m : Nat) (x y : Fin 7) : Bool :=
  let a := if x.val ≤ y.val then x.val else y.val
  let b := if x.val ≤ y.val then y.val else x.val
  if a == b then false
  else if a == 0 then b == 1 || b == 2 || b == 3 || b == 4
  else if a == 1 then b == 2 || b == 3 || b == 5
  else if a == 2 && b == 3 then ((m >>> 0) &&& 1) == 1
  else if a == 2 && b == 4 then ((m >>> 1) &&& 1) == 1
  else if a == 2 && b == 5 then ((m >>> 2) &&& 1) == 1
  else if a == 2 && b == 6 then ((m >>> 3) &&& 1) == 1
  else if a == 3 && b == 4 then ((m >>> 4) &&& 1) == 1
  else if a == 3 && b == 5 then ((m >>> 5) &&& 1) == 1
  else if a == 3 && b == 6 then ((m >>> 6) &&& 1) == 1
  else if a == 4 && b == 5 then ((m >>> 7) &&& 1) == 1
  else if a == 4 && b == 6 then ((m >>> 8) &&& 1) == 1
  else if a == 5 && b == 6 then ((m >>> 9) &&& 1) == 1
  else false

private lemma canonC3Adj_symm (m : Nat) (x y : Fin 7) : canonC3Adj m x y = canonC3Adj m y x := by
  unfold canonC3Adj
  by_cases h1 : x.val ≤ y.val <;> by_cases h2 : y.val ≤ x.val
  · have hxy : x.val = y.val := le_antisymm h1 h2
    simp [hxy]
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

private lemma canonC3Adj_irrefl (m : Nat) (x : Fin 7) : canonC3Adj m x x = false := by
  simp [canonC3Adj]

/-- The canonical `HasC3` graph on `Fin 7` for 10-bit mask `m`. -/
private def canonC3Graph (m : Nat) : SimpleGraph (Fin 7) where
  Adj x y := canonC3Adj m x y = true
  symm := ⟨fun x y h => by rw [canonC3Adj_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [canonC3Adj_irrefl] at h; exact Bool.false_ne_true h⟩

private instance (m : Nat) : DecidableRel (canonC3Graph m).Adj :=
  fun x y => inferInstanceAs (Decidable (canonC3Adj m x y = true))

/-- Extract the edge list of a vertex-list walk `[v₀, v₁, ..., v_k]`. -/
private def listEdges : List (Fin 7) → List (Sym2 (Fin 7))
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listEdges (b :: rest)

/-- Boolean validator that `l` has length ≥ 2 and consecutive pairs are adjacent. -/
private def checkWalk (adj : Fin 7 → Fin 7 → Bool) : List (Fin 7) → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest =>
    adj a b && (match rest with | [] => true | _ => checkWalk adj (b :: rest))

/-- Boolean validator that `ws` is a ≤ 3-path decomposition of `canonC3Graph m`. -/
private def checkDecomp (m : Nat) (ws : List (List (Fin 7))) : Bool :=
  (ws.length ≤ 3) &&
  ws.all (fun l => decide l.Nodup && checkWalk (canonC3Adj m) l) &&
  decide (ws.map listEdges).flatten.Nodup &&
  (List.finRange 7).all (fun x =>
    (List.finRange 7).all (fun y =>
      !(canonC3Adj m x y) || decide (s(x, y) ∈ (ws.map listEdges).flatten)))

/-- Build a genuine `PathPiece G` from a validated nodup vertex list `l`. -/
private lemma mkPieceOfList {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (l : List (Fin 7)) (hnd : l.Nodup)
    (hw : checkWalk (fun a b => decide (G.Adj a b)) l = true) :
    ∃ P : PathPiece G, P.walk.edges = listEdges l := by
  -- Stronger induction producing a walk from `a` to `b` with support `= l` and edges `= listEdges l`:
  have hwalk : ∀ (a b : Fin 7) (rest : List (Fin 7)),
      (a :: b :: rest).Nodup →
      checkWalk (fun x y => decide (G.Adj x y)) (a :: b :: rest) = true →
      ∃ (e : Fin 7) (w : G.Walk a e),
        w.support = a :: b :: rest ∧ w.edges = listEdges (a :: b :: rest) ∧ a ≠ e := by
    intro a b rest
    induction rest generalizing a b with
    | nil =>
      intro hnd2 hw2
      simp only [checkWalk, Bool.and_true, decide_eq_true_eq] at hw2
      have hab : a ≠ b := (List.nodup_cons.mp hnd2).1 |> fun h heq => h (heq ▸ List.mem_cons_self ..)
      exact ⟨b, Walk.cons hw2 Walk.nil, rfl, rfl, hab⟩
    | cons c rest' ih =>
      intro hnd3 hw3
      have hw3' : G.Adj a b ∧ checkWalk (fun x y => decide (G.Adj x y)) (b :: c :: rest') = true := by
        change (decide (G.Adj a b) && checkWalk (fun x y => decide (G.Adj x y)) (b :: c :: rest')) = true at hw3
        simpa [Bool.and_eq_true] using hw3
      have hnd_cons := List.nodup_cons.mp hnd3
      obtain ⟨e, w, hsupp, hedges, _⟩ := ih b c hnd_cons.2 hw3'.2
      have hae : a ≠ e := fun heq => hnd_cons.1 (by rw [← hsupp, heq]; exact Walk.end_mem_support w)
      exact ⟨e, Walk.cons hw3'.1 w, by simp [Walk.support_cons, hsupp],
        by simp [Walk.edges_cons, listEdges, hedges], hae⟩
  match l with
  | [] => simp [checkWalk] at hw
  | [_] => simp [checkWalk] at hw
  | a :: b :: rest =>
    obtain ⟨e, w, hsupp, hedges, hae⟩ := hwalk a b rest hnd hw
    have hp : w.IsPath := Walk.IsPath.mk' (hsupp.symm ▸ hnd)
    exact ⟨⟨a, e, w, hp, hae⟩, hedges⟩

/-- Soundness bridge: `checkDecomp m ws = true` yields a kernel-verified `StrongBP (canonC3Graph m)`! -/
private lemma strongBP_of_checkDecomp {m : Nat} {ws : List (List (Fin 7))}
    (h : checkDecomp m ws = true) : StrongBP (canonC3Graph m) := by
  simp only [checkDecomp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hlen, hall⟩, hflat_nd⟩, hcov⟩ := h
  have hbuild : ∀ (ls : List (List (Fin 7))),
      (∀ l ∈ ls, l.Nodup ∧ checkWalk (canonC3Adj m) l = true) →
      (ls.map listEdges).flatten.Nodup →
      ∃ L : List (PathPiece (canonC3Graph m)),
        L.length = ls.length ∧
        PairwiseEdgeDisj L ∧
        (∀ e : Sym2 (Fin 7), e ∈ edgeUnion L ↔ e ∈ (ls.map listEdges).flatten) := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      exact ⟨[], rfl, List.Pairwise.nil, fun e => by simp [edgeUnion]⟩
    | cons l ls' ih =>
      intro hall' hnd'
      have h1 := hall' l (List.mem_cons_self ..)
      have hw1 : checkWalk (fun a b => decide ((canonC3Graph m).Adj a b)) l = true := by
        have hfun : (fun a b => decide ((canonC3Graph m).Adj a b)) = canonC3Adj m := by
          funext a b; cases h : canonC3Adj m a b <;> simp [canonC3Graph, h]
        rw [hfun]; exact h1.2
      obtain ⟨P, hPe⟩ := mkPieceOfList (G := canonC3Graph m) l h1.1 hw1
      rw [List.map_cons, List.flatten_cons, List.nodup_append] at hnd'
      obtain ⟨L', hlen', hdisj', hunion'⟩ :=
        ih (fun l' hl' => hall' l' (List.mem_cons_of_mem l hl')) hnd'.2.1
      refine ⟨P :: L', by simp [hlen'], ?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, hdisj'⟩
        rw [Set.disjoint_left]; intro e heP heQ
        rw [Walk.mem_edges_toSubgraph, hPe] at heP
        have heL' : e ∈ edgeUnion L' := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
        rw [hunion'] at heL'
        exact hnd'.2.2 e heP e heL' rfl
      · intro e
        simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.map_cons, List.flatten_cons,
          List.mem_append]
        constructor
        · rintro ⟨Q, rfl | hQ, heQ⟩
          · left; rwa [Walk.mem_edges_toSubgraph, hPe] at heQ
          · right; exact (hunion' e).mp (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩)
        · rintro (he1 | he2)
          · exact ⟨P, Or.inl rfl, by rw [Walk.mem_edges_toSubgraph, hPe]; exact he1⟩
          · rcases Set.mem_iUnion₂.mp ((hunion' e).mpr he2) with ⟨Q, hQ, heQ⟩
            exact ⟨Q, Or.inr hQ, heQ⟩
  obtain ⟨L, hL_len, hL_disj, hL_mem⟩ := hbuild ws hall hflat_nd
  have hL_cov : edgeUnion L = (canonC3Graph m).edgeSet := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rw [hL_mem]
    constructor
    · intro he
      have he' : s(x, y) ∈ edgeUnion L := (hL_mem _).mpr he
      rcases Set.mem_iUnion₂.mp he' with ⟨P, _, hPe⟩
      exact P.walk.toSubgraph.edgeSet_subset hPe
    · intro hxy
      have hcov_xy := hcov x (List.mem_finRange x) y (List.mem_finRange y)
      rcases hcov_xy with hfalse | hin
      · exact absurd hxy (by simp [canonC3Graph, hfalse])
      · exact hin
  have hle3 : L.length ≤ 3 := by omega
  refine ⟨L, ⟨hL_disj, hL_cov⟩, ?_, ?_⟩
  · intro _; simp only [Fintype.card_fin]; omega
  · intro _; simp only [Fintype.card_fin]; omega

/-- 1-line Boolean predicates classifying the 40 hard masks on `Fin 1024`. -/
private def has6Mask (m : Nat) : Bool :=
  (m &&& ((1 <<< 3) ||| (1 <<< 6) ||| (1 <<< 8) ||| (1 <<< 9))) != 0

private def degLe5Mask (m : Nat) : Bool :=
  (List.finRange 7).all (fun v => ((List.finRange 7).countP (fun w => canonC3Adj m v w)) ≤ 5)

private def connGp5Mask (m : Nat) : Bool :=
  ((m &&& ((1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 5) ||| (1 <<< 7))) != 0) ||
  (((m &&& ((1 <<< 3) ||| (1 <<< 9))) != 0) && ((m &&& ((1 <<< 6) ||| (1 <<< 8))) != 0))

private def gpEdgesMask (m : Nat) : Nat :=
  let m' := m ||| (1 <<< 2) ||| (1 <<< 4)
  (List.range 10).countP (fun k => ((m' >>> k) &&& 1) == 1)

private def isHardC3Mask (m : Nat) : Bool :=
  has6Mask m && degLe5Mask m && (!(connGp5Mask m) || decide (9 ≤ gpEdgesMask m))

/-- Explicit ≤ 3-path decompositions for ALL 40 hard masks (16 connected `exc` + 24 disconnected). -/
private def witness3Paths (m : Nat) : List (List (Fin 7)) :=
  match m with
  | 8 => [[4, 0, 1, 2, 6], [1, 3, 0, 2], [1, 5]]
  | 12 => [[3, 0, 1, 5, 2, 6], [3, 1, 2, 0, 4]]
  | 24 => [[3, 4, 0, 1, 2, 6], [2, 0, 3, 1, 5]]
  | 28 => [[3, 4, 0, 1, 5, 2, 6], [0, 2, 1, 3], [0, 3]]
  | 64 => [[4, 0, 1, 3, 6], [0, 2, 1, 5], [0, 3]]
  | 68 => [[2, 5, 1, 0, 3, 6], [3, 1, 2, 0, 4]]
  | 80 => [[2, 1, 0, 4, 3, 6], [2, 0, 3, 1, 5]]
  | 84 => [[2, 5, 1, 0, 4, 3, 6], [0, 2, 1, 3], [0, 3]]
  | 256 => [[2, 1, 0, 4, 6], [1, 3, 0, 2], [1, 5]]
  | 260 => [[2, 5, 1, 0, 4, 6], [0, 2, 1, 3], [0, 3]]
  | 272 => [[5, 1, 0, 3, 4, 6], [3, 1, 2, 0, 4]]
  | 276 => [[2, 5, 1, 0, 3, 4, 6], [3, 1, 2, 0, 4]]
  | 320 => [[2, 1, 0, 4, 6, 3], [2, 0, 3, 1, 5]]
  | 324 => [[2, 5, 1, 0, 3, 6, 4], [3, 1, 2, 0, 4]]
  | 336 => [[2, 1, 0, 3, 6, 4], [0, 4, 3, 1, 5], [0, 2]]
  | 340 => [[2, 5, 1, 0, 3, 4, 6], [4, 0, 2, 1, 3, 6]]
  | 491 => [[0, 1, 2, 3, 5, 4, 6], [0, 4, 2, 6, 3, 1, 5], [2, 0, 3]]
  | 512 => [[2, 0, 1, 5, 6], [2, 1, 3, 0, 4]]
  | 516 => [[4, 0, 1, 2, 5, 6], [2, 0, 3, 1, 5]]
  | 520 => [[2, 6, 5, 1, 0, 3], [3, 1, 2, 0, 4]]
  | 524 => [[2, 6, 5, 1, 0, 3], [3, 1, 2, 0, 4], [2, 5]]
  | 528 => [[3, 4, 0, 1, 5, 6], [0, 2, 1, 3], [0, 3]]
  | 532 => [[3, 4, 0, 1, 2, 5, 6], [2, 0, 3, 1, 5]]
  | 536 => [[2, 6, 5, 1, 0, 3, 4], [3, 1, 2, 0, 4]]
  | 540 => [[2, 6, 5, 1, 0, 3, 4], [3, 1, 2, 0, 4], [2, 5]]
  | 747 => [[0, 1, 2, 4, 5, 3, 6], [2, 6, 5, 1, 3, 0, 4], [0, 2, 3]]
  | 875 => [[0, 1, 2, 3, 5, 6, 4], [0, 4, 2, 6, 3, 1, 5], [2, 0, 3]]
  | 939 => [[0, 1, 2, 3, 5, 4, 6], [0, 3, 1, 5, 6, 2, 4], [2, 0, 4]]
  | 955 => [[0, 1, 2, 3, 5, 4, 6], [0, 3, 1, 5, 6, 2, 4], [2, 0, 4, 3]]
  | 971 => [[0, 1, 2, 3, 6, 4, 5], [0, 3, 1, 5, 6, 2, 4], [2, 0, 4]]
  | 987 => [[0, 1, 2, 3, 4, 6, 5], [0, 2, 4, 5, 1, 3], [2, 6, 3, 0, 4]]
  | 995 => [[0, 1, 2, 3, 5, 6, 4], [0, 2, 4, 5, 1, 3, 6], [3, 0, 4]]
  | 999 => [[0, 1, 2, 3, 5, 4, 6], [0, 4, 2, 5, 1, 3], [2, 0, 3, 6, 5]]
  | 1001 => [[0, 1, 2, 3, 5, 4, 6], [3, 1, 5, 6, 2, 0, 4], [0, 3, 6]]
  | 1002 => [[0, 1, 2, 4, 5, 3, 6], [0, 4, 6, 5, 1, 3], [3, 0, 2, 6]]
  | 1003 => [[0, 1, 2, 3, 5, 4, 6], [0, 4, 2, 6, 5, 1, 3], [2, 0, 3, 6]]
  | 1005 => [[0, 1, 2, 3, 5, 6, 4], [0, 4, 5, 1, 3, 6, 2], [3, 0, 2, 5]]
  | 1006 => [[0, 1, 2, 4, 5, 3, 6], [2, 5, 1, 3, 0, 4, 6], [0, 2, 6, 5]]
  | 1018 => [[0, 1, 2, 4, 3, 5, 6], [3, 1, 5, 4, 0, 2, 6], [0, 3, 6, 4]]
  | 1022 => [[0, 1, 2, 4, 3, 6, 5], [0, 4, 6, 2, 5, 1, 3], [2, 0, 3, 5, 4]]
  | _ => []

/-- Pure kernel-checked verification (ZERO `native_decide`, depth 32 via `Fin 32 × Fin 32`)
of ALL 40 hard `n = 7` `HasC3` masks! -/
private lemma all_hard_c3_masks_ok_2d :
    ∀ (hi lo : Fin 32), isHardC3Mask (hi.val * 32 + lo.val) = true →
      checkDecomp (hi.val * 32 + lo.val) (witness3Paths (hi.val * 32 + lo.val)) = true := by
  decide

private lemma all_hard_c3_masks_ok :
    ∀ m : Fin 1024, isHardC3Mask m.val = true → checkDecomp m.val (witness3Paths m.val) = true := by
  intro m hm
  have hdiv : (m.val / 32) * 32 + m.val % 32 = m.val := by omega
  have h := all_hard_c3_masks_ok_2d ⟨m.val / 32, by omega⟩ ⟨m.val % 32, by omega⟩
  simpa [hdiv] using h (by simpa [hdiv] using hm)

/-- Helper: extract the 10-bit mask of a canonical `HasC3` graph `H` on `Fin 7`. -/
private def extractC3Mask (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj] : Fin 1024 :=
  let b (x y : Fin 7) (k : Nat) : Nat := if H.Adj x y then 1 <<< k else 0
  let v := b 2 3 0 + b 2 4 1 + b 2 5 2 + b 2 6 3 + b 3 4 4 +
           b 3 5 5 + b 3 6 6 + b 4 5 7 + b 4 6 8 + b 5 6 9
  ⟨v, by
    dsimp only [v, b]
    split_ifs <;> omega⟩

private lemma has6_bits_2d :
    ∀ (hi lo : Fin 32), has6Mask (hi.val * 32 + lo.val) = true →
      canonC3Adj (hi.val * 32 + lo.val) 2 6 = true ∨ canonC3Adj (hi.val * 32 + lo.val) 3 6 = true ∨
      canonC3Adj (hi.val * 32 + lo.val) 4 6 = true ∨ canonC3Adj (hi.val * 32 + lo.val) 5 6 = true := by
  decide

private lemma connGp5_bits_2d :
    ∀ (hi lo : Fin 32), connGp5Mask (hi.val * 32 + lo.val) = true →
      (canonC3Adj (hi.val * 32 + lo.val) 2 3 = true ∨ canonC3Adj (hi.val * 32 + lo.val) 2 4 = true ∨
       canonC3Adj (hi.val * 32 + lo.val) 3 5 = true ∨ canonC3Adj (hi.val * 32 + lo.val) 4 5 = true) ∨
      ((canonC3Adj (hi.val * 32 + lo.val) 2 6 = true ∨ canonC3Adj (hi.val * 32 + lo.val) 5 6 = true) ∧
       (canonC3Adj (hi.val * 32 + lo.val) 3 6 = true ∨ canonC3Adj (hi.val * 32 + lo.val) 4 6 = true)) := by
  decide

private lemma gpEdges_two_miss_2d :
    ∀ (hi lo : Fin 32), gpEdgesMask (hi.val * 32 + lo.val) < 9 →
      ∃ (p q : Fin 10), p < q ∧
        let (x₁, y₁) := remPairs7[p.val]'(by simp [remPairs7])
        let (x₂, y₂) := remPairs7[q.val]'(by simp [remPairs7])
        (canonC3Adj (hi.val * 32 + lo.val) x₁ y₁ = false ∧ s(x₁, y₁) ≠ s((4 : Fin 7), 3) ∧ s(x₁, y₁) ≠ s((2 : Fin 7), 5)) ∧
        (canonC3Adj (hi.val * 32 + lo.val) x₂ y₂ = false ∧ s(x₂, y₂) ≠ s((4 : Fin 7), 3) ∧ s(x₂, y₂) ≠ s((2 : Fin 7), 5)) := by
  decide

private lemma has6_of_bits_2d :
    ∀ (hi lo : Fin 32),
      (canonC3Adj (hi.val * 32 + lo.val) 2 6 = true ∨ canonC3Adj (hi.val * 32 + lo.val) 3 6 = true ∨
       canonC3Adj (hi.val * 32 + lo.val) 4 6 = true ∨ canonC3Adj (hi.val * 32 + lo.val) 5 6 = true) →
      has6Mask (hi.val * 32 + lo.val) = true := by
  decide

/-- Helper: for any `m : Fin 1024` with `has6Mask m = true` and `connGp5Mask m = true`,
`bpC3Graph (canonC3Graph m) 0 1 2 3 4 5` is connected! -/
private lemma bpC3Graph_canon_connected (m : Fin 1024)
    (h6 : has6Mask m.val = true) (hc : connGp5Mask m.val = true) :
    (bpC3Graph (canonC3Graph m.val) (0 : Fin 7) 1 2 3 4 5 (by decide) (by decide)).Connected := by
  let G' := bpC3Graph (canonC3Graph m.val) (0 : Fin 7) 1 2 3 4 5 (by decide) (by decide)
  let v2 : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨2, by decide⟩
  let v3 : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨3, by decide⟩
  let v4 : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨4, by decide⟩
  let v5 : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨5, by decide⟩
  let v6 : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨6, by decide⟩
  have h34 : G'.Reachable v3 v4 := (show G'.Adj v3 v4 from Or.inr (Or.inl Sym2.eq_swap)).reachable
  have h25 : G'.Reachable v2 v5 := (show G'.Adj v2 v5 from Or.inr (Or.inr rfl)).reachable
  have hbit : ∀ (x y : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1}), canonC3Adj m.val x.1 y.1 = true → G'.Reachable x y :=
    fun x y h => (show G'.Adj x y from Or.inl h).reachable
  have hdiv : (m.val / 32) * 32 + m.val % 32 = m.val := by omega
  -- Show `G'.Reachable v2 v3` and `G'.Reachable v6 v2 ∨ G'.Reachable v6 v3`:
  have h6_reach : G'.Reachable v6 v2 ∨ G'.Reachable v6 v3 := by
    have h6_bits : canonC3Adj m.val 2 6 = true ∨ canonC3Adj m.val 3 6 = true ∨
        canonC3Adj m.val 4 6 = true ∨ canonC3Adj m.val 5 6 = true := by
      have h := has6_bits_2d ⟨m.val / 32, by omega⟩ ⟨m.val % 32, by omega⟩
      simpa [hdiv] using h (by simpa [hdiv] using h6)
    rcases h6_bits with h | h | h | h
    · exact Or.inl (hbit v2 v6 h).symm
    · exact Or.inr (hbit v3 v6 h).symm
    · exact Or.inr ((hbit v4 v6 h).symm.trans h34.symm)
    · exact Or.inl ((hbit v5 v6 h).symm.trans h25.symm)
  have h23 : G'.Reachable v2 v3 := by
    have hc_bits : (canonC3Adj m.val 2 3 = true ∨ canonC3Adj m.val 2 4 = true ∨
        canonC3Adj m.val 3 5 = true ∨ canonC3Adj m.val 4 5 = true) ∨
        ((canonC3Adj m.val 2 6 = true ∨ canonC3Adj m.val 5 6 = true) ∧
         (canonC3Adj m.val 3 6 = true ∨ canonC3Adj m.val 4 6 = true)) := by
      have h := connGp5_bits_2d ⟨m.val / 32, by omega⟩ ⟨m.val % 32, by omega⟩
      simpa [hdiv] using h (by simpa [hdiv] using hc)
    rcases hc_bits with (h | h | h | h) | ⟨h25_6, h34_6⟩
    · exact hbit v2 v3 h
    · exact (hbit v2 v4 h).trans h34.symm
    · exact h25.trans (hbit v3 v5 h).symm
    · exact h25.trans ((hbit v4 v5 h).symm.trans h34.symm)
    · have hr1 : G'.Reachable v2 v6 := h25_6.elim (hbit v2 v6) (fun h => h25.trans (hbit v5 v6 h))
      have hr2 : G'.Reachable v6 v3 := h34_6.elim (fun h => (hbit v3 v6 h).symm)
        (fun h => (hbit v4 v6 h).symm.trans h34.symm)
      exact hr1.trans hr2
  have hall : ∀ x : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1}, G'.Reachable v2 x := by
    rintro ⟨x, hx⟩
    have hx_cases : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
      fin_cases x <;> simp_all
    rcases hx_cases with rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact h23
    · exact h23.trans h34
    · exact h25
    · exact h6_reach.elim (fun h => h.symm) (fun h => h23.trans h.symm)
  have hne : Nonempty {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨v2⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ hne
  intro a b
  exact (hall a).symm.trans (hall b)

/-- Helper: if `gpEdgesMask m < 9`, then `bpC3Graph (canonC3Graph m) 0 1 2 3 4 5` is NOT a
`C2BPExceptionsAndC5.IsBPException`! -/
private lemma bpC3Graph_canon_not_exc (m : Fin 1024) (hlt : gpEdgesMask m.val < 9) :
    ¬ Erdos583.C2BPExceptionsAndC5.IsBPException
      (bpC3Graph (canonC3Graph m.val) (0 : Fin 7) 1 2 3 4 5 (by decide) (by decide)) := by
  let G' := bpC3Graph (canonC3Graph m.val) (0 : Fin 7) 1 2 3 4 5 (by decide) (by decide)
  -- Since `gpEdgesMask m < 9`, there are TWO DISTINCT non-adjacent pairs in `{2, 3, 4, 5, 6}`!
  have h2miss : ∃ (a₁ b₁ a₂ b₂ : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1}),
      a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ s(a₁, b₁) ≠ s(a₂, b₂) ∧ ¬ G'.Adj a₁ b₁ ∧ ¬ G'.Adj a₂ b₂ := by
    have hdiv : (m.val / 32) * 32 + m.val % 32 = m.val := by omega
    have h2m := gpEdges_two_miss_2d ⟨m.val / 32, by omega⟩ ⟨m.val % 32, by omega⟩ (by simpa [hdiv] using hlt)
    rw [hdiv] at h2m
    obtain ⟨p, q, hpq, h1, h2⟩ := h2m
    have hge2 : ∀ (i : Fin 10),
        (remPairs7[i.val]'(by simp [remPairs7])).1 ≠ 0 ∧ (remPairs7[i.val]'(by simp [remPairs7])).1 ≠ 1 ∧
        (remPairs7[i.val]'(by simp [remPairs7])).2 ≠ 0 ∧ (remPairs7[i.val]'(by simp [remPairs7])).2 ≠ 1 ∧
        (remPairs7[i.val]'(by simp [remPairs7])).1 ≠ (remPairs7[i.val]'(by simp [remPairs7])).2 := by
      decide
    have hpair_ne : ∀ (i j : Fin 10), i < j →
        s((remPairs7[i.val]'(by simp [remPairs7])).1, (remPairs7[i.val]'(by simp [remPairs7])).2) ≠
        s((remPairs7[j.val]'(by simp [remPairs7])).1, (remPairs7[j.val]'(by simp [remPairs7])).2) := by
      decide
    let e₁ := remPairs7[p.val]'(by simp [remPairs7])
    let e₂ := remPairs7[q.val]'(by simp [remPairs7])
    have hp_ok := hge2 p
    have hq_ok := hge2 q
    let a₁ : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨e₁.1, hp_ok.1, hp_ok.2.1⟩
    let b₁ : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨e₁.2, hp_ok.2.2.1, hp_ok.2.2.2.1⟩
    let a₂ : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨e₂.1, hq_ok.1, hq_ok.2.1⟩
    let b₂ : {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} := ⟨e₂.2, hq_ok.2.2.1, hq_ok.2.2.2.1⟩
    refine ⟨a₁, b₁, a₂, b₂, fun h => hp_ok.2.2.2.2 (congrArg Subtype.val h),
      fun h => hq_ok.2.2.2.2 (congrArg Subtype.val h), fun h => hpair_ne p q hpq ?_, ?_, ?_⟩
    · have := congrArg (Sym2.map Subtype.val) h
      simpa [a₁, b₁, a₂, b₂, Sym2.map_mk] using this
    · rintro (hG | he1 | he2)
      · exact Bool.false_ne_true (h1.1.symm.trans hG)
      · exact h1.2.1 he1
      · exact h1.2.2 he2
    · rintro (hG | he1 | he2)
      · exact Bool.false_ne_true (h2.1.symm.trans hG)
      · exact h2.2.1 he1
      · exact h2.2.2 he2
  obtain ⟨a₁, b₁, a₂, b₂, hab1, hab2, hne12, hna1, hna2⟩ := h2miss
  rintro (hK3 | hK5 | hK5e)
  · have h5 : Fintype.card {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} = 5 := by decide
    have := hK3.1; omega
  · exact hna1 (hK5.2 a₁ b₁ hab1)
  · obtain ⟨_, x, y, _, hall⟩ := hK5e
    have h1 : s(a₁, b₁) = s(x, y) := by
      by_contra hne; exact hna1 ((hall a₁ b₁).mpr ⟨hab1, hne⟩)
    have h2 : s(a₂, b₂) = s(x, y) := by
      by_contra hne; exact hna2 ((hall a₂ b₂).mpr ⟨hab2, hne⟩)
    exact hne12 (h1.trans h2.symm)

/-- Strong BP for every valid canonical `HasC3` graph on `Fin 7` (40 hard masks via `decide`,
800 easy masks via `C2BPBase` + `bp_C3_deg4_edge_two_common_lift`). -/
private lemma strongBP_canonC3Graph (m : Fin 1024)
    (h6_true : has6Mask m.val = true) (hdeg5_true : degLe5Mask m.val = true) :
    StrongBP (canonC3Graph m.val) := by
  classical
  by_cases hhard : isHardC3Mask m.val = true
  · exact strongBP_of_checkDecomp (all_hard_c3_masks_ok m hhard)
  · have heasy : connGp5Mask m.val = true ∧ gpEdgesMask m.val < 9 := by
      simp only [isHardC3Mask, h6_true, hdeg5_true, Bool.true_and, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, not_or] at hhard
      cases hcg : connGp5Mask m.val
      · exact absurd hcg hhard.1
      · exact ⟨rfl, Nat.lt_of_not_le hhard.2⟩
    let Gc := canonC3Graph m.val
    let G' := bpC3Graph Gc (0 : Fin 7) 1 2 3 4 5 (by decide) (by decide)
    have hconn' : G'.Connected := bpC3Graph_canon_connected m h6_true heasy.1
    have hnexc' : ¬ Erdos583.C2BPExceptionsAndC5.IsBPException G' := bpC3Graph_canon_not_exc m heasy.2
    have hcard5' : Fintype.card {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} ≤ 5 := by decide
    obtain ⟨L', hL', hlen'⟩ :=
      Erdos583.C2BPExceptionsAndC5.hasPathListDecomp_card_le_five_of_not_exc G' hconn' hcard5' hnexc'
    have hcard_eq5 : Fintype.card {z : Fin 7 // z ≠ 0 ∧ z ≠ 1} = 5 := by decide
    have hfin7 : ∀ y : Fin 7, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by decide
    have h01 : Gc.Adj 0 1 := by simp [Gc, canonC3Graph, canonC3Adj]
    have hN0 : Gc.neighborFinset 0 = {1, 2, 3, 4} := by
      ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hfin7 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Gc, canonC3Graph, canonC3Adj]
    have hN1 : Gc.neighborFinset 1 = {0, 2, 3, 5} := by
      ext y; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hfin7 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Gc, canonC3Graph, canonC3Adj]
    have hd0 : Gc.degree 0 = 4 := by rw [← Gc.card_neighborFinset_eq_degree, hN0]; simp
    have hd1 : Gc.degree 1 = 4 := by rw [← Gc.card_neighborFinset_eq_degree, hN1]; simp
    obtain ⟨Q, L_sub, hQL, hlen_sub, _, _, _, _, _⟩ :=
      bp_C3_deg4_edge_two_common_lift h01 hd0 hd1 hN0 hN1 (by decide) (by decide) (by decide) hL'
    refine ⟨Q :: L_sub, hQL, ?_, ?_⟩
    · intro _; simp only [List.length_cons, hlen_sub, Fintype.card_fin]; omega
    · intro _; simp only [List.length_cons, hlen_sub, Fintype.card_fin]; omega

/-- **Unconditional Proof of `C3SingleExcHyp` (`n = 7`):**
Every connected `G : SimpleGraph (Fin 7)` with `Δ(G) ≤ 5` and `HasC3 G` satisfies `StrongBP G`
(decomposes into `≤ 3` pure paths)! -/
theorem c3SingleExcHyp_proved : C3SingleExcHyp := by
  intro G _ hconn hΔ hC3
  classical
  obtain ⟨u, v, c₁, c₂, t₃, w₃, huv, hdu4, hdv4, hc₁₂, htw, hNu, hNv⟩ := hC3
  -- All 6 vertices `{u, v, c₁, c₂, t₃, w₃}` are pairwise distinct!
  have hNu_card : ({v, c₁, c₂, t₃} : Finset (Fin 7)).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu4]
  have hNv_card : ({u, c₁, c₂, w₃} : Finset (Fin 7)).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdv4]
  have h3_le : ∀ x y z : Fin 7, ({x, y, z} : Finset (Fin 7)).card ≤ 3 := by
    intro x y z
    have h1 := Finset.card_insert_le x ({y, z} : Finset (Fin 7))
    have h2 := Finset.card_insert_le y ({z} : Finset (Fin 7))
    simp at h2; omega
  have h4d : ∀ {a b c d : Fin 7}, ({a, b, c, d} : Finset (Fin 7)).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst h; have hle := h3_le a c d
      have heq : ({a, a, c, d} : Finset (Fin 7)) = {a, c, d} := by ext x; simp
      rw [heq] at hc; omega
    · intro h; subst h; have hle := h3_le a b d
      have heq : ({a, b, a, d} : Finset (Fin 7)) = {a, b, d} := by ext x; simp; tauto
      rw [heq] at hc; omega
    · intro h; subst h; have hle := h3_le a b c
      have heq : ({a, b, c, a} : Finset (Fin 7)) = {a, b, c} := by ext x; simp; tauto
      rw [heq] at hc; omega
    · intro h; subst h; have hle := h3_le a b d
      have heq : ({a, b, b, d} : Finset (Fin 7)) = {a, b, d} := by ext x; simp
      rw [heq] at hc; omega
    · intro h; subst h; have hle := h3_le a b c
      have heq : ({a, b, c, b} : Finset (Fin 7)) = {a, b, c} := by ext x; simp; tauto
      rw [heq] at hc; omega
    · intro h; subst h; have hle := h3_le a b c
      have heq : ({a, b, c, c} : Finset (Fin 7)) = {a, b, c} := by ext x; simp
      rw [heq] at hc; omega
  have hdu := h4d hNu_card
  have hdv := h4d hNv_card
  have hu_adj : ∀ x ∈ ({v, c₁, c₂, t₃} : Finset (Fin 7)), G.Adj u x := fun x hx =>
    (mem_neighborFinset G u x).mp (hNu ▸ hx)
  have hv_adj : ∀ x ∈ ({u, c₁, c₂, w₃} : Finset (Fin 7)), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hNv ▸ hx)
  have huc₁ : G.Adj u c₁ := hu_adj c₁ (by simp)
  have huc₂ : G.Adj u c₂ := hu_adj c₂ (by simp)
  have hut₃ : G.Adj u t₃ := hu_adj t₃ (by simp)
  have hvw₃ : G.Adj v w₃ := hv_adj w₃ (by simp)
  -- Pick the unique 7th vertex `z ∉ {u, v, c₁, c₂, t₃, w₃}`!
  let S6 : Finset (Fin 7) := {u, v, c₁, c₂, t₃, w₃}
  have hS6_lt : S6.card < (Finset.univ : Finset (Fin 7)).card := by
    have hle : S6.card ≤ 6 := by
      refine (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le v ({c₁, c₂, t₃, w₃} : Finset (Fin 7))
        have := Finset.card_insert_le c₁ ({c₂, t₃, w₃} : Finset (Fin 7))
        have := Finset.card_insert_le c₂ ({t₃, w₃} : Finset (Fin 7))
        have := Finset.card_insert_le t₃ ({w₃} : Finset (Fin 7))
        simp at *; omega)
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨z, _, hz_out⟩ := Finset.exists_mem_notMem_of_card_lt_card hS6_lt
  simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_out
  -- Build bijection `e : Fin 7 ≃ Fin 7` sending `0..6 ↦ u, v, c₁, c₂, t₃, w₃, z`:
  let f7 : Fin 7 → Fin 7
    | 0 => u | 1 => v | 2 => c₁ | 3 => c₂ | 4 => t₃ | 5 => w₃ | 6 => z
  have hf7_inj : Function.Injective f7 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f7] at hab <;> first
      | rfl
      | exact absurd hab huv.ne
      | exact absurd hab huv.ne.symm
      | exact absurd hab huc₁.ne
      | exact absurd hab huc₁.ne.symm
      | exact absurd hab huc₂.ne
      | exact absurd hab huc₂.ne.symm
      | exact absurd hab hut₃.ne
      | exact absurd hab hut₃.ne.symm
      | exact absurd hab hdv.2.2.1
      | exact absurd hab hdv.2.2.1.symm
      | exact absurd hab hdu.1
      | exact absurd hab hdu.1.symm
      | exact absurd hab hdu.2.1
      | exact absurd hab hdu.2.1.symm
      | exact absurd hab hdu.2.2.1
      | exact absurd hab hdu.2.2.1.symm
      | exact absurd hab hvw₃.ne
      | exact absurd hab hvw₃.ne.symm
      | exact absurd hab hc₁₂
      | exact absurd hab hc₁₂.symm
      | exact absurd hab hdu.2.2.2.2.1
      | exact absurd hab hdu.2.2.2.2.1.symm
      | exact absurd hab hdv.2.2.2.2.1
      | exact absurd hab hdv.2.2.2.2.1.symm
      | exact absurd hab hdu.2.2.2.2.2
      | exact absurd hab hdu.2.2.2.2.2.symm
      | exact absurd hab hdv.2.2.2.2.2
      | exact absurd hab hdv.2.2.2.2.2.symm
      | exact absurd hab htw
      | exact absurd hab htw.symm
      | exact absurd hab.symm hz_out.1
      | exact absurd hab hz_out.1
      | exact absurd hab.symm hz_out.2.1
      | exact absurd hab hz_out.2.1
      | exact absurd hab.symm hz_out.2.2.1
      | exact absurd hab hz_out.2.2.1
      | exact absurd hab.symm hz_out.2.2.2.1
      | exact absurd hab hz_out.2.2.2.1
      | exact absurd hab.symm hz_out.2.2.2.2.1
      | exact absurd hab hz_out.2.2.2.2.1
      | exact absurd hab.symm hz_out.2.2.2.2.2
      | exact absurd hab hz_out.2.2.2.2.2
  let e : Fin 7 ≃ Fin 7 := Equiv.ofBijective f7 (Finite.injective_iff_bijective.mp hf7_inj)
  let H : SimpleGraph (Fin 7) := SimpleGraph.comap e G
  let iso : H ≃g G := { toEquiv := e, map_rel_iff' := by intro x y; rfl }
  -- Prove `H = canonC3Graph m.val` where `m := extractC3Mask H`!
  let m : Fin 1024 := extractC3Mask H
  have hH_0 : ∀ y : Fin 7, H.Adj 0 y ↔ (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4) := by
    intro y
    change G.Adj (f7 0) (f7 y) ↔ _
    rw [show f7 0 = u from rfl, ← mem_neighborFinset, hNu]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have h1 : f7 y = v ↔ y = 1 := ⟨fun h => hf7_inj h, fun h => h ▸ rfl⟩
    have h2 : f7 y = c₁ ↔ y = 2 := ⟨fun h => hf7_inj h, fun h => h ▸ rfl⟩
    have h3 : f7 y = c₂ ↔ y = 3 := ⟨fun h => hf7_inj h, fun h => h ▸ rfl⟩
    have h4 : f7 y = t₃ ↔ y = 4 := ⟨fun h => hf7_inj h, fun h => h ▸ rfl⟩
    rw [h1, h2, h3, h4]
  have hH_1 : ∀ y : Fin 7, H.Adj 1 y ↔ (y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 5) := by
    intro y
    change G.Adj (f7 1) (f7 y) ↔ _
    rw [show f7 1 = v from rfl, ← mem_neighborFinset, hNv]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have h0 : f7 y = u ↔ y = 0 := ⟨fun h => hf7_inj h, fun h => h ▸ rfl⟩
    have h2 : f7 y = c₁ ↔ y = 2 := ⟨fun h => hf7_inj h, fun h => h ▸ rfl⟩
    have h3 : f7 y = c₂ ↔ y = 3 := ⟨fun h => hf7_inj h, fun h => h ▸ rfl⟩
    have h5 : f7 y = w₃ ↔ y = 5 := ⟨fun h => hf7_inj h, fun h => h ▸ rfl⟩
    rw [h0, h2, h3, h5]
  have hH_eq : H = canonC3Graph m.val := by
    have hbit_eq : ∀ (x y : Fin 7), (H.Adj x y ↔ canonC3Adj m.val x y = true) := by
      have htest : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
          let v := (if b0 then 1 <<< 0 else 0) + (if b1 then 1 <<< 1 else 0) +
                   (if b2 then 1 <<< 2 else 0) + (if b3 then 1 <<< 3 else 0) +
                   (if b4 then 1 <<< 4 else 0) + (if b5 then 1 <<< 5 else 0) +
                   (if b6 then 1 <<< 6 else 0) + (if b7 then 1 <<< 7 else 0) +
                   (if b8 then 1 <<< 8 else 0) + (if b9 then 1 <<< 9 else 0)
          canonC3Adj v 2 3 = b0 ∧ canonC3Adj v 2 4 = b1 ∧ canonC3Adj v 2 5 = b2 ∧
          canonC3Adj v 2 6 = b3 ∧ canonC3Adj v 3 4 = b4 ∧ canonC3Adj v 3 5 = b5 ∧
          canonC3Adj v 3 6 = b6 ∧ canonC3Adj v 4 5 = b7 ∧ canonC3Adj v 4 6 = b8 ∧
          canonC3Adj v 5 6 = b9 := by decide
      have hm_bits := htest (decide (H.Adj 2 3)) (decide (H.Adj 2 4)) (decide (H.Adj 2 5))
        (decide (H.Adj 2 6)) (decide (H.Adj 3 4)) (decide (H.Adj 3 5)) (decide (H.Adj 3 6))
        (decide (H.Adj 4 5)) (decide (H.Adj 4 6)) (decide (H.Adj 5 6))
      have hm_val : m.val =
          (if decide (H.Adj 2 3) then 1 <<< 0 else 0) + (if decide (H.Adj 2 4) then 1 <<< 1 else 0) +
          (if decide (H.Adj 2 5) then 1 <<< 2 else 0) + (if decide (H.Adj 2 6) then 1 <<< 3 else 0) +
          (if decide (H.Adj 3 4) then 1 <<< 4 else 0) + (if decide (H.Adj 3 5) then 1 <<< 5 else 0) +
          (if decide (H.Adj 3 6) then 1 <<< 6 else 0) + (if decide (H.Adj 4 5) then 1 <<< 7 else 0) +
          (if decide (H.Adj 4 6) then 1 <<< 8 else 0) + (if decide (H.Adj 5 6) then 1 <<< 9 else 0) := by
        simp [m, extractC3Mask]
      dsimp only at hm_bits
      rw [← hm_val] at hm_bits
      have hfin : ∀ z : Fin 7, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by decide
      intro x y
      rcases hfin x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hfin y with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (simp only [canonC3Adj_irrefl, Bool.false_eq_true, iff_false]; exact H.loopless.irrefl _)
        | (rw [hH_0]; simp [canonC3Adj])
        | (rw [H.adj_comm, hH_0]; simp [canonC3Adj])
        | (rw [hH_1]; simp [canonC3Adj])
        | (rw [H.adj_comm, hH_1]; simp [canonC3Adj])
        | (rw [hm_bits.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.1]; simp)
        | (rw [hm_bits.2.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.1]; simp)
        | (rw [hm_bits.2.2.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.2.1]; simp)
        | (rw [hm_bits.2.2.2.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.2.2.1]; simp)
        | (rw [hm_bits.2.2.2.2.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.2.2.2.1]; simp)
        | (rw [hm_bits.2.2.2.2.2.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.2.2.2.2.1]; simp)
        | (rw [hm_bits.2.2.2.2.2.2.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.2.2.2.2.2.1]; simp)
        | (rw [hm_bits.2.2.2.2.2.2.2.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.2.2.2.2.2.2.1]; simp)
        | (rw [hm_bits.2.2.2.2.2.2.2.2.1]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.2.2.2.2.2.2.2.1]; simp)
        | (rw [hm_bits.2.2.2.2.2.2.2.2.2]; simp)
        | (rw [H.adj_comm, canonC3Adj_symm, hm_bits.2.2.2.2.2.2.2.2.2]; simp)
    ext x y; exact hbit_eq x y
  let iso' : canonC3Graph m.val ≃g G := {
    toEquiv := e
    map_rel_iff' := by intro x y; rw [← hH_eq]; rfl
  }
  -- Suffices to prove `StrongBP (canonC3Graph m.val)`!
  suffices hSB : StrongBP (canonC3Graph m.val) by
    exact strongBP_of_iso iso' hSB
  -- Verify `has6Mask m.val = true` and `degLe5Mask m.val = true` from `hconn` and `hΔ`:
  have hH_conn : (canonC3Graph m.val).Connected := by
    have hne : Nonempty (Fin 7) := ⟨0⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro a b
    obtain ⟨p⟩ := hconn (e a) (e b)
    exact ⟨(p.map iso'.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b)⟩
  have hH_Δ : ∀ x : Fin 7, (canonC3Graph m.val).degree x ≤ 5 := by
    intro x
    have hdeg : (canonC3Graph m.val).degree x = G.degree (e x) := by
      rw [← (canonC3Graph m.val).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have hmap : ((canonC3Graph m.val).neighborFinset x).image e = G.neighborFinset (e x) := by
        ext y; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact iso'.map_rel_iff.mpr hw
        · intro hy; exact ⟨e.symm y, by simpa [iso'] using iso'.symm.map_rel_iff.mpr hy, by simp⟩
      rw [← hmap, Finset.card_image_of_injective _ e.injective]
    rw [hdeg]; exact hΔ _
  have h6_true : has6Mask m.val = true := by
    obtain ⟨p⟩ := hH_conn 6 0
    cases p with
    | @cons _ w _ h6w _ =>
      have hw_ne : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by
        have h0 : ¬ (canonC3Graph m.val).Adj 6 0 := by simp [canonC3Graph, canonC3Adj]
        have h1 : ¬ (canonC3Graph m.val).Adj 6 1 := by simp [canonC3Graph, canonC3Adj]
        have h66 : w ≠ 6 := h6w.ne.symm
        fin_cases w
        · exact absurd h6w h0
        · exact absurd h6w h1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd rfl h66
      have h6_bits : canonC3Adj m.val 2 6 = true ∨ canonC3Adj m.val 3 6 = true ∨
          canonC3Adj m.val 4 6 = true ∨ canonC3Adj m.val 5 6 = true := by
        rcases hw_ne with rfl | rfl | rfl | rfl
        · exact Or.inl (by rw [canonC3Adj_symm]; exact h6w)
        · exact Or.inr (Or.inl (by rw [canonC3Adj_symm]; exact h6w))
        · exact Or.inr (Or.inr (Or.inl (by rw [canonC3Adj_symm]; exact h6w)))
        · exact Or.inr (Or.inr (Or.inr (by rw [canonC3Adj_symm]; exact h6w)))
      have hdiv : (m.val / 32) * 32 + m.val % 32 = m.val := by omega
      have h := has6_of_bits_2d ⟨m.val / 32, by omega⟩ ⟨m.val % 32, by omega⟩
      simpa [hdiv] using h (by simpa [hdiv] using h6_bits)
  have hdeg5_true : degLe5Mask m.val = true := by
    simp only [degLe5Mask, List.all_eq_true, decide_eq_true_eq]
    intro v _
    have hcnt : (List.finRange 7).countP (fun w => canonC3Adj m.val v w) = (canonC3Graph m.val).degree v := by
      rw [← (canonC3Graph m.val).card_neighborFinset_eq_degree, List.countP_eq_length_filter]
      have hnodup : ((List.finRange 7).filter (fun w => canonC3Adj m.val v w)).Nodup :=
        (List.nodup_finRange 7).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1; ext w
      rw [List.mem_toFinset, List.mem_filter, mem_neighborFinset]
      simp [canonC3Graph]
    rw [hcnt]; exact hH_Δ v
  exact strongBP_canonC3Graph m h6_true hdeg5_true

/- ## Part 2: `HalfCleanExc` Master Induction Skeleton for `Erdos583.erdos_583.R2.H1` -/

/-- The finset of even-degree vertices of `G`. -/
def evenVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V => Even (G.degree v))

/-- `G` is a Bonamy–Perrett exception `{K₃, K₅, K₅ - e}` AND `B₀` contains ALL even vertices of `G`. -/
def IsExcFull {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B₀ : Finset V) : Prop :=
  IsBPException G ∧ B₀ = evenVerts G

open scoped Classical in
/-- **Book Proof #6 Inductive Invariant (`HalfCleanExc`):**
For every subset `B₀ ⊆ V_E(G)` of even-degree vertices, there exists a clean decomposition `L` of `G`
hitting at most `|B₀| / 2` vertices of `B₀`, EXCEPT when `(G, B₀)` is `IsExcFull` (i.e., `G ∈ {K₃,
K₅, K₅ - e}` and `B₀ = V_E(G)`), in which case `2 * |B₀ ∩ S| ≤ |B₀| + 1`. -/
def HalfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ B₀ : Finset V, (∀ v ∈ B₀, Even (G.degree v)) →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card + (if IsExcFull G B₀ then 1 else 0)

/-- `HalfClean G` implies `HalfCleanExc G` immediately. -/
theorem halfCleanExc_of_halfClean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hhc : HalfClean G) : HalfCleanExc G := by
  intro B₀ hB₀
  obtain ⟨L, hclean, hle⟩ := hhc B₀ hB₀
  exact ⟨L, hclean, hle.trans (Nat.le_add_right _ _)⟩

/-- Every `IsEvenForest` graph satisfies `HalfCleanExc` (via `C5TriFreeCactusPTree.halfClean_of_evenForest`). -/
theorem halfCleanExc_of_evenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfor : IsEvenForest G) : HalfCleanExc G :=
  halfCleanExc_of_halfClean (halfClean_of_evenForest G hfor)

/-- On ANY graph with `6 ≤ |V|`, `IsBPException G` is false, so `HalfCleanExc G` implies FULL `HalfClean G`! -/
theorem halfClean_of_halfCleanExc_of_card_ge_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h6 : 6 ≤ Fintype.card V)
    (hhc : HalfCleanExc G) : HalfClean G := by
  intro B₀ hB₀
  obtain ⟨L, hclean, hle⟩ := hhc B₀ hB₀
  have hnot : ¬ IsExcFull G B₀ := fun h => by
    rcases card_of_isBPException h.1 with h3 | h5 <;> omega
  simp only [hnot, ↓reduceIte, add_zero] at hle
  exact ⟨L, hclean, hle⟩

/-- Transport `HalfCleanExc` along any graph isomorphism `e : G₁ ≃g G₂`. -/
theorem halfCleanExc_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (h1 : HalfCleanExc G₁) : HalfCleanExc G₂ := by
  classical
  have hdeg : ∀ v : V₁, G₂.degree (e v) = G₁.degree v := fun v => by
    rw [← G₂.card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
    have hmap : (G₁.neighborFinset v).image e = G₂.neighborFinset (e v) := by
      ext y; simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact e.map_rel_iff.mpr hz
      · intro hy; exact ⟨e.symm y, by simpa using e.symm.map_rel_iff.mpr hy, by simp⟩
    rw [← hmap, Finset.card_image_of_injective _ e.injective]
  intro B₀ hB₀
  let B₁ : Finset V₁ := B₀.image e.symm
  have hB₁_ev : ∀ v ∈ B₁, Even (G₁.degree v) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    rw [← hdeg (e.symm w), e.apply_symm_apply]; exact hB₀ w hw
  obtain ⟨L₁, hclean₁, hle₁⟩ := h1 B₁ hB₁_ev
  let g : PathPiece G₁ → PathPiece G₂ := PathPiece.map e.toHom e.injective
  let L₂ : List (PathPiece G₂) := L₁.map g
  have hmap_edge : ∀ P : PathPiece G₁,
      (g P).walk.toSubgraph.edgeSet = Sym2.map e '' P.walk.toSubgraph.edgeSet := by
    intro P; ext x
    simp only [g, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
      Set.mem_image]; rfl
  have hdec₂ : IsPathListDecomp G₂ L₂ := by
    constructor
    · rw [PairwiseEdgeDisj, List.pairwise_map]
      refine hclean₁.1.1.imp_of_mem (fun {A B} _ _ hAB => ?_)
      rw [hmap_edge A, hmap_edge B]
      exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective) hAB
    · ext x
      simp only [edgeUnion, L₂, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨P, _, rfl⟩, hx⟩; exact (g P).walk.toSubgraph.edgeSet_subset hx
      · intro hx
        induction x using Sym2.ind with | _ a b =>
        have h1' : s(e.symm a, e.symm b) ∈ edgeUnion L₁ := by
          rw [hclean₁.1.2]; exact e.symm.map_rel_iff.mpr hx
        rcases Set.mem_iUnion₂.mp h1' with ⟨P, hPL, hPx⟩
        refine ⟨g P, ⟨P, hPL, rfl⟩, ?_⟩
        rw [hmap_edge P]
        exact ⟨s(e.symm a, e.symm b), hPx, by simp [Sym2.map_mk]⟩
  have hec_eq : ∀ v : V₁, endCount L₂ (e v) = endCount L₁ v := by
    have hgen : ∀ (M : List (PathPiece G₁)) (v : V₁), endCount (M.map g) (e v) = endCount M v := by
      intro M v; induction M with
      | nil => rfl
      | cons P rest ih =>
        simp only [List.map_cons, endCount_cons]
        have h1' : (e v = (g P).fst ∨ e v = (g P).snd) ↔ (v = P.fst ∨ v = P.snd) := by
          simp [g, PathPiece.map, e.injective.eq_iff]
        simp [h1', ih]
    exact hgen L₁
  have hclean₂ : IsCleanDecomp G₂ L₂ := by
    refine ⟨hdec₂, ?_, ?_⟩
    · intro w hw
      have hw' : Odd (G₁.degree (e.symm w)) := by rwa [← hdeg (e.symm w), e.apply_symm_apply]
      have := hec_eq (e.symm w); rw [e.apply_symm_apply] at this
      rw [this]; exact hclean₁.2.1 (e.symm w) hw'
    · intro w hw
      have hw' : Even (G₁.degree (e.symm w)) := by rwa [← hdeg (e.symm w), e.apply_symm_apply]
      have := hec_eq (e.symm w); rw [e.apply_symm_apply] at this
      rw [this]; exact hclean₁.2.2 (e.symm w) hw'
  have hcard_B : B₁.card = B₀.card := Finset.card_image_of_injective _ e.symm.injective
  have hcard_inter : (B₀ ∩ evenSupport G₂ L₂).card = (B₁ ∩ evenSupport G₁ L₁).card := by
    have hmap : (B₁ ∩ evenSupport G₁ L₁).image e = B₀ ∩ evenSupport G₂ L₂ := by
      ext w; simp only [Finset.mem_image, Finset.mem_inter, mem_evenSupport]
      constructor
      · rintro ⟨v, ⟨hvB, hvE, hvec⟩, rfl⟩
        rcases Finset.mem_image.mp hvB with ⟨w', hw', hveq⟩
        have hww' : e v = w' := by rw [← hveq, e.apply_symm_apply]
        exact ⟨hww' ▸ hw', by rw [hdeg v]; exact hvE, by rw [hec_eq v]; exact hvec⟩
      · rintro ⟨hwB, hwE, hwec⟩
        refine ⟨e.symm w, ⟨Finset.mem_image.mpr ⟨w, hwB, rfl⟩, ?_, ?_⟩, e.apply_symm_apply w⟩
        · rw [← hdeg (e.symm w), e.apply_symm_apply]; exact hwE
        · rw [← hec_eq (e.symm w), e.apply_symm_apply]; exact hwec
    rw [← hmap, Finset.card_image_of_injective _ e.injective]
  have hexc_iff : IsExcFull G₁ B₁ ↔ IsExcFull G₂ B₀ := by
    constructor <;> rintro ⟨hexc, hB_eq⟩
    · refine ⟨(isBPException_iff_of_iso e).mp hexc, ?_⟩
      ext w; simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      have hm : e.symm w ∈ B₁ ↔ e.symm w ∈ evenVerts G₁ := by rw [hB_eq]
      simp only [B₁, evenVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [← hdeg (e.symm w), e.apply_symm_apply] at hm
      rw [← hm]
      exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨w', hw', heq⟩ => e.symm.injective heq ▸ hw'⟩
    · refine ⟨(isBPException_iff_of_iso e).mpr hexc, ?_⟩
      ext v; simp only [B₁, evenVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hdeg v]
      have hm : e v ∈ B₀ ↔ Even (G₂.degree (e v)) := by
        rw [hB_eq]; simp [evenVerts]
      rw [← hm]
      exact ⟨fun ⟨w, hw, heq⟩ => (by rw [← heq, e.apply_symm_apply]; exact hw),
        fun h => ⟨e v, h, e.symm_apply_apply v⟩⟩
  refine ⟨L₂, hclean₂, ?_⟩
  rw [hcard_inter, ← hcard_B]
  simpa [hexc_iff] using hle₁

open scoped Classical in
/-- **Connected-Component Assembly for `HalfCleanExc` (`halfCleanExc_of_components`):**
Given a (possibly disconnected) graph `G`, `B₀ ⊆ V_E(G)`, and `HalfCleanExc` on every connected
component `c` of `G`, produces a clean decomposition `L` of `G` together with per-component lists
`L_of c`, exact `endCount` preservation, and the exact budget:
`2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card + (# exc_full components)`! -/
theorem halfCleanExc_of_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₀ : Finset V) (hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    (hcomp : ∀ c : G.ConnectedComponent,
      HalfCleanExc (G.induce {x : V | G.connectedComponentMk x = c})) :
    let S_of (c : G.ConnectedComponent) : Set V := {x | G.connectedComponentMk x = c}
    let H_of (c : G.ConnectedComponent) := G.induce (S_of c)
    let B₀_of (c : G.ConnectedComponent) : Finset (S_of c) :=
      Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀)
    ∃ (L : List (PathPiece G)) (L_of : ∀ c : G.ConnectedComponent, List (PathPiece (H_of c))),
      IsCleanDecomp G L ∧
      (∀ c : G.ConnectedComponent, IsCleanDecomp (H_of c) (L_of c)) ∧
      (∀ (c : G.ConnectedComponent) (x : S_of c), endCount L x.1 = endCount (L_of c) x) ∧
      2 * (B₀ ∩ evenSupport G L).card ≤
        B₀.card + (Finset.univ.filter (fun c : G.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card := by
  classical
  let S_of (c : G.ConnectedComponent) : Set V := {x | G.connectedComponentMk x = c}
  let H_of (c : G.ConnectedComponent) := G.induce (S_of c)
  let B₀_of (c : G.ConnectedComponent) : Finset (S_of c) :=
    Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀)
  have hB₀_c_ev : ∀ (c : G.ConnectedComponent) (x : S_of c), x ∈ B₀_of c → Even ((H_of c).degree x) := by
    intro c x hx
    rw [degree_induce_component c x]
    exact hB₀ x.1 (Finset.mem_filter.mp hx).2
  have hex_c : ∀ c : G.ConnectedComponent,
      ∃ L_c : List (PathPiece (H_of c)), IsCleanDecomp (H_of c) L_c ∧
        2 * (B₀_of c ∩ evenSupport (H_of c) L_c).card ≤
          (B₀_of c).card + (if IsExcFull (H_of c) (B₀_of c) then 1 else 0) :=
    fun c => hcomp c (B₀_of c) (hB₀_c_ev c)
  let L_of (c : G.ConnectedComponent) : List (PathPiece (H_of c)) := Classical.choose (hex_c c)
  have hL_of_spec : ∀ c : G.ConnectedComponent,
      IsCleanDecomp (H_of c) (L_of c) ∧
      2 * (B₀_of c ∩ evenSupport (H_of c) (L_of c)).card ≤
        (B₀_of c).card + (if IsExcFull (H_of c) (B₀_of c) then 1 else 0) :=
    fun c => Classical.choose_spec (hex_c c)
  let cs : List G.ConnectedComponent := Finset.univ.toList
  have hnd : cs.Nodup := Finset.nodup_toList Finset.univ
  have hcomb := combine_component_lists cs hnd L_of (fun c _ => (hL_of_spec c).1.1.1)
  let L : List (PathPiece G) := (cs.map (fun c => (L_of c).map liftInduce)).flatten
  have hL_dec : IsPathListDecomp G L := by
    refine ⟨hcomb.2.1, ?_⟩
    rw [hcomb.2.2]
    ext e; simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, _, e', he', rfl⟩
      rw [(hL_of_spec c).1.1.2] at he'
      induction e' using Sym2.ind with | _ x y => exact he'
    · intro heG
      induction e using Sym2.ind with | _ x y =>
      let c := G.connectedComponentMk x
      have hyc : G.connectedComponentMk y = c := (ConnectedComponent.sound heG.reachable).symm
      refine ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), s(⟨x, rfl⟩, ⟨y, hyc⟩), ?_, by simp [Sym2.map_mk]⟩
      rw [(hL_of_spec c).1.1.2]; exact heG
  -- Exact `endCount` preservation across connected components!
  have hend_eq : ∀ (c : G.ConnectedComponent) (x : S_of c), endCount L x.1 = endCount (L_of c) x := by
    intro c x
    have hmap_ec : ∀ (c' : G.ConnectedComponent),
        endCount ((L_of c').map liftInduce) x.1 = if c' = c then endCount (L_of c) x else 0 := by
      intro c'
      by_cases hcc : c' = c
      · subst hcc; rw [if_pos rfl]
        have hgen : ∀ (M : List (PathPiece (H_of c'))),
            endCount (M.map liftInduce) x.1 = endCount M x := by
          intro M; induction M with
          | nil => rfl
          | cons P rest ih =>
            simp only [List.map_cons, endCount_cons]
            have h1 : (x.1 = (liftInduce P).fst ∨ x.1 = (liftInduce P).snd) ↔ (x = P.fst ∨ x = P.snd) := by
              simp [liftInduce, PathPiece.map, Subtype.ext_iff]
            simp [h1, ih]
        exact hgen (L_of c')
      · rw [if_neg hcc]
        have hgen : ∀ (M : List (PathPiece (H_of c'))), endCount (M.map liftInduce) x.1 = 0 := by
          intro M; induction M with
          | nil => rfl
          | cons P rest ih =>
            simp only [List.map_cons, endCount_cons, ih, add_zero]
            have hne1 : x.1 ≠ (liftInduce P).fst := fun h => by
              change x.1 = P.fst.1 at h
              exact hcc (P.fst.2.symm.trans (by rw [← h]; exact x.2))
            have hne2 : x.1 ≠ (liftInduce P).snd := fun h => by
              change x.1 = P.snd.1 at h
              exact hcc (P.snd.2.symm.trans (by rw [← h]; exact x.2))
            simp [hne1, hne2]
        exact hgen (L_of c')
    have hflat_ec : ∀ (ds : List G.ConnectedComponent), ds.Nodup →
        endCount (ds.map (fun c' => (L_of c').map liftInduce)).flatten x.1 =
        if c ∈ ds then endCount (L_of c) x else 0 := by
      intro ds hds
      induction ds with
      | nil => simp [endCount]
      | cons d ds' ih =>
        have hnd' := List.nodup_cons.mp hds
        rw [List.map_cons, List.flatten_cons, endCount_append, hmap_ec d, ih hnd'.2]
        by_cases hdc : d = c
        · subst hdc; simp [hnd'.1]
        · simp [hdc, Ne.symm hdc]
    rw [hflat_ec cs hnd, if_pos (Finset.mem_toList.mpr (Finset.mem_univ c))]
  have hL_clean : IsCleanDecomp G L := by
    refine ⟨hL_dec, ?_, ?_⟩
    · intro v hv
      let c := G.connectedComponentMk v
      have hv' : Odd ((H_of c).degree ⟨v, rfl⟩) := by rw [degree_induce_component c ⟨v, rfl⟩]; exact hv
      rw [hend_eq c ⟨v, rfl⟩]; exact (hL_of_spec c).1.2.1 ⟨v, rfl⟩ hv'
    · intro v hv
      let c := G.connectedComponentMk v
      have hv' : Even ((H_of c).degree ⟨v, rfl⟩) := by rw [degree_induce_component c ⟨v, rfl⟩]; exact hv
      rw [hend_eq c ⟨v, rfl⟩]; exact (hL_of_spec c).1.2.2 ⟨v, rfl⟩ hv'
  -- Exact cardinality sums over connected components!
  have hB0_sum : B₀.card = ∑ c : G.ConnectedComponent, (B₀_of c).card := by
    have hbi : B₀ = Finset.univ.biUnion (fun c : G.ConnectedComponent => (B₀_of c).image Subtype.val) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, B₀_of,
        Finset.mem_filter, Subtype.exists]
      constructor
      · intro hv; exact ⟨G.connectedComponentMk v, v, rfl, hv, rfl⟩
      · rintro ⟨_, _, _, hv, rfl⟩; exact hv
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun c _ => Finset.card_image_of_injective _ Subtype.val_injective)
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨x₂, _, heq⟩
      exact hne (x₁.2.symm.trans (heq ▸ x₂.2))
  have hinter_sum : (B₀ ∩ evenSupport G L).card =
      ∑ c : G.ConnectedComponent, (B₀_of c ∩ evenSupport (H_of c) (L_of c)).card := by
    have hbi : B₀ ∩ evenSupport G L =
        Finset.univ.biUnion (fun c : G.ConnectedComponent =>
          (B₀_of c ∩ evenSupport (H_of c) (L_of c)).image Subtype.val) := by
      ext v
      simp only [Finset.mem_inter, mem_evenSupport, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, B₀_of, Finset.mem_filter, Subtype.exists]
      constructor
      · rintro ⟨hvB, hvE, hvec⟩
        let c := G.connectedComponentMk v
        refine ⟨c, v, rfl, ⟨hvB, ?_, ?_⟩, rfl⟩
        · rw [degree_induce_component c ⟨v, rfl⟩]; exact hvE
        · rw [← hend_eq c ⟨v, rfl⟩]; exact hvec
      · rintro ⟨c, w, hwc, ⟨hwB, hwE, hwec⟩, rfl⟩
        refine ⟨hwB, ?_, ?_⟩
        · rw [← degree_induce_component c ⟨w, hwc⟩]; exact hwE
        · rw [hend_eq c ⟨w, hwc⟩]; exact hwec
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun c _ => Finset.card_image_of_injective _ Subtype.val_injective)
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨x₂, _, heq⟩
      exact hne (x₁.2.symm.trans (heq ▸ x₂.2))
  have hbudget : 2 * (B₀ ∩ evenSupport G L).card ≤
      B₀.card + (Finset.univ.filter (fun c : G.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card := by
    rw [hinter_sum, hB0_sum, Finset.mul_sum]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => (hL_of_spec c).2)
    rw [Finset.sum_add_distrib] at hsum
    have hcnt : (∑ c : G.ConnectedComponent, if IsExcFull (H_of c) (B₀_of c) then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun c : G.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card := by
      rw [Finset.sum_boole, Nat.cast_id]
    rwa [hcnt] at hsum
  exact ⟨L, L_of, hL_clean, fun c => (hL_of_spec c).1, hend_eq, hbudget⟩

/- ### Exact Book Proof #6 Priority Predicates & Abstract Step Contracts -/

/-- **Universal Rule #2 (`HasRule2 G B₀`):**
A degree-4 vertex `v ∉ B₀` with at least 2 even-degree neighbors! -/
def HasRule2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B₀ : Finset V) : Prop :=
  ∃ v : V, G.degree v = 4 ∧ v ∉ B₀ ∧
    2 ≤ ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card

/-- **`C5_deg2` (`HasC5Deg2Any G`):**
A triangle `(a, b, c)` with `d(a) = 2`, `d(b) = 4`, and `d(c) ∈ {2, 4}` (covers BOTH `5A` and `5B`). -/
def HasC5Deg2Any {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ a b c : V,
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
    G.degree a = 2 ∧ G.degree b = 4 ∧ (G.degree c = 2 ∨ G.degree c = 4)

/-- **`C5_444` (`HasC5_444 G`):**
A triangle `(u, v, w)` with `d(u) = d(v) = d(w) = 4`. -/
def HasC5_444 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v w : V,
    G.Adj u v ∧ G.Adj v w ∧ G.Adj w u ∧
    G.degree u = 4 ∧ G.degree v = 4 ∧ G.degree w = 4

/-- Strong-induction hypothesis on `Fin m` (`m < n`) for `HalfCleanExc`. -/
def HC_IH (n : ℕ) : Prop :=
  ∀ (m : ℕ), m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.Connected → (∀ v : Fin m, H.degree v ≤ 5) → HalfCleanExc H

/-- Base contract (`n ≤ 5`): discharged by `C1HalfCleanC3AndC5`. -/
def HCBaseLeFiveHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → n ≤ 5 → HalfCleanExc G

/-- Universal Rule #2 contract: discharged by `C5HalfCleanCore`. -/
def HCRule2StepHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → 6 ≤ n →
    ¬ IsEvenForest G →
    ∀ B₀ : Finset (Fin n), (∀ v ∈ B₀, Even (G.degree v)) →
    HasRule2 G B₀ → HC_IH n →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- `C1` contract: discharged by `C5HalfCleanCore`. -/
def HCC1StepHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → 6 ≤ n →
    ¬ IsEvenForest G → HasC1 G →
    ∀ B₀ : Finset (Fin n), (∀ v ∈ B₀, Even (G.degree v)) →
    ¬ HasRule2 G B₀ → HC_IH n →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- `C2` contract: discharged by `C5HalfCleanCore`. -/
def HCC2StepHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → 6 ≤ n →
    ¬ IsEvenForest G → ¬ HasC1 G → HasC2 G →
    ∀ B₀ : Finset (Fin n), (∀ v ∈ B₀, Even (G.degree v)) →
    ¬ HasRule2 G B₀ → HC_IH n →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- `C5_deg2` (`5A` + `5B`) contract: discharged by `C1HalfCleanC3AndC5`. -/
def HCC5Deg2StepHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → 6 ≤ n →
    ¬ IsEvenForest G → ¬ HasC1 G → ¬ HasC2 G → HasC5Deg2Any G →
    ∀ B₀ : Finset (Fin n), (∀ v ∈ B₀, Even (G.degree v)) →
    ¬ HasRule2 G B₀ → HC_IH n →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- `C3` contract: discharged by `C1HalfCleanC3AndC5`. -/
def HCC3StepHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → 6 ≤ n →
    ¬ IsEvenForest G → ¬ HasC1 G → ¬ HasC2 G → ¬ HasC5Deg2Any G → HasC3 G →
    ∀ B₀ : Finset (Fin n), (∀ v ∈ B₀, Even (G.degree v)) →
    ¬ HasRule2 G B₀ → HC_IH n →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- `C4` contract: discharged by `C5HalfCleanCore`. -/
def HCC4StepHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → 6 ≤ n →
    ¬ IsEvenForest G → ¬ HasC1 G → ¬ HasC2 G → ¬ HasC5Deg2Any G → ¬ HasC3 G → HasC4 G →
    ∀ B₀ : Finset (Fin n), (∀ v ∈ B₀, Even (G.degree v)) →
    ¬ HasRule2 G B₀ → HC_IH n →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- `C5_444` (`K₅ - e` and `K₅` blocks) contract: discharged by `C1HalfCleanC3AndC5`. -/
def HCC5444StepHyp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v : Fin n, G.degree v ≤ 5) → 6 ≤ n →
    ¬ IsEvenForest G → ¬ HasC1 G → ¬ HasC2 G → ¬ HasC5Deg2Any G → ¬ HasC3 G → ¬ HasC4 G →
    HasC5_444 G →
    ∀ B₀ : Finset (Fin n), (∀ v ∈ B₀, Even (G.degree v)) →
    ¬ HasRule2 G B₀ → HC_IH n →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- **Master `HalfCleanExc` Strong-Induction Skeleton (`halfCleanExc_master_of_steps`):**
Follows Book Proof #6's exact deadlock-free priority chain (`n ≤ 5` → `IsEvenForest` → `Rule #2` →
`C1` → `C2` → `C5_deg2` → `C3` → `C4` → `C5_444`) on `Fin n` and transports to arbitrary `[Fintype V]`! -/
theorem halfCleanExc_master_of_steps
    (hBase : HCBaseLeFiveHyp)
    (hRule2 : HCRule2StepHyp)
    (hC1 : HCC1StepHyp)
    (hC2 : HCC2StepHyp)
    (hC5d2 : HCC5Deg2StepHyp)
    (hC3 : HCC3StepHyp)
    (hC4 : HCC4StepHyp)
    (hC5_444 : HCC5444StepHyp)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) :
    HalfCleanExc G := by
  classical
  have hFin : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, H.degree v ≤ 5) → HalfCleanExc H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H _ hHconn hHΔ
      by_cases h5 : n ≤ 5
      · exact hBase n H hHconn hHΔ h5
      · have h6 : 6 ≤ n := by omega
        by_cases hEF : IsEvenForest H
        · exact halfCleanExc_of_evenForest H hEF
        · intro B₀ hB₀
          have lift_le : (∃ L : List (PathPiece H), IsCleanDecomp H L ∧
              2 * (B₀ ∩ evenSupport H L).card ≤ B₀.card) →
              ∃ L : List (PathPiece H), IsCleanDecomp H L ∧
                2 * (B₀ ∩ evenSupport H L).card ≤ B₀.card + (if IsExcFull H B₀ then 1 else 0) :=
            fun ⟨L, hc, hle⟩ => ⟨L, hc, hle.trans (Nat.le_add_right _ _)⟩
          apply lift_le
          by_cases hR2 : HasRule2 H B₀
          · exact hRule2 n H hHconn hHΔ h6 hEF B₀ hB₀ hR2 ih
          · by_cases hc1 : HasC1 H
            · exact hC1 n H hHconn hHΔ h6 hEF hc1 B₀ hB₀ hR2 ih
            · by_cases hc2 : HasC2 H
              · exact hC2 n H hHconn hHΔ h6 hEF hc1 hc2 B₀ hB₀ hR2 ih
              · by_cases hc5d2 : HasC5Deg2Any H
                · exact hC5d2 n H hHconn hHΔ h6 hEF hc1 hc2 hc5d2 B₀ hB₀ hR2 ih
                · by_cases hc3 : HasC3 H
                  · exact hC3 n H hHconn hHΔ h6 hEF hc1 hc2 hc5d2 hc3 B₀ hB₀ hR2 ih
                  · by_cases hc4 : HasC4 H
                    · exact hC4 n H hHconn hHΔ h6 hEF hc1 hc2 hc5d2 hc3 hc4 B₀ hB₀ hR2 ih
                    · -- `bp_lemma_3_2_dichotomy` yields `HasC5 H`, and `¬ HasC5Deg2Any H` forces `HasC5_444 H`!
                      have hc5_444 : HasC5_444 H := by
                        rcases bp_lemma_3_2_dichotomy H hHconn hHΔ with h | h | h | h | h | h
                        · exact absurd h hEF
                        · have h3 : Fintype.card (Fin n) = 3 := h.1
                          simp at h3; omega
                        · exact absurd h hc1
                        · exact absurd h hc3
                        · exact absurd h hc4
                        · obtain ⟨u, v, w, huv, hvw, hwu, hdu, hdv, hdw⟩ := h
                          rcases hdv with hv2 | hv4
                          · exact absurd ⟨v, u, w, huv.symm, hwu.symm, hvw.symm, hv2, hdu, hdw⟩ hc5d2
                          · rcases hdw with hw2 | hw4
                            · exact absurd ⟨w, u, v, hwu, huv, hvw, hw2, hdu, Or.inr hv4⟩ hc5d2
                            · exact ⟨u, v, w, huv, hvw, hwu, hdu, hv4, hw4⟩
                      exact hC5_444 n H hHconn hHΔ h6 hEF hc1 hc2 hc5d2 hc3 hc4 hc5_444 B₀ hB₀ hR2 ih
  -- Transport from `Fin (Fintype.card V)` to arbitrary `V`:
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro x y; simp [G'] }
  have hG'conn : G'.Connected := by
    obtain ⟨v₀⟩ := hconn.nonempty
    have hne : Nonempty (Fin (Fintype.card V)) := ⟨e v₀⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro x y
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hG'Δ : ∀ v : Fin (Fintype.card V), G'.degree v ≤ 5 := fun v => by
    have hdeg : G'.degree v = G.degree (e.symm v) := by
      rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have hmap : (G.neighborFinset (e.symm v)).image e = G'.neighborFinset v := by
        ext y; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [iso] using iso.map_rel_iff.mpr hz
        · intro hy; refine ⟨e.symm y, ?_, by simp⟩; exact iso.symm.map_rel_iff.mpr hy
      rw [← hmap, Finset.card_image_of_injective _ e.injective]
    rw [hdeg]; exact hΔ _
  exact halfCleanExc_of_iso iso.symm (hFin (Fintype.card V) G' hG'conn hG'Δ)

/-- Transport `IsTwoConnected` along a graph isomorphism `e : B₁ ≃g B₂`. -/
private lemma isTwoConnected_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂}
    (e : B₁ ≃g B₂) (h2c : IsTwoConnected B₁) : IsTwoConnected B₂ := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact h2c.1, ?_, ?_⟩
  · obtain ⟨v₀⟩ := h2c.2.1.nonempty
    have hne : Nonempty W₂ := ⟨e v₀⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro x y
    obtain ⟨p⟩ := h2c.2.1 (e.symm x) (e.symm y)
    exact ⟨(p.map e.toHom).copy (by simp) (by simp)⟩
  · intro x
    have hconn1 := h2c.2.2 (e.symm x)
    obtain ⟨⟨w₀, hw₀⟩⟩ := hconn1.nonempty
    have hne : Nonempty {z : W₂ // z ∈ ({x}ᶜ : Set W₂)} :=
      ⟨⟨e w₀, fun h => hw₀ (by simpa using congrArg e.symm h)⟩⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : e.symm a ∈ ({e.symm x}ᶜ : Set W₁) := fun h => ha (by simpa using congrArg e h)
    have hb' : e.symm b ∈ ({e.symm x}ᶜ : Set W₁) := fun h => hb (by simpa using congrArg e h)
    obtain ⟨p⟩ := hconn1 ⟨e.symm a, ha'⟩ ⟨e.symm b, hb'⟩
    let fSub : {z : W₁ // z ∈ ({e.symm x}ᶜ : Set W₁)} → {z : W₂ // z ∈ ({x}ᶜ : Set W₂)} :=
      fun z => ⟨e z.1, fun h => z.2 (by simpa using congrArg e.symm h)⟩
    let homSub : (B₁.induce ({e.symm x}ᶜ : Set W₁)) →g (B₂.induce ({x}ᶜ : Set W₂)) :=
      ⟨fSub, fun h => e.map_rel_iff.mpr h⟩
    exact ⟨(p.map homSub).copy (Subtype.ext (e.apply_symm_apply a)) (Subtype.ext (e.apply_symm_apply b))⟩

/-- Transport `PTree` along a graph isomorphism `e : B₁ ≃g B₂`. -/
private lemma pTree_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂}
    (e : B₁ ≃g B₂) (hpt : PTree B₁) : PTree B₂ := by
  intro y t ht
  let t₁ : W₁ → ℕ := fun v => t (e v)
  have ht₁ : ∀ v : W₁, v ≠ e.symm y → t₁ v ≤ 2 := fun v hv =>
    ht (e v) (fun h => hv (by rw [← h, e.symm_apply_apply]))
  obtain ⟨L₁, hL₁, hy₁, hsum₁⟩ := hpt (e.symm y) t₁ ht₁
  let g : PathPiece B₁ → PathPiece B₂ := PathPiece.map e.toHom e.injective
  let L₂ : List (PathPiece B₂) := L₁.map g
  have hmap_edge : ∀ P : PathPiece B₁,
      (g P).walk.toSubgraph.edgeSet = Sym2.map e '' P.walk.toSubgraph.edgeSet := by
    intro P; ext x
    simp only [g, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
      Set.mem_image]; rfl
  have hL₂ : IsPathListDecomp B₂ L₂ := by
    constructor
    · rw [PairwiseEdgeDisj, List.pairwise_map]
      refine hL₁.1.imp_of_mem (fun {A B} _ _ hAB => ?_)
      rw [hmap_edge A, hmap_edge B]
      exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective) hAB
    · ext x
      simp only [edgeUnion, L₂, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨P, _, rfl⟩, hx⟩; exact (g P).walk.toSubgraph.edgeSet_subset hx
      · intro hx
        induction x using Sym2.ind with | _ a b =>
        have h1' : s(e.symm a, e.symm b) ∈ edgeUnion L₁ := by
          rw [hL₁.2]; exact e.symm.map_rel_iff.mpr hx
        rcases Set.mem_iUnion₂.mp h1' with ⟨P, hPL, hPx⟩
        refine ⟨g P, ⟨P, hPL, rfl⟩, ?_⟩
        rw [hmap_edge P]
        exact ⟨s(e.symm a, e.symm b), hPx, by simp [Sym2.map_mk]⟩
  have hec_eq : ∀ v : W₁, endCount L₂ (e v) = endCount L₁ v := by
    have hgen : ∀ (M : List (PathPiece B₁)) (v : W₁), endCount (M.map g) (e v) = endCount M v := by
      intro M v; induction M with
      | nil => rfl
      | cons P rest ih =>
        simp only [List.map_cons, endCount_cons]
        have h1' : (e v = (g P).fst ∨ e v = (g P).snd) ↔ (v = P.fst ∨ v = P.snd) := by
          simp [g, PathPiece.map, e.injective.eq_iff]
        simp [h1', ih]
    exact hgen L₁
  have hsum_eq : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L₂ v) (t v)) =
      (∑ v ∈ Finset.univ.erase (e.symm y), Nat.dist (endCount L₁ v) (t₁ v)) := by
    refine (Finset.sum_bij (fun v _ => e v) ?_ ?_ ?_ ?_).symm
    · intro v hv
      rw [Finset.mem_erase] at hv ⊢
      exact ⟨fun h => hv.1 (by rw [← h, e.symm_apply_apply]), Finset.mem_univ _⟩
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro w hw
      rw [Finset.mem_erase] at hw
      exact ⟨e.symm w, Finset.mem_erase.mpr ⟨fun h => hw.1 (e.symm.injective h), Finset.mem_univ _⟩,
        e.apply_symm_apply w⟩
    · intro v _; simp [hec_eq v, t₁]
  have hy_eq : endCount L₂ y = endCount L₁ (e.symm y) := by
    have := hec_eq (e.symm y); rwa [e.apply_symm_apply] at this
  refine ⟨L₂, hL₂, ?_, ?_⟩
  · rw [hsum_eq, ← Fintype.card_congr e.toEquiv]; exact hy₁
  · rw [hy_eq, hsum_eq, ← Fintype.card_congr e.toEquiv]; exact hsum₁

/-- **Master `R2.H1` Bridge (`erdos_583_R2_H1_of_halfCleanExc`):**
Every 2-connected finite simple graph `B` with `Δ(B) ≤ 5` satisfying `HalfCleanExc B` satisfies
**FULL `PTree B`** across ALL cardinalities `|V| ≥ 3`! -/
theorem erdos_583_R2_H1_of_halfCleanExc {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (_hΔ : ∀ v : V, B.degree v ≤ 5)
    (hhc : HalfCleanExc B) : PTree B := by
  have hge3 : 3 ≤ Fintype.card V := h2c.1
  by_cases h3 : Fintype.card V = 3
  · exact pTree_of_card_three B h3 h2c
  · by_cases h4 : Fintype.card V = 4
    · let e4 : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
      let B4 : SimpleGraph (Fin 4) := SimpleGraph.comap e4.symm B
      let iso : B ≃g B4 := { toEquiv := e4, map_rel_iff' := by intro x y; simp [B4] }
      exact pTree_of_iso iso.symm (Erdos583.C5K4.pTree_of_card_four B4 (isTwoConnected_of_iso iso h2c))
    · by_cases h5 : Fintype.card V = 5
      · let e5 : V ≃ Fin 5 := Fintype.equivFinOfCardEq h5
        let B5 : SimpleGraph (Fin 5) := SimpleGraph.comap e5.symm B
        let iso : B ≃g B5 := { toEquiv := e5, map_rel_iff' := by intro x y; simp [B5] }
        exact pTree_of_iso iso.symm (Erdos583.C6K5.pTree_of_card_five B5 (isTwoConnected_of_iso iso h2c))
      · have h6 : 6 ≤ Fintype.card V := by omega
        exact halfClean_implies_pTree_of_twoConnected h2c
          (halfClean_of_halfCleanExc_of_card_ge_six h6 hhc)

/-- **Master `Erdos583.erdos_583.R2.H1` Theorem (`erdos_583_R2_H1_of_steps`):**
Given the 8 local `HalfCleanExc` step contracts (`C5HalfCleanCore` + `C1HalfCleanC3AndC5`), EVERY
2-connected finite simple graph `B` with `Δ(B) ≤ 5` satisfies **FULL `PTree B`**! -/
theorem erdos_583_R2_H1_of_steps
    (hBase : HCBaseLeFiveHyp)
    (hRule2 : HCRule2StepHyp)
    (hC1 : HCC1StepHyp)
    (hC2 : HCC2StepHyp)
    (hC5d2 : HCC5Deg2StepHyp)
    (hC3 : HCC3StepHyp)
    (hC4 : HCC4StepHyp)
    (hC5_444 : HCC5444StepHyp)
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hΔ : ∀ v : V, B.degree v ≤ 5) :
    PTree B :=
  erdos_583_R2_H1_of_halfCleanExc B h2c hΔ
    (halfCleanExc_master_of_steps hBase hRule2 hC1 hC2 hC5d2 hC3 hC4 hC5_444 B h2c.2.1 hΔ)

end Erdos583.C3HalfCleanMasterSkeleton
