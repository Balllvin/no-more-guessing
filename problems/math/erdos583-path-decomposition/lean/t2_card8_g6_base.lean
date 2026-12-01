import T2EvenG4PTree

/-!
# Extended H2/Small-Block Reduction Base (`T2Card8G6Base`): `g = 6` `HasCleanAtTwo` Engine & Bucket Tables

Provides:
1. `checkClean4G6` Boolean checker & kernel-verified soundness theorem `clean4_of_checkClean4G6`
   converting any verified 4-path list on `Fin 8` into an `IsCleanDecomp B L` with `L.length ≤ 4`
   and `endCount L (e 5) = 2`.
2. Universal parity-uniqueness lemma `adj_iff_of_agree_except_one` + `symm_iff_of_lt`.
3. Pure kernel-`decide` verified witness tables for all 5 dense buckets (`b1`, `b2a`, `b2b`, `b3`, `b4`).
4. `clean_even_g_six_of_star3_nonadj_exc1_at_a` and `clean_even_g_six_of_forced_oddStar_at_a`:
   exposing `endCount L a = 2` directly from `C6UncondG6`'s star-absorption proofs.
-/

namespace Erdos583.T2Card8G6Base

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1OrderedEvenMatching
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6OddStarAndG7
open Erdos583.C6UncondG6
open Erdos583.T2EvenG4PTree

/- ## 1. `Fin 8` Clean 4-Path Verifier & Soundness Theorem -/

def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

def rowAdj (row : Fin 8 → Nat) (u v : Fin 8) : Bool := (row u).testBit v.val

def edgePair (u v : Fin 8) : Fin 8 × Fin 8 :=
  if u.val ≤ v.val then (u, v) else (v, u)

def pathEdges : List (Fin 8) → List (Fin 8 × Fin 8)
  | u :: v :: rest => edgePair u v :: pathEdges (v :: rest)
  | _ => []

def adjChain (adj : Fin 8 → Fin 8 → Bool) : List (Fin 8) → Bool
  | u :: v :: rest => adj u v && adjChain adj (v :: rest)
  | _ => true

def isPathOk (adj : Fin 8 → Fin 8 → Bool) (p : List (Fin 8)) : Bool :=
  (2 ≤ p.length) && p.Nodup && adjChain adj p

def lastOf (a : Fin 8) : List (Fin 8) → Fin 8
  | [] => a
  | b :: rest => lastOf b rest

def isEndOf (v : Fin 8) (p : List (Fin 8)) : Bool :=
  match p with
  | [] => false
  | a :: rest => (v == a) || (v == lastOf a rest)

def ecOf (ps : List (List (Fin 8))) (v : Fin 8) : Nat :=
  ps.countP (isEndOf v)

def degOf (adj : Fin 8 → Fin 8 → Bool) (v : Fin 8) : Nat :=
  fin8List.countP (fun u => adj v u)

def checkAdjSymmIrrefl (adj : Fin 8 → Fin 8 → Bool) : Bool :=
  fin8List.all (fun u => !adj u u && fin8List.all (fun v => adj u v == adj v u))

def checkClean4G6 (adj : Fin 8 → Fin 8 → Bool) (ps : List (List (Fin 8))) : Bool :=
  checkAdjSymmIrrefl adj &&
  (ps.length == 4) &&
  (ps.all (isPathOk adj)) &&
  (let es := ps.flatMap pathEdges
   es.Nodup &&
   fin8List.all (fun u => fin8List.all (fun v =>
     if u.val < v.val then adj u v == es.contains (u, v) else true))) &&
  (ecOf ps 5 == 2) &&
  fin8List.all (fun v =>
    let d := degOf adj v
    let c := ecOf ps v
    if d % 2 == 1 then c == 1 else (c == 0 || c == 2))

def checkRowValid (row : Fin 8 → Nat) : Bool :=
  let adj := rowAdj row
  checkAdjSymmIrrefl adj &&
  fin8List.all (fun v =>
    let d := degOf adj v
    (2 ≤ d) && (if v.val < 6 then d % 2 == 0 else d % 2 == 1))

private lemma mem_fin8List (u : Fin 8) : u ∈ fin8List := by
  fin_cases u <;> decide

private lemma nodup_fin8List : fin8List.Nodup := by decide

private lemma lastOf_mem_cons (a b : Fin 8) (rest : List (Fin 8)) :
    lastOf a (b :: rest) ∈ b :: rest := by
  induction rest generalizing a b with
  | nil => simp [lastOf]
  | cons c r ih =>
    simp only [lastOf]
    exact List.mem_cons_of_mem b (ih b c)

private lemma pathEdges_le : ∀ (p : List (Fin 8)) (q : Fin 8 × Fin 8),
    q ∈ pathEdges p → q.1.val ≤ q.2.val
  | [], _, h => by simp [pathEdges] at h
  | [_], _, h => by simp [pathEdges] at h
  | a :: b :: r, q, h => by
    simp only [pathEdges, List.mem_cons] at h
    rcases h with rfl | h'
    · unfold edgePair; split_ifs with hle
      · exact hle
      · dsimp only; omega
    · exact pathEdges_le (b :: r) q h'

/-- Convert a valid vertex list `a :: rest` into a `Walk` in `B` along `e : Fin 8 ≃ W`. -/
private def listToWalk {W : Type*} {B : SimpleGraph W} (e : Fin 8 ≃ W)
    (adj : Fin 8 → Fin 8 → Bool) (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true) :
    (a : Fin 8) → (rest : List (Fin 8)) → adjChain adj (a :: rest) = true →
    B.Walk (e a) (e (lastOf a rest))
  | _, [], _ => Walk.nil
  | a, b :: rest, h =>
    have hab : adj a b = true := by simp [adjChain] at h; exact h.1
    have hrest : adjChain adj (b :: rest) = true := by simp [adjChain] at h; exact h.2
    Walk.cons ((hadj a b).mpr hab) (listToWalk e adj hadj b rest hrest)

private lemma listToWalk_support {W : Type*} {B : SimpleGraph W} (e : Fin 8 ≃ W)
    (adj : Fin 8 → Fin 8 → Bool) (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true)
    (a : Fin 8) (rest : List (Fin 8)) (h : adjChain adj (a :: rest) = true) :
    (listToWalk e adj hadj a rest h).support = (a :: rest).map e := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [listToWalk, lastOf, Walk.support_cons, List.map_cons]
    congr 1
    exact ih b _

private lemma listToWalk_edges {W : Type*} {B : SimpleGraph W} (e : Fin 8 ≃ W)
    (adj : Fin 8 → Fin 8 → Bool) (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true)
    (a : Fin 8) (rest : List (Fin 8)) (h : adjChain adj (a :: rest) = true) :
    (listToWalk e adj hadj a rest h).edges =
      (pathEdges (a :: rest)).map (fun p => s(e p.1, e p.2)) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [listToWalk, lastOf, Walk.edges_cons, pathEdges, List.map_cons]
    congr 1
    · unfold edgePair; split_ifs; rfl; exact Sym2.eq_swap
    · exact ih b _

private def listToPiece {W : Type*} {B : SimpleGraph W} (e : Fin 8 ≃ W)
    (adj : Fin 8 → Fin 8 → Bool) (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true)
    (p : List (Fin 8)) (hp : isPathOk adj p = true) : PathPiece B :=
  match p, hp with
  | [], hp => by simp [isPathOk] at hp
  | a :: [], hp => by simp [isPathOk] at hp
  | a :: b :: rest, hp =>
    have hnd : (a :: b :: rest).Nodup := by
      simp only [isPathOk, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.2
    have hch : adjChain adj (a :: b :: rest) = true := by
      simp only [isPathOk, Bool.and_eq_true] at hp; exact hp.2
    { fst := e a
      snd := e (lastOf a (b :: rest))
      walk := listToWalk e adj hadj a (b :: rest) hch
      isPath := by
        rw [Walk.isPath_def, listToWalk_support]
        exact hnd.map e.injective
      ne_ends := by
        intro heq
        have ha_eq : a = lastOf a (b :: rest) := e.injective heq
        exact (List.nodup_cons.mp hnd).1 (ha_eq ▸ lastOf_mem_cons a b rest) }

private lemma listToPiece_edgeSet {W : Type*} {B : SimpleGraph W} (e : Fin 8 ≃ W)
    (adj : Fin 8 → Fin 8 → Bool) (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true)
    (p : List (Fin 8)) (hp : isPathOk adj p = true) (ed : Sym2 W) :
    ed ∈ (listToPiece e adj hadj p hp).walk.toSubgraph.edgeSet ↔
      ed ∈ (pathEdges p).map (fun q => s(e q.1, e q.2)) := by
  cases p with
  | nil => simp [isPathOk] at hp
  | cons a rest =>
    cases rest with
    | nil => simp [isPathOk] at hp
    | cons b r =>
      simp only [listToPiece, Walk.mem_edges_toSubgraph, listToWalk_edges]

private lemma listToPiece_end_iff {W : Type*} {B : SimpleGraph W} (e : Fin 8 ≃ W)
    (adj : Fin 8 → Fin 8 → Bool) (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true)
    (p : List (Fin 8)) (hp : isPathOk adj p = true) (v : Fin 8) :
    (e v = (listToPiece e adj hadj p hp).fst ∨ e v = (listToPiece e adj hadj p hp).snd) ↔
      isEndOf v p = true := by
  cases p with
  | nil => simp [isPathOk] at hp
  | cons a rest =>
    cases rest with
    | nil => simp [isPathOk] at hp
    | cons b r =>
      simp only [listToPiece, isEndOf, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (h | h)
        · exact Or.inl (e.injective h)
        · exact Or.inr (e.injective h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl

private lemma degOf_eq_degree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (e : Fin 8 ≃ W) (adj : Fin 8 → Fin 8 → Bool)
    (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true) (v : Fin 8) :
    degOf adj v = B.degree (e v) := by
  rw [← B.card_neighborFinset_eq_degree, degOf, List.countP_eq_length_filter]
  have hnd : (fin8List.filter (fun u => adj v u)).Nodup := nodup_fin8List.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : (fin8List.filter (fun u => adj v u)).toFinset.image e = B.neighborFinset (e v) := by
    ext w
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, mem_neighborFinset]
    constructor
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩
      exact (hadj v u).mpr hu
    · intro hw
      refine ⟨e.symm w, ⟨mem_fin8List _, (hadj v (e.symm w)).mp (by rwa [e.apply_symm_apply])⟩,
        e.apply_symm_apply w⟩
  rw [← heq, Finset.card_image_of_injective _ e.injective]

/-- **Master Soundness Theorem (`clean4_of_checkClean4G6`):**
If `checkClean4G6 adj ps = true` and `B` matches `adj` along `e : Fin 8 ≃ W`, then `B` admits a
clean 4-path decomposition `L` with `L.length ≤ 4` and `endCount L (e 5) = 2`! -/
theorem clean4_of_checkClean4G6 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (e : Fin 8 ≃ W) (adj : Fin 8 → Fin 8 → Bool)
    (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true)
    (ps : List (List (Fin 8)))
    (hok : checkClean4G6 adj ps = true) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ L.length ≤ 4 ∧ endCount L (e 5) = 2 := by
  simp only [checkClean4G6, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨hsym, hlen4⟩, hall_ok⟩, ⟨hes_nd, hcov⟩⟩, hec5⟩, hdeg_ec⟩
  have hnd_all : (ps.flatMap pathEdges).Nodup := of_decide_eq_true hes_nd
  let L : List (PathPiece B) := ps.attach.map (fun ⟨p, hp⟩ => listToPiece e adj hadj p (hall_ok p hp))
  have hL_len : L.length = 4 := by simp [L, hlen4]
  have hpair_inj : ∀ q₁ q₂ : Fin 8 × Fin 8,
      q₁ ∈ ps.flatMap pathEdges → q₂ ∈ ps.flatMap pathEdges →
      s(e q₁.1, e q₁.2) = s(e q₂.1, e q₂.2) → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hseq
    rcases List.mem_flatMap.mp hq₁ with ⟨p₁, _, hq₁'⟩
    rcases List.mem_flatMap.mp hq₂ with ⟨p₂, _, hq₂'⟩
    have h1 := pathEdges_le p₁ q₁ hq₁'
    have h2 := pathEdges_le p₂ q₂ hq₂'
    rw [Sym2.eq_iff] at hseq
    rcases hseq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (e.injective ha) (e.injective hb)
    · have ha' := e.injective ha
      have hb' := e.injective hb
      have heq12 : q₁.1 = q₁.2 := Fin.ext (by
        have := congrArg Fin.val ha'; have := congrArg Fin.val hb'; omega)
      exact Prod.ext (heq12.trans hb') (heq12.symm.trans ha')
  have hpd : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj]
    suffices ∀ (l : List (List (Fin 8))) (hl_ok : ∀ p ∈ l, isPathOk adj p = true),
        (l.flatMap pathEdges).Nodup →
        (∀ q₁ q₂, q₁ ∈ l.flatMap pathEdges → q₂ ∈ l.flatMap pathEdges →
          s(e q₁.1, e q₁.2) = s(e q₂.1, e q₂.2) → q₁ = q₂) →
        (l.attach.map (fun x => listToPiece e adj hadj x.1 (hl_ok x.1 x.2))).Pairwise
          (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) by
      exact this ps hall_ok hnd_all hpair_inj
    intro l
    induction l with
    | nil => intros; exact List.Pairwise.nil
    | cons p rest ih =>
      intro hl_ok hnd hpinj
      rw [List.attach_cons, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro Q hQ
        rw [List.mem_map] at hQ
        rcases hQ with ⟨⟨p', hp'⟩, hmem', rfl⟩
        rw [List.mem_map] at hmem'
        rcases hmem' with ⟨⟨a, ha⟩, _, heqa⟩
        have hap : a = p' := congrArg Subtype.val heqa
        subst hap
        rw [Set.disjoint_left]
        intro ed he1 he2
        rw [listToPiece_edgeSet] at he1 he2
        rcases List.mem_map.mp he1 with ⟨q₁, hq₁, rfl⟩
        rcases List.mem_map.mp he2 with ⟨q₂, hq₂, hseq⟩
        have hq₁_all : q₁ ∈ (p :: rest).flatMap pathEdges :=
          List.mem_flatMap.mpr ⟨p, List.mem_cons_self, hq₁⟩
        have hq₂_all : q₂ ∈ (p :: rest).flatMap pathEdges :=
          List.mem_flatMap.mpr ⟨a, List.mem_cons_of_mem _ ha, hq₂⟩
        have hqeq : q₁ = q₂ := hpinj q₁ q₂ hq₁_all hq₂_all hseq.symm
        subst hqeq
        rw [List.flatMap_cons, List.nodup_append] at hnd
        exact hnd.2.2 q₁ hq₁ q₁ (List.mem_flatMap.mpr ⟨a, ha, hq₂⟩) rfl
      · rw [List.flatMap_cons, List.nodup_append] at hnd
        have hrest_inj : ∀ q₁ q₂, q₁ ∈ rest.flatMap pathEdges → q₂ ∈ rest.flatMap pathEdges →
            s(e q₁.1, e q₁.2) = s(e q₂.1, e q₂.2) → q₁ = q₂ := fun q₁ q₂ h1 h2 hseq =>
          hpinj q₁ q₂ (List.mem_append_right _ h1) (List.mem_append_right _ h2) hseq
        have hih := ih (fun p' hp' => hl_ok p' (List.mem_cons_of_mem _ hp')) hnd.2.1 hrest_inj
        rw [List.map_map]
        exact hih
  have hu : edgeUnion L = B.edgeSet := by
    ext ed
    induction ed using Sym2.ind with
    | _ x y =>
      rw [edgeUnion, Set.mem_iUnion₂, SimpleGraph.mem_edgeSet]
      let u := e.symm x
      let v := e.symm y
      have hx : x = e u := (e.apply_symm_apply x).symm
      have hy : y = e v := (e.apply_symm_apply y).symm
      rw [hx, hy]
      have hiff_mem : (∃ P, ∃ (_ : P ∈ L), s(e u, e v) ∈ P.walk.toSubgraph.edgeSet) ↔
          edgePair u v ∈ ps.flatMap pathEdges := by
        constructor
        · rintro ⟨P, hPL, hed⟩
          simp only [L, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hPL
          rcases hPL with ⟨p, hp, rfl⟩
          rw [listToPiece_edgeSet] at hed
          rcases List.mem_map.mp hed with ⟨q, hq, hseq⟩
          have hq_all : q ∈ ps.flatMap pathEdges := List.mem_flatMap.mpr ⟨p, hp, hq⟩
          have hle_q := pathEdges_le p q hq
          have hq_eq : edgePair u v = q := by
            rw [Sym2.eq_iff] at hseq
            unfold edgePair
            rcases hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' := e.injective h1; have h2' := e.injective h2
              rw [← h1', ← h2', if_pos hle_q]
            · have h1' := e.injective h1; have h2' := e.injective h2
              rw [← h1', ← h2']
              split_ifs with hle2
              · have heq : q.1 = q.2 := Fin.ext (by omega)
                exact Prod.ext heq.symm heq
              · rfl
          rwa [hq_eq]
        · intro hmem
          rcases List.mem_flatMap.mp hmem with ⟨p, hp, hq⟩
          refine ⟨listToPiece e adj hadj p (hall_ok p hp), ?_, ?_⟩
          · simp only [L, List.mem_map, List.mem_attach, true_and, Subtype.exists]
            exact ⟨p, hp, rfl⟩
          · rw [listToPiece_edgeSet]
            refine List.mem_map.mpr ⟨edgePair u v, hq, ?_⟩
            unfold edgePair; split_ifs; rfl; exact Sym2.eq_swap
      rw [hiff_mem, hadj u v]
      by_cases huv : u = v
      · rw [huv]
        have hirr : adj v v = false := by
          simp only [checkAdjSymmIrrefl, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsym
          exact (hsym v (mem_fin8List v)).1
        rw [hirr]
        constructor
        · intro hmem
          rcases List.mem_flatMap.mp hmem with ⟨p, hp, hq⟩
          have hp_ok := hall_ok p hp
          have hch : adjChain adj p = true := by simp [isPathOk] at hp_ok; exact hp_ok.2
          have : ∀ l, adjChain adj l = true → ∀ q ∈ pathEdges l, adj q.1 q.2 = true := by
            intro l; induction l with
            | nil => intros _ _ h; simp [pathEdges] at h
            | cons a rest ih =>
              cases rest with
              | nil => intros _ _ h; simp [pathEdges] at h
              | cons b r =>
                intro hc q hq'
                simp only [adjChain, Bool.and_eq_true] at hc
                simp only [pathEdges, List.mem_cons] at hq'
                rcases hq' with rfl | hq''
                · unfold edgePair; split_ifs
                  · exact hc.1
                  · simp only [checkAdjSymmIrrefl, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hsym
                    rw [← (hsym a (mem_fin8List a)).2 b (mem_fin8List b)]; exact hc.1
                · exact ih hc.2 q hq''
          have h1 := this p hch (edgePair v v) hq
          simp [edgePair, hirr] at h1
        · intro h; cases h
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
        · have hc := hcov u (mem_fin8List u) v (mem_fin8List v)
          rw [if_pos hlt, beq_iff_eq] at hc
          have hep : edgePair u v = (u, v) := by unfold edgePair; rw [if_pos (le_of_lt hlt)]
          rw [hep, ← List.contains_iff_mem, hc]
        · have hc := hcov v (mem_fin8List v) u (mem_fin8List u)
          rw [if_pos hgt, beq_iff_eq] at hc
          have hsym_uv : adj u v = adj v u := by
            simp only [checkAdjSymmIrrefl, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hsym
            exact (hsym u (mem_fin8List u)).2 v (mem_fin8List v)
          have hep : edgePair u v = (v, u) := by unfold edgePair; rw [if_neg (by omega)]
          rw [hep, hsym_uv, ← List.contains_iff_mem, hc]
  have hec : ∀ v : Fin 8, endCount L (e v) = ecOf ps v := by
    intro v
    rw [endCount, ecOf]
    simp only [L, List.countP_map]
    have hcongr : ∀ x ∈ ps.attach,
        (((fun P : PathPiece B => decide (e v = P.fst ∨ e v = P.snd)) ∘
          fun x : {x // x ∈ ps} => listToPiece e adj hadj x.1 (hall_ok x.1 x.2)) x = true) ↔
        (isEndOf v x.1 = true) := by
      intro ⟨p, hp⟩ _
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact listToPiece_end_iff e adj hadj p (hall_ok p hp) v
    rw [List.countP_congr hcongr]
    have : ∀ (l : List (List (Fin 8))), l.attach.countP (fun x => isEndOf v x.1) = l.countP (isEndOf v) := by
      intro l; induction l with
      | nil => rfl
      | cons a r ih =>
        rw [List.attach_cons, List.countP_cons, List.countP_cons, List.countP_map]
        have hcomp : ((fun x : {x // x ∈ a :: r} => isEndOf v x.1) ∘
            fun x : {x // x ∈ r} => ⟨x.1, List.mem_cons_of_mem a x.2⟩) =
            (fun x : {x // x ∈ r} => isEndOf v x.1) := by funext ⟨y, h⟩; rfl
        rw [hcomp, ih]
    exact this ps
  refine ⟨L, ⟨⟨hpd, hu⟩, ?_, ?_⟩, by omega, by rw [hec 5]; exact hec5⟩
  · intro w hw_odd
    let v := e.symm w
    have hw : w = e v := (e.apply_symm_apply w).symm
    rw [hw, hec v]
    have hdv := degOf_eq_degree e adj hadj v
    have hodd_d : degOf adj v % 2 = 1 := by
      rw [hdv, ← hw]; exact Nat.odd_iff.mp hw_odd
    have hde := hdeg_ec v (mem_fin8List v)
    simp only [hodd_d, ↓reduceIte, beq_iff_eq] at hde
    exact hde
  · intro w hw_ev
    let v := e.symm w
    have hw : w = e v := (e.apply_symm_apply w).symm
    rw [hw, hec v]
    have hdv := degOf_eq_degree e adj hadj v
    have hev_d : degOf adj v % 2 = 0 := by
      rw [hdv, ← hw]; exact Nat.even_iff.mp hw_ev
    have hde := hdeg_ec v (mem_fin8List v)
    simp only [hev_d, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte, Bool.or_eq_true] at hde
    exact hde

/- ## 2. Universal Parity-Uniqueness Lemmas on `Fin 8` -/

/-- If `B` and `adj` agree on all edges incident to `i` EXCEPT possibly one edge `(i, k)`,
and `B.degree (e i)` and `degOf adj i` have the same parity, then they agree on `(i, k)` too! -/
lemma adj_iff_of_agree_except_one {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (e : Fin 8 ≃ W) (adj : Fin 8 → Fin 8 → Bool)
    {i k : Fin 8}
    (hother : ∀ j : Fin 8, j ≠ k → (B.Adj (e i) (e j) ↔ adj i j = true))
    (hpar : B.degree (e i) % 2 = degOf adj i % 2) :
    B.Adj (e i) (e k) ↔ adj i k = true := by
  have hdegB : B.degree (e i) = fin8List.countP (fun j => decide (B.Adj (e i) (e j))) := by
    rw [← B.card_neighborFinset_eq_degree, List.countP_eq_length_filter]
    have hnd : (fin8List.filter (fun j => decide (B.Adj (e i) (e j)))).Nodup := nodup_fin8List.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have heq : (fin8List.filter (fun j => decide (B.Adj (e i) (e j)))).toFinset.image e =
        B.neighborFinset (e i) := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_neighborFinset]
      constructor
      · rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact hj
      · intro hw; exact ⟨e.symm w, ⟨mem_fin8List _, by rwa [e.apply_symm_apply]⟩, e.apply_symm_apply w⟩
    rw [← heq, Finset.card_image_of_injective _ e.injective]
  have hsplit : ∀ (f : Fin 8 → Bool),
      fin8List.countP f = (if f k then 1 else 0) + (fin8List.erase k).countP f := by
    intro f
    have hperm : fin8List.Perm (k :: fin8List.erase k) := List.perm_cons_erase (mem_fin8List k)
    rw [hperm.countP_eq, List.countP_cons]; split_ifs <;> omega
  have hcongr : (fin8List.erase k).countP (fun j => decide (B.Adj (e i) (e j))) =
      (fin8List.erase k).countP (fun j => adj i j) := by
    apply List.countP_congr
    intro j hj
    have hjk : j ≠ k := by
      have hnd := nodup_fin8List
      have hperm := List.perm_cons_erase (mem_fin8List k)
      have hnd' := hperm.nodup_iff.mp hnd
      intro h; subst h; exact (List.nodup_cons.mp hnd').1 hj
    rw [decide_eq_true_eq]; exact hother j hjk
  rw [hdegB, degOf, hsplit, hsplit, hcongr] at hpar
  by_cases hB : B.Adj (e i) (e k) <;> cases hA : adj i k
  · simp [hB, hA] at hpar ⊢; omega
  · simp [hB]
  · simp [hB]
  · simp [hB, hA] at hpar ⊢; omega

lemma symm_iff_of_lt {W : Type*} {B : SimpleGraph W}
    (e : Fin 8 ≃ W) (adj : Fin 8 → Fin 8 → Bool)
    (hsym : checkAdjSymmIrrefl adj = true)
    (hlt : ∀ i j : Fin 8, i.val < j.val → (B.Adj (e i) (e j) ↔ adj i j = true)) :
    ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ adj i j = true := by
  simp only [checkAdjSymmIrrefl, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsym
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [(hsym i (mem_fin8List i)).1]
    simp
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
    · exact hlt i j h1
    · rw [(hsym i (mem_fin8List i)).2 j (mem_fin8List j), SimpleGraph.adj_comm]
      exact hlt j i h2

/- ## 3. Kernel-Verified Witness Tables for Buckets 1, 2a, 2b, 3, 4 -/

private def b1Row_0 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 111 | 5 => 159 | 6 => 31 | 7 => 32
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 111 | 5 => 159 | 6 => 158 | 7 => 97
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 111 | 5 => 159 | 6 => 157 | 7 => 98
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 111 | 5 => 159 | 6 => 28 | 7 => 35
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 111 | 5 => 159 | 6 => 155 | 7 => 100
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 111 | 5 => 159 | 6 => 26 | 7 => 37
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 111 | 5 => 159 | 6 => 25 | 7 => 38
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 111 | 5 => 159 | 6 => 152 | 7 => 103
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 111 | 5 => 159 | 6 => 151 | 7 => 104
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 111 | 5 => 159 | 6 => 22 | 7 => 41
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 111 | 5 => 159 | 6 => 21 | 7 => 42
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 111 | 5 => 159 | 6 => 148 | 7 => 107
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 111 | 5 => 159 | 6 => 19 | 7 => 44
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 111 | 5 => 159 | 6 => 146 | 7 => 109
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 111 | 5 => 159 | 6 => 145 | 7 => 110
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 111 | 5 => 159 | 6 => 16 | 7 => 47
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 175 | 5 => 159 | 6 => 143 | 7 => 112
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 175 | 5 => 159 | 6 => 14 | 7 => 49
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 175 | 5 => 159 | 6 => 13 | 7 => 50
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 175 | 5 => 159 | 6 => 140 | 7 => 115
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 175 | 5 => 159 | 6 => 11 | 7 => 52
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 175 | 5 => 159 | 6 => 138 | 7 => 117
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 175 | 5 => 159 | 6 => 137 | 7 => 118
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 175 | 5 => 159 | 6 => 8 | 7 => 55
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 175 | 5 => 159 | 6 => 7 | 7 => 56
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 175 | 5 => 159 | 6 => 134 | 7 => 121
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 175 | 5 => 159 | 6 => 133 | 7 => 122
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 175 | 5 => 159 | 6 => 4 | 7 => 59
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 175 | 5 => 159 | 6 => 131 | 7 => 124
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 175 | 5 => 159 | 6 => 2 | 7 => 61
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 175 | 5 => 159 | 6 => 1 | 7 => 62
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 175 | 5 => 159 | 6 => 128 | 7 => 127
  | _ => 0

private def b1Wit_0 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 2, 3, 4, 5, 7, 6, 1], [0, 3, 5, 2, 6, 4, 1], [5, 0, 4, 2, 1, 3, 6], [5, 1, 0, 7]]
  | 2 => [[0, 2, 3, 4, 6, 7, 5, 1], [0, 3, 6, 2, 5, 4, 1], [5, 3, 1, 2, 4, 0, 6], [5, 0, 1, 7]]
  | 3 => [[0, 2, 3, 6, 4, 5, 7, 1], [0, 3, 4, 2, 5, 1], [5, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 4 => [[0, 2, 3, 4, 5, 7, 6, 1], [0, 3, 6, 4, 2, 5, 1], [5, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 5 => [[0, 2, 7, 5, 3, 4, 6, 1], [0, 3, 2, 4, 5, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 6 => [[0, 2, 3, 6, 4, 5, 7, 1], [0, 3, 4, 2, 5, 1], [5, 0, 4, 1, 2, 7], [5, 3, 1, 0, 6]]
  | 7 => [[0, 2, 3, 4, 6, 7, 5, 1], [0, 3, 5, 4, 2, 7, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 8 => [[0, 2, 3, 4, 5, 7, 6, 1], [0, 3, 5, 2, 6, 4, 1], [5, 1, 2, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 9 => [[0, 2, 3, 7, 5, 4, 6, 1], [0, 3, 4, 2, 5, 1], [5, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 10 => [[0, 2, 6, 4, 3, 5, 7, 1], [0, 3, 2, 4, 5, 1], [5, 0, 4, 1, 3, 7], [5, 2, 1, 0, 6]]
  | 11 => [[0, 2, 3, 4, 6, 7, 5, 1], [0, 4, 2, 5, 3, 7, 1], [5, 4, 1, 3, 0, 7], [5, 0, 1, 2, 6]]
  | 12 => [[0, 2, 3, 7, 5, 4, 6, 1], [0, 3, 4, 2, 5, 1], [5, 0, 4, 1, 2, 7], [5, 3, 1, 0, 6]]
  | 13 => [[0, 2, 3, 4, 5, 7, 6, 1], [0, 4, 2, 7, 3, 5, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 4, 6]]
  | 14 => [[0, 2, 3, 4, 6, 7, 5, 1], [0, 3, 5, 4, 2, 7, 1], [5, 0, 4, 1, 3, 7], [5, 2, 1, 0, 6]]
  | 15 => []
  | 16 => [[0, 2, 3, 4, 5, 7, 6, 1], [0, 4, 2, 6, 3, 5, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 4, 7]]
  | 17 => [[0, 2, 4, 7, 5, 3, 6, 1], [0, 3, 2, 5, 4, 1], [5, 1, 3, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 18 => [[0, 2, 6, 3, 4, 5, 7, 1], [0, 4, 2, 3, 5, 1], [5, 0, 3, 1, 4, 7], [5, 2, 1, 0, 6]]
  | 19 => [[0, 2, 3, 6, 7, 4, 5, 1], [0, 3, 4, 2, 5, 7, 1], [5, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 20 => [[0, 2, 4, 7, 5, 3, 6, 1], [0, 3, 2, 5, 4, 1], [5, 0, 4, 3, 1, 2, 7], [5, 1, 0, 6]]
  | 21 => [[0, 2, 3, 4, 5, 7, 6, 1], [0, 3, 5, 2, 7, 4, 1], [5, 1, 2, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 22 => [[0, 2, 3, 6, 7, 4, 5, 1], [0, 3, 4, 2, 5, 7, 1], [5, 0, 4, 1, 2, 7], [5, 3, 1, 0, 6]]
  | 23 => []
  | 24 => [[0, 3, 4, 7, 5, 2, 6, 1], [0, 2, 3, 5, 4, 1], [5, 0, 4, 2, 1, 3, 7], [5, 1, 0, 6]]
  | 25 => [[0, 2, 3, 4, 5, 7, 6, 1], [0, 3, 7, 4, 2, 5, 1], [5, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 26 => [[0, 2, 6, 7, 3, 4, 5, 1], [0, 3, 2, 5, 7, 4, 1], [5, 0, 4, 2, 1, 7], [5, 3, 1, 0, 6]]
  | 27 => []
  | 28 => [[0, 2, 3, 4, 5, 7, 6, 1], [0, 3, 5, 2, 7, 4, 1], [5, 0, 4, 2, 1, 3, 7], [5, 1, 0, 6]]
  | 29 => []
  | 30 => []
  | 31 => []
  | _ => []

private def b1Row_1 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 7 | 7 => 32
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 134 | 7 => 97
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 133 | 7 => 98
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 4 | 7 => 35
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 131 | 7 => 100
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 2 | 7 => 37
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 1 | 7 => 38
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 128 | 7 => 103
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 143 | 7 => 104
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 14 | 7 => 41
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 13 | 7 => 42
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 140 | 7 => 107
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 11 | 7 => 44
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 138 | 7 => 109
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 137 | 7 => 110
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 8 | 7 => 47
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 151 | 7 => 112
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 22 | 7 => 49
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 21 | 7 => 50
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 148 | 7 => 115
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 19 | 7 => 52
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 146 | 7 => 117
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 145 | 7 => 118
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 16 | 7 => 55
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 31 | 7 => 56
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 158 | 7 => 121
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 157 | 7 => 122
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 28 | 7 => 59
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 155 | 7 => 124
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 26 | 7 => 61
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 25 | 7 => 62
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 152 | 7 => 127
  | _ => 0

private def b1Wit_1 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 3, 2, 4, 5, 7, 6, 1], [0, 2, 5, 3, 1], [5, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 2 => [[0, 3, 2, 6, 7, 5, 4, 1], [0, 4, 2, 5, 3, 1], [5, 0, 2, 1, 7], [5, 1, 0, 6]]
  | 3 => []
  | 4 => [[0, 3, 2, 4, 5, 7, 6, 1], [0, 2, 5, 3, 1], [5, 0, 4, 1, 2, 7], [5, 1, 0, 6]]
  | 5 => []
  | 6 => []
  | 7 => []
  | 8 => [[0, 2, 3, 6, 7, 5, 4, 1], [0, 3, 5, 2, 6, 1], [5, 1, 2, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 9 => [[0, 2, 4, 5, 7, 3, 6, 1], [0, 3, 2, 5, 1], [5, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 10 => [[0, 2, 6, 3, 7, 5, 4, 1], [0, 4, 2, 3, 5, 1], [5, 0, 3, 1, 7], [5, 2, 1, 0, 6]]
  | 11 => [[0, 2, 3, 6, 7, 5, 4, 1], [0, 4, 2, 5, 3, 7, 1], [5, 1, 3, 0, 7], [5, 0, 1, 2, 6]]
  | 12 => [[0, 2, 4, 5, 7, 3, 6, 1], [0, 3, 2, 5, 1], [5, 0, 4, 1, 2, 7], [5, 3, 1, 0, 6]]
  | 13 => [[0, 2, 3, 6, 7, 5, 4, 1], [0, 4, 2, 7, 3, 5, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 6]]
  | 14 => [[0, 2, 3, 6, 7, 5, 4, 1], [0, 4, 2, 5, 3, 7, 1], [5, 0, 3, 1, 2, 7], [5, 1, 0, 6]]
  | 15 => []
  | 16 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 4, 2, 5, 1], [5, 0, 3, 1, 2, 6], [5, 4, 1, 0, 6, 7]]
  | 17 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 4, 2, 5, 1], [5, 4, 1, 3, 0, 7], [5, 0, 1, 2, 6]]
  | 18 => [[0, 2, 6, 4, 7, 5, 3, 1], [0, 3, 2, 4, 5, 1], [5, 0, 4, 1, 7], [5, 2, 1, 0, 6]]
  | 19 => [[0, 2, 3, 5, 4, 6, 7, 1], [0, 4, 7, 5, 2, 1], [5, 1, 3, 0, 7], [5, 0, 1, 4, 2, 6]]
  | 20 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 4, 2, 5, 1], [5, 0, 3, 1, 2, 7], [5, 4, 1, 0, 6]]
  | 21 => [[0, 2, 3, 5, 4, 7, 6, 1], [0, 4, 2, 7, 5, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 4, 6]]
  | 22 => [[0, 2, 3, 5, 4, 6, 7, 1], [0, 4, 2, 7, 5, 1], [5, 0, 3, 1, 4, 7], [5, 2, 1, 0, 6]]
  | 23 => []
  | 24 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 3, 6, 2, 4, 5, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 25 => [[0, 2, 3, 5, 4, 7, 6, 1], [0, 3, 7, 5, 2, 6, 4, 1], [5, 1, 2, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 26 => [[0, 2, 3, 5, 4, 6, 7, 1], [0, 3, 6, 2, 4, 7, 5, 1], [5, 0, 4, 1, 3, 7], [5, 2, 1, 0, 6]]
  | 27 => [[0, 2, 3, 6, 4, 5, 7, 1], [0, 3, 7, 4, 2, 5, 1], [5, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 28 => [[0, 2, 3, 5, 4, 7, 6, 1], [0, 3, 6, 4, 2, 7, 5, 1], [5, 0, 4, 1, 3, 7], [5, 2, 1, 0, 6]]
  | 29 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 3, 7, 2, 4, 5, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 30 => [[0, 2, 3, 6, 4, 5, 7, 1], [0, 3, 5, 2, 7, 4, 1], [5, 0, 4, 2, 1, 3, 7], [5, 1, 0, 6]]
  | 31 => [[5, 0, 1, 2, 3, 6, 4, 7], [0, 2, 4, 5, 7, 3, 1], [0, 3, 5, 2, 7, 1], [5, 1, 4, 0, 7, 6]]
  | _ => []

private def b1Row_2 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 57 | 2 => 57 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 1 | 7 => 32
  | 1 => match i with | 0 => 190 | 1 => 57 | 2 => 57 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 128 | 7 => 97
  | 2 => match i with | 0 => 126 | 1 => 249 | 2 => 57 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 131 | 7 => 98
  | 3 => match i with | 0 => 190 | 1 => 249 | 2 => 57 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 2 | 7 => 35
  | 4 => match i with | 0 => 126 | 1 => 57 | 2 => 249 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 133 | 7 => 100
  | 5 => match i with | 0 => 190 | 1 => 57 | 2 => 249 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 4 | 7 => 37
  | 6 => match i with | 0 => 126 | 1 => 249 | 2 => 249 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 7 | 7 => 38
  | 7 => match i with | 0 => 190 | 1 => 249 | 2 => 249 | 3 => 39 | 4 => 39 | 5 => 159 | 6 => 134 | 7 => 103
  | 8 => match i with | 0 => 126 | 1 => 57 | 2 => 57 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 137 | 7 => 104
  | 9 => match i with | 0 => 190 | 1 => 57 | 2 => 57 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 8 | 7 => 41
  | 10 => match i with | 0 => 126 | 1 => 249 | 2 => 57 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 11 | 7 => 42
  | 11 => match i with | 0 => 190 | 1 => 249 | 2 => 57 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 138 | 7 => 107
  | 12 => match i with | 0 => 126 | 1 => 57 | 2 => 249 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 13 | 7 => 44
  | 13 => match i with | 0 => 190 | 1 => 57 | 2 => 249 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 140 | 7 => 109
  | 14 => match i with | 0 => 126 | 1 => 249 | 2 => 249 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 143 | 7 => 110
  | 15 => match i with | 0 => 190 | 1 => 249 | 2 => 249 | 3 => 231 | 4 => 39 | 5 => 159 | 6 => 14 | 7 => 47
  | 16 => match i with | 0 => 126 | 1 => 57 | 2 => 57 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 145 | 7 => 112
  | 17 => match i with | 0 => 190 | 1 => 57 | 2 => 57 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 16 | 7 => 49
  | 18 => match i with | 0 => 126 | 1 => 249 | 2 => 57 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 19 | 7 => 50
  | 19 => match i with | 0 => 190 | 1 => 249 | 2 => 57 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 146 | 7 => 115
  | 20 => match i with | 0 => 126 | 1 => 57 | 2 => 249 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 21 | 7 => 52
  | 21 => match i with | 0 => 190 | 1 => 57 | 2 => 249 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 148 | 7 => 117
  | 22 => match i with | 0 => 126 | 1 => 249 | 2 => 249 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 151 | 7 => 118
  | 23 => match i with | 0 => 190 | 1 => 249 | 2 => 249 | 3 => 39 | 4 => 231 | 5 => 159 | 6 => 22 | 7 => 55
  | 24 => match i with | 0 => 126 | 1 => 57 | 2 => 57 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 25 | 7 => 56
  | 25 => match i with | 0 => 190 | 1 => 57 | 2 => 57 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 152 | 7 => 121
  | 26 => match i with | 0 => 126 | 1 => 249 | 2 => 57 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 155 | 7 => 122
  | 27 => match i with | 0 => 190 | 1 => 249 | 2 => 57 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 26 | 7 => 59
  | 28 => match i with | 0 => 126 | 1 => 57 | 2 => 249 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 157 | 7 => 124
  | 29 => match i with | 0 => 190 | 1 => 57 | 2 => 249 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 28 | 7 => 61
  | 30 => match i with | 0 => 126 | 1 => 249 | 2 => 249 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 31 | 7 => 62
  | 31 => match i with | 0 => 190 | 1 => 249 | 2 => 249 | 3 => 231 | 4 => 231 | 5 => 159 | 6 => 158 | 7 => 127
  | _ => 0

private def b1Wit_2 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => []
  | 2 => [[0, 3, 2, 4, 5, 7, 6, 1], [0, 2, 5, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 3 => []
  | 4 => [[0, 3, 2, 6, 7, 5, 4, 1], [0, 4, 2, 5, 3, 1], [5, 1, 0, 6], [5, 0, 2, 7]]
  | 5 => []
  | 6 => [[0, 3, 2, 4, 5, 7, 1], [0, 6, 2, 5, 3, 1], [5, 1, 4, 0, 2, 7], [5, 0, 1, 6]]
  | 7 => [[0, 3, 2, 4, 5, 7, 6, 1], [0, 7, 2, 5, 3, 1], [5, 0, 4, 1, 7], [5, 1, 0, 2, 6]]
  | 8 => [[0, 2, 3, 6, 7, 5, 4, 1], [0, 4, 2, 5, 3, 1], [5, 1, 0, 6], [5, 0, 3, 7]]
  | 9 => []
  | 10 => [[0, 2, 4, 5, 7, 3, 6, 1], [0, 3, 2, 5, 1], [5, 0, 4, 1, 7], [5, 3, 1, 0, 6]]
  | 11 => [[0, 2, 3, 6, 7, 5, 4, 1], [0, 4, 2, 5, 3, 7, 1], [5, 1, 3, 0, 7], [5, 0, 1, 6]]
  | 12 => [[0, 2, 6, 3, 7, 5, 4, 1], [0, 4, 2, 5, 3, 1], [5, 1, 0, 3, 2, 7], [5, 0, 6]]
  | 13 => [[0, 2, 3, 6, 7, 5, 4, 1], [0, 3, 7, 2, 5, 1], [5, 3, 1, 0, 7], [5, 0, 4, 2, 6]]
  | 14 => [[0, 2, 3, 6, 7, 5, 4, 1], [0, 4, 2, 5, 3, 7, 1], [5, 0, 3, 1, 6, 2, 7], [5, 1, 0, 6]]
  | 15 => [[0, 2, 4, 5, 7, 3, 6, 1], [0, 3, 5, 2, 7, 1], [5, 1, 4, 0, 7], [5, 0, 1, 3, 2, 6]]
  | 16 => [[0, 2, 4, 6, 7, 5, 3, 1], [0, 3, 2, 5, 4, 1], [5, 1, 0, 6], [5, 0, 4, 7]]
  | 17 => []
  | 18 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 4, 2, 5, 1], [5, 0, 3, 1, 7], [5, 4, 1, 0, 6]]
  | 19 => [[0, 2, 3, 5, 4, 6, 7, 1], [0, 7, 5, 2, 4, 1], [5, 1, 3, 0, 4, 7], [5, 0, 1, 6]]
  | 20 => [[0, 2, 6, 4, 7, 5, 3, 1], [0, 3, 2, 5, 4, 1], [5, 1, 0, 4, 2, 7], [5, 0, 6]]
  | 21 => [[0, 2, 4, 6, 7, 5, 3, 1], [0, 3, 2, 5, 4, 1], [5, 1, 0, 4, 7], [5, 0, 7, 2, 6]]
  | 22 => [[0, 2, 3, 5, 4, 6, 7, 1], [0, 4, 7, 5, 2, 6, 1], [5, 0, 3, 1, 4, 2, 7], [5, 1, 0, 6]]
  | 23 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 4, 5, 2, 7, 1], [5, 1, 3, 0, 7], [5, 0, 1, 4, 2, 6]]
  | 24 => [[5, 1, 0, 2, 3, 6, 4, 7], [0, 3, 7, 5, 2, 4, 1], [0, 4, 5, 3, 1], [5, 0, 6]]
  | 25 => [[5, 0, 1, 3, 2, 4, 6, 7], [0, 2, 5, 3, 7, 4, 1], [0, 4, 5, 1], [5, 7, 0, 3, 6]]
  | 26 => [[0, 2, 3, 5, 4, 6, 7, 1], [0, 4, 2, 5, 7, 3, 6, 1], [5, 0, 3, 1, 4, 7], [5, 1, 0, 6]]
  | 27 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 4, 2, 5, 1], [5, 4, 1, 0, 3, 7], [5, 0, 7, 1, 3, 6]]
  | 28 => [[5, 0, 1, 3, 2, 4, 6, 7], [5, 2, 0, 4, 7, 3, 6], [0, 6, 2, 7, 5, 4, 1], [0, 3, 5, 1]]
  | 29 => [[5, 0, 1, 3, 2, 6, 4, 7], [0, 2, 7, 3, 5, 4, 1], [0, 4, 2, 5, 1], [5, 7, 0, 3, 6]]
  | 30 => [[0, 2, 3, 5, 7, 4, 6, 1], [0, 4, 5, 2, 6, 3, 7, 1], [5, 0, 3, 1, 4, 2, 7], [5, 1, 0, 6]]
  | 31 => [[5, 0, 1, 3, 2, 4, 6, 7], [0, 2, 5, 4, 7, 3, 6, 1], [0, 3, 5, 7, 1], [5, 1, 4, 0, 7, 2, 6]]
  | _ => []

def b1Row (k : Nat) (i : Fin 8) : Nat :=
  match k / 32 with
  | 0 => b1Row_0 (k % 32) i
  | 1 => b1Row_1 (k % 32) i
  | 2 => b1Row_2 (k % 32) i
  | _ => 0

def b1Wit (k : Nat) : List (List (Fin 8)) :=
  match k / 32 with
  | 0 => b1Wit_0 (k % 32)
  | 1 => b1Wit_1 (k % 32)
  | 2 => b1Wit_2 (k % 32)
  | _ => []

private lemma b1_ok_0 : ∀ k : Fin 32,
    checkRowValid (b1Row (k.val + 0)) = true →
    checkClean4G6 (rowAdj (b1Row (k.val + 0))) (b1Wit (k.val + 0)) = true := by decide

private lemma b1_ok_1 : ∀ k : Fin 32,
    checkRowValid (b1Row (k.val + 32)) = true →
    checkClean4G6 (rowAdj (b1Row (k.val + 32))) (b1Wit (k.val + 32)) = true := by decide

private lemma b1_ok_2 : ∀ k : Fin 32,
    checkRowValid (b1Row (k.val + 64)) = true →
    checkClean4G6 (rowAdj (b1Row (k.val + 64))) (b1Wit (k.val + 64)) = true := by decide

theorem b1_ok (k : Fin 96) (hv : checkRowValid (b1Row k.val) = true) :
    checkClean4G6 (rowAdj (b1Row k.val)) (b1Wit k.val) = true := by
  by_cases h0 : k.val < 32
  · have hlt : k.val - 0 < 32 := by omega
    have heq : k.val - 0 + 0 = k.val := by omega
    exact heq ▸ b1_ok_0 ⟨k.val - 0, hlt⟩ (heq.symm ▸ hv)
  by_cases h1 : k.val < 64
  · have hlt : k.val - 32 < 32 := by omega
    have heq : k.val - 32 + 32 = k.val := by omega
    exact heq ▸ b1_ok_1 ⟨k.val - 32, hlt⟩ (heq.symm ▸ hv)
  have hlt : k.val - 64 < 32 := by omega
  have heq : k.val - 64 + 64 = k.val := by omega
  exact heq ▸ b1_ok_2 ⟨k.val - 64, hlt⟩ (heq.symm ▸ hv)
private def b2aRow_0 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 15 | 5 => 207 | 6 => 47 | 7 => 32
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 15 | 5 => 207 | 6 => 174 | 7 => 97
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 15 | 5 => 207 | 6 => 173 | 7 => 98
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 15 | 5 => 207 | 6 => 44 | 7 => 35
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 15 | 5 => 207 | 6 => 171 | 7 => 100
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 15 | 5 => 207 | 6 => 42 | 7 => 37
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 15 | 5 => 207 | 6 => 41 | 7 => 38
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 15 | 5 => 207 | 6 => 168 | 7 => 103
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 15 | 5 => 207 | 6 => 167 | 7 => 104
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 15 | 5 => 207 | 6 => 38 | 7 => 41
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 15 | 5 => 207 | 6 => 37 | 7 => 42
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 15 | 5 => 207 | 6 => 164 | 7 => 107
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 15 | 5 => 207 | 6 => 35 | 7 => 44
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 15 | 5 => 207 | 6 => 162 | 7 => 109
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 15 | 5 => 207 | 6 => 161 | 7 => 110
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 15 | 5 => 207 | 6 => 32 | 7 => 47
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 207 | 5 => 207 | 6 => 191 | 7 => 112
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 207 | 5 => 207 | 6 => 62 | 7 => 49
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 207 | 5 => 207 | 6 => 61 | 7 => 50
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 207 | 5 => 207 | 6 => 188 | 7 => 115
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 207 | 5 => 207 | 6 => 59 | 7 => 52
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 207 | 5 => 207 | 6 => 186 | 7 => 117
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 207 | 5 => 207 | 6 => 185 | 7 => 118
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 207 | 5 => 207 | 6 => 56 | 7 => 55
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 207 | 5 => 207 | 6 => 55 | 7 => 56
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 207 | 5 => 207 | 6 => 182 | 7 => 121
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 207 | 5 => 207 | 6 => 181 | 7 => 122
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 207 | 5 => 207 | 6 => 52 | 7 => 59
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 207 | 5 => 207 | 6 => 179 | 7 => 124
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 207 | 5 => 207 | 6 => 50 | 7 => 61
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 207 | 5 => 207 | 6 => 49 | 7 => 62
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 207 | 5 => 207 | 6 => 176 | 7 => 127
  | _ => 0

private def b2aWit_0 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 2, 4, 3, 5, 7, 6, 1], [0, 3, 2, 6, 5, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | 2 => [[0, 2, 4, 3, 6, 5, 7, 1], [0, 3, 2, 5, 1], [5, 0, 4, 1, 2, 6], [5, 3, 1, 0, 6, 7]]
  | 3 => [[0, 2, 4, 3, 6, 5, 7, 1], [0, 3, 2, 5, 1], [5, 0, 4, 1, 2, 6], [5, 3, 1, 0, 7]]
  | 4 => [[0, 2, 4, 3, 5, 7, 6, 1], [0, 3, 6, 5, 2, 1], [5, 1, 4, 0, 6], [5, 0, 1, 3, 2, 7]]
  | 5 => [[0, 2, 7, 5, 6, 3, 4, 1], [0, 4, 2, 3, 5, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 6 => [[0, 2, 4, 3, 6, 5, 7, 1], [0, 3, 2, 5, 1], [5, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 7 => [[0, 2, 4, 3, 5, 6, 7, 1], [0, 3, 2, 7, 5, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 8 => [[0, 2, 4, 3, 5, 7, 6, 1], [0, 3, 2, 6, 5, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 9 => [[0, 2, 4, 3, 7, 5, 6, 1], [0, 3, 2, 5, 1], [5, 0, 4, 1, 2, 6], [5, 3, 1, 0, 7]]
  | 10 => [[0, 2, 6, 5, 7, 3, 4, 1], [0, 4, 2, 3, 5, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 11 => [[0, 2, 4, 3, 5, 6, 7, 1], [0, 3, 7, 5, 2, 1], [5, 1, 4, 0, 7], [5, 0, 1, 3, 2, 6]]
  | 12 => [[0, 2, 4, 3, 7, 5, 6, 1], [0, 3, 2, 5, 1], [5, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 13 => [[0, 2, 4, 3, 7, 5, 6, 1], [0, 3, 2, 5, 1], [5, 0, 4, 1, 2, 7], [5, 3, 1, 0, 7, 6]]
  | 14 => [[0, 2, 4, 3, 5, 6, 7, 1], [0, 3, 2, 7, 5, 1], [5, 0, 4, 1, 3, 7], [5, 2, 1, 0, 6]]
  | 15 => []
  | 16 => [[5, 7, 4, 0, 1, 2, 3, 6], [0, 2, 4, 3, 5, 6, 1], [0, 5, 2, 6, 4, 1], [5, 1, 3, 0, 6, 7]]
  | 17 => [[0, 2, 3, 4, 7, 5, 6, 1], [0, 3, 5, 2, 6, 4, 1], [5, 0, 4, 2, 1, 3, 6], [5, 1, 0, 7]]
  | 18 => [[0, 2, 3, 4, 6, 5, 7, 1], [0, 4, 2, 6, 3, 5, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 4, 7]]
  | 19 => [[0, 2, 3, 4, 6, 5, 7, 1], [0, 3, 5, 2, 6, 7, 4, 1], [5, 0, 4, 2, 1, 3, 6], [5, 1, 0, 7]]
  | 20 => [[0, 2, 3, 4, 7, 5, 6, 1], [0, 3, 6, 4, 2, 5, 1], [5, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 21 => [[0, 2, 3, 4, 6, 7, 5, 1], [0, 3, 6, 5, 2, 7, 4, 1], [5, 0, 4, 2, 1, 6], [5, 3, 1, 0, 7]]
  | 22 => [[0, 2, 3, 4, 6, 5, 7, 1], [0, 3, 6, 7, 4, 2, 5, 1], [5, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 2, 3, 4, 6, 5, 7, 1], [0, 3, 5, 2, 7, 4, 1], [5, 1, 2, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 24 => [[0, 2, 3, 4, 7, 5, 6, 1], [0, 3, 5, 2, 6, 4, 1], [5, 1, 2, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 25 => [[0, 2, 3, 4, 6, 7, 5, 1], [0, 3, 7, 4, 2, 5, 6, 1], [5, 0, 4, 1, 2, 6], [5, 3, 1, 0, 7]]
  | 26 => [[0, 2, 3, 4, 6, 5, 7, 1], [0, 3, 5, 2, 6, 7, 4, 1], [5, 1, 2, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 27 => [[0, 2, 3, 4, 6, 5, 7, 1], [0, 3, 7, 4, 2, 5, 1], [5, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 28 => [[0, 2, 3, 4, 6, 7, 5, 1], [0, 3, 7, 4, 2, 5, 6, 1], [5, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 29 => [[0, 2, 3, 4, 7, 5, 6, 1], [0, 4, 2, 7, 3, 5, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 4, 6]]
  | 30 => [[0, 2, 3, 4, 6, 5, 7, 1], [0, 3, 5, 2, 7, 4, 1], [5, 0, 4, 2, 1, 3, 7], [5, 1, 0, 6]]
  | 31 => [[5, 6, 4, 0, 1, 2, 3, 7], [0, 2, 4, 3, 5, 7, 1], [0, 5, 2, 7, 4, 1], [5, 1, 3, 0, 7, 6]]
  | _ => []

private def b2aRow_1 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 71 | 5 => 207 | 6 => 55 | 7 => 32
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 71 | 5 => 207 | 6 => 182 | 7 => 97
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 71 | 5 => 207 | 6 => 181 | 7 => 98
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 71 | 5 => 207 | 6 => 52 | 7 => 35
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 71 | 5 => 207 | 6 => 179 | 7 => 100
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 71 | 5 => 207 | 6 => 50 | 7 => 37
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 71 | 5 => 207 | 6 => 49 | 7 => 38
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 71 | 5 => 207 | 6 => 176 | 7 => 103
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 71 | 5 => 207 | 6 => 191 | 7 => 104
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 71 | 5 => 207 | 6 => 62 | 7 => 41
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 71 | 5 => 207 | 6 => 61 | 7 => 42
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 71 | 5 => 207 | 6 => 188 | 7 => 107
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 71 | 5 => 207 | 6 => 59 | 7 => 44
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 71 | 5 => 207 | 6 => 186 | 7 => 109
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 71 | 5 => 207 | 6 => 185 | 7 => 110
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 71 | 5 => 207 | 6 => 56 | 7 => 47
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 135 | 5 => 207 | 6 => 167 | 7 => 112
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 135 | 5 => 207 | 6 => 38 | 7 => 49
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 135 | 5 => 207 | 6 => 37 | 7 => 50
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 135 | 5 => 207 | 6 => 164 | 7 => 115
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 135 | 5 => 207 | 6 => 35 | 7 => 52
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 135 | 5 => 207 | 6 => 162 | 7 => 117
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 135 | 5 => 207 | 6 => 161 | 7 => 118
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 135 | 5 => 207 | 6 => 32 | 7 => 55
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 135 | 5 => 207 | 6 => 47 | 7 => 56
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 135 | 5 => 207 | 6 => 174 | 7 => 121
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 135 | 5 => 207 | 6 => 173 | 7 => 122
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 135 | 5 => 207 | 6 => 44 | 7 => 59
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 135 | 5 => 207 | 6 => 171 | 7 => 124
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 135 | 5 => 207 | 6 => 42 | 7 => 61
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 135 | 5 => 207 | 6 => 41 | 7 => 62
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 135 | 5 => 207 | 6 => 168 | 7 => 127
  | _ => 0

private def b2aWit_1 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 2, 3, 5, 7, 6, 4, 1], [0, 4, 2, 5, 6, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 2 => [[0, 2, 3, 5, 7, 6, 4, 1], [0, 4, 2, 6, 5, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 3 => [[0, 3, 2, 4, 6, 5, 7, 1], [0, 2, 5, 3, 1], [5, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 4 => [[0, 2, 3, 5, 7, 6, 4, 1], [0, 4, 2, 5, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 5 => [[0, 3, 2, 7, 5, 6, 4, 1], [0, 4, 2, 5, 3, 1], [5, 1, 2, 0, 7], [5, 0, 1, 6]]
  | 6 => [[0, 3, 2, 4, 6, 5, 7, 1], [0, 2, 5, 3, 1], [5, 0, 4, 1, 2, 7], [5, 1, 0, 6]]
  | 7 => [[0, 3, 2, 4, 6, 5, 7, 1], [0, 2, 5, 3, 1], [5, 0, 4, 1, 2, 7], [5, 1, 0, 7, 6]]
  | 8 => [[5, 7, 3, 0, 1, 2, 4, 6], [0, 2, 3, 5, 6, 1], [0, 5, 2, 6, 3, 1], [5, 1, 4, 0, 6, 7]]
  | 9 => [[0, 2, 3, 7, 5, 6, 4, 1], [0, 4, 2, 5, 3, 6, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 10 => [[0, 2, 3, 7, 5, 6, 4, 1], [0, 4, 2, 6, 3, 5, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 11 => [[0, 2, 3, 5, 7, 6, 4, 1], [0, 4, 2, 5, 6, 3, 7, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 12 => [[0, 2, 3, 7, 5, 6, 4, 1], [0, 4, 2, 5, 3, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 13 => [[0, 2, 3, 5, 7, 6, 4, 1], [0, 4, 2, 7, 3, 6, 5, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 14 => [[0, 2, 3, 5, 7, 6, 4, 1], [0, 4, 2, 5, 6, 3, 7, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 15 => [[0, 2, 3, 7, 5, 6, 4, 1], [0, 3, 5, 2, 7, 1], [5, 1, 2, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 16 => [[0, 3, 2, 4, 7, 5, 6, 1], [0, 2, 5, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 6, 7]]
  | 17 => [[0, 3, 2, 4, 7, 5, 6, 1], [0, 2, 5, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 18 => [[0, 3, 2, 6, 5, 7, 4, 1], [0, 4, 2, 5, 3, 1], [5, 1, 2, 0, 6], [5, 0, 1, 7]]
  | 19 => [[0, 2, 3, 5, 6, 7, 4, 1], [0, 4, 2, 5, 7, 1], [5, 1, 3, 0, 7], [5, 0, 1, 2, 6]]
  | 20 => [[0, 3, 2, 4, 7, 5, 6, 1], [0, 2, 5, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 21 => [[0, 2, 3, 5, 6, 7, 4, 1], [0, 4, 2, 7, 5, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 6]]
  | 22 => [[0, 2, 3, 5, 6, 7, 4, 1], [0, 4, 2, 5, 7, 1], [5, 0, 3, 1, 2, 7], [5, 1, 0, 6]]
  | 23 => []
  | 24 => [[0, 2, 3, 6, 5, 7, 4, 1], [0, 3, 5, 2, 6, 1], [5, 1, 2, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 25 => [[0, 2, 3, 5, 6, 7, 4, 1], [0, 4, 2, 5, 7, 3, 6, 1], [5, 1, 3, 0, 7], [5, 0, 1, 2, 6]]
  | 26 => [[0, 2, 3, 5, 6, 7, 4, 1], [0, 4, 2, 6, 3, 7, 5, 1], [5, 0, 3, 1, 7], [5, 2, 1, 0, 6]]
  | 27 => [[0, 2, 3, 6, 5, 7, 4, 1], [0, 4, 2, 5, 3, 7, 1], [5, 1, 3, 0, 7], [5, 0, 1, 2, 6]]
  | 28 => [[0, 2, 3, 5, 6, 7, 4, 1], [0, 4, 2, 5, 7, 3, 6, 1], [5, 0, 3, 1, 2, 7], [5, 1, 0, 6]]
  | 29 => [[0, 2, 3, 6, 5, 7, 4, 1], [0, 4, 2, 7, 3, 5, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 6]]
  | 30 => [[0, 2, 3, 6, 5, 7, 4, 1], [0, 4, 2, 5, 3, 7, 1], [5, 0, 3, 1, 2, 7], [5, 1, 0, 6]]
  | 31 => [[5, 6, 3, 0, 1, 2, 4, 7], [0, 2, 3, 5, 7, 1], [0, 5, 2, 7, 3, 1], [5, 1, 4, 0, 7, 6]]
  | _ => []

def b2aRow (k : Nat) (i : Fin 8) : Nat :=
  match k / 32 with
  | 0 => b2aRow_0 (k % 32) i
  | 1 => b2aRow_1 (k % 32) i
  | _ => 0

def b2aWit (k : Nat) : List (List (Fin 8)) :=
  match k / 32 with
  | 0 => b2aWit_0 (k % 32)
  | 1 => b2aWit_1 (k % 32)
  | _ => []

private lemma b2a_ok_0 : ∀ k : Fin 32,
    checkRowValid (b2aRow (k.val + 0)) = true →
    checkClean4G6 (rowAdj (b2aRow (k.val + 0))) (b2aWit (k.val + 0)) = true := by decide

private lemma b2a_ok_1 : ∀ k : Fin 32,
    checkRowValid (b2aRow (k.val + 32)) = true →
    checkClean4G6 (rowAdj (b2aRow (k.val + 32))) (b2aWit (k.val + 32)) = true := by decide

theorem b2a_ok (k : Fin 64) (hv : checkRowValid (b2aRow k.val) = true) :
    checkClean4G6 (rowAdj (b2aRow k.val)) (b2aWit k.val) = true := by
  by_cases h0 : k.val < 32
  · have hlt : k.val - 0 < 32 := by omega
    have heq : k.val - 0 + 0 = k.val := by omega
    exact heq ▸ b2a_ok_0 ⟨k.val - 0, hlt⟩ (heq.symm ▸ hv)
  have hlt : k.val - 32 < 32 := by omega
  have heq : k.val - 32 + 32 = k.val := by omega
  exact heq ▸ b2a_ok_1 ⟨k.val - 32, hlt⟩ (heq.symm ▸ hv)
private def b2bRow_0 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 15 | 5 => 15 | 6 => 143 | 7 => 64
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 15 | 5 => 15 | 6 => 14 | 7 => 1
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 15 | 5 => 15 | 6 => 13 | 7 => 2
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 15 | 5 => 15 | 6 => 140 | 7 => 67
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 15 | 5 => 15 | 6 => 11 | 7 => 4
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 15 | 5 => 15 | 6 => 138 | 7 => 69
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 15 | 5 => 15 | 6 => 137 | 7 => 70
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 15 | 5 => 15 | 6 => 8 | 7 => 7
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 15 | 5 => 15 | 6 => 7 | 7 => 8
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 15 | 5 => 15 | 6 => 134 | 7 => 73
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 15 | 5 => 15 | 6 => 133 | 7 => 74
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 15 | 5 => 15 | 6 => 4 | 7 => 11
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 15 | 5 => 15 | 6 => 131 | 7 => 76
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 15 | 5 => 15 | 6 => 2 | 7 => 13
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 15 | 5 => 15 | 6 => 1 | 7 => 14
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 15 | 5 => 15 | 6 => 128 | 7 => 79
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 207 | 5 => 15 | 6 => 31 | 7 => 16
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 119 | 4 => 207 | 5 => 15 | 6 => 158 | 7 => 81
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 207 | 5 => 15 | 6 => 157 | 7 => 82
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 119 | 4 => 207 | 5 => 15 | 6 => 28 | 7 => 19
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 207 | 5 => 15 | 6 => 155 | 7 => 84
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 119 | 4 => 207 | 5 => 15 | 6 => 26 | 7 => 21
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 207 | 5 => 15 | 6 => 25 | 7 => 22
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 119 | 4 => 207 | 5 => 15 | 6 => 152 | 7 => 87
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 207 | 5 => 15 | 6 => 151 | 7 => 88
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 183 | 4 => 207 | 5 => 15 | 6 => 22 | 7 => 25
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 207 | 5 => 15 | 6 => 21 | 7 => 26
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 183 | 4 => 207 | 5 => 15 | 6 => 148 | 7 => 91
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 207 | 5 => 15 | 6 => 19 | 7 => 28
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 183 | 4 => 207 | 5 => 15 | 6 => 146 | 7 => 93
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 207 | 5 => 15 | 6 => 145 | 7 => 94
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 183 | 4 => 207 | 5 => 15 | 6 => 16 | 7 => 31
  | _ => 0

private def b2bWit_0 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [[0, 4, 2, 5, 3, 6, 7, 1], [0, 2, 3, 4, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 4 => []
  | 5 => [[0, 4, 2, 7, 6, 3, 5, 1], [0, 2, 3, 4, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 6 => [[0, 4, 2, 5, 3, 6, 7, 1], [0, 2, 3, 4, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 7 => []
  | 8 => []
  | 9 => [[0, 4, 2, 5, 3, 7, 6, 1], [0, 2, 3, 4, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 10 => [[0, 4, 2, 6, 7, 3, 5, 1], [0, 2, 3, 4, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 11 => []
  | 12 => [[0, 4, 2, 5, 3, 7, 6, 1], [0, 2, 3, 4, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 13 => []
  | 14 => []
  | 15 => []
  | 16 => []
  | 17 => [[0, 2, 4, 7, 6, 3, 5, 1], [0, 3, 2, 6, 4, 1], [5, 0, 4, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 18 => [[0, 2, 4, 7, 6, 3, 5, 1], [0, 3, 2, 6, 4, 1], [5, 2, 1, 3, 4, 0, 6], [5, 0, 1, 7]]
  | 19 => [[0, 2, 5, 3, 6, 4, 7, 1], [0, 3, 2, 4, 1], [5, 0, 4, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 20 => [[0, 2, 4, 7, 6, 3, 5, 1], [0, 3, 4, 6, 1], [5, 2, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 21 => [[0, 2, 7, 4, 6, 3, 5, 1], [0, 3, 2, 4, 1], [5, 0, 4, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 22 => [[0, 2, 5, 3, 6, 4, 7, 1], [0, 3, 2, 4, 1], [5, 1, 3, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 2, 4, 7, 6, 3, 5, 1], [0, 4, 3, 2, 7, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 4, 6]]
  | 24 => [[0, 2, 4, 6, 7, 3, 5, 1], [0, 4, 3, 2, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 4, 7]]
  | 25 => [[0, 2, 5, 3, 7, 4, 6, 1], [0, 3, 2, 4, 1], [5, 0, 4, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 26 => [[0, 2, 6, 4, 7, 3, 5, 1], [0, 3, 2, 4, 1], [5, 2, 1, 3, 4, 0, 6], [5, 0, 1, 7]]
  | 27 => [[0, 2, 4, 6, 7, 3, 5, 1], [0, 3, 4, 7, 1], [5, 2, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 28 => [[0, 2, 5, 3, 7, 4, 6, 1], [0, 3, 2, 4, 1], [5, 1, 3, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 29 => [[0, 2, 4, 6, 7, 3, 5, 1], [0, 3, 2, 7, 4, 1], [5, 2, 1, 3, 4, 0, 7], [5, 0, 1, 6]]
  | 30 => [[0, 2, 4, 6, 7, 3, 5, 1], [0, 3, 2, 7, 4, 1], [5, 0, 4, 3, 1, 7], [5, 2, 1, 0, 6]]
  | 31 => []
  | _ => []

private def b2bRow_1 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 71 | 5 => 15 | 6 => 151 | 7 => 64
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 71 | 5 => 15 | 6 => 22 | 7 => 1
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 71 | 5 => 15 | 6 => 21 | 7 => 2
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 71 | 5 => 15 | 6 => 148 | 7 => 67
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 71 | 5 => 15 | 6 => 19 | 7 => 4
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 71 | 5 => 15 | 6 => 146 | 7 => 69
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 71 | 5 => 15 | 6 => 145 | 7 => 70
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 71 | 5 => 15 | 6 => 16 | 7 => 7
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 71 | 5 => 15 | 6 => 31 | 7 => 8
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 71 | 5 => 15 | 6 => 158 | 7 => 73
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 71 | 5 => 15 | 6 => 157 | 7 => 74
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 71 | 5 => 15 | 6 => 28 | 7 => 11
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 71 | 5 => 15 | 6 => 155 | 7 => 76
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 71 | 5 => 15 | 6 => 26 | 7 => 13
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 71 | 5 => 15 | 6 => 25 | 7 => 14
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 71 | 5 => 15 | 6 => 152 | 7 => 79
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 135 | 5 => 15 | 6 => 7 | 7 => 16
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 39 | 4 => 135 | 5 => 15 | 6 => 134 | 7 => 81
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 135 | 5 => 15 | 6 => 133 | 7 => 82
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 39 | 4 => 135 | 5 => 15 | 6 => 4 | 7 => 19
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 135 | 5 => 15 | 6 => 131 | 7 => 84
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 39 | 4 => 135 | 5 => 15 | 6 => 2 | 7 => 21
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 135 | 5 => 15 | 6 => 1 | 7 => 22
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 39 | 4 => 135 | 5 => 15 | 6 => 128 | 7 => 87
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 135 | 5 => 15 | 6 => 143 | 7 => 88
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 231 | 4 => 135 | 5 => 15 | 6 => 14 | 7 => 25
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 135 | 5 => 15 | 6 => 13 | 7 => 26
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 231 | 4 => 135 | 5 => 15 | 6 => 140 | 7 => 91
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 135 | 5 => 15 | 6 => 11 | 7 => 28
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 231 | 4 => 135 | 5 => 15 | 6 => 138 | 7 => 93
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 135 | 5 => 15 | 6 => 137 | 7 => 94
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 231 | 4 => 135 | 5 => 15 | 6 => 8 | 7 => 31
  | _ => 0

private def b2bWit_1 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [[0, 3, 5, 2, 4, 6, 7, 1], [0, 2, 3, 1], [5, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 4 => []
  | 5 => [[0, 3, 5, 2, 7, 6, 4, 1], [0, 4, 2, 3, 1], [5, 1, 2, 0, 7], [5, 0, 1, 6]]
  | 6 => [[0, 3, 5, 2, 4, 6, 7, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 7], [5, 1, 0, 6]]
  | 7 => []
  | 8 => []
  | 9 => [[0, 2, 4, 6, 7, 3, 5, 1], [0, 3, 2, 6, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | 10 => [[0, 2, 4, 6, 7, 3, 5, 1], [0, 3, 6, 2, 1], [5, 2, 3, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 11 => [[0, 4, 6, 2, 5, 3, 7, 1], [0, 3, 2, 4, 1], [5, 1, 2, 0, 7], [5, 0, 1, 3, 6]]
  | 12 => [[0, 2, 4, 6, 7, 3, 5, 1], [0, 3, 6, 1], [5, 2, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 13 => [[0, 4, 6, 3, 7, 2, 5, 1], [0, 3, 2, 4, 1], [5, 3, 1, 2, 0, 7], [5, 0, 1, 6]]
  | 14 => [[0, 4, 6, 3, 5, 2, 7, 1], [0, 3, 2, 4, 1], [5, 0, 2, 1, 3, 7], [5, 1, 0, 6]]
  | 15 => [[0, 2, 4, 6, 7, 3, 5, 1], [0, 3, 2, 7, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 16 => []
  | 17 => [[0, 3, 5, 2, 4, 7, 6, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 18 => [[0, 3, 5, 2, 6, 7, 4, 1], [0, 4, 2, 3, 1], [5, 1, 2, 0, 6], [5, 0, 1, 7]]
  | 19 => []
  | 20 => [[0, 3, 5, 2, 4, 7, 6, 1], [0, 2, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 21 => []
  | 22 => []
  | 23 => []
  | 24 => [[0, 2, 4, 7, 6, 3, 5, 1], [0, 3, 2, 6, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 25 => [[0, 4, 7, 3, 5, 2, 6, 1], [0, 3, 2, 4, 1], [5, 0, 2, 1, 3, 6], [5, 1, 0, 7]]
  | 26 => [[0, 4, 7, 3, 6, 2, 5, 1], [0, 3, 2, 4, 1], [5, 3, 1, 2, 0, 6], [5, 0, 1, 7]]
  | 27 => [[0, 2, 4, 7, 6, 3, 5, 1], [0, 3, 7, 1], [5, 2, 3, 1, 4, 0, 7], [5, 0, 1, 2, 6]]
  | 28 => [[0, 4, 7, 2, 5, 3, 6, 1], [0, 3, 2, 4, 1], [5, 1, 2, 0, 6], [5, 0, 1, 3, 7]]
  | 29 => [[0, 2, 4, 7, 6, 3, 5, 1], [0, 3, 7, 2, 1], [5, 2, 3, 1, 4, 0, 7], [5, 0, 1, 6]]
  | 30 => [[0, 2, 4, 7, 6, 3, 5, 1], [0, 3, 2, 7, 1], [5, 0, 4, 1, 3, 7], [5, 2, 1, 0, 6]]
  | 31 => []
  | _ => []

def b2bRow (k : Nat) (i : Fin 8) : Nat :=
  match k / 32 with
  | 0 => b2bRow_0 (k % 32) i
  | 1 => b2bRow_1 (k % 32) i
  | _ => 0

def b2bWit (k : Nat) : List (List (Fin 8)) :=
  match k / 32 with
  | 0 => b2bWit_0 (k % 32)
  | 1 => b2bWit_1 (k % 32)
  | _ => []

private lemma b2b_ok_0 : ∀ k : Fin 32,
    checkRowValid (b2bRow (k.val + 0)) = true →
    checkClean4G6 (rowAdj (b2bRow (k.val + 0))) (b2bWit (k.val + 0)) = true := by decide

private lemma b2b_ok_1 : ∀ k : Fin 32,
    checkRowValid (b2bRow (k.val + 32)) = true →
    checkClean4G6 (rowAdj (b2bRow (k.val + 32))) (b2bWit (k.val + 32)) = true := by decide

theorem b2b_ok (k : Fin 64) (hv : checkRowValid (b2bRow k.val) = true) :
    checkClean4G6 (rowAdj (b2bRow k.val)) (b2bWit k.val) = true := by
  by_cases h0 : k.val < 32
  · have hlt : k.val - 0 < 32 := by omega
    have heq : k.val - 0 + 0 = k.val := by omega
    exact heq ▸ b2b_ok_0 ⟨k.val - 0, hlt⟩ (heq.symm ▸ hv)
  have hlt : k.val - 32 < 32 := by omega
  have heq : k.val - 32 + 32 = k.val := by omega
  exact heq ▸ b2b_ok_1 ⟨k.val - 32, hlt⟩ (heq.symm ▸ hv)
private def b3Row_0 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 135 | 4 => 135 | 5 => 71 | 6 => 167 | 7 => 88
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 135 | 4 => 135 | 5 => 71 | 6 => 38 | 7 => 25
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 135 | 4 => 135 | 5 => 71 | 6 => 37 | 7 => 26
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 135 | 4 => 135 | 5 => 71 | 6 => 164 | 7 => 91
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 135 | 4 => 135 | 5 => 71 | 6 => 35 | 7 => 28
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 135 | 4 => 135 | 5 => 71 | 6 => 162 | 7 => 93
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 135 | 4 => 135 | 5 => 71 | 6 => 161 | 7 => 94
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 135 | 4 => 135 | 5 => 71 | 6 => 32 | 7 => 31
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 135 | 4 => 71 | 5 => 71 | 6 => 55 | 7 => 8
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 135 | 4 => 71 | 5 => 71 | 6 => 182 | 7 => 73
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 135 | 4 => 71 | 5 => 71 | 6 => 181 | 7 => 74
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 135 | 4 => 71 | 5 => 71 | 6 => 52 | 7 => 11
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 135 | 4 => 71 | 5 => 71 | 6 => 179 | 7 => 76
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 135 | 4 => 71 | 5 => 71 | 6 => 50 | 7 => 13
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 135 | 4 => 71 | 5 => 71 | 6 => 49 | 7 => 14
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 135 | 4 => 71 | 5 => 71 | 6 => 176 | 7 => 79
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 71 | 4 => 135 | 5 => 71 | 6 => 47 | 7 => 16
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 71 | 4 => 135 | 5 => 71 | 6 => 174 | 7 => 81
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 71 | 4 => 135 | 5 => 71 | 6 => 173 | 7 => 82
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 71 | 4 => 135 | 5 => 71 | 6 => 44 | 7 => 19
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 71 | 4 => 135 | 5 => 71 | 6 => 171 | 7 => 84
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 71 | 4 => 135 | 5 => 71 | 6 => 42 | 7 => 21
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 71 | 4 => 135 | 5 => 71 | 6 => 41 | 7 => 22
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 71 | 4 => 135 | 5 => 71 | 6 => 168 | 7 => 87
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 71 | 4 => 71 | 5 => 71 | 6 => 191 | 7 => 64
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 71 | 4 => 71 | 5 => 71 | 6 => 62 | 7 => 1
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 71 | 4 => 71 | 5 => 71 | 6 => 61 | 7 => 2
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 71 | 4 => 71 | 5 => 71 | 6 => 188 | 7 => 67
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 71 | 4 => 71 | 5 => 71 | 6 => 59 | 7 => 4
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 71 | 4 => 71 | 5 => 71 | 6 => 186 | 7 => 69
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 71 | 4 => 71 | 5 => 71 | 6 => 185 | 7 => 70
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 71 | 4 => 71 | 5 => 71 | 6 => 56 | 7 => 7
  | _ => 0

private def b3Wit_0 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 2, 6, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 1 => [[0, 3, 7, 4, 2, 5, 6, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 2 => [[0, 3, 7, 4, 2, 6, 5, 1], [0, 2, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 3 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 7, 3, 1], [5, 2, 0, 4, 1, 7], [5, 0, 1, 2, 6]]
  | 4 => [[0, 3, 7, 4, 2, 5, 6, 1], [0, 2, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 5 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 2, 7, 3, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 6]]
  | 6 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 2, 7, 3, 1], [5, 0, 4, 1, 7], [5, 2, 1, 0, 6]]
  | 7 => []
  | 8 => []
  | 9 => [[0, 3, 7, 6, 4, 2, 5, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 6, 1, 0, 7]]
  | 10 => [[0, 3, 7, 6, 4, 2, 5, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 6, 0, 1, 7]]
  | 11 => [[0, 4, 6, 5, 2, 3, 7, 1], [0, 2, 4, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 12 => [[0, 3, 7, 2, 4, 6, 5, 1], [0, 2, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 7]]
  | 13 => [[0, 3, 7, 2, 4, 6, 5, 1], [0, 2, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 14 => [[0, 3, 7, 2, 4, 6, 5, 1], [0, 2, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 15 => [[0, 3, 7, 2, 4, 6, 5, 1], [0, 2, 3, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 7, 6]]
  | 16 => []
  | 17 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 2, 6, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 18 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 2, 6, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 19 => [[0, 3, 6, 5, 2, 4, 7, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 20 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 6, 3, 1], [5, 2, 0, 4, 1, 6], [5, 0, 1, 2, 7]]
  | 21 => [[0, 3, 6, 5, 2, 7, 4, 1], [0, 4, 2, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | 22 => [[0, 3, 6, 5, 2, 4, 7, 1], [0, 2, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 2, 7, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 24 => []
  | 25 => []
  | 26 => []
  | 27 => [[0, 3, 2, 4, 6, 5, 1], [0, 2, 6, 3, 1], [5, 2, 1, 4, 0, 7, 6], [5, 0, 1, 7]]
  | 28 => []
  | 29 => [[0, 3, 2, 4, 6, 5, 1], [0, 2, 7, 6, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 30 => [[0, 3, 2, 4, 6, 5, 1], [0, 2, 7, 6, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 31 => [[0, 3, 2, 4, 6, 5, 1], [0, 2, 7, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | _ => []

private def b3Row_1 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 23 | 4 => 15 | 5 => 71 | 6 => 167 | 7 => 64
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 23 | 4 => 15 | 5 => 71 | 6 => 38 | 7 => 1
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 23 | 4 => 15 | 5 => 71 | 6 => 37 | 7 => 2
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 23 | 4 => 15 | 5 => 71 | 6 => 164 | 7 => 67
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 23 | 4 => 15 | 5 => 71 | 6 => 35 | 7 => 4
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 23 | 4 => 15 | 5 => 71 | 6 => 162 | 7 => 69
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 23 | 4 => 15 | 5 => 71 | 6 => 161 | 7 => 70
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 23 | 4 => 15 | 5 => 71 | 6 => 32 | 7 => 7
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 23 | 4 => 207 | 5 => 71 | 6 => 55 | 7 => 16
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 23 | 4 => 207 | 5 => 71 | 6 => 182 | 7 => 81
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 23 | 4 => 207 | 5 => 71 | 6 => 181 | 7 => 82
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 23 | 4 => 207 | 5 => 71 | 6 => 52 | 7 => 19
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 23 | 4 => 207 | 5 => 71 | 6 => 179 | 7 => 84
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 23 | 4 => 207 | 5 => 71 | 6 => 50 | 7 => 21
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 23 | 4 => 207 | 5 => 71 | 6 => 49 | 7 => 22
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 23 | 4 => 207 | 5 => 71 | 6 => 176 | 7 => 87
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 215 | 4 => 15 | 5 => 71 | 6 => 47 | 7 => 8
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 215 | 4 => 15 | 5 => 71 | 6 => 174 | 7 => 73
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 215 | 4 => 15 | 5 => 71 | 6 => 173 | 7 => 74
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 215 | 4 => 15 | 5 => 71 | 6 => 44 | 7 => 11
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 215 | 4 => 15 | 5 => 71 | 6 => 171 | 7 => 76
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 215 | 4 => 15 | 5 => 71 | 6 => 42 | 7 => 13
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 215 | 4 => 15 | 5 => 71 | 6 => 41 | 7 => 14
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 215 | 4 => 15 | 5 => 71 | 6 => 168 | 7 => 79
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 123 | 3 => 215 | 4 => 207 | 5 => 71 | 6 => 191 | 7 => 88
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 123 | 3 => 215 | 4 => 207 | 5 => 71 | 6 => 62 | 7 => 25
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 123 | 3 => 215 | 4 => 207 | 5 => 71 | 6 => 61 | 7 => 26
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 123 | 3 => 215 | 4 => 207 | 5 => 71 | 6 => 188 | 7 => 91
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 187 | 3 => 215 | 4 => 207 | 5 => 71 | 6 => 59 | 7 => 28
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 187 | 3 => 215 | 4 => 207 | 5 => 71 | 6 => 186 | 7 => 93
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 187 | 3 => 215 | 4 => 207 | 5 => 71 | 6 => 185 | 7 => 94
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 187 | 3 => 215 | 4 => 207 | 5 => 71 | 6 => 56 | 7 => 31
  | _ => 0

private def b3Wit_1 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [[0, 3, 4, 2, 5, 6, 7, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 4 => []
  | 5 => [[0, 3, 4, 2, 7, 6, 5, 1], [0, 2, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 6 => [[0, 3, 4, 2, 5, 6, 7, 1], [0, 2, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 7 => []
  | 8 => []
  | 9 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 6, 1], [5, 0, 3, 1, 4, 6], [5, 2, 1, 0, 7]]
  | 10 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 6, 2, 1], [5, 2, 4, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 11 => [[0, 3, 2, 5, 6, 4, 7, 1], [0, 2, 4, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 12 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 6, 1], [5, 2, 4, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 13 => [[0, 3, 2, 7, 4, 6, 5, 1], [0, 2, 4, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 14 => [[0, 3, 2, 5, 6, 4, 7, 1], [0, 2, 4, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 15 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 7, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 4, 6]]
  | 16 => []
  | 17 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 2, 6, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | 18 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 6, 2, 1], [5, 2, 3, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 19 => [[0, 4, 2, 5, 6, 3, 7, 1], [0, 2, 3, 4, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 20 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 6, 1], [5, 2, 3, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 21 => [[0, 4, 2, 7, 3, 6, 5, 1], [0, 2, 3, 4, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 22 => [[0, 4, 2, 5, 6, 3, 7, 1], [0, 2, 3, 4, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 2, 7, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 24 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 6, 2, 4, 1], [5, 2, 1, 0, 4, 6], [5, 0, 6, 1, 3, 7]]
  | 25 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 4, 2, 6, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | 26 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 6, 2, 4, 1], [5, 2, 1, 3, 4, 0, 6], [5, 0, 1, 7]]
  | 27 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 6, 3, 7, 1], [5, 0, 3, 1, 4, 6], [5, 2, 1, 0, 7]]
  | 28 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 4, 3, 6, 1], [5, 2, 4, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 29 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 7, 2, 4, 6, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | 30 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 6, 4, 2, 7, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 31 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 4, 2, 7, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | _ => []

private def b3Row_2 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 43 | 3 => 135 | 4 => 3 | 5 => 71 | 6 => 35 | 7 => 8
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 43 | 3 => 135 | 4 => 3 | 5 => 71 | 6 => 162 | 7 => 73
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 43 | 3 => 135 | 4 => 3 | 5 => 71 | 6 => 161 | 7 => 74
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 43 | 3 => 135 | 4 => 3 | 5 => 71 | 6 => 32 | 7 => 11
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 235 | 3 => 135 | 4 => 3 | 5 => 71 | 6 => 167 | 7 => 76
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 235 | 3 => 135 | 4 => 3 | 5 => 71 | 6 => 38 | 7 => 13
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 235 | 3 => 135 | 4 => 3 | 5 => 71 | 6 => 37 | 7 => 14
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 235 | 3 => 135 | 4 => 3 | 5 => 71 | 6 => 164 | 7 => 79
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 43 | 3 => 135 | 4 => 195 | 5 => 71 | 6 => 179 | 7 => 88
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 43 | 3 => 135 | 4 => 195 | 5 => 71 | 6 => 50 | 7 => 25
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 43 | 3 => 135 | 4 => 195 | 5 => 71 | 6 => 49 | 7 => 26
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 43 | 3 => 135 | 4 => 195 | 5 => 71 | 6 => 176 | 7 => 91
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 235 | 3 => 135 | 4 => 195 | 5 => 71 | 6 => 55 | 7 => 28
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 235 | 3 => 135 | 4 => 195 | 5 => 71 | 6 => 182 | 7 => 93
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 235 | 3 => 135 | 4 => 195 | 5 => 71 | 6 => 181 | 7 => 94
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 235 | 3 => 135 | 4 => 195 | 5 => 71 | 6 => 52 | 7 => 31
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 43 | 3 => 71 | 4 => 3 | 5 => 71 | 6 => 171 | 7 => 64
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 43 | 3 => 71 | 4 => 3 | 5 => 71 | 6 => 42 | 7 => 1
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 43 | 3 => 71 | 4 => 3 | 5 => 71 | 6 => 41 | 7 => 2
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 43 | 3 => 71 | 4 => 3 | 5 => 71 | 6 => 168 | 7 => 67
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 235 | 3 => 71 | 4 => 3 | 5 => 71 | 6 => 47 | 7 => 4
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 235 | 3 => 71 | 4 => 3 | 5 => 71 | 6 => 174 | 7 => 69
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 235 | 3 => 71 | 4 => 3 | 5 => 71 | 6 => 173 | 7 => 70
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 235 | 3 => 71 | 4 => 3 | 5 => 71 | 6 => 44 | 7 => 7
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 43 | 3 => 71 | 4 => 195 | 5 => 71 | 6 => 59 | 7 => 16
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 43 | 3 => 71 | 4 => 195 | 5 => 71 | 6 => 186 | 7 => 81
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 43 | 3 => 71 | 4 => 195 | 5 => 71 | 6 => 185 | 7 => 82
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 43 | 3 => 71 | 4 => 195 | 5 => 71 | 6 => 56 | 7 => 19
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 235 | 3 => 71 | 4 => 195 | 5 => 71 | 6 => 191 | 7 => 84
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 235 | 3 => 71 | 4 => 195 | 5 => 71 | 6 => 62 | 7 => 21
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 235 | 3 => 71 | 4 => 195 | 5 => 71 | 6 => 61 | 7 => 22
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 235 | 3 => 71 | 4 => 195 | 5 => 71 | 6 => 188 | 7 => 87
  | _ => 0

private def b3Wit_2 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 2, 3, 7, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 2 => [[0, 2, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 3 => []
  | 4 => [[0, 2, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 2, 7]]
  | 5 => [[0, 3, 7, 2, 5, 6, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 6 => [[0, 3, 7, 2, 6, 5, 1], [0, 2, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 7 => [[0, 2, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 7, 2, 6]]
  | 8 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 7]]
  | 9 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 10 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 11 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 7, 6]]
  | 12 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 2, 7]]
  | 13 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 2, 7, 6], [5, 2, 6, 1, 0, 7]]
  | 14 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 2, 7, 6], [5, 2, 6, 0, 1, 7]]
  | 15 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 7, 2, 6], [5, 2, 1, 0, 7]]
  | 16 => []
  | 17 => []
  | 18 => []
  | 19 => [[0, 3, 2, 5, 6, 7, 1], [0, 2, 1], [5, 0, 4, 1, 3, 6], [5, 1, 0, 7]]
  | 20 => []
  | 21 => [[0, 3, 2, 7, 6, 5, 1], [0, 2, 6, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 22 => [[0, 3, 2, 5, 6, 7, 1], [0, 2, 6, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 3, 6, 5, 2, 7, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 24 => []
  | 25 => [[0, 3, 2, 5, 6, 7, 4, 1], [0, 4, 6, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | 26 => [[0, 3, 2, 5, 6, 4, 7, 1], [0, 2, 1], [5, 0, 4, 1, 3, 6], [5, 1, 0, 6, 7]]
  | 27 => [[0, 3, 2, 5, 6, 4, 7, 1], [0, 2, 1], [5, 0, 4, 1, 3, 6], [5, 1, 0, 7]]
  | 28 => [[0, 3, 2, 5, 6, 7, 4, 1], [0, 2, 6, 3, 1], [5, 1, 0, 4, 6], [5, 0, 6, 1, 2, 7]]
  | 29 => [[0, 3, 2, 7, 4, 6, 5, 1], [0, 2, 6, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 30 => [[0, 3, 2, 5, 6, 4, 7, 1], [0, 2, 6, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 31 => [[0, 3, 2, 5, 6, 4, 7, 1], [0, 2, 7, 6, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | _ => []

private def b3Row_3 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 43 | 3 => 23 | 4 => 139 | 5 => 71 | 6 => 35 | 7 => 16
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 43 | 3 => 23 | 4 => 139 | 5 => 71 | 6 => 162 | 7 => 81
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 43 | 3 => 23 | 4 => 139 | 5 => 71 | 6 => 161 | 7 => 82
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 43 | 3 => 23 | 4 => 139 | 5 => 71 | 6 => 32 | 7 => 19
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 235 | 3 => 23 | 4 => 139 | 5 => 71 | 6 => 167 | 7 => 84
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 235 | 3 => 23 | 4 => 139 | 5 => 71 | 6 => 38 | 7 => 21
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 235 | 3 => 23 | 4 => 139 | 5 => 71 | 6 => 37 | 7 => 22
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 235 | 3 => 23 | 4 => 139 | 5 => 71 | 6 => 164 | 7 => 87
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 43 | 3 => 23 | 4 => 75 | 5 => 71 | 6 => 179 | 7 => 64
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 43 | 3 => 23 | 4 => 75 | 5 => 71 | 6 => 50 | 7 => 1
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 43 | 3 => 23 | 4 => 75 | 5 => 71 | 6 => 49 | 7 => 2
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 43 | 3 => 23 | 4 => 75 | 5 => 71 | 6 => 176 | 7 => 67
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 235 | 3 => 23 | 4 => 75 | 5 => 71 | 6 => 55 | 7 => 4
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 235 | 3 => 23 | 4 => 75 | 5 => 71 | 6 => 182 | 7 => 69
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 235 | 3 => 23 | 4 => 75 | 5 => 71 | 6 => 181 | 7 => 70
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 235 | 3 => 23 | 4 => 75 | 5 => 71 | 6 => 52 | 7 => 7
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 43 | 3 => 215 | 4 => 139 | 5 => 71 | 6 => 171 | 7 => 88
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 43 | 3 => 215 | 4 => 139 | 5 => 71 | 6 => 42 | 7 => 25
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 43 | 3 => 215 | 4 => 139 | 5 => 71 | 6 => 41 | 7 => 26
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 43 | 3 => 215 | 4 => 139 | 5 => 71 | 6 => 168 | 7 => 91
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 235 | 3 => 215 | 4 => 139 | 5 => 71 | 6 => 47 | 7 => 28
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 235 | 3 => 215 | 4 => 139 | 5 => 71 | 6 => 174 | 7 => 93
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 235 | 3 => 215 | 4 => 139 | 5 => 71 | 6 => 173 | 7 => 94
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 235 | 3 => 215 | 4 => 139 | 5 => 71 | 6 => 44 | 7 => 31
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 43 | 3 => 215 | 4 => 75 | 5 => 71 | 6 => 59 | 7 => 8
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 43 | 3 => 215 | 4 => 75 | 5 => 71 | 6 => 186 | 7 => 73
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 43 | 3 => 215 | 4 => 75 | 5 => 71 | 6 => 185 | 7 => 74
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 43 | 3 => 215 | 4 => 75 | 5 => 71 | 6 => 56 | 7 => 11
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 235 | 3 => 215 | 4 => 75 | 5 => 71 | 6 => 191 | 7 => 76
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 235 | 3 => 215 | 4 => 75 | 5 => 71 | 6 => 62 | 7 => 13
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 235 | 3 => 215 | 4 => 75 | 5 => 71 | 6 => 61 | 7 => 14
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 235 | 3 => 215 | 4 => 75 | 5 => 71 | 6 => 188 | 7 => 79
  | _ => 0

private def b3Wit_3 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 2 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 3 => []
  | 4 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 2, 7]]
  | 5 => [[0, 3, 4, 7, 2, 5, 6, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 6 => [[0, 3, 4, 7, 2, 6, 5, 1], [0, 2, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 7 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 7, 2, 6]]
  | 8 => []
  | 9 => []
  | 10 => []
  | 11 => [[0, 4, 3, 2, 5, 6, 7, 1], [0, 2, 1], [5, 0, 3, 1, 4, 6], [5, 1, 0, 7]]
  | 12 => []
  | 13 => [[0, 3, 4, 6, 7, 2, 5, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 6, 1, 0, 7]]
  | 14 => [[0, 3, 4, 6, 5, 2, 7, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 6, 7]]
  | 15 => [[0, 3, 4, 6, 5, 2, 7, 1], [0, 2, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 16 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 6, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 17 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 3, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 18 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 3, 2, 1], [5, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 19 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 7, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | 20 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 3, 2, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 21 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 7, 2, 6, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | 22 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 6, 2, 7, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 23 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 3, 7, 2, 1], [5, 0, 4, 1, 3, 2, 6], [5, 1, 0, 7]]
  | 24 => []
  | 25 => [[0, 2, 5, 6, 7, 3, 4, 1], [0, 4, 6, 3, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 26 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 3, 2, 1], [5, 0, 4, 1, 3, 6], [5, 1, 0, 6, 7]]
  | 27 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 3, 2, 1], [5, 0, 4, 1, 3, 6], [5, 1, 0, 7]]
  | 28 => [[0, 2, 5, 6, 7, 3, 4, 1], [0, 4, 6, 2, 3, 1], [5, 1, 0, 3, 6], [5, 0, 6, 1, 2, 7]]
  | 29 => [[0, 2, 7, 3, 4, 6, 5, 1], [0, 3, 2, 6, 1], [5, 0, 4, 1, 3, 6], [5, 2, 1, 0, 7]]
  | 30 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 3, 6, 2, 1], [5, 1, 4, 0, 6], [5, 0, 1, 3, 2, 7]]
  | 31 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 3, 6, 7, 2, 1], [5, 0, 4, 1, 3, 2, 6], [5, 1, 0, 7]]
  | _ => []

private def b3Row_4 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 45 | 2 => 123 | 3 => 135 | 4 => 5 | 5 => 71 | 6 => 37 | 7 => 8
  | 1 => match i with | 0 => 190 | 1 => 45 | 2 => 123 | 3 => 135 | 4 => 5 | 5 => 71 | 6 => 164 | 7 => 73
  | 2 => match i with | 0 => 126 | 1 => 237 | 2 => 123 | 3 => 135 | 4 => 5 | 5 => 71 | 6 => 167 | 7 => 74
  | 3 => match i with | 0 => 190 | 1 => 237 | 2 => 123 | 3 => 135 | 4 => 5 | 5 => 71 | 6 => 38 | 7 => 11
  | 4 => match i with | 0 => 126 | 1 => 45 | 2 => 187 | 3 => 135 | 4 => 5 | 5 => 71 | 6 => 161 | 7 => 76
  | 5 => match i with | 0 => 190 | 1 => 45 | 2 => 187 | 3 => 135 | 4 => 5 | 5 => 71 | 6 => 32 | 7 => 13
  | 6 => match i with | 0 => 126 | 1 => 237 | 2 => 187 | 3 => 135 | 4 => 5 | 5 => 71 | 6 => 35 | 7 => 14
  | 7 => match i with | 0 => 190 | 1 => 237 | 2 => 187 | 3 => 135 | 4 => 5 | 5 => 71 | 6 => 162 | 7 => 79
  | 8 => match i with | 0 => 126 | 1 => 45 | 2 => 123 | 3 => 135 | 4 => 197 | 5 => 71 | 6 => 181 | 7 => 88
  | 9 => match i with | 0 => 190 | 1 => 45 | 2 => 123 | 3 => 135 | 4 => 197 | 5 => 71 | 6 => 52 | 7 => 25
  | 10 => match i with | 0 => 126 | 1 => 237 | 2 => 123 | 3 => 135 | 4 => 197 | 5 => 71 | 6 => 55 | 7 => 26
  | 11 => match i with | 0 => 190 | 1 => 237 | 2 => 123 | 3 => 135 | 4 => 197 | 5 => 71 | 6 => 182 | 7 => 91
  | 12 => match i with | 0 => 126 | 1 => 45 | 2 => 187 | 3 => 135 | 4 => 197 | 5 => 71 | 6 => 49 | 7 => 28
  | 13 => match i with | 0 => 190 | 1 => 45 | 2 => 187 | 3 => 135 | 4 => 197 | 5 => 71 | 6 => 176 | 7 => 93
  | 14 => match i with | 0 => 126 | 1 => 237 | 2 => 187 | 3 => 135 | 4 => 197 | 5 => 71 | 6 => 179 | 7 => 94
  | 15 => match i with | 0 => 190 | 1 => 237 | 2 => 187 | 3 => 135 | 4 => 197 | 5 => 71 | 6 => 50 | 7 => 31
  | 16 => match i with | 0 => 126 | 1 => 45 | 2 => 123 | 3 => 71 | 4 => 5 | 5 => 71 | 6 => 173 | 7 => 64
  | 17 => match i with | 0 => 190 | 1 => 45 | 2 => 123 | 3 => 71 | 4 => 5 | 5 => 71 | 6 => 44 | 7 => 1
  | 18 => match i with | 0 => 126 | 1 => 237 | 2 => 123 | 3 => 71 | 4 => 5 | 5 => 71 | 6 => 47 | 7 => 2
  | 19 => match i with | 0 => 190 | 1 => 237 | 2 => 123 | 3 => 71 | 4 => 5 | 5 => 71 | 6 => 174 | 7 => 67
  | 20 => match i with | 0 => 126 | 1 => 45 | 2 => 187 | 3 => 71 | 4 => 5 | 5 => 71 | 6 => 41 | 7 => 4
  | 21 => match i with | 0 => 190 | 1 => 45 | 2 => 187 | 3 => 71 | 4 => 5 | 5 => 71 | 6 => 168 | 7 => 69
  | 22 => match i with | 0 => 126 | 1 => 237 | 2 => 187 | 3 => 71 | 4 => 5 | 5 => 71 | 6 => 171 | 7 => 70
  | 23 => match i with | 0 => 190 | 1 => 237 | 2 => 187 | 3 => 71 | 4 => 5 | 5 => 71 | 6 => 42 | 7 => 7
  | 24 => match i with | 0 => 126 | 1 => 45 | 2 => 123 | 3 => 71 | 4 => 197 | 5 => 71 | 6 => 61 | 7 => 16
  | 25 => match i with | 0 => 190 | 1 => 45 | 2 => 123 | 3 => 71 | 4 => 197 | 5 => 71 | 6 => 188 | 7 => 81
  | 26 => match i with | 0 => 126 | 1 => 237 | 2 => 123 | 3 => 71 | 4 => 197 | 5 => 71 | 6 => 191 | 7 => 82
  | 27 => match i with | 0 => 190 | 1 => 237 | 2 => 123 | 3 => 71 | 4 => 197 | 5 => 71 | 6 => 62 | 7 => 19
  | 28 => match i with | 0 => 126 | 1 => 45 | 2 => 187 | 3 => 71 | 4 => 197 | 5 => 71 | 6 => 185 | 7 => 84
  | 29 => match i with | 0 => 190 | 1 => 45 | 2 => 187 | 3 => 71 | 4 => 197 | 5 => 71 | 6 => 56 | 7 => 21
  | 30 => match i with | 0 => 126 | 1 => 237 | 2 => 187 | 3 => 71 | 4 => 197 | 5 => 71 | 6 => 59 | 7 => 22
  | 31 => match i with | 0 => 190 | 1 => 237 | 2 => 187 | 3 => 71 | 4 => 197 | 5 => 71 | 6 => 186 | 7 => 87
  | _ => 0

private def b3Wit_4 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 4, 2, 3, 7, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 0, 7]]
  | 2 => [[0, 4, 2, 3, 7, 6, 5, 1], [0, 2, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 3 => [[0, 5, 6, 2, 3, 7, 1], [0, 4, 2, 1], [5, 2, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 4 => [[0, 4, 2, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 6], [5, 0, 2, 7]]
  | 5 => []
  | 6 => [[0, 3, 7, 2, 5, 6, 1], [0, 4, 2, 3, 1], [5, 1, 2, 0, 6], [5, 0, 1, 7]]
  | 7 => [[0, 4, 2, 3, 7, 6, 5, 1], [0, 2, 7, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 6]]
  | 8 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 4, 0, 6, 7]]
  | 9 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 4, 0, 7]]
  | 10 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 4, 2, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 11 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 4, 2, 6, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 12 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 6], [5, 0, 4, 2, 7]]
  | 13 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 7], [5, 2, 4, 0, 7, 6]]
  | 14 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 4, 2, 7, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 15 => [[0, 2, 3, 7, 4, 6, 5, 1], [0, 4, 2, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 16 => []
  | 17 => []
  | 18 => []
  | 19 => [[0, 3, 2, 5, 6, 7, 1], [0, 4, 2, 6, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | 20 => []
  | 21 => [[0, 3, 2, 7, 6, 5, 1], [0, 4, 2, 1], [5, 2, 0, 1, 3, 6], [5, 0, 7]]
  | 22 => [[0, 3, 2, 5, 6, 7, 1], [0, 4, 2, 1], [5, 0, 1, 3, 6], [5, 1, 6, 0, 2, 7]]
  | 23 => [[0, 3, 6, 5, 2, 7, 1], [0, 4, 2, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | 24 => []
  | 25 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 2, 6, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 7]]
  | 26 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 2, 6, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 6, 1, 7]]
  | 27 => [[0, 3, 2, 5, 6, 4, 7, 1], [0, 4, 2, 6, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | 28 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 4, 6, 3, 1], [5, 2, 1, 0, 6], [5, 0, 2, 7]]
  | 29 => [[0, 3, 2, 7, 4, 6, 5, 1], [0, 4, 2, 1], [5, 2, 0, 1, 3, 6], [5, 0, 7]]
  | 30 => [[0, 3, 2, 5, 6, 4, 7, 1], [0, 4, 2, 1], [5, 0, 1, 3, 6], [5, 1, 6, 0, 2, 7]]
  | 31 => [[0, 3, 2, 4, 7, 6, 5, 1], [0, 4, 6, 3, 1], [5, 0, 2, 7, 1, 6], [5, 2, 1, 0, 7]]
  | _ => []

private def b3Row_5 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 45 | 2 => 123 | 3 => 23 | 4 => 141 | 5 => 71 | 6 => 37 | 7 => 16
  | 1 => match i with | 0 => 190 | 1 => 45 | 2 => 123 | 3 => 23 | 4 => 141 | 5 => 71 | 6 => 164 | 7 => 81
  | 2 => match i with | 0 => 126 | 1 => 237 | 2 => 123 | 3 => 23 | 4 => 141 | 5 => 71 | 6 => 167 | 7 => 82
  | 3 => match i with | 0 => 190 | 1 => 237 | 2 => 123 | 3 => 23 | 4 => 141 | 5 => 71 | 6 => 38 | 7 => 19
  | 4 => match i with | 0 => 126 | 1 => 45 | 2 => 187 | 3 => 23 | 4 => 141 | 5 => 71 | 6 => 161 | 7 => 84
  | 5 => match i with | 0 => 190 | 1 => 45 | 2 => 187 | 3 => 23 | 4 => 141 | 5 => 71 | 6 => 32 | 7 => 21
  | 6 => match i with | 0 => 126 | 1 => 237 | 2 => 187 | 3 => 23 | 4 => 141 | 5 => 71 | 6 => 35 | 7 => 22
  | 7 => match i with | 0 => 190 | 1 => 237 | 2 => 187 | 3 => 23 | 4 => 141 | 5 => 71 | 6 => 162 | 7 => 87
  | 8 => match i with | 0 => 126 | 1 => 45 | 2 => 123 | 3 => 23 | 4 => 77 | 5 => 71 | 6 => 181 | 7 => 64
  | 9 => match i with | 0 => 190 | 1 => 45 | 2 => 123 | 3 => 23 | 4 => 77 | 5 => 71 | 6 => 52 | 7 => 1
  | 10 => match i with | 0 => 126 | 1 => 237 | 2 => 123 | 3 => 23 | 4 => 77 | 5 => 71 | 6 => 55 | 7 => 2
  | 11 => match i with | 0 => 190 | 1 => 237 | 2 => 123 | 3 => 23 | 4 => 77 | 5 => 71 | 6 => 182 | 7 => 67
  | 12 => match i with | 0 => 126 | 1 => 45 | 2 => 187 | 3 => 23 | 4 => 77 | 5 => 71 | 6 => 49 | 7 => 4
  | 13 => match i with | 0 => 190 | 1 => 45 | 2 => 187 | 3 => 23 | 4 => 77 | 5 => 71 | 6 => 176 | 7 => 69
  | 14 => match i with | 0 => 126 | 1 => 237 | 2 => 187 | 3 => 23 | 4 => 77 | 5 => 71 | 6 => 179 | 7 => 70
  | 15 => match i with | 0 => 190 | 1 => 237 | 2 => 187 | 3 => 23 | 4 => 77 | 5 => 71 | 6 => 50 | 7 => 7
  | 16 => match i with | 0 => 126 | 1 => 45 | 2 => 123 | 3 => 215 | 4 => 141 | 5 => 71 | 6 => 173 | 7 => 88
  | 17 => match i with | 0 => 190 | 1 => 45 | 2 => 123 | 3 => 215 | 4 => 141 | 5 => 71 | 6 => 44 | 7 => 25
  | 18 => match i with | 0 => 126 | 1 => 237 | 2 => 123 | 3 => 215 | 4 => 141 | 5 => 71 | 6 => 47 | 7 => 26
  | 19 => match i with | 0 => 190 | 1 => 237 | 2 => 123 | 3 => 215 | 4 => 141 | 5 => 71 | 6 => 174 | 7 => 91
  | 20 => match i with | 0 => 126 | 1 => 45 | 2 => 187 | 3 => 215 | 4 => 141 | 5 => 71 | 6 => 41 | 7 => 28
  | 21 => match i with | 0 => 190 | 1 => 45 | 2 => 187 | 3 => 215 | 4 => 141 | 5 => 71 | 6 => 168 | 7 => 93
  | 22 => match i with | 0 => 126 | 1 => 237 | 2 => 187 | 3 => 215 | 4 => 141 | 5 => 71 | 6 => 171 | 7 => 94
  | 23 => match i with | 0 => 190 | 1 => 237 | 2 => 187 | 3 => 215 | 4 => 141 | 5 => 71 | 6 => 42 | 7 => 31
  | 24 => match i with | 0 => 126 | 1 => 45 | 2 => 123 | 3 => 215 | 4 => 77 | 5 => 71 | 6 => 61 | 7 => 8
  | 25 => match i with | 0 => 190 | 1 => 45 | 2 => 123 | 3 => 215 | 4 => 77 | 5 => 71 | 6 => 188 | 7 => 73
  | 26 => match i with | 0 => 126 | 1 => 237 | 2 => 123 | 3 => 215 | 4 => 77 | 5 => 71 | 6 => 191 | 7 => 74
  | 27 => match i with | 0 => 190 | 1 => 237 | 2 => 123 | 3 => 215 | 4 => 77 | 5 => 71 | 6 => 62 | 7 => 11
  | 28 => match i with | 0 => 126 | 1 => 45 | 2 => 187 | 3 => 215 | 4 => 77 | 5 => 71 | 6 => 185 | 7 => 76
  | 29 => match i with | 0 => 190 | 1 => 45 | 2 => 187 | 3 => 215 | 4 => 77 | 5 => 71 | 6 => 56 | 7 => 13
  | 30 => match i with | 0 => 126 | 1 => 237 | 2 => 187 | 3 => 215 | 4 => 77 | 5 => 71 | 6 => 59 | 7 => 14
  | 31 => match i with | 0 => 190 | 1 => 237 | 2 => 187 | 3 => 215 | 4 => 77 | 5 => 71 | 6 => 186 | 7 => 79
  | _ => 0

private def b3Wit_5 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 4, 0, 7]]
  | 2 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 3 => [[0, 5, 6, 2, 3, 4, 7, 1], [0, 4, 2, 1], [5, 2, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 4 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 6], [5, 0, 4, 2, 7]]
  | 5 => []
  | 6 => [[0, 3, 4, 7, 2, 5, 6, 1], [0, 4, 2, 3, 1], [5, 1, 2, 0, 6], [5, 0, 1, 7]]
  | 7 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 7, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 6]]
  | 8 => []
  | 9 => []
  | 10 => []
  | 11 => [[0, 3, 4, 2, 5, 6, 7, 1], [0, 4, 6, 2, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | 12 => []
  | 13 => [[0, 3, 4, 2, 7, 6, 5, 1], [0, 2, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 7]]
  | 14 => [[0, 3, 4, 2, 5, 6, 7, 1], [0, 2, 3, 1], [5, 1, 0, 4, 6], [5, 0, 6, 1, 2, 7]]
  | 15 => [[0, 3, 4, 6, 5, 2, 7, 1], [0, 4, 2, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | 16 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 6, 3, 1], [5, 2, 1, 0, 6], [5, 0, 3, 7]]
  | 17 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 4, 3, 1], [5, 0, 1, 2, 6], [5, 2, 3, 0, 7]]
  | 18 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 4, 3, 2, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 19 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 6, 3, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 20 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 4, 3, 1], [5, 2, 1, 0, 6], [5, 0, 3, 2, 7]]
  | 21 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 7, 3, 1], [5, 2, 1, 0, 7], [5, 0, 3, 6]]
  | 22 => [[0, 2, 3, 4, 7, 6, 5, 1], [0, 4, 2, 7, 3, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 23 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 4, 3, 2, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 24 => []
  | 25 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 6, 2, 3, 1], [5, 2, 1, 0, 3, 6], [5, 0, 7]]
  | 26 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 6, 2, 3, 1], [5, 2, 1, 0, 3, 6], [5, 0, 6, 1, 7]]
  | 27 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 4, 2, 3, 6, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 28 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 6, 3, 1], [5, 2, 1, 0, 6], [5, 0, 3, 2, 7]]
  | 29 => [[0, 2, 7, 3, 4, 6, 5, 1], [0, 4, 2, 3, 1], [5, 2, 1, 0, 3, 6], [5, 0, 7]]
  | 30 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 4, 2, 3, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 31 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 6, 3, 2, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | _ => []

private def b3Row_6 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 51 | 3 => 3 | 4 => 135 | 5 => 71 | 6 => 35 | 7 => 16
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 51 | 3 => 3 | 4 => 135 | 5 => 71 | 6 => 162 | 7 => 81
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 51 | 3 => 3 | 4 => 135 | 5 => 71 | 6 => 161 | 7 => 82
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 51 | 3 => 3 | 4 => 135 | 5 => 71 | 6 => 32 | 7 => 19
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 243 | 3 => 3 | 4 => 135 | 5 => 71 | 6 => 167 | 7 => 84
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 243 | 3 => 3 | 4 => 135 | 5 => 71 | 6 => 38 | 7 => 21
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 243 | 3 => 3 | 4 => 135 | 5 => 71 | 6 => 37 | 7 => 22
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 243 | 3 => 3 | 4 => 135 | 5 => 71 | 6 => 164 | 7 => 87
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 51 | 3 => 3 | 4 => 71 | 5 => 71 | 6 => 179 | 7 => 64
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 51 | 3 => 3 | 4 => 71 | 5 => 71 | 6 => 50 | 7 => 1
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 51 | 3 => 3 | 4 => 71 | 5 => 71 | 6 => 49 | 7 => 2
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 51 | 3 => 3 | 4 => 71 | 5 => 71 | 6 => 176 | 7 => 67
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 243 | 3 => 3 | 4 => 71 | 5 => 71 | 6 => 55 | 7 => 4
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 243 | 3 => 3 | 4 => 71 | 5 => 71 | 6 => 182 | 7 => 69
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 243 | 3 => 3 | 4 => 71 | 5 => 71 | 6 => 181 | 7 => 70
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 243 | 3 => 3 | 4 => 71 | 5 => 71 | 6 => 52 | 7 => 7
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 51 | 3 => 195 | 4 => 135 | 5 => 71 | 6 => 171 | 7 => 88
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 51 | 3 => 195 | 4 => 135 | 5 => 71 | 6 => 42 | 7 => 25
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 51 | 3 => 195 | 4 => 135 | 5 => 71 | 6 => 41 | 7 => 26
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 51 | 3 => 195 | 4 => 135 | 5 => 71 | 6 => 168 | 7 => 91
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 243 | 3 => 195 | 4 => 135 | 5 => 71 | 6 => 47 | 7 => 28
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 243 | 3 => 195 | 4 => 135 | 5 => 71 | 6 => 174 | 7 => 93
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 243 | 3 => 195 | 4 => 135 | 5 => 71 | 6 => 173 | 7 => 94
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 243 | 3 => 195 | 4 => 135 | 5 => 71 | 6 => 44 | 7 => 31
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 51 | 3 => 195 | 4 => 71 | 5 => 71 | 6 => 59 | 7 => 8
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 51 | 3 => 195 | 4 => 71 | 5 => 71 | 6 => 186 | 7 => 73
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 51 | 3 => 195 | 4 => 71 | 5 => 71 | 6 => 185 | 7 => 74
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 51 | 3 => 195 | 4 => 71 | 5 => 71 | 6 => 56 | 7 => 11
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 243 | 3 => 195 | 4 => 71 | 5 => 71 | 6 => 191 | 7 => 76
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 243 | 3 => 195 | 4 => 71 | 5 => 71 | 6 => 62 | 7 => 13
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 243 | 3 => 195 | 4 => 71 | 5 => 71 | 6 => 61 | 7 => 14
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 243 | 3 => 195 | 4 => 71 | 5 => 71 | 6 => 188 | 7 => 79
  | _ => 0

private def b3Wit_6 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 2, 4, 7, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 2 => [[0, 2, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 3 => []
  | 4 => [[0, 2, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 2, 7]]
  | 5 => [[0, 4, 7, 2, 5, 6, 1], [0, 2, 4, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 6 => [[0, 4, 7, 2, 6, 5, 1], [0, 2, 4, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 7 => [[0, 2, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 7, 2, 6]]
  | 8 => []
  | 9 => []
  | 10 => []
  | 11 => [[0, 4, 2, 5, 6, 7, 1], [0, 2, 1], [5, 0, 3, 1, 4, 6], [5, 1, 0, 7]]
  | 12 => []
  | 13 => [[0, 4, 2, 7, 6, 5, 1], [0, 2, 6, 4, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 14 => [[0, 4, 2, 5, 6, 7, 1], [0, 2, 6, 4, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 15 => [[0, 4, 6, 5, 2, 7, 1], [0, 2, 4, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 16 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 7]]
  | 17 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 18 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 19 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 7, 6]]
  | 20 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 2, 7]]
  | 21 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 2, 7, 6], [5, 2, 6, 1, 0, 7]]
  | 22 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 2, 7, 6], [5, 2, 6, 0, 1, 7]]
  | 23 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 7, 2, 6], [5, 2, 1, 0, 7]]
  | 24 => []
  | 25 => [[0, 3, 7, 6, 4, 2, 5, 1], [0, 2, 1], [5, 0, 4, 1, 3, 6], [5, 6, 1, 0, 7]]
  | 26 => [[0, 3, 7, 6, 4, 2, 5, 1], [0, 2, 1], [5, 0, 4, 1, 3, 6], [5, 6, 0, 1, 7]]
  | 27 => [[0, 4, 2, 5, 6, 3, 7, 1], [0, 2, 1], [5, 0, 3, 1, 4, 6], [5, 1, 0, 7]]
  | 28 => [[0, 3, 7, 2, 4, 6, 5, 1], [0, 2, 6, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 7]]
  | 29 => [[0, 3, 7, 2, 4, 6, 5, 1], [0, 2, 6, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 30 => [[0, 3, 7, 2, 4, 6, 5, 1], [0, 2, 6, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 31 => [[0, 3, 7, 2, 4, 6, 5, 1], [0, 2, 6, 3, 1], [5, 2, 1, 4, 0, 7, 6], [5, 0, 1, 7]]
  | _ => []

private def b3Row_7 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 51 | 3 => 147 | 4 => 15 | 5 => 71 | 6 => 35 | 7 => 8
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 51 | 3 => 147 | 4 => 15 | 5 => 71 | 6 => 162 | 7 => 73
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 51 | 3 => 147 | 4 => 15 | 5 => 71 | 6 => 161 | 7 => 74
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 51 | 3 => 147 | 4 => 15 | 5 => 71 | 6 => 32 | 7 => 11
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 243 | 3 => 147 | 4 => 15 | 5 => 71 | 6 => 167 | 7 => 76
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 243 | 3 => 147 | 4 => 15 | 5 => 71 | 6 => 38 | 7 => 13
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 243 | 3 => 147 | 4 => 15 | 5 => 71 | 6 => 37 | 7 => 14
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 243 | 3 => 147 | 4 => 15 | 5 => 71 | 6 => 164 | 7 => 79
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 51 | 3 => 147 | 4 => 207 | 5 => 71 | 6 => 179 | 7 => 88
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 51 | 3 => 147 | 4 => 207 | 5 => 71 | 6 => 50 | 7 => 25
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 51 | 3 => 147 | 4 => 207 | 5 => 71 | 6 => 49 | 7 => 26
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 51 | 3 => 147 | 4 => 207 | 5 => 71 | 6 => 176 | 7 => 91
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 243 | 3 => 147 | 4 => 207 | 5 => 71 | 6 => 55 | 7 => 28
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 243 | 3 => 147 | 4 => 207 | 5 => 71 | 6 => 182 | 7 => 93
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 243 | 3 => 147 | 4 => 207 | 5 => 71 | 6 => 181 | 7 => 94
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 243 | 3 => 147 | 4 => 207 | 5 => 71 | 6 => 52 | 7 => 31
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 51 | 3 => 83 | 4 => 15 | 5 => 71 | 6 => 171 | 7 => 64
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 51 | 3 => 83 | 4 => 15 | 5 => 71 | 6 => 42 | 7 => 1
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 51 | 3 => 83 | 4 => 15 | 5 => 71 | 6 => 41 | 7 => 2
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 51 | 3 => 83 | 4 => 15 | 5 => 71 | 6 => 168 | 7 => 67
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 243 | 3 => 83 | 4 => 15 | 5 => 71 | 6 => 47 | 7 => 4
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 243 | 3 => 83 | 4 => 15 | 5 => 71 | 6 => 174 | 7 => 69
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 243 | 3 => 83 | 4 => 15 | 5 => 71 | 6 => 173 | 7 => 70
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 243 | 3 => 83 | 4 => 15 | 5 => 71 | 6 => 44 | 7 => 7
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 51 | 3 => 83 | 4 => 207 | 5 => 71 | 6 => 59 | 7 => 16
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 51 | 3 => 83 | 4 => 207 | 5 => 71 | 6 => 186 | 7 => 81
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 51 | 3 => 83 | 4 => 207 | 5 => 71 | 6 => 185 | 7 => 82
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 51 | 3 => 83 | 4 => 207 | 5 => 71 | 6 => 56 | 7 => 19
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 243 | 3 => 83 | 4 => 207 | 5 => 71 | 6 => 191 | 7 => 84
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 243 | 3 => 83 | 4 => 207 | 5 => 71 | 6 => 62 | 7 => 21
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 243 | 3 => 83 | 4 => 207 | 5 => 71 | 6 => 61 | 7 => 22
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 243 | 3 => 83 | 4 => 207 | 5 => 71 | 6 => 188 | 7 => 87
  | _ => 0

private def b3Wit_7 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 2 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 7]]
  | 3 => []
  | 4 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 6, 2, 7]]
  | 5 => [[0, 4, 3, 7, 2, 5, 6, 1], [0, 2, 4, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 6 => [[0, 4, 3, 7, 2, 6, 5, 1], [0, 2, 4, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 7 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 4, 0, 7], [5, 0, 1, 7, 2, 6]]
  | 8 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 4, 7]]
  | 9 => [[0, 2, 5, 6, 4, 7, 3, 1], [0, 3, 4, 2, 1], [5, 0, 4, 1, 6], [5, 1, 0, 7]]
  | 10 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 4, 2, 1], [5, 1, 3, 0, 6], [5, 0, 1, 4, 7]]
  | 11 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 7, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 4, 6]]
  | 12 => [[0, 2, 5, 6, 4, 7, 3, 1], [0, 3, 4, 2, 6, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 13 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 7, 2, 6, 1], [5, 0, 3, 1, 4, 6], [5, 2, 1, 0, 7]]
  | 14 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 6, 2, 7, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 4, 7]]
  | 15 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 4, 7, 2, 1], [5, 0, 3, 1, 4, 2, 6], [5, 1, 0, 7]]
  | 16 => []
  | 17 => []
  | 18 => []
  | 19 => [[0, 3, 4, 2, 5, 6, 7, 1], [0, 2, 1], [5, 0, 4, 1, 3, 6], [5, 1, 0, 7]]
  | 20 => []
  | 21 => [[0, 3, 4, 2, 7, 6, 5, 1], [0, 2, 6, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 22 => [[0, 3, 4, 2, 5, 6, 7, 1], [0, 2, 6, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 4, 3, 6, 5, 2, 7, 1], [0, 2, 4, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 24 => []
  | 25 => [[0, 2, 5, 6, 7, 4, 3, 1], [0, 3, 6, 4, 2, 1], [5, 0, 4, 1, 6], [5, 1, 0, 7]]
  | 26 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 4, 2, 1], [5, 0, 3, 1, 4, 6], [5, 1, 0, 6, 7]]
  | 27 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 4, 2, 1], [5, 0, 3, 1, 4, 6], [5, 1, 0, 7]]
  | 28 => [[0, 2, 5, 6, 7, 4, 3, 1], [0, 3, 6, 2, 4, 1], [5, 1, 0, 4, 6], [5, 0, 6, 1, 2, 7]]
  | 29 => [[0, 2, 7, 4, 3, 6, 5, 1], [0, 4, 2, 6, 1], [5, 0, 3, 1, 4, 6], [5, 2, 1, 0, 7]]
  | 30 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 4, 6, 2, 1], [5, 1, 3, 0, 6], [5, 0, 1, 4, 2, 7]]
  | 31 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 4, 6, 7, 2, 1], [5, 0, 3, 1, 4, 2, 6], [5, 1, 0, 7]]
  | _ => []

private def b3Row_8 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 99 | 3 => 3 | 4 => 3 | 5 => 71 | 6 => 167 | 7 => 64
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 99 | 3 => 3 | 4 => 3 | 5 => 71 | 6 => 38 | 7 => 1
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 99 | 3 => 3 | 4 => 3 | 5 => 71 | 6 => 37 | 7 => 2
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 99 | 3 => 3 | 4 => 3 | 5 => 71 | 6 => 164 | 7 => 67
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 163 | 3 => 3 | 4 => 3 | 5 => 71 | 6 => 35 | 7 => 4
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 163 | 3 => 3 | 4 => 3 | 5 => 71 | 6 => 162 | 7 => 69
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 163 | 3 => 3 | 4 => 3 | 5 => 71 | 6 => 161 | 7 => 70
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 163 | 3 => 3 | 4 => 3 | 5 => 71 | 6 => 32 | 7 => 7
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 99 | 3 => 3 | 4 => 195 | 5 => 71 | 6 => 55 | 7 => 16
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 99 | 3 => 3 | 4 => 195 | 5 => 71 | 6 => 182 | 7 => 81
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 99 | 3 => 3 | 4 => 195 | 5 => 71 | 6 => 181 | 7 => 82
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 99 | 3 => 3 | 4 => 195 | 5 => 71 | 6 => 52 | 7 => 19
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 163 | 3 => 3 | 4 => 195 | 5 => 71 | 6 => 179 | 7 => 84
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 163 | 3 => 3 | 4 => 195 | 5 => 71 | 6 => 50 | 7 => 21
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 163 | 3 => 3 | 4 => 195 | 5 => 71 | 6 => 49 | 7 => 22
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 163 | 3 => 3 | 4 => 195 | 5 => 71 | 6 => 176 | 7 => 87
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 99 | 3 => 195 | 4 => 3 | 5 => 71 | 6 => 47 | 7 => 8
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 99 | 3 => 195 | 4 => 3 | 5 => 71 | 6 => 174 | 7 => 73
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 99 | 3 => 195 | 4 => 3 | 5 => 71 | 6 => 173 | 7 => 74
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 99 | 3 => 195 | 4 => 3 | 5 => 71 | 6 => 44 | 7 => 11
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 163 | 3 => 195 | 4 => 3 | 5 => 71 | 6 => 171 | 7 => 76
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 163 | 3 => 195 | 4 => 3 | 5 => 71 | 6 => 42 | 7 => 13
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 163 | 3 => 195 | 4 => 3 | 5 => 71 | 6 => 41 | 7 => 14
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 163 | 3 => 195 | 4 => 3 | 5 => 71 | 6 => 168 | 7 => 79
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 99 | 3 => 195 | 4 => 195 | 5 => 71 | 6 => 191 | 7 => 88
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 99 | 3 => 195 | 4 => 195 | 5 => 71 | 6 => 62 | 7 => 25
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 99 | 3 => 195 | 4 => 195 | 5 => 71 | 6 => 61 | 7 => 26
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 99 | 3 => 195 | 4 => 195 | 5 => 71 | 6 => 188 | 7 => 91
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 163 | 3 => 195 | 4 => 195 | 5 => 71 | 6 => 59 | 7 => 28
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 163 | 3 => 195 | 4 => 195 | 5 => 71 | 6 => 186 | 7 => 93
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 163 | 3 => 195 | 4 => 195 | 5 => 71 | 6 => 185 | 7 => 94
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 163 | 3 => 195 | 4 => 195 | 5 => 71 | 6 => 56 | 7 => 31
  | _ => 0

private def b3Wit_8 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [[0, 2, 5, 6, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 4 => []
  | 5 => [[0, 2, 7, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 6 => [[0, 2, 5, 6, 7, 1], [0, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 7 => []
  | 8 => []
  | 9 => [[0, 2, 5, 6, 7, 4, 1], [0, 4, 6, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 10 => [[0, 2, 5, 6, 4, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 6, 7]]
  | 11 => [[0, 2, 5, 6, 4, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 12 => [[0, 2, 5, 6, 7, 4, 1], [0, 4, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 13 => [[0, 2, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 14 => [[0, 2, 5, 6, 4, 7, 1], [0, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 15 => [[0, 2, 5, 6, 4, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 7], [5, 1, 0, 7, 6]]
  | 16 => []
  | 17 => [[0, 2, 5, 6, 7, 3, 1], [0, 3, 6, 2, 1], [5, 0, 4, 1, 6], [5, 1, 0, 7]]
  | 18 => [[0, 2, 5, 6, 3, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 6, 7]]
  | 19 => [[0, 2, 5, 6, 3, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 20 => [[0, 2, 5, 6, 7, 3, 1], [0, 3, 6, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 21 => [[0, 2, 7, 3, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 22 => [[0, 2, 5, 6, 3, 7, 1], [0, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 2, 5, 6, 3, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 7], [5, 1, 0, 7, 6]]
  | 24 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 6, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 6, 7]]
  | 25 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 6, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 26 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 6, 2, 1], [5, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 27 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 6, 2, 1], [5, 0, 3, 1, 7, 6], [5, 1, 0, 7]]
  | 28 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 29 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 6, 7, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 30 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 4, 6, 7, 2, 1], [5, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 31 => [[0, 2, 5, 6, 3, 7, 4, 1], [0, 7, 2, 1], [5, 0, 3, 1, 7], [5, 1, 0, 4, 6]]
  | _ => []

private def b3Row_9 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 125 | 2 => 99 | 3 => 147 | 4 => 139 | 5 => 71 | 6 => 167 | 7 => 88
  | 1 => match i with | 0 => 190 | 1 => 125 | 2 => 99 | 3 => 147 | 4 => 139 | 5 => 71 | 6 => 38 | 7 => 25
  | 2 => match i with | 0 => 126 | 1 => 189 | 2 => 99 | 3 => 147 | 4 => 139 | 5 => 71 | 6 => 37 | 7 => 26
  | 3 => match i with | 0 => 190 | 1 => 189 | 2 => 99 | 3 => 147 | 4 => 139 | 5 => 71 | 6 => 164 | 7 => 91
  | 4 => match i with | 0 => 126 | 1 => 125 | 2 => 163 | 3 => 147 | 4 => 139 | 5 => 71 | 6 => 35 | 7 => 28
  | 5 => match i with | 0 => 190 | 1 => 125 | 2 => 163 | 3 => 147 | 4 => 139 | 5 => 71 | 6 => 162 | 7 => 93
  | 6 => match i with | 0 => 126 | 1 => 189 | 2 => 163 | 3 => 147 | 4 => 139 | 5 => 71 | 6 => 161 | 7 => 94
  | 7 => match i with | 0 => 190 | 1 => 189 | 2 => 163 | 3 => 147 | 4 => 139 | 5 => 71 | 6 => 32 | 7 => 31
  | 8 => match i with | 0 => 126 | 1 => 125 | 2 => 99 | 3 => 147 | 4 => 75 | 5 => 71 | 6 => 55 | 7 => 8
  | 9 => match i with | 0 => 190 | 1 => 125 | 2 => 99 | 3 => 147 | 4 => 75 | 5 => 71 | 6 => 182 | 7 => 73
  | 10 => match i with | 0 => 126 | 1 => 189 | 2 => 99 | 3 => 147 | 4 => 75 | 5 => 71 | 6 => 181 | 7 => 74
  | 11 => match i with | 0 => 190 | 1 => 189 | 2 => 99 | 3 => 147 | 4 => 75 | 5 => 71 | 6 => 52 | 7 => 11
  | 12 => match i with | 0 => 126 | 1 => 125 | 2 => 163 | 3 => 147 | 4 => 75 | 5 => 71 | 6 => 179 | 7 => 76
  | 13 => match i with | 0 => 190 | 1 => 125 | 2 => 163 | 3 => 147 | 4 => 75 | 5 => 71 | 6 => 50 | 7 => 13
  | 14 => match i with | 0 => 126 | 1 => 189 | 2 => 163 | 3 => 147 | 4 => 75 | 5 => 71 | 6 => 49 | 7 => 14
  | 15 => match i with | 0 => 190 | 1 => 189 | 2 => 163 | 3 => 147 | 4 => 75 | 5 => 71 | 6 => 176 | 7 => 79
  | 16 => match i with | 0 => 126 | 1 => 125 | 2 => 99 | 3 => 83 | 4 => 139 | 5 => 71 | 6 => 47 | 7 => 16
  | 17 => match i with | 0 => 190 | 1 => 125 | 2 => 99 | 3 => 83 | 4 => 139 | 5 => 71 | 6 => 174 | 7 => 81
  | 18 => match i with | 0 => 126 | 1 => 189 | 2 => 99 | 3 => 83 | 4 => 139 | 5 => 71 | 6 => 173 | 7 => 82
  | 19 => match i with | 0 => 190 | 1 => 189 | 2 => 99 | 3 => 83 | 4 => 139 | 5 => 71 | 6 => 44 | 7 => 19
  | 20 => match i with | 0 => 126 | 1 => 125 | 2 => 163 | 3 => 83 | 4 => 139 | 5 => 71 | 6 => 171 | 7 => 84
  | 21 => match i with | 0 => 190 | 1 => 125 | 2 => 163 | 3 => 83 | 4 => 139 | 5 => 71 | 6 => 42 | 7 => 21
  | 22 => match i with | 0 => 126 | 1 => 189 | 2 => 163 | 3 => 83 | 4 => 139 | 5 => 71 | 6 => 41 | 7 => 22
  | 23 => match i with | 0 => 190 | 1 => 189 | 2 => 163 | 3 => 83 | 4 => 139 | 5 => 71 | 6 => 168 | 7 => 87
  | 24 => match i with | 0 => 126 | 1 => 125 | 2 => 99 | 3 => 83 | 4 => 75 | 5 => 71 | 6 => 191 | 7 => 64
  | 25 => match i with | 0 => 190 | 1 => 125 | 2 => 99 | 3 => 83 | 4 => 75 | 5 => 71 | 6 => 62 | 7 => 1
  | 26 => match i with | 0 => 126 | 1 => 189 | 2 => 99 | 3 => 83 | 4 => 75 | 5 => 71 | 6 => 61 | 7 => 2
  | 27 => match i with | 0 => 190 | 1 => 189 | 2 => 99 | 3 => 83 | 4 => 75 | 5 => 71 | 6 => 188 | 7 => 67
  | 28 => match i with | 0 => 126 | 1 => 125 | 2 => 163 | 3 => 83 | 4 => 75 | 5 => 71 | 6 => 59 | 7 => 4
  | 29 => match i with | 0 => 190 | 1 => 125 | 2 => 163 | 3 => 83 | 4 => 75 | 5 => 71 | 6 => 186 | 7 => 69
  | 30 => match i with | 0 => 126 | 1 => 189 | 2 => 163 | 3 => 83 | 4 => 75 | 5 => 71 | 6 => 185 | 7 => 70
  | 31 => match i with | 0 => 190 | 1 => 189 | 2 => 163 | 3 => 83 | 4 => 75 | 5 => 71 | 6 => 56 | 7 => 7
  | _ => 0

private def b3Wit_9 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => [[0, 2, 5, 6, 7, 3, 4, 1], [0, 6, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 4, 7]]
  | 1 => [[0, 2, 5, 6, 1], [0, 3, 7, 4, 1], [5, 0, 4, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 2 => [[0, 2, 6, 5, 1], [0, 3, 4, 7, 1], [5, 2, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 3 => [[0, 2, 5, 6, 7, 3, 4, 1], [0, 4, 7, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 4 => [[0, 3, 4, 7, 2, 5, 6, 1], [0, 2, 1], [5, 1, 4, 0, 6], [5, 0, 1, 3, 7]]
  | 5 => [[0, 2, 5, 6, 7, 3, 4, 1], [0, 4, 7, 2, 1], [5, 1, 3, 0, 7], [5, 0, 1, 6]]
  | 6 => [[0, 2, 5, 6, 7, 3, 4, 1], [0, 4, 7, 2, 1], [5, 0, 3, 1, 7], [5, 1, 0, 6]]
  | 7 => []
  | 8 => []
  | 9 => [[0, 2, 5, 6, 7, 3, 4, 1], [0, 4, 6, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 10 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 6, 7]]
  | 11 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 12 => [[0, 2, 5, 6, 7, 3, 4, 1], [0, 4, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 13 => [[0, 2, 7, 3, 4, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 14 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 15 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 7], [5, 1, 0, 7, 6]]
  | 16 => []
  | 17 => [[0, 2, 5, 6, 7, 4, 3, 1], [0, 3, 6, 2, 1], [5, 0, 4, 1, 6], [5, 1, 0, 7]]
  | 18 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 6, 7]]
  | 19 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 6], [5, 1, 0, 7]]
  | 20 => [[0, 2, 5, 6, 7, 4, 3, 1], [0, 3, 6, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 21 => [[0, 2, 7, 4, 3, 6, 5, 1], [0, 3, 1], [5, 0, 4, 1, 6], [5, 2, 1, 0, 7]]
  | 22 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 3, 1], [5, 1, 4, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 3, 1], [5, 0, 4, 1, 2, 7], [5, 1, 0, 7, 6]]
  | 24 => []
  | 25 => []
  | 26 => []
  | 27 => [[0, 2, 5, 6, 3, 4, 1], [0, 4, 6, 2, 1], [5, 0, 3, 1, 7, 6], [5, 1, 0, 7]]
  | 28 => []
  | 29 => [[0, 3, 4, 6, 7, 2, 5, 1], [0, 2, 1], [5, 0, 4, 1, 3, 6], [5, 6, 1, 0, 7]]
  | 30 => [[0, 3, 4, 6, 5, 2, 7, 1], [0, 2, 1], [5, 0, 4, 1, 3, 6], [5, 1, 0, 6, 7]]
  | 31 => [[0, 3, 4, 6, 5, 2, 7, 1], [0, 2, 1], [5, 1, 4, 0, 7], [5, 0, 1, 3, 6]]
  | _ => []

private def b3Row_10 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 45 | 2 => 51 | 3 => 3 | 4 => 5 | 5 => 71 | 6 => 161 | 7 => 64
  | 1 => match i with | 0 => 190 | 1 => 45 | 2 => 51 | 3 => 3 | 4 => 5 | 5 => 71 | 6 => 32 | 7 => 1
  | 2 => match i with | 0 => 126 | 1 => 237 | 2 => 51 | 3 => 3 | 4 => 5 | 5 => 71 | 6 => 35 | 7 => 2
  | 3 => match i with | 0 => 190 | 1 => 237 | 2 => 51 | 3 => 3 | 4 => 5 | 5 => 71 | 6 => 162 | 7 => 67
  | 4 => match i with | 0 => 126 | 1 => 45 | 2 => 243 | 3 => 3 | 4 => 5 | 5 => 71 | 6 => 37 | 7 => 4
  | 5 => match i with | 0 => 190 | 1 => 45 | 2 => 243 | 3 => 3 | 4 => 5 | 5 => 71 | 6 => 164 | 7 => 69
  | 6 => match i with | 0 => 126 | 1 => 237 | 2 => 243 | 3 => 3 | 4 => 5 | 5 => 71 | 6 => 167 | 7 => 70
  | 7 => match i with | 0 => 190 | 1 => 237 | 2 => 243 | 3 => 3 | 4 => 5 | 5 => 71 | 6 => 38 | 7 => 7
  | 8 => match i with | 0 => 126 | 1 => 45 | 2 => 51 | 3 => 3 | 4 => 197 | 5 => 71 | 6 => 49 | 7 => 16
  | 9 => match i with | 0 => 190 | 1 => 45 | 2 => 51 | 3 => 3 | 4 => 197 | 5 => 71 | 6 => 176 | 7 => 81
  | 10 => match i with | 0 => 126 | 1 => 237 | 2 => 51 | 3 => 3 | 4 => 197 | 5 => 71 | 6 => 179 | 7 => 82
  | 11 => match i with | 0 => 190 | 1 => 237 | 2 => 51 | 3 => 3 | 4 => 197 | 5 => 71 | 6 => 50 | 7 => 19
  | 12 => match i with | 0 => 126 | 1 => 45 | 2 => 243 | 3 => 3 | 4 => 197 | 5 => 71 | 6 => 181 | 7 => 84
  | 13 => match i with | 0 => 190 | 1 => 45 | 2 => 243 | 3 => 3 | 4 => 197 | 5 => 71 | 6 => 52 | 7 => 21
  | 14 => match i with | 0 => 126 | 1 => 237 | 2 => 243 | 3 => 3 | 4 => 197 | 5 => 71 | 6 => 55 | 7 => 22
  | 15 => match i with | 0 => 190 | 1 => 237 | 2 => 243 | 3 => 3 | 4 => 197 | 5 => 71 | 6 => 182 | 7 => 87
  | 16 => match i with | 0 => 126 | 1 => 45 | 2 => 51 | 3 => 195 | 4 => 5 | 5 => 71 | 6 => 41 | 7 => 8
  | 17 => match i with | 0 => 190 | 1 => 45 | 2 => 51 | 3 => 195 | 4 => 5 | 5 => 71 | 6 => 168 | 7 => 73
  | 18 => match i with | 0 => 126 | 1 => 237 | 2 => 51 | 3 => 195 | 4 => 5 | 5 => 71 | 6 => 171 | 7 => 74
  | 19 => match i with | 0 => 190 | 1 => 237 | 2 => 51 | 3 => 195 | 4 => 5 | 5 => 71 | 6 => 42 | 7 => 11
  | 20 => match i with | 0 => 126 | 1 => 45 | 2 => 243 | 3 => 195 | 4 => 5 | 5 => 71 | 6 => 173 | 7 => 76
  | 21 => match i with | 0 => 190 | 1 => 45 | 2 => 243 | 3 => 195 | 4 => 5 | 5 => 71 | 6 => 44 | 7 => 13
  | 22 => match i with | 0 => 126 | 1 => 237 | 2 => 243 | 3 => 195 | 4 => 5 | 5 => 71 | 6 => 47 | 7 => 14
  | 23 => match i with | 0 => 190 | 1 => 237 | 2 => 243 | 3 => 195 | 4 => 5 | 5 => 71 | 6 => 174 | 7 => 79
  | 24 => match i with | 0 => 126 | 1 => 45 | 2 => 51 | 3 => 195 | 4 => 197 | 5 => 71 | 6 => 185 | 7 => 88
  | 25 => match i with | 0 => 190 | 1 => 45 | 2 => 51 | 3 => 195 | 4 => 197 | 5 => 71 | 6 => 56 | 7 => 25
  | 26 => match i with | 0 => 126 | 1 => 237 | 2 => 51 | 3 => 195 | 4 => 197 | 5 => 71 | 6 => 59 | 7 => 26
  | 27 => match i with | 0 => 190 | 1 => 237 | 2 => 51 | 3 => 195 | 4 => 197 | 5 => 71 | 6 => 186 | 7 => 91
  | 28 => match i with | 0 => 126 | 1 => 45 | 2 => 243 | 3 => 195 | 4 => 197 | 5 => 71 | 6 => 61 | 7 => 28
  | 29 => match i with | 0 => 190 | 1 => 45 | 2 => 243 | 3 => 195 | 4 => 197 | 5 => 71 | 6 => 188 | 7 => 93
  | 30 => match i with | 0 => 126 | 1 => 237 | 2 => 243 | 3 => 195 | 4 => 197 | 5 => 71 | 6 => 191 | 7 => 94
  | 31 => match i with | 0 => 190 | 1 => 237 | 2 => 243 | 3 => 195 | 4 => 197 | 5 => 71 | 6 => 62 | 7 => 31
  | _ => 0

private def b3Wit_10 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [[0, 4, 2, 5, 6, 7, 1], [0, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 4 => []
  | 5 => [[0, 4, 2, 7, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 0, 7]]
  | 6 => [[0, 4, 2, 5, 6, 7, 1], [0, 2, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 7 => [[0, 4, 2, 5, 6, 1], [0, 2, 7, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 8 => []
  | 9 => [[0, 2, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 7], [5, 0, 4, 6]]
  | 10 => [[0, 2, 4, 7, 6, 5, 1], [0, 4, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 11 => [[0, 2, 5, 6, 4, 7, 1], [0, 4, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 12 => [[0, 2, 4, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 6, 2, 7]]
  | 13 => [[0, 2, 7, 4, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 4, 0, 7]]
  | 14 => [[0, 2, 5, 6, 4, 7, 1], [0, 4, 2, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 15 => [[0, 2, 4, 7, 6, 5, 1], [0, 4, 6, 2, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 16 => []
  | 17 => [[0, 4, 2, 5, 6, 7, 3, 1], [0, 2, 1], [5, 1, 0, 7], [5, 0, 3, 6]]
  | 18 => [[0, 4, 2, 5, 6, 3, 7, 1], [0, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 6, 7]]
  | 19 => [[0, 4, 2, 5, 6, 3, 7, 1], [0, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 20 => [[0, 4, 2, 5, 6, 7, 3, 1], [0, 3, 6, 2, 1], [5, 1, 0, 6], [5, 0, 2, 7]]
  | 21 => [[0, 4, 2, 7, 3, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 0, 7]]
  | 22 => [[0, 4, 2, 5, 6, 3, 7, 1], [0, 2, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 4, 2, 5, 6, 3, 7, 1], [0, 2, 7, 6, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 24 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 6, 7]]
  | 25 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 7]]
  | 26 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 4, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 27 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 4, 6, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 28 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 6, 2, 7]]
  | 29 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 7, 6], [5, 2, 6, 4, 0, 7]]
  | 30 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 4, 6, 2, 7, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 6, 7]]
  | 31 => [[0, 2, 4, 7, 3, 6, 5, 1], [0, 4, 6, 2, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | _ => []

private def b3Row_11 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 126 | 1 => 45 | 2 => 51 | 3 => 147 | 4 => 141 | 5 => 71 | 6 => 161 | 7 => 88
  | 1 => match i with | 0 => 190 | 1 => 45 | 2 => 51 | 3 => 147 | 4 => 141 | 5 => 71 | 6 => 32 | 7 => 25
  | 2 => match i with | 0 => 126 | 1 => 237 | 2 => 51 | 3 => 147 | 4 => 141 | 5 => 71 | 6 => 35 | 7 => 26
  | 3 => match i with | 0 => 190 | 1 => 237 | 2 => 51 | 3 => 147 | 4 => 141 | 5 => 71 | 6 => 162 | 7 => 91
  | 4 => match i with | 0 => 126 | 1 => 45 | 2 => 243 | 3 => 147 | 4 => 141 | 5 => 71 | 6 => 37 | 7 => 28
  | 5 => match i with | 0 => 190 | 1 => 45 | 2 => 243 | 3 => 147 | 4 => 141 | 5 => 71 | 6 => 164 | 7 => 93
  | 6 => match i with | 0 => 126 | 1 => 237 | 2 => 243 | 3 => 147 | 4 => 141 | 5 => 71 | 6 => 167 | 7 => 94
  | 7 => match i with | 0 => 190 | 1 => 237 | 2 => 243 | 3 => 147 | 4 => 141 | 5 => 71 | 6 => 38 | 7 => 31
  | 8 => match i with | 0 => 126 | 1 => 45 | 2 => 51 | 3 => 147 | 4 => 77 | 5 => 71 | 6 => 49 | 7 => 8
  | 9 => match i with | 0 => 190 | 1 => 45 | 2 => 51 | 3 => 147 | 4 => 77 | 5 => 71 | 6 => 176 | 7 => 73
  | 10 => match i with | 0 => 126 | 1 => 237 | 2 => 51 | 3 => 147 | 4 => 77 | 5 => 71 | 6 => 179 | 7 => 74
  | 11 => match i with | 0 => 190 | 1 => 237 | 2 => 51 | 3 => 147 | 4 => 77 | 5 => 71 | 6 => 50 | 7 => 11
  | 12 => match i with | 0 => 126 | 1 => 45 | 2 => 243 | 3 => 147 | 4 => 77 | 5 => 71 | 6 => 181 | 7 => 76
  | 13 => match i with | 0 => 190 | 1 => 45 | 2 => 243 | 3 => 147 | 4 => 77 | 5 => 71 | 6 => 52 | 7 => 13
  | 14 => match i with | 0 => 126 | 1 => 237 | 2 => 243 | 3 => 147 | 4 => 77 | 5 => 71 | 6 => 55 | 7 => 14
  | 15 => match i with | 0 => 190 | 1 => 237 | 2 => 243 | 3 => 147 | 4 => 77 | 5 => 71 | 6 => 182 | 7 => 79
  | 16 => match i with | 0 => 126 | 1 => 45 | 2 => 51 | 3 => 83 | 4 => 141 | 5 => 71 | 6 => 41 | 7 => 16
  | 17 => match i with | 0 => 190 | 1 => 45 | 2 => 51 | 3 => 83 | 4 => 141 | 5 => 71 | 6 => 168 | 7 => 81
  | 18 => match i with | 0 => 126 | 1 => 237 | 2 => 51 | 3 => 83 | 4 => 141 | 5 => 71 | 6 => 171 | 7 => 82
  | 19 => match i with | 0 => 190 | 1 => 237 | 2 => 51 | 3 => 83 | 4 => 141 | 5 => 71 | 6 => 42 | 7 => 19
  | 20 => match i with | 0 => 126 | 1 => 45 | 2 => 243 | 3 => 83 | 4 => 141 | 5 => 71 | 6 => 173 | 7 => 84
  | 21 => match i with | 0 => 190 | 1 => 45 | 2 => 243 | 3 => 83 | 4 => 141 | 5 => 71 | 6 => 44 | 7 => 21
  | 22 => match i with | 0 => 126 | 1 => 237 | 2 => 243 | 3 => 83 | 4 => 141 | 5 => 71 | 6 => 47 | 7 => 22
  | 23 => match i with | 0 => 190 | 1 => 237 | 2 => 243 | 3 => 83 | 4 => 141 | 5 => 71 | 6 => 174 | 7 => 87
  | 24 => match i with | 0 => 126 | 1 => 45 | 2 => 51 | 3 => 83 | 4 => 77 | 5 => 71 | 6 => 185 | 7 => 64
  | 25 => match i with | 0 => 190 | 1 => 45 | 2 => 51 | 3 => 83 | 4 => 77 | 5 => 71 | 6 => 56 | 7 => 1
  | 26 => match i with | 0 => 126 | 1 => 237 | 2 => 51 | 3 => 83 | 4 => 77 | 5 => 71 | 6 => 59 | 7 => 2
  | 27 => match i with | 0 => 190 | 1 => 237 | 2 => 51 | 3 => 83 | 4 => 77 | 5 => 71 | 6 => 186 | 7 => 67
  | 28 => match i with | 0 => 126 | 1 => 45 | 2 => 243 | 3 => 83 | 4 => 77 | 5 => 71 | 6 => 61 | 7 => 4
  | 29 => match i with | 0 => 190 | 1 => 45 | 2 => 243 | 3 => 83 | 4 => 77 | 5 => 71 | 6 => 188 | 7 => 69
  | 30 => match i with | 0 => 126 | 1 => 237 | 2 => 243 | 3 => 83 | 4 => 77 | 5 => 71 | 6 => 191 | 7 => 70
  | 31 => match i with | 0 => 190 | 1 => 237 | 2 => 243 | 3 => 83 | 4 => 77 | 5 => 71 | 6 => 62 | 7 => 7
  | _ => 0

private def b3Wit_11 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 6], [5, 0, 4, 7]]
  | 1 => []
  | 2 => [[0, 3, 7, 4, 2, 5, 6, 1], [0, 4, 3, 1], [5, 1, 2, 0, 6], [5, 0, 1, 7]]
  | 3 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 7, 1], [5, 2, 1, 3, 0, 7], [5, 0, 1, 6]]
  | 4 => [[0, 3, 4, 7, 2, 6, 5, 1], [0, 4, 2, 1], [5, 2, 0, 6], [5, 0, 1, 3, 7]]
  | 5 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 4, 7], [5, 0, 7, 2, 6]]
  | 6 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 7, 2, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 7 => [[0, 3, 4, 7, 2, 5, 6, 1], [0, 4, 2, 1], [5, 1, 3, 7, 0, 2, 6], [5, 0, 1, 7]]
  | 8 => []
  | 9 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 7]]
  | 10 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 6, 1], [5, 2, 1, 3, 0, 6], [5, 0, 1, 7]]
  | 11 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 4, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 12 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 6, 2, 7]]
  | 13 => [[0, 2, 7, 3, 4, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 4, 0, 7]]
  | 14 => [[0, 2, 5, 6, 4, 3, 7, 1], [0, 4, 2, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 15 => [[0, 2, 4, 3, 7, 6, 5, 1], [0, 4, 6, 2, 7, 1], [5, 0, 3, 1, 6], [5, 2, 1, 0, 7]]
  | 16 => []
  | 17 => [[0, 2, 5, 6, 7, 4, 3, 1], [0, 4, 2, 1], [5, 1, 0, 3, 6], [5, 0, 7]]
  | 18 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 4, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 6, 7]]
  | 19 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 4, 2, 1], [5, 0, 3, 1, 6], [5, 1, 0, 7]]
  | 20 => [[0, 2, 5, 6, 7, 4, 3, 1], [0, 3, 6, 2, 1], [5, 1, 0, 6], [5, 0, 4, 2, 7]]
  | 21 => [[0, 2, 7, 4, 3, 6, 5, 1], [0, 3, 1], [5, 0, 1, 2, 6], [5, 2, 4, 0, 7]]
  | 22 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 4, 2, 6, 1], [5, 1, 3, 0, 6], [5, 0, 1, 2, 7]]
  | 23 => [[0, 2, 5, 6, 3, 4, 7, 1], [0, 4, 2, 7, 6, 1], [5, 0, 3, 1, 2, 6], [5, 1, 0, 7]]
  | 24 => []
  | 25 => []
  | 26 => []
  | 27 => [[0, 3, 4, 2, 5, 6, 7, 1], [0, 4, 6, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | 28 => []
  | 29 => [[0, 3, 4, 2, 7, 6, 5, 1], [0, 2, 6, 3, 1], [5, 2, 1, 0, 4, 6], [5, 0, 7]]
  | 30 => [[0, 3, 4, 2, 5, 6, 7, 1], [0, 2, 6, 3, 1], [5, 1, 0, 4, 6], [5, 0, 6, 1, 2, 7]]
  | 31 => [[0, 3, 4, 6, 5, 2, 7, 1], [0, 4, 2, 6, 3, 1], [5, 0, 2, 1, 6], [5, 1, 0, 7]]
  | _ => []

def b3Row (k : Nat) (i : Fin 8) : Nat :=
  match k / 32 with
  | 0 => b3Row_0 (k % 32) i
  | 1 => b3Row_1 (k % 32) i
  | 2 => b3Row_2 (k % 32) i
  | 3 => b3Row_3 (k % 32) i
  | 4 => b3Row_4 (k % 32) i
  | 5 => b3Row_5 (k % 32) i
  | 6 => b3Row_6 (k % 32) i
  | 7 => b3Row_7 (k % 32) i
  | 8 => b3Row_8 (k % 32) i
  | 9 => b3Row_9 (k % 32) i
  | 10 => b3Row_10 (k % 32) i
  | 11 => b3Row_11 (k % 32) i
  | _ => 0

def b3Wit (k : Nat) : List (List (Fin 8)) :=
  match k / 32 with
  | 0 => b3Wit_0 (k % 32)
  | 1 => b3Wit_1 (k % 32)
  | 2 => b3Wit_2 (k % 32)
  | 3 => b3Wit_3 (k % 32)
  | 4 => b3Wit_4 (k % 32)
  | 5 => b3Wit_5 (k % 32)
  | 6 => b3Wit_6 (k % 32)
  | 7 => b3Wit_7 (k % 32)
  | 8 => b3Wit_8 (k % 32)
  | 9 => b3Wit_9 (k % 32)
  | 10 => b3Wit_10 (k % 32)
  | 11 => b3Wit_11 (k % 32)
  | _ => []

private lemma b3_ok_0 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 0)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 0))) (b3Wit (k.val + 0)) = true := by decide

private lemma b3_ok_1 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 32)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 32))) (b3Wit (k.val + 32)) = true := by decide

private lemma b3_ok_2 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 64)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 64))) (b3Wit (k.val + 64)) = true := by decide

private lemma b3_ok_3 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 96)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 96))) (b3Wit (k.val + 96)) = true := by decide

private lemma b3_ok_4 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 128)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 128))) (b3Wit (k.val + 128)) = true := by decide

private lemma b3_ok_5 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 160)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 160))) (b3Wit (k.val + 160)) = true := by decide

private lemma b3_ok_6 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 192)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 192))) (b3Wit (k.val + 192)) = true := by decide

private lemma b3_ok_7 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 224)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 224))) (b3Wit (k.val + 224)) = true := by decide

private lemma b3_ok_8 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 256)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 256))) (b3Wit (k.val + 256)) = true := by decide

private lemma b3_ok_9 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 288)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 288))) (b3Wit (k.val + 288)) = true := by decide

private lemma b3_ok_10 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 320)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 320))) (b3Wit (k.val + 320)) = true := by decide

private lemma b3_ok_11 : ∀ k : Fin 32,
    checkRowValid (b3Row (k.val + 352)) = true →
    checkClean4G6 (rowAdj (b3Row (k.val + 352))) (b3Wit (k.val + 352)) = true := by decide

theorem b3_ok (k : Fin 384) (hv : checkRowValid (b3Row k.val) = true) :
    checkClean4G6 (rowAdj (b3Row k.val)) (b3Wit k.val) = true := by
  by_cases h0 : k.val < 32
  · have hlt : k.val - 0 < 32 := by omega
    have heq : k.val - 0 + 0 = k.val := by omega
    exact heq ▸ b3_ok_0 ⟨k.val - 0, hlt⟩ (heq.symm ▸ hv)
  by_cases h1 : k.val < 64
  · have hlt : k.val - 32 < 32 := by omega
    have heq : k.val - 32 + 32 = k.val := by omega
    exact heq ▸ b3_ok_1 ⟨k.val - 32, hlt⟩ (heq.symm ▸ hv)
  by_cases h2 : k.val < 96
  · have hlt : k.val - 64 < 32 := by omega
    have heq : k.val - 64 + 64 = k.val := by omega
    exact heq ▸ b3_ok_2 ⟨k.val - 64, hlt⟩ (heq.symm ▸ hv)
  by_cases h3 : k.val < 128
  · have hlt : k.val - 96 < 32 := by omega
    have heq : k.val - 96 + 96 = k.val := by omega
    exact heq ▸ b3_ok_3 ⟨k.val - 96, hlt⟩ (heq.symm ▸ hv)
  by_cases h4 : k.val < 160
  · have hlt : k.val - 128 < 32 := by omega
    have heq : k.val - 128 + 128 = k.val := by omega
    exact heq ▸ b3_ok_4 ⟨k.val - 128, hlt⟩ (heq.symm ▸ hv)
  by_cases h5 : k.val < 192
  · have hlt : k.val - 160 < 32 := by omega
    have heq : k.val - 160 + 160 = k.val := by omega
    exact heq ▸ b3_ok_5 ⟨k.val - 160, hlt⟩ (heq.symm ▸ hv)
  by_cases h6 : k.val < 224
  · have hlt : k.val - 192 < 32 := by omega
    have heq : k.val - 192 + 192 = k.val := by omega
    exact heq ▸ b3_ok_6 ⟨k.val - 192, hlt⟩ (heq.symm ▸ hv)
  by_cases h7 : k.val < 256
  · have hlt : k.val - 224 < 32 := by omega
    have heq : k.val - 224 + 224 = k.val := by omega
    exact heq ▸ b3_ok_7 ⟨k.val - 224, hlt⟩ (heq.symm ▸ hv)
  by_cases h8 : k.val < 288
  · have hlt : k.val - 256 < 32 := by omega
    have heq : k.val - 256 + 256 = k.val := by omega
    exact heq ▸ b3_ok_8 ⟨k.val - 256, hlt⟩ (heq.symm ▸ hv)
  by_cases h9 : k.val < 320
  · have hlt : k.val - 288 < 32 := by omega
    have heq : k.val - 288 + 288 = k.val := by omega
    exact heq ▸ b3_ok_9 ⟨k.val - 288, hlt⟩ (heq.symm ▸ hv)
  by_cases h10 : k.val < 352
  · have hlt : k.val - 320 < 32 := by omega
    have heq : k.val - 320 + 320 = k.val := by omega
    exact heq ▸ b3_ok_10 ⟨k.val - 320, hlt⟩ (heq.symm ▸ hv)
  have hlt : k.val - 352 < 32 := by omega
  have heq : k.val - 352 + 352 = k.val := by omega
  exact heq ▸ b3_ok_11 ⟨k.val - 352, hlt⟩ (heq.symm ▸ hv)
private def b4Row_0 (k : Nat) (i : Fin 8) : Nat :=
  match k with
  | 0 => match i with | 0 => 222 | 1 => 221 | 2 => 219 | 3 => 215 | 4 => 207 | 5 => 192 | 6 => 191 | 7 => 127
  | 1 => match i with | 0 => 222 | 1 => 221 | 2 => 219 | 3 => 71 | 4 => 71 | 5 => 192 | 6 => 191 | 7 => 103
  | 2 => match i with | 0 => 222 | 1 => 89 | 2 => 89 | 3 => 71 | 4 => 71 | 5 => 192 | 6 => 191 | 7 => 97
  | 3 => match i with | 0 => 222 | 1 => 221 | 2 => 219 | 3 => 215 | 4 => 15 | 5 => 192 | 6 => 47 | 7 => 47
  | 4 => match i with | 0 => 222 | 1 => 221 | 2 => 219 | 3 => 71 | 4 => 135 | 5 => 192 | 6 => 47 | 7 => 55
  | 5 => match i with | 0 => 222 | 1 => 221 | 2 => 219 | 3 => 135 | 4 => 135 | 5 => 192 | 6 => 167 | 7 => 127
  | 6 => match i with | 0 => 222 | 1 => 221 | 2 => 219 | 3 => 23 | 4 => 15 | 5 => 192 | 6 => 167 | 7 => 103
  | 7 => match i with | 0 => 222 | 1 => 221 | 2 => 75 | 3 => 135 | 4 => 3 | 5 => 192 | 6 => 167 | 7 => 107
  | 8 => match i with | 0 => 222 | 1 => 221 | 2 => 75 | 3 => 23 | 4 => 139 | 5 => 192 | 6 => 167 | 7 => 115
  | 9 => match i with | 0 => 222 | 1 => 77 | 2 => 219 | 3 => 135 | 4 => 5 | 5 => 192 | 6 => 167 | 7 => 109
  | 10 => match i with | 0 => 222 | 1 => 77 | 2 => 219 | 3 => 23 | 4 => 141 | 5 => 192 | 6 => 167 | 7 => 117
  | 11 => match i with | 0 => 222 | 1 => 221 | 2 => 83 | 3 => 3 | 4 => 135 | 5 => 192 | 6 => 167 | 7 => 115
  | 12 => match i with | 0 => 222 | 1 => 221 | 2 => 83 | 3 => 147 | 4 => 15 | 5 => 192 | 6 => 167 | 7 => 107
  | 13 => match i with | 0 => 222 | 1 => 221 | 2 => 195 | 3 => 3 | 4 => 3 | 5 => 192 | 6 => 167 | 7 => 103
  | 14 => match i with | 0 => 222 | 1 => 221 | 2 => 195 | 3 => 147 | 4 => 139 | 5 => 192 | 6 => 167 | 7 => 127
  | 15 => match i with | 0 => 222 | 1 => 77 | 2 => 83 | 3 => 3 | 4 => 5 | 5 => 192 | 6 => 167 | 7 => 97
  | 16 => match i with | 0 => 222 | 1 => 77 | 2 => 83 | 3 => 147 | 4 => 141 | 5 => 192 | 6 => 167 | 7 => 121
  | _ => 0

private def b4Wit_0 (k : Nat) : List (List (Fin 8)) :=
  match k with
  | 0 => [[5, 7, 0, 1, 2, 3, 4, 6], [5, 6, 0, 2, 4, 1, 3, 7], [0, 3, 6, 2, 7, 1], [0, 4, 7, 6, 1]]
  | 1 => [[5, 7, 0, 1, 3, 2, 4, 6], [5, 6, 3, 0, 4, 1, 2, 7], [0, 2, 6, 7, 1], [0, 6, 1]]
  | 2 => [[5, 7, 0, 1, 3, 2, 4, 6], [0, 2, 6, 1], [0, 3, 6, 7], [1, 4, 0, 6, 5]]
  | 3 => [[0, 4, 2, 6, 3, 7, 1], [0, 2, 3, 4, 1], [5, 7, 2, 1, 3, 0, 6], [5, 6, 1, 0, 7]]
  | 4 => [[0, 3, 6, 2, 4, 7, 1], [0, 2, 3, 1], [5, 7, 2, 1, 4, 0, 6], [5, 6, 1, 0, 7]]
  | 5 => [[5, 7, 0, 3, 1, 4, 2, 6], [5, 6, 0, 1, 2, 3, 7], [0, 2, 7, 6, 1], [0, 4, 7, 1]]
  | 6 => [[0, 3, 4, 2, 6, 7, 1], [0, 2, 3, 1], [5, 7, 2, 1, 4, 0, 6], [5, 6, 1, 0, 7]]
  | 7 => [[0, 2, 3, 7, 6, 1], [0, 3, 1], [5, 7, 0, 4, 1, 2, 6], [5, 6, 0, 1, 7]]
  | 8 => [[0, 2, 3, 4, 7, 6, 1], [0, 3, 1], [5, 7, 0, 4, 1, 2, 6], [5, 6, 0, 1, 7]]
  | 9 => [[5, 7, 0, 4, 2, 3, 1, 6], [5, 6, 2, 0, 3, 7], [0, 6, 7, 2, 1], [0, 1]]
  | 10 => [[5, 7, 0, 1, 3, 4, 2, 6], [5, 6, 0, 3, 2, 7], [0, 4, 7, 6, 1], [0, 2, 1]]
  | 11 => [[0, 2, 4, 7, 6, 1], [0, 3, 1], [5, 7, 0, 4, 1, 2, 6], [5, 6, 0, 1, 7]]
  | 12 => [[0, 2, 4, 3, 7, 6, 1], [0, 3, 1], [5, 7, 0, 4, 1, 2, 6], [5, 6, 0, 1, 7]]
  | 13 => [[0, 2, 6, 7, 1], [0, 3, 1], [5, 7, 2, 1, 4, 0, 6], [5, 6, 1, 0, 7]]
  | 14 => [[0, 2, 6, 7, 3, 4, 1], [0, 4, 7, 2, 1], [5, 7, 0, 3, 1, 6], [5, 6, 0, 1, 7]]
  | 15 => [[5, 7, 0, 4, 2, 1, 6], [0, 3, 1], [0, 2, 6, 7], [1, 0, 6, 5]]
  | 16 => [[0, 2, 4, 3, 7, 6, 1], [0, 3, 1], [5, 7, 4, 0, 1, 2, 6], [5, 6, 0, 7]]
  | _ => []

def b4Row (k : Nat) (i : Fin 8) : Nat :=
  match k / 32 with
  | 0 => b4Row_0 (k % 32) i
  | _ => 0

def b4Wit (k : Nat) : List (List (Fin 8)) :=
  match k / 32 with
  | 0 => b4Wit_0 (k % 32)
  | _ => []

private lemma b4_ok_0 : ∀ k : Fin 17,
    checkRowValid (b4Row (k.val + 0)) = true →
    checkClean4G6 (rowAdj (b4Row (k.val + 0))) (b4Wit (k.val + 0)) = true := by decide

theorem b4_ok (k : Fin 17) (hv : checkRowValid (b4Row k.val) = true) :
    checkClean4G6 (rowAdj (b4Row k.val)) (b4Wit k.val) = true := by
  have hlt : k.val - 0 < 17 := by omega
  have heq : k.val - 0 + 0 = k.val := by omega
  exact heq ▸ b4_ok_0 ⟨k.val - 0, hlt⟩ (heq.symm ▸ hv)

/-- Helper: if `B` is 2-connected, `e : Fin 8 ≃ W` puts `V_E(B)` on `0..5` and `V_O(B)` on `6..7`,
and `B.Adj (e i) (e j) ↔ rowAdj row i j = true`, then `checkRowValid row = true` automatically! -/
lemma checkRowValid_of_adj {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (e : Fin 8 ≃ W)
    (heven : ∀ i : Fin 8, i.val < 6 → Even (B.degree (e i)))
    (hodd6 : Odd (B.degree (e 6))) (hodd7 : Odd (B.degree (e 7)))
    (row : Fin 8 → Nat)
    (hadj : ∀ i j : Fin 8, B.Adj (e i) (e j) ↔ rowAdj row i j = true) :
    checkRowValid row = true := by
  simp only [checkRowValid, checkAdjSymmIrrefl, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · intro u _
    refine ⟨?_, ?_⟩
    · cases h : rowAdj row u u
      · rfl
      · exact absurd ((hadj u u).mpr h) (B.loopless.irrefl _)
    · intro v _
      rw [Bool.eq_iff_iff, ← hadj u v, ← hadj v u, SimpleGraph.adj_comm]
  · intro v _
    rw [degOf_eq_degree e (rowAdj row) hadj v]
    refine ⟨min_deg_ge_two h2c (e v), ?_⟩
    split_ifs with hlt
    · exact beq_iff_eq.mpr (Nat.even_iff.mp (heven v hlt))
    · have hv67 : v = 6 ∨ v = 7 := by have := v.isLt; omega
      rcases hv67 with rfl | rfl
      · exact beq_iff_eq.mpr (Nat.odd_iff.mp hodd6)
      · exact beq_iff_eq.mpr (Nat.odd_iff.mp hodd7)

def b1Core (miss : Fin 3) (m0 m1 m2 m3 m4 : Bool) (i j : Fin 8) : Bool :=
  if i.val < 5 ∧ j.val < 5 then
    if i == j then false
    else if miss == 1 ∧ ((i == 3 ∧ j == 4) ∨ (i == 4 ∧ j == 3)) then false
    else if miss == 2 ∧ ((i == 1 ∧ j == 2) ∨ (i == 2 ∧ j == 1) ∨ (i == 3 ∧ j == 4) ∨ (i == 4 ∧ j == 3)) then false
    else true
  else if j == 5 then i.val < 5
  else if i == 5 ∧ j == 6 then false
  else if i == 5 ∧ j == 7 then true
  else if j == 7 then
    match i with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | _ => false
  else false

def b1Idx (miss : Fin 3) (m0 m1 m2 m3 m4 : Bool) : Fin 96 :=
  ⟨miss.val * 32 + (if m0 then 1 else 0) + (if m1 then 2 else 0) + (if m2 then 4 else 0) +
    (if m3 then 8 else 0) + (if m4 then 16 else 0), by
    have := miss.isLt; split_ifs <;> omega⟩

def b2aCore (non4 m0 m1 m2 m3 m4 : Bool) (i j : Fin 8) : Bool :=
  if i.val < 4 ∧ j.val < 4 then i != j
  else if i.val < 4 ∧ j == 4 then !(non4 && i == 3)
  else if j == 5 then i.val < 4
  else if i == 5 ∧ (j == 6 ∨ j == 7) then true
  else if j == 7 then
    match i with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | _ => false
  else false

def b2bCore (non4 m0 m1 m2 m3 m4 : Bool) (i j : Fin 8) : Bool :=
  if i.val < 4 ∧ j.val < 4 then i != j
  else if i.val < 4 ∧ j == 4 then !(non4 && i == 3)
  else if j == 5 then i.val < 4
  else if i == 5 ∧ (j == 6 ∨ j == 7) then false
  else if j == 7 then
    match i with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | _ => false
  else false

def b2Idx (non4 m0 m1 m2 m3 m4 : Bool) : Fin 64 :=
  ⟨(if non4 then 32 else 0) + (if m0 then 1 else 0) + (if m1 then 2 else 0) +
    (if m2 then 4 else 0) + (if m3 then 8 else 0) + (if m4 then 16 else 0), by
    split_ifs <;> omega⟩

def b3Core (non3 : Bool) (non4 : Fin 3) (e34 e36 e46 m0 m1 m2 : Bool) (i j : Fin 8) : Bool :=
  if i.val < 3 ∧ j.val < 3 then i != j
  else if i.val < 3 ∧ j == 3 then !(non3 && i == 2)
  else if i.val < 3 ∧ j == 4 then
    !(non4 == 1 && i == 2) && !(non4 == 2 && i == 1)
  else if i == 3 ∧ j == 4 then e34
  else if j == 5 then i.val < 3
  else if i == 3 ∧ j == 6 then e36
  else if i == 4 ∧ j == 6 then e46
  else if i == 5 ∧ j == 6 then true
  else if i == 5 ∧ j == 7 then false
  else if j == 7 then
    match i with | 0 => m0 | 1 => m1 | 2 => m2 | _ => false
  else false

def b3Idx (non3 : Bool) (non4 : Fin 3) (e34 e36 e46 m0 m1 m2 : Bool) : Fin 384 :=
  ⟨(if non3 then 192 else 0) + non4.val * 64 + (if e34 then 32 else 0) + (if e36 then 16 else 0) +
    (if e46 then 8 else 0) + (if m0 then 1 else 0) + (if m1 then 2 else 0) + (if m2 then 4 else 0), by
    have := non4.isLt; split_ifs <;> omega⟩

def b4Core (k : Fin 17) (i j : Fin 8) : Bool :=
  if i == 5 then j == 6 || j == 7
  else if k.val < 3 then
    if i.val < 5 ∧ j.val < 5 then
      if i == j then false
      else if k.val == 1 ∧ ((i == 3 ∧ j == 4) ∨ (i == 4 ∧ j == 3)) then false
      else if k.val == 2 ∧ ((i == 1 ∧ j == 2) ∨ (i == 2 ∧ j == 1) ∨ (i == 3 ∧ j == 4) ∨ (i == 4 ∧ j == 3)) then false
      else true
    else if j == 6 then i.val < 5
    else false
  else if k.val < 5 then
    if i.val < 4 ∧ j.val < 4 then i != j
    else if i.val < 4 ∧ j == 4 then !(k.val == 4 && i == 3)
    else if j == 6 then i.val < 4
    else false
  else
    let idx := k.val - 5
    let non3 := idx / 6 == 1
    let non4 := (idx / 2) % 3
    let e34 := idx % 2 == 1
    if i.val < 3 ∧ j.val < 3 then i != j
    else if i.val < 3 ∧ j == 3 then !(non3 && i == 2)
    else if i.val < 3 ∧ j == 4 then !(non4 == 1 && i == 2) && !(non4 == 2 && i == 1)
    else if i == 3 ∧ j == 4 then e34
    else if j == 6 then i.val < 3
    else false

lemma b1Row_props : ∀ k : Fin 96,
    checkAdjSymmIrrefl (rowAdj (b1Row k.val)) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b1Row k.val)) i % 2 = 0) ∧
    degOf (rowAdj (b1Row k.val)) 6 % 2 = 1 := by decide

lemma b1Row_core : ∀ (miss : Fin 3) (m0 m1 m2 m3 m4 : Bool) (i j : Fin 8),
    i.val < j.val → ¬(i.val < 5 ∧ j = 6) → ¬(i = 6 ∧ j = 7) →
    rowAdj (b1Row (b1Idx miss m0 m1 m2 m3 m4).val) i j = b1Core miss m0 m1 m2 m3 m4 i j := by decide

lemma b2aRow_props : ∀ k : Fin 64,
    checkAdjSymmIrrefl (rowAdj (b2aRow k.val)) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b2aRow k.val)) i % 2 = 0) ∧
    degOf (rowAdj (b2aRow k.val)) 6 % 2 = 1 := by decide

lemma b2aRow_core : ∀ (non4 m0 m1 m2 m3 m4 : Bool) (i j : Fin 8),
    i.val < j.val → ¬(i.val < 5 ∧ j = 6) → ¬(i = 6 ∧ j = 7) →
    rowAdj (b2aRow (b2Idx non4 m0 m1 m2 m3 m4).val) i j = b2aCore non4 m0 m1 m2 m3 m4 i j := by decide

lemma b2bRow_props : ∀ k : Fin 64,
    checkAdjSymmIrrefl (rowAdj (b2bRow k.val)) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b2bRow k.val)) i % 2 = 0) ∧
    degOf (rowAdj (b2bRow k.val)) 6 % 2 = 1 := by decide

lemma b2bRow_core : ∀ (non4 m0 m1 m2 m3 m4 : Bool) (i j : Fin 8),
    i.val < j.val → ¬(i.val < 5 ∧ j = 6) → ¬(i = 6 ∧ j = 7) →
    rowAdj (b2bRow (b2Idx non4 m0 m1 m2 m3 m4).val) i j = b2bCore non4 m0 m1 m2 m3 m4 i j := by decide

private lemma b3Row_props_0 : ∀ k : Fin 64,
    checkAdjSymmIrrefl (rowAdj (b3Row k.val)) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b3Row k.val)) i % 2 = 0) ∧
    degOf (rowAdj (b3Row k.val)) 6 % 2 = 1 := by decide

private lemma b3Row_props_1 : ∀ k : Fin 64,
    checkAdjSymmIrrefl (rowAdj (b3Row (k.val + 64))) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b3Row (k.val + 64))) i % 2 = 0) ∧
    degOf (rowAdj (b3Row (k.val + 64))) 6 % 2 = 1 := by decide

private lemma b3Row_props_2 : ∀ k : Fin 64,
    checkAdjSymmIrrefl (rowAdj (b3Row (k.val + 128))) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b3Row (k.val + 128))) i % 2 = 0) ∧
    degOf (rowAdj (b3Row (k.val + 128))) 6 % 2 = 1 := by decide

private lemma b3Row_props_3 : ∀ k : Fin 64,
    checkAdjSymmIrrefl (rowAdj (b3Row (k.val + 192))) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b3Row (k.val + 192))) i % 2 = 0) ∧
    degOf (rowAdj (b3Row (k.val + 192))) 6 % 2 = 1 := by decide

private lemma b3Row_props_4 : ∀ k : Fin 64,
    checkAdjSymmIrrefl (rowAdj (b3Row (k.val + 256))) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b3Row (k.val + 256))) i % 2 = 0) ∧
    degOf (rowAdj (b3Row (k.val + 256))) 6 % 2 = 1 := by decide

private lemma b3Row_props_5 : ∀ k : Fin 64,
    checkAdjSymmIrrefl (rowAdj (b3Row (k.val + 320))) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b3Row (k.val + 320))) i % 2 = 0) ∧
    degOf (rowAdj (b3Row (k.val + 320))) 6 % 2 = 1 := by decide

lemma b3Row_props (k : Fin 384) :
    checkAdjSymmIrrefl (rowAdj (b3Row k.val)) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b3Row k.val)) i % 2 = 0) ∧
    degOf (rowAdj (b3Row k.val)) 6 % 2 = 1 := by
  by_cases h0 : k.val < 64
  · exact b3Row_props_0 ⟨k.val, h0⟩
  · by_cases h1 : k.val < 128
    · exact (show k.val - 64 + 64 = k.val by omega) ▸ b3Row_props_1 ⟨k.val - 64, by omega⟩
    · by_cases h2 : k.val < 192
      · exact (show k.val - 128 + 128 = k.val by omega) ▸ b3Row_props_2 ⟨k.val - 128, by omega⟩
      · by_cases h3 : k.val < 256
        · exact (show k.val - 192 + 192 = k.val by omega) ▸ b3Row_props_3 ⟨k.val - 192, by omega⟩
        · by_cases h4 : k.val < 320
          · exact (show k.val - 256 + 256 = k.val by omega) ▸ b3Row_props_4 ⟨k.val - 256, by omega⟩
          · exact (show k.val - 320 + 320 = k.val by omega) ▸ b3Row_props_5 ⟨k.val - 320, by omega⟩

private lemma b3Row_core_0 : ∀ (non4 : Fin 3) (e34 e36 e46 m0 m1 m2 : Bool) (i j : Fin 8),
    i.val < j.val → ¬(i.val < 3 ∧ j = 6) → ¬((i = 3 ∨ i = 4 ∨ i = 6) ∧ j = 7) →
    rowAdj (b3Row (b3Idx false non4 e34 e36 e46 m0 m1 m2).val) i j =
      b3Core false non4 e34 e36 e46 m0 m1 m2 i j := by decide

private lemma b3Row_core_1 : ∀ (non4 : Fin 3) (e34 e36 e46 m0 m1 m2 : Bool) (i j : Fin 8),
    i.val < j.val → ¬(i.val < 3 ∧ j = 6) → ¬((i = 3 ∨ i = 4 ∨ i = 6) ∧ j = 7) →
    rowAdj (b3Row (b3Idx true non4 e34 e36 e46 m0 m1 m2).val) i j =
      b3Core true non4 e34 e36 e46 m0 m1 m2 i j := by decide

lemma b3Row_core (non3 : Bool) (non4 : Fin 3) (e34 e36 e46 m0 m1 m2 : Bool) (i j : Fin 8)
    (hlt : i.val < j.val) (h1 : ¬(i.val < 3 ∧ j = 6)) (h2 : ¬((i = 3 ∨ i = 4 ∨ i = 6) ∧ j = 7)) :
    rowAdj (b3Row (b3Idx non3 non4 e34 e36 e46 m0 m1 m2).val) i j =
      b3Core non3 non4 e34 e36 e46 m0 m1 m2 i j := by
  cases non3
  · exact b3Row_core_0 non4 e34 e36 e46 m0 m1 m2 i j hlt h1 h2
  · exact b3Row_core_1 non4 e34 e36 e46 m0 m1 m2 i j hlt h1 h2

lemma b4Row_props : ∀ k : Fin 17,
    checkAdjSymmIrrefl (rowAdj (b4Row k.val)) = true ∧
    (∀ i : Fin 8, i.val < 6 → degOf (rowAdj (b4Row k.val)) i % 2 = 0) ∧
    degOf (rowAdj (b4Row k.val)) 6 % 2 = 1 := by decide

lemma b4Row_core : ∀ (k : Fin 17) (i j : Fin 8),
    i.val < j.val → ¬((i.val < 5 ∨ i = 6) ∧ j = 7) →
    rowAdj (b4Row k.val) i j = b4Core k i j := by decide

/- ## 4. Exposed `endCount L a = 2` Versions of `C6UncondG6` Star Absorbers -/

theorem clean_even_g_six_of_star3_nonadj_exc1_at_a {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    {a b c d e f b_exc : V}
    (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d, e, f})
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hnot_af : ¬G.Adj a f)
    (he_pos : 0 < G.degree e)
    (hbexc_mem : b_exc ∈ ({b, c, d} : Finset V))
    (hgood : ∀ x ∈ ({b, c, d} : Finset V), x ≠ b_exc →
      ∃ w ∈ (({b, c, d} : Finset V).erase x ∪ {f}), ¬G.Adj x w) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 ∧ endCount L a = 2 := by
  classical
  have ha_ev : Even (G.degree a) := (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hb_ev : Even (G.degree b) := (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hc_ev : Even (G.degree c) := (Finset.mem_filter.mp (show c ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hd_ev : Even (G.degree d) := (Finset.mem_filter.mp (show d ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have he_ev : Even (G.degree e) := (Finset.mem_filter.mp (show e ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hf_ev : Even (G.degree f) := (Finset.mem_filter.mp (show f ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  let B : Finset V := {b, c, d}
  have hB_card : B.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hB_adj : ∀ x ∈ B, G.Adj a x := by
    intro x hx; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact hab; exact hac; exact had
  have ha_notB : a ∉ B := fun hm => (hB_adj a hm).ne rfl
  have he_notB : e ∉ B := by simp [B, hbe.symm, hce.symm, hde.symm]
  have hf_notB : f ∉ B := by simp [B, hbf.symm, hcf.symm, hdf.symm]
  let S := starEdges a B
  let H := delEdges G S
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset G a B hB_adj
  change H.degree a + B.card = G.degree a at hda
  change ∀ x ∈ B, H.degree x + 1 = G.degree x at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H.degree v = G.degree v at hdo
  have hev_H : C1OrderedEvenMatching.evenVerts H = {e, f} := by
    ext v; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hva : v = a
    · subst v; simp only [hae, haf, or_self, iff_false]
      rw [Nat.not_even_iff_odd]; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    · by_cases hvB : v ∈ B
      · have h1 := hdb v hvB
        have hv_ne_e : v ≠ e := fun h => he_notB (h ▸ hvB)
        have hv_ne_f : v ≠ f := fun h => hf_notB (h ▸ hvB)
        simp only [hv_ne_e, hv_ne_f, or_self, iff_false]
        have hv_ev : Even (G.degree v) := by
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hvB
          rcases hvB with rfl | rfl | rfl; exact hb_ev; exact hc_ev; exact hd_ev
        rw [Nat.not_even_iff_odd]; rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rw [hdo v hva hvB]
        constructor
        · intro hv_ev
          have hm : v ∈ ({a, b, c, d, e, f} : Finset V) :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hva rfl).elim
          · exact (hvB (by simp [B])).elim
          · exact (hvB (by simp [B])).elim
          · exact (hvB (by simp [B])).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl); exact he_ev; exact hf_ev
  have he_pos_H : 0 < H.degree e := by rw [hdo e hae.symm he_notB]; exact he_pos
  obtain ⟨L₀, hcl₀, hlen₀, he2, hf0⟩ := clean_even_g_two_choose_two H heven hef hev_H he_pos_H
  have hle : H ≤ G := delEdges_le G S
  let L : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hcl₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = G.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hcl₀.1.2]
    ext q; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨q', hq', rfl⟩; induction q' using Sym2.ind with | _ x y => exact hq'
    · intro hq; induction q using Sym2.ind with | _ x y => exact ⟨s(x, y), hq, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  have hL_ec_one : ∀ v : V, v ≠ e → v ≠ f → endCount L v = 1 := by
    intro v hve hvf
    rw [hL_ec]
    have hv_odd : Odd (H.degree v) := by
      rw [← Nat.not_even_iff_odd]; intro hv_ev
      have hm : v ∈ ({e, f} : Finset V) :=
        hev_H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hve rfl; exact hvf rfl
    exact hcl₀.2.1 v hv_odd
  have hB_not : ∀ x ∈ B, s(a, x) ∉ edgeUnion L := by
    intro x hx hm; rw [hL_u] at hm; exact hm.2 ⟨x, hx, rfl⟩
  -- Step 1: Absorb `s(a, b_exc)` FIRST (`Z_a = ∅ < 1 = endCount L b_exc` since `¬G.Adj a f`)!
  have hZa0 : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L v = 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_cases hvf : v = f
    · subst v; exact hnot_af hv.1
    · by_cases hve : v = e
      · subst v; rw [hL_ec] at hv; omega
      · rw [hL_ec_one v hve hvf] at hv; omega
  have hsurp1 : (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L v = 0)).card < endCount L b_exc := by
    rw [hZa0, Finset.card_empty, hL_ec_one b_exc (fun h => he_notB (h ▸ hbexc_mem)) (fun h => hf_notB (h ▸ hbexc_mem))]
    omega
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecb, hL₁_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L hL_disj a b_exc (hB_adj b_exc hbexc_mem) (hB_not b_exc hbexc_mem) hsurp1
  have hL₁_eca_eq : endCount L₁ a = 2 := by rw [hL₁_eca, hL_ec_one a hae haf]
  have hL₁_ecb_eq : endCount L₁ b_exc = 0 := by
    have := hL_ec_one b_exc (fun h => he_notB (h ▸ hbexc_mem)) (fun h => hf_notB (h ▸ hbexc_mem)); omega
  -- Step 2: Absorb ONE of `T = B.erase b_exc` into `a` (`|Z_a| ≤ |{b_exc}| = 1 < 2 = ∑_{y ∈ T} endCount L₁ y`)!
  let T := B.erase b_exc
  have hT_card : T.card = 2 := by
    have h1 : (B.erase b_exc).card + 1 = B.card := Finset.card_erase_add_one hbexc_mem
    dsimp only [T]; omega
  have hT_adj : ∀ y ∈ T, G.Adj a y := fun y hy => hB_adj y (Finset.mem_erase.mp hy).2
  have hT_not : ∀ y ∈ T, s(a, y) ∉ edgeUnion L₁ := by
    intro y hy hm
    rw [hL₁_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hmL
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact (Finset.mem_erase.mp hy).1 rfl
      · exact (hB_adj b_exc hbexc_mem).ne h1
    · exact hB_not y (Finset.mem_erase.mp hy).2 hmL
  have hT_ec : ∀ y ∈ T, endCount L₁ y = 1 := by
    intro y hy
    have hyB : y ∈ B := (Finset.mem_erase.mp hy).2
    have hya : y ≠ a := (hB_adj y hyB).ne.symm
    have hyb : y ≠ b_exc := (Finset.mem_erase.mp hy).1
    rw [hL₁_ecO y hya hyb, hL_ec_one y (fun h => he_notB (h ▸ hyB)) (fun h => hf_notB (h ▸ hyB))]
  have hZa1_sub : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0) ⊆ {b_exc} := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
    by_contra hvb
    by_cases hva : v = a
    · subst v; omega
    · rw [hL₁_ecO v hva hvb] at hv
      by_cases hvf : v = f
      · subst v; exact hnot_af hv.1
      · by_cases hve : v = e
        · subst v; rw [hL_ec] at hv; omega
        · rw [hL_ec_one v hve hvf] at hv; omega
  have hsurp2 : (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0)).card <
      ∑ y ∈ T, endCount L₁ y := by
    have hsum : ∑ y ∈ T, endCount L₁ y = 2 := by
      rw [Finset.sum_congr rfl hT_ec, Finset.sum_const, smul_eq_mul, mul_one, hT_card]
    calc (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0)).card
        ≤ ({b_exc} : Finset V).card := Finset.card_le_card hZa1_sub
      _ = 1 := Finset.card_singleton _
      _ < 2 := by omega
      _ = ∑ y ∈ T, endCount L₁ y := hsum.symm
  obtain ⟨x, hxT, L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_ecx, hL₂_ecO⟩ :=
    absorb_one_of_set_of_nb_surplus L₁ hL₁_disj a T hT_adj hT_not hsurp2
  have hxB : x ∈ B := (Finset.mem_erase.mp hxT).2
  have hxb : x ≠ b_exc := (Finset.mem_erase.mp hxT).1
  have hL₂_eca_eq : endCount L₂ a = 3 := by omega
  have hL₂_ecx_eq : endCount L₂ x = 0 := by have := hT_ec x hxT; omega
  -- Extract the unique remaining vertex `d' ∈ T.erase x`!
  have hTx_card : (T.erase x).card = 1 := by
    have := Finset.card_erase_add_one hxT; omega
  obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hTx_card
  have hd'_mem : d' ∈ T.erase x := by rw [hd'_eq]; exact Finset.mem_singleton_self d'
  have hd'_ne_x : d' ≠ x := (Finset.mem_erase.mp hd'_mem).1
  have hd'_T : d' ∈ T := (Finset.mem_erase.mp hd'_mem).2
  have hd'_ne_bexc : d' ≠ b_exc := (Finset.mem_erase.mp hd'_T).1
  have hd'_B : d' ∈ B := (Finset.mem_erase.mp hd'_T).2
  have had' : G.Adj a d' := hB_adj d' hd'_B
  have hB_eq : B = {d', b_exc, x} := by
    ext u; constructor
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hub : u = b_exc; exact Or.inr (Or.inl hub)
      by_cases hux : u = x; exact Or.inr (Or.inr hux)
      have huTx : u ∈ T.erase x := Finset.mem_erase.mpr ⟨hux, Finset.mem_erase.mpr ⟨hub, hu⟩⟩
      rw [hd'_eq, Finset.mem_singleton] at huTx; exact Or.inl huTx
    · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl; exact hd'_B; exact hbexc_mem; exact hxB
  -- Step 3: Absorb `s(d', a)` using `hgood d' hd'_B hd'_ne_bexc`: `|Z_{d'}| ≤ 2 < 3 = endCount L₂ a`!
  have hnot_d'a : s(d', a) ∉ edgeUnion L₂ := by
    intro hm; rw [hL₂_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₁
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact had'.ne.symm h1
      · exact hd'_ne_x h2
    · rw [Sym2.eq_swap] at hm₁; exact hT_not d' hd'_T hm₁
  have hZ_sub3 : Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₂ v = 0) ⊆
      (B.erase d' ∪ {f}).filter (fun v => G.Adj d' v) := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨?_, hv.1⟩
    have hv_ne_a : v ≠ a := fun h => by subst v; omega
    by_cases hvx : v = x
    · subst v; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hd'_ne_x.symm, hxB⟩)
    · rw [hL₂_ecO v hv_ne_a hvx] at hv
      by_cases hvb : v = b_exc
      · subst v; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hd'_ne_bexc.symm, hbexc_mem⟩)
      · rw [hL₁_ecO v hv_ne_a hvb] at hv
        by_cases hvf : v = f
        · subst v; exact Finset.mem_union_right _ (Finset.mem_singleton_self f)
        · by_cases hve : v = e
          · subst v; rw [hL_ec] at hv; omega
          · rw [hL_ec_one v hve hvf] at hv; omega
  obtain ⟨w_miss, hw_miss_mem, hw_miss_not⟩ := hgood d' hd'_B hd'_ne_bexc
  have hcard_U : (B.erase d' ∪ {f}).card ≤ 3 := by
    have h1 : (B.erase d').card = 2 := by have := Finset.card_erase_add_one hd'_B; omega
    calc (B.erase d' ∪ {f}).card ≤ (B.erase d').card + ({f} : Finset V).card := Finset.card_union_le _ _
      _ = 3 := by simp [h1]
  have hcard_filt : ((B.erase d' ∪ {f}).filter (fun v => G.Adj d' v)).card ≤ 2 := by
    have hsub_er : (B.erase d' ∪ {f}).filter (fun v => G.Adj d' v) ⊆ (B.erase d' ∪ {f}).erase w_miss := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_erase] at hv ⊢
      exact ⟨fun h => hw_miss_not (h ▸ hv.2), hv.1⟩
    have h1 : ((B.erase d' ∪ {f}).erase w_miss).card + 1 = (B.erase d' ∪ {f}).card :=
      Finset.card_erase_add_one hw_miss_mem
    calc ((B.erase d' ∪ {f}).filter (fun v => G.Adj d' v)).card
        ≤ ((B.erase d' ∪ {f}).erase w_miss).card := Finset.card_le_card hsub_er
      _ ≤ 2 := by omega
  have hsurp3 : (Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₂ v = 0)).card < endCount L₂ a := by
    calc (Finset.univ.filter (fun v : V => G.Adj d' v ∧ endCount L₂ v = 0)).card
        ≤ ((B.erase d' ∪ {f}).filter (fun v => G.Adj d' v)).card := Finset.card_le_card hZ_sub3
      _ ≤ 2 := hcard_filt
      _ < 3 := by omega
      _ = endCount L₂ a := hL₂_eca_eq.symm
  obtain ⟨L₃, hL₃_len, hL₃_disj, hL₃_u, hL₃_ecd', hL₃_eca, hL₃_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₂ hL₂_disj d' a had'.symm hnot_d'a hsurp3
  have hL₂_ecd'_eq : endCount L₂ d' = 1 := by
    rw [hL₂_ecO d' had'.ne.symm hd'_ne_x, hT_ec d' hd'_T]
  refine ⟨L₃, ⟨⟨hL₃_disj, ?_⟩, ?_, ?_⟩, by omega, by omega⟩
  · rw [hL₃_u, hL₂_u, hL₁_u, hL_u]
    ext q; simp only [Set.mem_insert_iff, Set.mem_sdiff, S, starEdges, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | ⟨hq, _⟩)
      · exact had'.symm
      · exact hB_adj x hxB
      · exact hB_adj b_exc hbexc_mem
      · exact hq
    · intro hq
      by_cases hS : ∃ u ∈ B, q = s(a, u)
      · rcases hS with ⟨u, huB, rfl⟩
        rw [hB_eq] at huB; simp only [Finset.mem_insert, Finset.mem_singleton] at huB
        rcases huB with rfl | rfl | rfl
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨hq, hS⟩))
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hve : v ≠ e := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ he_ev)
    have hvf : v ≠ f := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hf_ev)
    have hvB : v ∉ B := fun hm => by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hb_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hc_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) hd_ev
    have hvd' : v ≠ d' := fun h => hvB (h ▸ hd'_B)
    have hvx : v ≠ x := fun h => hvB (h ▸ hxB)
    have hvb : v ≠ b_exc := fun h => hvB (h ▸ hbexc_mem)
    rw [hL₃_ecO v hvd' hva, hL₂_ecO v hva hvx, hL₁_ecO v hva hvb, hL_ec_one v hve hvf]
  · intro v hv_ev
    by_cases hva : v = a
    · subst v; exact Or.inr (by omega)
    · by_cases hvd' : v = d'
      · subst v; exact Or.inr (by omega)
      · rw [hL₃_ecO v hvd' hva]
        by_cases hvx : v = x
        · subst v; exact Or.inl hL₂_ecx_eq
        · rw [hL₂_ecO v hva hvx]
          by_cases hvb : v = b_exc
          · subst v; exact Or.inl hL₁_ecb_eq
          · rw [hL₁_ecO v hva hvb, hL_ec]
            have hm : v ∈ ({a, b, c, d, e, f} : Finset V) :=
              heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hva rfl).elim
            · have hvB : v ∈ ({d', b_exc, x} : Finset V) := hB_eq ▸ by simp [B]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
              rcases hvB with h | h | h; exact (hvd' h).elim; exact (hvb h).elim; exact (hvx h).elim
            · have hvB : v ∈ ({d', b_exc, x} : Finset V) := hB_eq ▸ by simp [B]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
              rcases hvB with h | h | h; exact (hvd' h).elim; exact (hvb h).elim; exact (hvx h).elim
            · have hvB : v ∈ ({d', b_exc, x} : Finset V) := hB_eq ▸ by simp [B]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
              rcases hvB with h | h | h; exact (hvd' h).elim; exact (hvb h).elim; exact (hvx h).elim
            · exact Or.inr he2
            · exact Or.inl hf0


theorem clean_even_g_six_of_forced_oddStar_at_a {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b₀ : V} {B : Finset V}
    (hB_card : B.card = 5)
    (hadj : ∀ x ∈ B, G.Adj a x)
    (heq : C1OrderedEvenMatching.evenVerts G = insert a B)
    (hb₀_mem : b₀ ∈ B)
    (hforced : ∀ d₁ ∈ B.erase b₀, ∀ d₂ ∈ B.erase b₀, d₁ ≠ d₂ →
      (∃ w ∈ (B.erase d₁).erase d₂, ¬G.Adj d₁ w) ∨
      (∃ w ∈ (B.erase d₁).erase d₂, ¬G.Adj d₂ w)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 ∧ endCount L a = 2 := by
  classical
  have ha_notB : a ∉ B := fun hm => (hadj a hm).ne rfl
  have ha_ev : Even (G.degree a) := (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hB_ev : ∀ x ∈ B, Even (G.degree x) := fun x hx =>
    (Finset.mem_filter.mp (show x ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; exact Finset.mem_insert_of_mem hx)).2
  let S := starEdges a B
  let H := delEdges G S
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset G a B hadj
  change H.degree a + B.card = G.degree a at hda
  change ∀ x ∈ B, H.degree x + 1 = G.degree x at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H.degree v = G.degree v at hdo
  have hH_odd : ∀ v : V, Odd (H.degree v) := by
    intro v
    by_cases hva : v = a
    · subst v; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 3, by omega⟩
    · by_cases hvB : v ∈ B
      · have h1 := hdb v hvB; rcases hB_ev v hvB with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rw [hdo v hva hvB, ← Nat.not_even_iff_odd]; intro hv_ev
        have hm : v ∈ insert a B := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
        rcases Finset.mem_insert.mp hm with rfl | h; exact hva rfl; exact hvB h
  obtain ⟨L₀, ⟨hL₀_disj, hL₀_u⟩, hL₀_len, hL₀_ec⟩ := lovasz_all_odd_list H hH_odd
  have hle : H ≤ G := delEdges_le G S
  let L : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hL₀_disj.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = G.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hL₀_u]
    ext q; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨q', hq', rfl⟩; induction q' using Sym2.ind with | _ x y => exact hq'
    · intro hq; induction q using Sym2.ind with | _ x y => exact ⟨s(x, y), hq, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = 1 := fun v => by
    change endCount (L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))) ((homLe hle) v) = 1
    rw [endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v, hL₀_ec v]
  have hB_not : ∀ x ∈ B, s(a, x) ∉ edgeUnion L := by
    intro x hx hm; rw [hL_u] at hm; exact hm.2 ⟨x, hx, rfl⟩
  -- Step 1a: Absorb `s(a, b₀)` FIRST (`|Z_a| = 0 < 1`)!
  have hZa0 : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L v = 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; rw [hL_ec] at hv; omega
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecb0, hL₁_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L hL_disj a b₀ (hadj b₀ hb₀_mem) (hB_not b₀ hb₀_mem)
      (by rw [hZa0, Finset.card_empty, hL_ec]; omega)
  have hL₁_eca_eq : endCount L₁ a = 2 := by rw [hL₁_eca, hL_ec]
  have hL₁_ecb0_eq : endCount L₁ b₀ = 0 := by rw [hL_ec] at hL₁_ecb0; omega
  -- Step 1b: Absorb `a₂ ∈ T₁ = B.erase b₀` (`|Z_a| ≤ 1 < 4`)!
  let T₁ := B.erase b₀
  have hT₁_card : T₁.card = 4 := by have := Finset.card_erase_add_one hb₀_mem; dsimp only [T₁]; omega
  have hT₁_not : ∀ y ∈ T₁, s(a, y) ∉ edgeUnion L₁ := by
    intro y hy hm; rw [hL₁_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hmL
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact (Finset.mem_erase.mp hy).1 rfl
      · exact (hadj b₀ hb₀_mem).ne h1
    · exact hB_not y (Finset.mem_erase.mp hy).2 hmL
  have hT₁_ec : ∀ y ∈ T₁, endCount L₁ y = 1 := by
    intro y hy
    rw [hL₁_ecO y (hadj y (Finset.mem_erase.mp hy).2).ne.symm (Finset.mem_erase.mp hy).1, hL_ec]
  have hZa1_sub : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0) ⊆ {b₀} := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
    by_contra hvb; by_cases hva : v = a; · subst v; omega
    · rw [hL₁_ecO v hva hvb, hL_ec] at hv; omega
  have hsurp1b : (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0)).card <
      ∑ y ∈ T₁, endCount L₁ y := by
    have hsum : ∑ y ∈ T₁, endCount L₁ y = 4 := by
      rw [Finset.sum_congr rfl hT₁_ec, Finset.sum_const, smul_eq_mul, mul_one, hT₁_card]
    calc (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₁ v = 0)).card
        ≤ ({b₀} : Finset V).card := Finset.card_le_card hZa1_sub
      _ = 1 := Finset.card_singleton _
      _ < 4 := by omega
      _ = ∑ y ∈ T₁, endCount L₁ y := hsum.symm
  obtain ⟨a₂, ha₂T₁, L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_eca₂, hL₂_ecO⟩ :=
    absorb_one_of_set_of_nb_surplus L₁ hL₁_disj a T₁ (fun y hy => hadj y (Finset.mem_erase.mp hy).2) hT₁_not hsurp1b
  have ha₂B : a₂ ∈ B := (Finset.mem_erase.mp ha₂T₁).2
  have ha₂_ne_b0 : a₂ ≠ b₀ := (Finset.mem_erase.mp ha₂T₁).1
  have hL₂_eca_eq : endCount L₂ a = 3 := by omega
  have hL₂_eca₂_eq : endCount L₂ a₂ = 0 := by have := hT₁_ec a₂ ha₂T₁; omega
  -- Step 1c: Absorb `a₃ ∈ T₂ = T₁.erase a₂` (`|Z_a| ≤ 2 < 3`)!
  let T₂ := T₁.erase a₂
  have hT₂_card : T₂.card = 3 := by have := Finset.card_erase_add_one ha₂T₁; dsimp only [T₂]; omega
  have hT₂_not : ∀ y ∈ T₂, s(a, y) ∉ edgeUnion L₂ := by
    intro y hy hm; rw [hL₂_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₁
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact (Finset.mem_erase.mp hy).1 rfl
      · exact (hadj a₂ ha₂B).ne h1
    · exact hT₁_not y (Finset.mem_erase.mp hy).2 hm₁
  have hT₂_ec : ∀ y ∈ T₂, endCount L₂ y = 1 := by
    intro y hy
    have hyT₁ := (Finset.mem_erase.mp hy).2
    rw [hL₂_ecO y (hadj y (Finset.mem_erase.mp hyT₁).2).ne.symm (Finset.mem_erase.mp hy).1, hT₁_ec y hyT₁]
  have hZa2_sub : Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₂ v = 0) ⊆ {b₀, a₂} := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    by_contra hnot2; push Not at hnot2
    by_cases hva : v = a; · subst v; omega
    · rw [hL₂_ecO v hva hnot2.2, hL₁_ecO v hva hnot2.1, hL_ec] at hv; omega
  have hsurp1c : (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₂ v = 0)).card <
      ∑ y ∈ T₂, endCount L₂ y := by
    have hsum : ∑ y ∈ T₂, endCount L₂ y = 3 := by
      rw [Finset.sum_congr rfl hT₂_ec, Finset.sum_const, smul_eq_mul, mul_one, hT₂_card]
    calc (Finset.univ.filter (fun v : V => G.Adj a v ∧ endCount L₂ v = 0)).card
        ≤ ({b₀, a₂} : Finset V).card := Finset.card_le_card hZa2_sub
      _ ≤ 2 := Finset.card_le_two
      _ < 3 := by omega
      _ = ∑ y ∈ T₂, endCount L₂ y := hsum.symm
  obtain ⟨a₃, ha₃T₂, L₃, hL₃_len, hL₃_disj, hL₃_u, hL₃_eca, hL₃_eca₃, hL₃_ecO⟩ :=
    absorb_one_of_set_of_nb_surplus L₂ hL₂_disj a T₂
      (fun y hy => hadj y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2) hT₂_not hsurp1c
  have ha₃T₁ : a₃ ∈ T₁ := (Finset.mem_erase.mp ha₃T₂).2
  have ha₃_ne_a₂ : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃T₂).1
  have ha₃_ne_b0 : a₃ ≠ b₀ := (Finset.mem_erase.mp ha₃T₁).1
  have ha₃B : a₃ ∈ B := (Finset.mem_erase.mp ha₃T₁).2
  have hL₃_eca_eq : endCount L₃ a = 4 := by omega
  have hL₃_eca₃_eq : endCount L₃ a₃ = 0 := by have := hT₂_ec a₃ ha₃T₂; omega
  -- Extract the 2 remaining vertices `D = T₂.erase a₃ = {x₁, x₂}`!
  let D := T₂.erase a₃
  have hD_card : D.card = 2 := by have := Finset.card_erase_add_one ha₃T₂; dsimp only [D]; omega
  obtain ⟨x₁, x₂, hx12, hD_eq⟩ := Finset.card_eq_two.mp hD_card
  have hx₁D : x₁ ∈ D := by rw [hD_eq]; simp
  have hx₂D : x₂ ∈ D := by rw [hD_eq]; simp
  have hx₁T₁ : x₁ ∈ T₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁D).2).2
  have hx₂T₁ : x₂ ∈ T₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂D).2).2
  -- Orient `(d_bad, d_good)` so `d_good` has a non-neighbor in `A = {b₀, a₂, a₃} = (B.erase x₁).erase x₂`!
  have hA_eq : (B.erase x₁).erase x₂ = {b₀, a₂, a₃} := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hu2, hu1, huB⟩
      by_cases hub : u = b₀; exact Or.inl hub
      by_cases hu_a2 : u = a₂; exact Or.inr (Or.inl hu_a2)
      by_cases hu_a3 : u = a₃; exact Or.inr (Or.inr hu_a3)
      have huD : u ∈ D := Finset.mem_erase.mpr ⟨hu_a3, Finset.mem_erase.mpr ⟨hu_a2, Finset.mem_erase.mpr ⟨hub, huB⟩⟩⟩
      rw [hD_eq] at huD; simp only [Finset.mem_insert, Finset.mem_singleton] at huD
      rcases huD with h | h; exact (hu1 h).elim; exact (hu2 h).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨(Finset.mem_erase.mp hx₂T₁).1.symm, (Finset.mem_erase.mp hx₁T₁).1.symm, hb₀_mem⟩
      · exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx₂D).2).1.symm,
               (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁D).2).1.symm, ha₂B⟩
      · exact ⟨(Finset.mem_erase.mp hx₂D).1.symm, (Finset.mem_erase.mp hx₁D).1.symm, ha₃B⟩
  have hpair : ∃ d_bad d_good w_miss : V,
      d_bad ≠ d_good ∧ D = {d_bad, d_good} ∧
      w_miss ∈ ({b₀, a₂, a₃} : Finset V) ∧ ¬G.Adj d_good w_miss := by
    rcases hforced x₁ hx₁T₁ x₂ hx₂T₁ hx12 with ⟨w, hw, hnot⟩ | ⟨w, hw, hnot⟩
    · rw [hA_eq] at hw
      exact ⟨x₂, x₁, w, hx12.symm, by rw [hD_eq, Finset.pair_comm], hw, hnot⟩
    · rw [hA_eq] at hw
      exact ⟨x₁, x₂, w, hx12, hD_eq, hw, hnot⟩
  obtain ⟨d_bad, d_good, w_miss, hdb_dg, hD_eq', hw_miss_A, hw_miss_not⟩ := hpair
  have hdb_D : d_bad ∈ D := by rw [hD_eq']; simp
  have hdg_D : d_good ∈ D := by rw [hD_eq']; simp
  have hdb_T₂ : d_bad ∈ T₂ := (Finset.mem_erase.mp hdb_D).2
  have hdg_T₂ : d_good ∈ T₂ := (Finset.mem_erase.mp hdg_D).2
  have hdb_B : d_bad ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hdb_T₂).2).2
  have hdg_B : d_good ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hdg_T₂).2).2
  have hdb_not3 : s(d_bad, a) ∉ edgeUnion L₃ := by
    intro hm; rw [hL₃_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₂
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (hadj d_bad hdb_B).ne.symm h1
      · exact (Finset.mem_erase.mp hdb_D).1 h2
    · rw [Sym2.eq_swap] at hm₂; exact hT₂_not d_bad hdb_T₂ hm₂
  have hdg_not3 : s(d_good, a) ∉ edgeUnion L₃ := by
    intro hm; rw [hL₃_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₂
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (hadj d_good hdg_B).ne.symm h1
      · exact (Finset.mem_erase.mp hdg_D).1 h2
    · rw [Sym2.eq_swap] at hm₂; exact hT₂_not d_good hdg_T₂ hm₂
  have hL₃_zero_in_A : ∀ v : V, endCount L₃ v = 0 → v ∈ ({b₀, a₂, a₃} : Finset V) := by
    intro v hv0
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot3; push Not at hnot3
    by_cases hva : v = a; · subst v; omega
    · rw [hL₃_ecO v hva hnot3.2.2, hL₂_ecO v hva hnot3.2.1, hL₁_ecO v hva hnot3.1, hL_ec] at hv0; omega
  -- Step 2a: Absorb `s(d_bad, a)` FIRST (`|Z_{d_bad}| ≤ |{b₀, a₂, a₃}| ≤ 3 < 4 = endCount L₃ a`)!
  have hsurp2a : (Finset.univ.filter (fun v : V => G.Adj d_bad v ∧ endCount L₃ v = 0)).card < endCount L₃ a := by
    have hsub : Finset.univ.filter (fun v : V => G.Adj d_bad v ∧ endCount L₃ v = 0) ⊆ ({b₀, a₂, a₃} : Finset V) :=
      fun v hv => hL₃_zero_in_A v (Finset.mem_filter.mp hv).2.2
    have hcard3 : ({b₀, a₂, a₃} : Finset V).card ≤ 3 := by
      calc ({b₀, a₂, a₃} : Finset V).card ≤ ({a₂, a₃} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by have := Finset.card_le_two (a := a₂) (b := a₃); omega
    calc (Finset.univ.filter (fun v : V => G.Adj d_bad v ∧ endCount L₃ v = 0)).card
        ≤ ({b₀, a₂, a₃} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 3 := hcard3
      _ < 4 := by omega
      _ = endCount L₃ a := hL₃_eca_eq.symm
  obtain ⟨L₄, hL₄_len, hL₄_disj, hL₄_u, hL₄_ecdb, hL₄_eca, hL₄_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₃ hL₃_disj d_bad a (hadj d_bad hdb_B).symm hdb_not3 hsurp2a
  have hL₃_ecdb : endCount L₃ d_bad = 1 := by
    rw [hL₃_ecO d_bad (hadj d_bad hdb_B).ne.symm (Finset.mem_erase.mp hdb_D).1, hT₂_ec d_bad hdb_T₂]
  have hL₃_ecdg : endCount L₃ d_good = 1 := by
    rw [hL₃_ecO d_good (hadj d_good hdg_B).ne.symm (Finset.mem_erase.mp hdg_D).1, hT₂_ec d_good hdg_T₂]
  have hL₄_eca_eq : endCount L₄ a = 3 := by omega
  have hL₄_ecdb_eq : endCount L₄ d_bad = 2 := by omega
  have hL₄_ecdg_eq : endCount L₄ d_good = 1 := by
    rw [hL₄_ecO d_good hdb_dg.symm (hadj d_good hdg_B).ne.symm, hL₃_ecdg]
  -- Step 2b: Absorb `s(d_good, a)` SECOND (`|Z_{d_good}| ≤ |{b₀, a₂, a₃}.erase w_miss| ≤ 2 < 3 = endCount L₄ a`)!
  have hdg_not4 : s(d_good, a) ∉ edgeUnion L₄ := by
    intro hm; rw [hL₄_u, Set.mem_insert_iff] at hm
    rcases hm with heq_e | hm₃
    · rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hdb_dg h1.symm
      · exact (hadj d_good hdg_B).ne.symm h2
    · exact hdg_not3 hm₃
  have hZdg_sub : Finset.univ.filter (fun v : V => G.Adj d_good v ∧ endCount L₄ v = 0) ⊆
      ({b₀, a₂, a₃} : Finset V).erase w_miss := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
    refine ⟨fun h => hw_miss_not (h ▸ hv.1), ?_⟩
    by_cases hvdb : v = d_bad; · subst v; omega
    by_cases hva : v = a; · subst v; omega
    rw [hL₄_ecO v hvdb hva] at hv
    exact hL₃_zero_in_A v hv.2
  have hcard_Aer : (({b₀, a₂, a₃} : Finset V).erase w_miss).card ≤ 2 := by
    have hcard3 : ({b₀, a₂, a₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha₂_ne_b0.symm, ha₃_ne_b0.symm]),
          Finset.card_pair ha₃_ne_a₂.symm]
    have h1 := Finset.card_erase_add_one hw_miss_A
    omega
  have hsurp2b : (Finset.univ.filter (fun v : V => G.Adj d_good v ∧ endCount L₄ v = 0)).card < endCount L₄ a := by
    calc (Finset.univ.filter (fun v : V => G.Adj d_good v ∧ endCount L₄ v = 0)).card
        ≤ (({b₀, a₂, a₃} : Finset V).erase w_miss).card := Finset.card_le_card hZdg_sub
      _ ≤ 2 := hcard_Aer
      _ < 3 := by omega
      _ = endCount L₄ a := hL₄_eca_eq.symm
  obtain ⟨L₅, hL₅_len, hL₅_disj, hL₅_u, hL₅_ecdg, hL₅_eca, hL₅_ecO⟩ :=
    absorb_uncovered_edge_of_nb_surplus L₄ hL₄_disj d_good a (hadj d_good hdg_B).symm hdg_not4 hsurp2b
  have hB_eq : B = {b₀, a₂, a₃, d_bad, d_good} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      by_cases h1 : u = b₀; exact Or.inl h1
      by_cases h2 : u = a₂; exact Or.inr (Or.inl h2)
      by_cases h3 : u = a₃; exact Or.inr (Or.inr (Or.inl h3))
      have huD : u ∈ D := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩⟩
      rw [hD_eq'] at huD; simp only [Finset.mem_insert, Finset.mem_singleton] at huD
      rcases huD with h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rintro (rfl | rfl | rfl | rfl | rfl); exact hb₀_mem; exact ha₂B; exact ha₃B; exact hdb_B; exact hdg_B
  refine ⟨L₅, ⟨⟨hL₅_disj, ?_⟩, ?_, ?_⟩, by omega, by omega⟩
  · rw [hL₅_u, hL₄_u, hL₃_u, hL₂_u, hL₁_u, hL_u]
    ext q; simp only [Set.mem_insert_iff, Set.mem_sdiff, S, starEdges, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | ⟨hq, _⟩)
      · exact (hadj d_good hdg_B).symm
      · exact (hadj d_bad hdb_B).symm
      · exact hadj a₃ ha₃B
      · exact hadj a₂ ha₂B
      · exact hadj b₀ hb₀_mem
      · exact hq
    · intro hq
      by_cases hS : ∃ u ∈ B, q = s(a, u)
      · rcases hS with ⟨u, huB, rfl⟩
        rw [hB_eq] at huB; simp only [Finset.mem_insert, Finset.mem_singleton] at huB
        rcases huB with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, hS⟩))))
  · intro v hv_odd
    have hv_not : v ∉ insert a B := fun hm =>
      (Nat.not_even_iff_odd.mpr hv_odd)
        (Finset.mem_filter.mp (show v ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; exact hm)).2
    have hva : v ≠ a := fun h => hv_not (h ▸ Finset.mem_insert_self a B)
    have hvB : v ∉ B := fun h => hv_not (Finset.mem_insert_of_mem h)
    rw [hL₅_ecO v (fun h => hvB (h ▸ hdg_B)) hva,
        hL₄_ecO v (fun h => hvB (h ▸ hdb_B)) hva,
        hL₃_ecO v hva (fun h => hvB (h ▸ ha₃B)),
        hL₂_ecO v hva (fun h => hvB (h ▸ ha₂B)),
        hL₁_ecO v hva (fun h => hvB (h ▸ hb₀_mem)), hL_ec]
  · intro v hv_ev
    by_cases hva : v = a; · subst v; exact Or.inr (by omega)
    by_cases hvdg : v = d_good; · subst v; exact Or.inr (by omega)
    rw [hL₅_ecO v hvdg hva]
    by_cases hvdb : v = d_bad; · subst v; exact Or.inr hL₄_ecdb_eq
    rw [hL₄_ecO v hvdb hva]
    by_cases hva3 : v = a₃; · subst v; exact Or.inl hL₃_eca₃_eq
    rw [hL₃_ecO v hva hva3]
    by_cases hva2 : v = a₂; · subst v; exact Or.inl hL₂_eca₂_eq
    rw [hL₂_ecO v hva hva2]
    by_cases hvb0 : v = b₀; · subst v; exact Or.inl hL₁_ecb0_eq
    exfalso
    have hm : v ∈ insert a B := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    rcases Finset.mem_insert.mp hm with rfl | hvB
    · exact hva rfl
    · rw [hB_eq] at hvB; simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
      rcases hvB with rfl | rfl | rfl | rfl | rfl
      · exact hvb0 rfl
      · exact hva2 rfl
      · exact hva3 rfl
      · exact hvdb rfl
      · exact hvdg rfl


end Erdos583.T2Card8G6Base
