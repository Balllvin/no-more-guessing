import C1HCC3

/-!
# HalfClean `C5_deg2` Lift (`C1HCC5Deg2.olean`)

Shared subtype-graph / edge-split / degree-4-decomposition infrastructure PLUS the complete
0-`sorry` `HalfClean` lift for `C5_deg2` triangles `(a, b, c)` (`d(a)=2, d(b)=4, d(c)∈{2,4}`)
under `NoRule2 G B₀`, `Δ(G) ≤ 5`, `|V| ≥ 6`:
- `5A`: `d(c) = 2` (delete `{a, c}`, connected `G'`, zero `exc_full`)
- `5B.1`: `d(c) = 4, b_ext ∩ c_ext = ∅` (contract `{a, b, c} → t`, connected `G'`, `t ∉ B₀'`, zero `exc_full`)
- `5B.2`: `d(c) = 4, b_ext ∩ c_ext ≠ ∅` (`{b, c} ⊆ B₀` by `NoRule2`):
  - `H_tri` (`¬G.Adj y₁ y₂` on `b_ext` or `c_ext`, zero `exc_full`)
  - `K4` (`|shared| = 2`, `+1` slack absorbed by `b, c ∈ B₀`)
  - `sh1_add` (`|shared| = 1, ¬G.Adj b₂ c₂`, `+1` slack absorbed by `b, c ∈ B₀`)
  - `sh1_del` (`|shared| = 1, G.Adj b₂ c₂`, `+1` slack absorbed by `b, c ∈ B₀`)
-/

namespace Erdos583.C1HCC5

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C6AllOdd Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions Erdos583.C1HCBase Erdos583.C1HCC3

-- Section 1: Universal Subtype-Graph, Induction, & Path-Decomposition Helpers

/-- Strong-induction transfer: if every connected graph on a strictly smaller `Finset V`
with `Δ ≤ 5` satisfies `HalfCleanExc`, then ANY connected graph `G'` on `{z : V // p z}`
(missing at least one vertex of `V`) with `Δ(G') ≤ 5` satisfies `HalfCleanExc G'`. -/
lemma halfCleanExc_of_IH_sub {V : Type*} [Fintype V] [DecidableEq V]
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H)
    {p : V → Prop} [DecidablePred p]
    {G' : SimpleGraph {z : V // p z}} [DecidableRel G'.Adj]
    (hmiss : ∃ v : V, ¬p v) (hΔ' : ∀ w, G'.degree w ≤ 5) (hconn' : G'.Connected) :
    HalfCleanExc G' := by
  let S : Finset V := Finset.univ.filter p
  have hScard : S.card < Fintype.card V := by
    obtain ⟨v, hv⟩ := hmiss
    have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hv (by have := h ▸ Finset.mem_univ v; exact (Finset.mem_filter.mp this).2)⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  let e : {z : V // p z} ≃ S :=
    { toFun := fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
      invFun := fun z => ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let H : SimpleGraph S :=
    { Adj := fun a b => G'.Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G'.ne_of_adj h rfl⟩ }
  let : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (G'.Adj (e.symm a) (e.symm b)))
  let iso : G' ≃g H :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [H, e] }
  have hΔH : ∀ w : S, H.degree w ≤ 5 := fun w => by
    have hdeg := iso.degree_eq (e.symm w)
    rw [show iso (e.symm w) = w from e.apply_symm_apply w] at hdeg
    rw [hdeg]; exact hΔ' (e.symm w)
  have hconnH : H.Connected :=
    { preconnected := fun a b => by
        obtain ⟨w⟩ := hconn' (e.symm a) (e.symm b)
        exact ⟨(w.map iso.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩
      nonempty := ⟨e hconn'.nonempty.some⟩ }
  exact halfCleanExc_of_iso iso.symm (hIH S H hScard hΔH hconnH)

/-- Strong-induction transfer to EVERY connected component of a (possibly disconnected) graph `G'`
on `{z : V // p z}` missing at least one vertex of `V` with `Δ(G') ≤ 5`. -/
lemma halfCleanExc_comp_of_IH_sub {V : Type*} [Fintype V] [DecidableEq V]
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H)
    {p : V → Prop} [DecidablePred p]
    {G' : SimpleGraph {z : V // p z}} [DecidableRel G'.Adj]
    (hmiss : ∃ v : V, ¬p v) (hΔ' : ∀ w, G'.degree w ≤ 5)
    (C : G'.ConnectedComponent) [DecidablePred (· ∈ C.supp)] :
    HalfCleanExc (G'.induce C.supp) := by
  let S : Finset V := Finset.univ.filter (fun v => ∃ hv : p v, (⟨v, hv⟩ : {z : V // p z}) ∈ C.supp)
  have hScard : S.card < Fintype.card V := by
    obtain ⟨v, hv⟩ := hmiss
    have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => by
        have hm := (Finset.mem_filter.mp (h ▸ Finset.mem_univ v)).2
        exact hv hm.1⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  let e : C.supp ≃ S :=
    { toFun := fun z => ⟨z.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, (Finset.mem_filter.mp z.2).2.1⟩, (Finset.mem_filter.mp z.2).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let H : SimpleGraph S :=
    { Adj := fun a b => (G'.induce C.supp).Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => (G'.induce C.supp).ne_of_adj h rfl⟩ }
  let : DecidableRel H.Adj := fun a b =>
    inferInstanceAs (Decidable ((G'.induce C.supp).Adj (e.symm a) (e.symm b)))
  let iso : G'.induce C.supp ≃g H :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [H, e] }
  have hΔH : ∀ w : S, H.degree w ≤ 5 := fun w => by
    have hdeg := iso.degree_eq (e.symm w)
    rw [show iso (e.symm w) = w from e.apply_symm_apply w] at hdeg
    have hdC : (G'.induce C.supp).degree (e.symm w) = G'.degree (e.symm w).1 := by
      convert degree_induce_comp G' C (e.symm w)
    rw [hdeg, hdC]; exact hΔ' (e.symm w).1
  have hconnC : (G'.induce C.supp).Connected :=
    { preconnected := fun a b => by
        have hab : G'.Reachable a.1 b.1 :=
          ConnectedComponent.eq.mp ((a.2 : G'.connectedComponentMk a.1 = C).trans b.2.symm)
        obtain ⟨w⟩ := hab
        have hsupp : ∀ z ∈ w.support, z ∈ C.supp := fun z hz => by
          have hr : G'.Reachable a.1 z := ⟨w.takeUntil z hz⟩
          exact (ConnectedComponent.eq.mpr hr.symm).trans a.2
        exact ⟨w.induce C.supp hsupp⟩
      nonempty := let ⟨x0, hx0⟩ := C.nonempty_supp; ⟨⟨x0, hx0⟩⟩ }
  have hconnH : H.Connected :=
    { preconnected := fun a b => by
        obtain ⟨w⟩ := hconnC (e.symm a) (e.symm b)
        exact ⟨(w.map iso.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩
      nonempty := ⟨e hconnC.nonempty.some⟩ }
  exact halfCleanExc_of_iso iso.symm (hIH S H hScard hΔH hconnH)

/-- In any path decomposition `L` of `G`, every edge `G.Adj u v` belongs to some piece `P ∈ L`. -/
lemma exists_piece_covering_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L) {u v : V} (huv : G.Adj u v) :
    ∃ (P : PathPiece G) (R : List (PathPiece G)),
      L.Perm (P :: R) ∧ s(u, v) ∈ P.walk.edges := by
  have he : s(u, v) ∈ edgeUnion L := by rw [hL.2]; exact huv
  simp only [edgeUnion, Set.mem_iUnion] at he
  obtain ⟨P, hP_mem, hP_e⟩ := he
  obtain ⟨R, hperm⟩ := list_mem_perm_cons hP_mem
  exact ⟨P, R, hperm, (Walk.mem_edges_toSubgraph P.walk).mp hP_e⟩

/-- If `v` has positive degree and `endCount L v = 0`, some piece `P ∈ L` has `v` as an
INTERNAL vertex (`v ∈ P.walk.support ∧ v ≠ P.fst ∧ v ≠ P.snd`). -/
lemma exists_internal_piece_at {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L)
    {v : V} (hpos : 0 < G.degree v) (h0 : endCount L v = 0) :
    ∃ (P : PathPiece G) (R : List (PathPiece G)),
      L.Perm (P :: R) ∧ v ∈ P.walk.support ∧ v ≠ P.fst ∧ v ≠ P.snd := by
  have hne : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hpos)
  obtain ⟨w, hw⟩ := hne
  obtain ⟨P, R, hperm, he⟩ := exists_piece_covering_edge hL ((mem_neighborFinset G v w).mp hw)
  have hv_supp : v ∈ P.walk.support := Walk.fst_mem_support_of_mem_edges P.walk he
  have h0' : endCount (P :: R) v = 0 := (endCount_of_perm hperm v).symm.trans h0
  rw [endCount_cons_eq] at h0'
  have hne_end : ¬(v = P.fst ∨ v = P.snd) := by
    intro h; rw [if_pos h] at h0'; omega
  exact ⟨P, R, hperm, hv_supp, fun h => hne_end (Or.inl h), fun h => hne_end (Or.inr h)⟩

/-- Exact count of edges in a simple walk `W` incident to a vertex `v`:
`0` if `v ∉ W.support`, `1` if `v` is an endpoint (for non-trivial `W`), `2` if `v` is internal. -/
lemma walk_incident_edges_card_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u w : V} (W : G.Walk u w) (hW : W.IsPath) (v : V) :
    (W.edges.toFinset.filter (fun e => v ∈ e)).card =
      if v ∈ W.support then (if v = u then 0 else 1) + (if v = w then 0 else 1) else 0 := by
  induction W with
  | nil => simp; intro h; simp [h]
  | @cons a b c hab p ih =>
    have hp : p.IsPath := hW.of_cons
    have ha_np : a ∉ p.support := (List.nodup_cons.mp hW.support_nodup).1
    have ha_ne_b : a ≠ b := hab.ne
    have ha_ne_c : a ≠ c := fun h => ha_np (h ▸ Walk.end_mem_support p)
    have hnot_mem : s(a, b) ∉ p.edges.toFinset := by
      rw [List.mem_toFinset]; intro h; exact ha_np (Walk.fst_mem_support_of_mem_edges p h)
    rw [Walk.edges_cons, List.toFinset_cons, Finset.filter_insert]
    by_cases hv_ab : v ∈ s(a, b)
    · rw [if_pos hv_ab, Finset.card_insert_of_notMem (fun h => hnot_mem (Finset.mem_filter.mp h).1), ih hp]
      rcases Sym2.mem_iff.mp hv_ab with rfl | rfl
      · simp [ha_np, ha_ne_c]
      · simp [Walk.start_mem_support p, ha_ne_b.symm]; omega
    · rw [if_neg hv_ab, ih hp]
      have hva : v ≠ a := fun h => hv_ab (h ▸ Sym2.mem_mk_left a b)
      have hvb : v ≠ b := fun h => hv_ab (h ▸ Sym2.mem_mk_right a b)
      simp only [Walk.support_cons, List.mem_cons, hva, false_or, hvb, ↓reduceIte]

/-- Helper: count of edges of `L` incident to `v` equals the sum of per-piece incident-edge counts,
and equals `G.degree v` for any path decomposition `L`. -/
lemma sum_incident_edges_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L) (v : V) :
    (L.map fun P => if v ∈ P.walk.support then (if v = P.fst ∨ v = P.snd then 1 else 2) else 0).sum =
      G.degree v := by
  classical
  have hcard_piece : ∀ P : PathPiece G,
      (P.walk.edges.toFinset.filter (fun e => v ∈ e)).card =
        if v ∈ P.walk.support then (if v = P.fst ∨ v = P.snd then 1 else 2) else 0 := by
    intro P
    rw [walk_incident_edges_card_eq P.walk P.isPath v]
    by_cases hv : v ∈ P.walk.support
    · rw [if_pos hv, if_pos hv]
      by_cases h1 : v = P.fst
      · subst h1; simp [P.ne_ends]
      · by_cases h2 : v = P.snd
        · subst h2; simp [P.ne_ends.symm]
        · simp [h1, h2]
    · rw [if_neg hv, if_neg hv]
  have hsum_card : ∀ (M : List (PathPiece G)), PairwiseEdgeDisj M →
      (M.map fun (P : PathPiece G) => (P.walk.edges.toFinset.filter (fun e => v ∈ e)).card).sum =
        ((M.foldr (fun (P : PathPiece G) (s : Finset (Sym2 V)) => P.walk.edges.toFinset ∪ s) ∅).filter (fun e => v ∈ e)).card := by
    intro M hpd
    induction M with
    | nil => simp
    | cons P R ih =>
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.filter_union]
      rw [ih hpd.2]
      have hdisj : Disjoint (P.walk.edges.toFinset.filter (fun e => v ∈ e))
          ((R.foldr (fun (Q : PathPiece G) (s : Finset (Sym2 V)) => Q.walk.edges.toFinset ∪ s) ∅).filter (fun e => v ∈ e)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have h1 : e ∈ P.walk.toSubgraph.edgeSet :=
          (Walk.mem_edges_toSubgraph _).mpr (List.mem_toFinset.mp (Finset.mem_filter.mp he1).1)
        have h2 : e ∈ edgeUnion R := by
          have hmem := (Finset.mem_filter.mp he2).1
          clear he1 he2 h1 hpd ih
          induction R with
          | nil => simp at hmem
          | cons Q T ihT =>
            simp only [List.foldr_cons, Finset.mem_union] at hmem
            rcases hmem with hQ | hT
            · exact Set.mem_iUnion₂.mpr ⟨Q, List.mem_cons_self, (Walk.mem_edges_toSubgraph _).mpr (List.mem_toFinset.mp hQ)⟩
            · obtain ⟨Q', hQ'T, heQ'⟩ := Set.mem_iUnion₂.mp (ihT hT)
              exact Set.mem_iUnion₂.mpr ⟨Q', List.mem_cons_of_mem _ hQ'T, heQ'⟩
        obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp h2
        exact Set.disjoint_left.mp (hpd.1 Q hQR) h1 heQ
      rw [Finset.card_union_of_disjoint hdisj]
  have hmem_fold : ∀ (M : List (PathPiece G)) (e : Sym2 V),
      e ∈ M.foldr (fun (P : PathPiece G) (s : Finset (Sym2 V)) => P.walk.edges.toFinset ∪ s) ∅ ↔ e ∈ edgeUnion M := by
    intro M e
    induction M with
    | nil => simp [edgeUnion]
    | cons P R ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset, ih, edgeUnion_cons, Set.mem_union,
        Walk.mem_edges_toSubgraph]
  have hfold_eq : (L.foldr (fun (P : PathPiece G) (s : Finset (Sym2 V)) => P.walk.edges.toFinset ∪ s) ∅).filter (fun e => v ∈ e) =
      (G.neighborFinset v).image (fun w => s(v, w)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, mem_neighborFinset, hmem_fold L e, hL.2]
    induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    constructor
    · rintro ⟨hxy, rfl | rfl⟩
      · exact ⟨y, hxy, rfl⟩
      · exact ⟨x, hxy.symm, Sym2.eq_swap⟩
    · rintro ⟨w, hvw, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hvw, Or.inl rfl⟩
      · exact ⟨hvw.symm, Or.inr rfl⟩
  have heq1 : (L.map fun P => if v ∈ P.walk.support then (if v = P.fst ∨ v = P.snd then 1 else 2) else 0) =
      (L.map fun (P : PathPiece G) => (P.walk.edges.toFinset.filter (fun e => v ∈ e)).card) :=
    List.map_congr_left fun P _ => (hcard_piece P).symm
  rw [heq1, hsum_card L hL.1, hfold_eq, Finset.card_image_of_injective]
  · exact G.card_neighborFinset_eq_degree v
  · intro a b hab
    rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- At a degree-4 vertex `t` in a clean decomposition `L`, either:
- `endCount L t = 0` and TWO pieces `P₁, P₂` pass internally through `t`, with all other pieces avoiding `t`; OR
- `endCount L t = 2` and ONE piece `P₀` passes internally through `t` and TWO pieces `P₁, P₂` end at `t`,
  with all other pieces avoiding `t`. -/
lemma deg4_pieces_at {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hcl : IsCleanDecomp G L)
    {t : V} (hdt : G.degree t = 4) :
    (∃ P₁ P₂ R, L.Perm (P₁ :: P₂ :: R) ∧
      (t ∈ P₁.walk.support ∧ t ≠ P₁.fst ∧ t ≠ P₁.snd) ∧
      (t ∈ P₂.walk.support ∧ t ≠ P₂.fst ∧ t ≠ P₂.snd) ∧
      (∀ Q ∈ R, t ∉ Q.walk.support)) ∨
    (∃ P₀ P₁ P₂ R, L.Perm (P₀ :: P₁ :: P₂ :: R) ∧
      (t ∈ P₀.walk.support ∧ t ≠ P₀.fst ∧ t ≠ P₀.snd) ∧
      (t = P₁.fst ∨ t = P₁.snd) ∧ (t = P₂.fst ∨ t = P₂.snd) ∧
      (∀ Q ∈ R, t ∉ Q.walk.support)) := by
  let wt : PathPiece G → ℕ := fun P =>
    if t ∈ P.walk.support then (if t = P.fst ∨ t = P.snd then 1 else 2) else 0
  have hsum : (L.map wt).sum = 4 := by
    have h := sum_incident_edges_eq_degree hcl.1 t; rw [hdt] at h; exact h
  have hwt_perm : ∀ {A B : List (PathPiece G)}, A.Perm B → (A.map wt).sum = (B.map wt).sum :=
    fun h => (h.map wt).sum_eq
  have hsum_zero_notmem : ∀ (R : List (PathPiece G)), (R.map wt).sum = 0 → ∀ Q ∈ R, t ∉ Q.walk.support := by
    intro R h0 Q hQR htQ
    have hle : wt Q ≤ (R.map wt).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨Q, hQR, rfl⟩)
    have hpos : 0 < wt Q := by dsimp [wt]; rw [if_pos htQ]; split_ifs <;> omega
    omega
  have hex_pos : ∀ (R : List (PathPiece G)), 0 < (R.map wt).sum → ∃ Q ∈ R, 0 < wt Q := by
    intro R hpos
    by_contra hall; push Not at hall
    have hz : (R.map wt).sum = 0 := List.sum_eq_zero (fun x hx => by
      obtain ⟨Q, hQR, rfl⟩ := List.mem_map.mp hx; exact Nat.eq_zero_of_le_zero (hall Q hQR))
    omega
  rcases hcl.2.2 t (by rw [hdt]; decide) with h0 | h2
  · left
    have hno_end : ∀ Q ∈ L, ¬(t = Q.fst ∨ t = Q.snd) := by
      intro Q hQL hQe
      obtain ⟨R, hp⟩ := list_mem_perm_cons hQL
      have h' := (endCount_of_perm hp t).symm.trans h0
      rw [endCount_cons_eq, if_pos hQe] at h'; omega
    obtain ⟨P₁, hP1L, hP1pos⟩ := hex_pos L (by omega)
    obtain ⟨R1, hp1⟩ := list_mem_perm_cons hP1L
    have hP1_supp : t ∈ P₁.walk.support := by
      by_contra hn; dsimp [wt] at hP1pos; rw [if_neg hn] at hP1pos; omega
    have hP1_ne : ¬(t = P₁.fst ∨ t = P₁.snd) := hno_end P₁ hP1L
    have hP1_wt : wt P₁ = 2 := by dsimp [wt]; rw [if_pos hP1_supp, if_neg hP1_ne]
    have hR1_sum : (R1.map wt).sum = 2 := by
      have := (hwt_perm hp1).symm.trans hsum; rw [List.map_cons, List.sum_cons, hP1_wt] at this; omega
    obtain ⟨P₂, hP2R, hP2pos⟩ := hex_pos R1 (by omega)
    obtain ⟨R2, hp2⟩ := list_mem_perm_cons hP2R
    have hperm : L.Perm (P₁ :: P₂ :: R2) := hp1.trans (hp2.cons P₁)
    have hP2L : P₂ ∈ L := hperm.symm.subset (by simp)
    have hP2_supp : t ∈ P₂.walk.support := by
      by_contra hn; dsimp [wt] at hP2pos; rw [if_neg hn] at hP2pos; omega
    have hP2_ne : ¬(t = P₂.fst ∨ t = P₂.snd) := hno_end P₂ hP2L
    have hP2_wt : wt P₂ = 2 := by dsimp [wt]; rw [if_pos hP2_supp, if_neg hP2_ne]
    have hR2_sum : (R2.map wt).sum = 0 := by
      have := (hwt_perm hperm).symm.trans hsum
      simp only [List.map_cons, List.sum_cons, hP1_wt, hP2_wt] at this; omega
    exact ⟨P₁, P₂, R2, hperm, ⟨hP1_supp, fun h => hP1_ne (Or.inl h), fun h => hP1_ne (Or.inr h)⟩,
      ⟨hP2_supp, fun h => hP2_ne (Or.inl h), fun h => hP2_ne (Or.inr h)⟩, hsum_zero_notmem R2 hR2_sum⟩
  · right
    obtain ⟨P₁, P₂, R0, hp0, hP1e, hP2e⟩ := exists_two_pieces_ending_at (by omega : 2 ≤ endCount L t)
    have hP1_supp : t ∈ P₁.walk.support :=
      hP1e.elim (fun h => h ▸ Walk.start_mem_support P₁.walk) (fun h => h ▸ Walk.end_mem_support P₁.walk)
    have hP2_supp : t ∈ P₂.walk.support :=
      hP2e.elim (fun h => h ▸ Walk.start_mem_support P₂.walk) (fun h => h ▸ Walk.end_mem_support P₂.walk)
    have hP1_wt : wt P₁ = 1 := by dsimp [wt]; rw [if_pos hP1_supp, if_pos hP1e]
    have hP2_wt : wt P₂ = 1 := by dsimp [wt]; rw [if_pos hP2_supp, if_pos hP2e]
    have hR0_end : endCount R0 t = 0 := by
      have h := (endCount_of_perm hp0 t).symm.trans h2
      rw [endCount_cons_eq, endCount_cons_eq, if_pos hP1e, if_pos hP2e] at h; omega
    have hR0_sum : (R0.map wt).sum = 2 := by
      have := (hwt_perm hp0).symm.trans hsum
      simp only [List.map_cons, List.sum_cons, hP1_wt, hP2_wt] at this; omega
    obtain ⟨P₀, hP0R, hP0pos⟩ := hex_pos R0 (by omega)
    obtain ⟨R, hpR⟩ := list_mem_perm_cons hP0R
    have hP0_supp : t ∈ P₀.walk.support := by
      by_contra hn; dsimp [wt] at hP0pos; rw [if_neg hn] at hP0pos; omega
    have hP0_ne : ¬(t = P₀.fst ∨ t = P₀.snd) := by
      intro h; have h' := (endCount_of_perm hpR t).symm.trans hR0_end
      rw [endCount_cons_eq, if_pos h] at h'; omega
    have hP0_wt : wt P₀ = 2 := by dsimp [wt]; rw [if_pos hP0_supp, if_neg hP0_ne]
    have hR_sum : (R.map wt).sum = 0 := by
      have := (hwt_perm hpR).symm.trans hR0_sum
      rw [List.map_cons, List.sum_cons, hP0_wt] at this; omega
    have hperm : L.Perm (P₀ :: P₁ :: P₂ :: R) :=
      hp0.trans ((hpR.cons P₂).cons P₁) |>.trans
        ((List.Perm.swap P₀ P₂ R).cons P₁ |>.trans (List.Perm.swap P₀ P₁ (P₂ :: R)))
    exact ⟨P₀, P₁, P₂, R, hperm, ⟨hP0_supp, fun h => hP0_ne (Or.inl h), fun h => hP0_ne (Or.inr h)⟩,
      hP1e, hP2e, hsum_zero_notmem R hR_sum⟩

/-- Append a non-trivial tail path `tail : x ⇝ q` (`x ≠ q`) onto ANY path `w : p ⇝ x`
(including `Walk.nil` when `p = x`!) meeting `tail` only at `x`, producing a `PathPiece G`. -/
lemma walk_append_tail {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p x q : V} (w : G.Walk p x) (hw : w.IsPath)
    (tail : G.Walk x q) (htail : tail.IsPath) (hxq : x ≠ q)
    (hinter : ∀ z, z ∈ w.support → z ∈ tail.support → z = x) :
    ∃ M : PathPiece G,
      M.fst = p ∧ M.snd = q ∧
      M.walk.toSubgraph.edgeSet = w.toSubgraph.edgeSet ∪ tail.toSubgraph.edgeSet ∧
      (∀ z, z ∈ M.walk.support ↔ z ∈ w.support ∨ z ∈ tail.support) := by
  obtain ⟨hpath, _, hunion, hsupp⟩ := append_path_disj hw htail hinter
  have hpq : p ≠ q := fun h => hxq (hinter q (h ▸ Walk.start_mem_support w) (Walk.end_mem_support tail)).symm
  exact ⟨⟨p, q, w.append tail, hpath, hpq⟩, rfl, rfl, hunion, hsupp⟩

/-- Lift a `PathPiece` from a subgraph `G'` on `{z : V // p z}` directly into `G`. -/
def liftSubHom {V : Type*} {G : SimpleGraph V} {p : V → Prop}
    {G' : SimpleGraph {z : V // p z}} (hsub : ∀ a b, G'.Adj a b → G.Adj a.1 b.1) :
    G' →g G where
  toFun := Subtype.val
  map_rel' := hsub _ _

lemma liftSub_piece_props {V : Type*} {G : SimpleGraph V} {p : V → Prop}
    {G' : SimpleGraph {z : V // p z}} (hsub : ∀ a b, G'.Adj a b → G.Adj a.1 b.1)
    (P : PathPiece G') :
    let Q := PathPiece.map (liftSubHom hsub) Subtype.val_injective P
    Q.fst = P.fst.1 ∧ Q.snd = P.snd.1 ∧
    Q.walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet ∧
    (∀ z, z ∈ Q.walk.support ↔ ∃ x ∈ P.walk.support, x.1 = z) := by
  refine ⟨rfl, rfl, ?_, fun z => ?_⟩
  · ext e; simp only [PathPiece.map, liftSubHom, Walk.mem_edges_toSubgraph, Walk.edges_map,
      List.mem_map, Set.mem_image]; rfl
  · simp only [PathPiece.map, liftSubHom, Walk.support_map, List.mem_map]; rfl

lemma liftSub_list_props {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → Prop} [DecidablePred p]
    {G' : SimpleGraph {z : V // p z}} (hsub : ∀ a b, G'.Adj a b → G.Adj a.1 b.1)
    (R : List (PathPiece G')) (hpd : PairwiseEdgeDisj R) :
    let LR := R.map (PathPiece.map (liftSubHom hsub) Subtype.val_injective)
    PairwiseEdgeDisj LR ∧
    edgeUnion LR = Sym2.map Subtype.val '' edgeUnion R ∧
    (∀ z : V, endCount LR z = if hz : p z then endCount R ⟨z, hz⟩ else 0) := by
  dsimp only
  refine ⟨?_, ?_, fun z => ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hpd.imp fun {A B} hAB => ?_
    rw [Set.disjoint_left]
    intro e heA heB
    rw [(liftSub_piece_props hsub A).2.2.1] at heA
    rw [(liftSub_piece_props hsub B).2.2.1] at heB
    rcases heA with ⟨e1, h1, rfl⟩; rcases heB with ⟨e2, h2, heq⟩
    exact Set.disjoint_left.mp hAB h1 ((Sym2.map.injective Subtype.val_injective heq) ▸ h2)
  · ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨P, hPR, rfl⟩, heP⟩
      rw [(liftSub_piece_props hsub P).2.2.1] at heP
      rcases heP with ⟨e', he', rfl⟩
      exact ⟨e', ⟨P, hPR, he'⟩, rfl⟩
    · rintro ⟨e', ⟨P, hPR, he'⟩, rfl⟩
      exact ⟨PathPiece.map (liftSubHom hsub) Subtype.val_injective P, ⟨P, hPR, rfl⟩,
        (liftSub_piece_props hsub P).2.2.1 ▸ ⟨e', he', rfl⟩⟩
  · clear hpd
    induction R with
    | nil => simp [endCount]
    | cons P T ih =>
      rw [List.map_cons, endCount_cons_eq, ih]
      by_cases hp : p z
      · rw [dif_pos hp, dif_pos hp, endCount_cons_eq]
        have hiff : (z = P.fst.1 ∨ z = P.snd.1) ↔ (⟨z, hp⟩ = P.fst ∨ ⟨z, hp⟩ = P.snd) := by
          constructor <;> rintro (h | h)
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (congrArg Subtype.val h)
        change endCount T ⟨z, hp⟩ + (if z = P.fst.1 ∨ z = P.snd.1 then 1 else 0) = _
        rw [if_congr hiff rfl rfl]
      · rw [dif_neg hp, dif_neg hp]
        have hne : ¬(z = P.fst.1 ∨ z = P.snd.1) := fun h =>
          h.elim (fun heq => hp (heq ▸ P.fst.2)) (fun heq => hp (heq ▸ P.snd.2))
        change 0 + (if z = P.fst.1 ∨ z = P.snd.1 then 1 else 0) = 0
        rw [if_neg hne]

/-- **8-Line Universal Connectivity Portal Lemma:**
If `G` is connected, every `G`-edge inside `p` stays reachable in `G'`, and every boundary
vertex `u` (`p u` adjacent in `G` to some `v` with `¬p v`) is reachable to a portal `r` in `G'`,
then `G'` is connected! -/
lemma connected_of_connected_portal {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {p : V → Prop} {G' : SimpleGraph {z : V // p z}} (r : {z : V // p z})
    (hedge : ∀ a b : {z : V // p z}, G.Adj a.1 b.1 → G'.Reachable a b)
    (hbdry : ∀ (u : {z : V // p z}) (v : V), ¬p v → G.Adj u.1 v → G'.Reachable u r) :
    G'.Connected := by
  have hto_r : ∀ x : {z : V // p z}, G'.Reachable x r := by
    intro x
    obtain ⟨w⟩ := hconn x.1 r.1
    have htr : ∀ {u b : V} (w0 : G.Walk u b), b = r.1 → (hu : p u) → G'.Reachable ⟨u, hu⟩ r := by
      intro u b w0
      induction w0 with
      | nil => intro hb hu; exact (show (⟨_, hu⟩ : {z : V // p z}) = r from Subtype.ext hb) ▸ Reachable.refl _
      | @cons u v _ huv rest ih =>
        intro hb hu
        by_cases hpv : p v
        · exact (hedge ⟨u, hu⟩ ⟨v, hpv⟩ huv).trans (ih hb hpv)
        · exact hbdry ⟨u, hu⟩ v hpv huv
    exact htr w rfl x.2
  exact { preconnected := fun x y => (hto_r x).trans (hto_r y).symm, nonempty := ⟨r⟩ }

/-- **Universal Subgraph-Plus-One-Edge Lift (`lift_sub_plus_edge`):**
If `G'` on `{z : V // p z}` has edge set `{e ∈ G | p} ∪ {s(x', y')}` (with `¬G.Adj x'.1 y'.1`),
then ANY `IsPathListDecomp G' L'` decomposes as `P_e :: R` where:
- `LR` lifts `R` directly into `G` avoiding `¬p`,
- `P_e` splits at `s(x', y')` into vertex-disjoint walks `wA : G.Walk pA x'.1` and `wB : G.Walk y'.1 pB`
  both avoiding `¬p`, with `LR`, `wA`, `wB` pairwise edge-disjoint covering `{e ∈ G | ∀ z ∈ e, p z}`! -/
lemma lift_sub_plus_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : V → Prop} [DecidablePred p] {G' : SimpleGraph {z : V // p z}}
    {x' y' : {z : V // p z}} (hnadj : ¬G.Adj x'.1 y'.1)
    (hadj' : ∀ a b : {z : V // p z}, G'.Adj a b ↔ G.Adj a.1 b.1 ∨ s(a, b) = s(x', y'))
    {L' : List (PathPiece G')} (hL' : IsPathListDecomp G' L') :
    ∃ (LR : List (PathPiece G)) (pA pB : V) (wA : G.Walk pA x'.1) (wB : G.Walk y'.1 pB),
      PairwiseEdgeDisj LR ∧
      wA.IsPath ∧ wB.IsPath ∧
      (∀ z ∈ wA.support, p z) ∧ (∀ z ∈ wB.support, p z) ∧
      (∀ z, z ∈ wA.support → z ∉ wB.support) ∧
      Disjoint wA.toSubgraph.edgeSet wB.toSubgraph.edgeSet ∧
      Disjoint (edgeUnion LR) wA.toSubgraph.edgeSet ∧
      Disjoint (edgeUnion LR) wB.toSubgraph.edgeSet ∧
      (edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet =
        {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ z ∈ e, p z}) ∧
      (∀ z : V, endCount LR z + (if z = pA then 1 else 0) + (if z = pB then 1 else 0) =
        if hz : p z then endCount L' ⟨z, hz⟩ else 0) := by
  have hxy' : G'.Adj x' y' := (hadj' x' y').mpr (Or.inr rfl)
  obtain ⟨Pe, R, hperm, hePe⟩ := exists_piece_covering_edge hL' hxy'
  have hpd' : PairwiseEdgeDisj (Pe :: R) := pairwiseEdgeDisj_of_perm hperm hL'.1
  rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
  have hnot_xy_R : ∀ Q ∈ R, s(x', y') ∉ Q.walk.toSubgraph.edgeSet := fun Q hQR hmem =>
    Set.disjoint_left.mp (hpd'.1 Q hQR) ((Walk.mem_edges_toSubgraph _).mpr hePe) hmem
  -- Define the pure subgraph `G₀` on `{z // p z}` = `G'` minus `s(x', y')` (hence `G₀.Adj → G.Adj`)!
  let G₀ : SimpleGraph {z : V // p z} :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
  have hsub₀ : ∀ a b : {z : V // p z}, G₀.Adj a b → G.Adj a.1 b.1 := fun _ _ h => h
  have hwalk_to_G : ∀ {a b : {z : V // p z}} (w : G'.Walk a b),
      s(x', y') ∉ w.toSubgraph.edgeSet →
      ∃ wG : G.Walk a.1 b.1, (w.IsPath → wG.IsPath) ∧
        wG.toSubgraph.edgeSet = Sym2.map Subtype.val '' w.toSubgraph.edgeSet ∧
        (∀ z, z ∈ wG.support ↔ ∃ u ∈ w.support, u.1 = z) := by
    intro a b w hnot
    have htr : ∀ {u v : {z : V // p z}} (w0 : G'.Walk u v), s(x', y') ∉ w0.toSubgraph.edgeSet →
        ∃ wG : G.Walk u.1 v.1, wG.support = w0.support.map Subtype.val ∧
          wG.edges = w0.edges.map (Sym2.map Subtype.val) := by
      intro u v w0
      induction w0 with
      | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
      | @cons u v c h p0 ih =>
        intro hn
        have hne : s(u, v) ≠ s(x', y') := fun heq => hn ((Walk.mem_edges_toSubgraph _).mpr (by simp [heq]))
        have huvG : G.Adj u.1 v.1 := ((hadj' u v).mp h).elim id (fun heq => absurd heq hne)
        have hnp0 : s(x', y') ∉ p0.toSubgraph.edgeSet := fun hm =>
          hn ((Walk.mem_edges_toSubgraph _).mpr (List.mem_cons_of_mem _ ((Walk.mem_edges_toSubgraph _).mp hm)))
        obtain ⟨wG, hsup, hedg⟩ := ih hnp0
        exact ⟨Walk.cons huvG wG, by simp [hsup], by simp [hedg]⟩
    obtain ⟨wG, hsup, hedg⟩ := htr w hnot
    refine ⟨wG, fun hp => Walk.IsPath.mk' (by rw [hsup]; exact hp.support_nodup.map Subtype.val_injective), ?_, fun z => ?_⟩
    · ext e; simp only [Walk.mem_edges_toSubgraph, hedg, List.mem_map, Set.mem_image]
    · simp only [hsup, List.mem_map]
  -- Lift every piece in `R` to `G`!
  have hliftR_ex : ∀ Q ∈ R, ∃ QG : PathPiece G,
      QG.fst = Q.fst.1 ∧ QG.snd = Q.snd.1 ∧
      QG.walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' Q.walk.toSubgraph.edgeSet := by
    intro Q hQR
    obtain ⟨wG, hp, hedg, _⟩ := hwalk_to_G Q.walk (hnot_xy_R Q hQR)
    exact ⟨⟨Q.fst.1, Q.snd.1, wG, hp Q.isPath, fun h => Q.ne_ends (Subtype.ext h)⟩, rfl, rfl, hedg⟩
  have hlift_list : ∀ (M : List (PathPiece G')), (∀ Q ∈ M, s(x', y') ∉ Q.walk.toSubgraph.edgeSet) →
      PairwiseEdgeDisj M →
      ∃ LM : List (PathPiece G), PairwiseEdgeDisj LM ∧
        edgeUnion LM = Sym2.map Subtype.val '' edgeUnion M ∧
        (∀ z : V, endCount LM z = if hz : p z then endCount M ⟨z, hz⟩ else 0) := by
    intro M
    induction M with
    | nil =>
      intro _ _
      exact ⟨[], by simp [PairwiseEdgeDisj], by simp [edgeUnion], fun z => by simp [endCount]⟩
    | cons Q T ih =>
      intro hnot hpdM
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpdM
      obtain ⟨wG, hpG, hedgG, _⟩ := hwalk_to_G Q.walk (hnot Q List.mem_cons_self)
      let QG : PathPiece G := ⟨Q.fst.1, Q.snd.1, wG, hpG Q.isPath, fun h => Q.ne_ends (Subtype.ext h)⟩
      obtain ⟨LT, hpdLT, huLT, hecLT⟩ := ih (fun X hX => hnot X (List.mem_cons_of_mem _ hX)) hpdM.2
      refine ⟨QG :: LT, ?_, ?_, fun z => ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun X hX => ?_, hpdLT⟩
        rw [Set.disjoint_left]; intro e he1 he2
        have h1 : e ∈ Sym2.map Subtype.val '' Q.walk.toSubgraph.edgeSet := hedgG ▸ he1
        have h2 : e ∈ Sym2.map Subtype.val '' edgeUnion T := huLT ▸ Set.mem_iUnion₂.mpr ⟨X, hX, he2⟩
        rcases h1 with ⟨e1, h1', rfl⟩; rcases h2 with ⟨e2, h2', heq⟩
        obtain ⟨Y, hYT, heY⟩ := Set.mem_iUnion₂.mp h2'
        exact Set.disjoint_left.mp (hpdM.1 Y hYT) h1' ((Sym2.map.injective Subtype.val_injective heq) ▸ heY)
      · ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, Set.mem_image]
        constructor
        · rintro ⟨X, rfl | hXT, heX⟩
          · obtain ⟨e', he', rfl⟩ := hedgG ▸ heX; exact ⟨e', ⟨Q, Or.inl rfl, he'⟩, rfl⟩
          · have : e ∈ Sym2.map Subtype.val '' edgeUnion T := huLT ▸ Set.mem_iUnion₂.mpr ⟨X, hXT, heX⟩
            rcases this with ⟨e', he', rfl⟩
            obtain ⟨Y, hYT, heY⟩ := Set.mem_iUnion₂.mp he'
            exact ⟨e', ⟨Y, Or.inr hYT, heY⟩, rfl⟩
        · rintro ⟨e', ⟨Y, rfl | hYT, heY⟩, rfl⟩
          · exact ⟨QG, Or.inl rfl, hedgG.symm ▸ ⟨e', heY, rfl⟩⟩
          · have : Sym2.map Subtype.val e' ∈ edgeUnion LT := huLT.symm ▸ ⟨e', Set.mem_iUnion₂.mpr ⟨Y, hYT, heY⟩, rfl⟩
            obtain ⟨X, hXT, heX⟩ := Set.mem_iUnion₂.mp this
            exact ⟨X, Or.inr hXT, heX⟩
      · rw [endCount_cons_eq, hecLT z]
        by_cases hpz : p z
        · rw [dif_pos hpz, dif_pos hpz, endCount_cons_eq]
          have hiff : (z = QG.fst ∨ z = QG.snd) ↔ (⟨z, hpz⟩ = Q.fst ∨ ⟨z, hpz⟩ = Q.snd) := by
            constructor <;> rintro (h | h)
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (congrArg Subtype.val h)
          rw [if_congr hiff rfl rfl]
        · rw [dif_neg hpz, dif_neg hpz]
          have hne : ¬(z = QG.fst ∨ z = QG.snd) := fun h =>
            h.elim (fun heq => hpz (heq ▸ Q.fst.2)) (fun heq => hpz (heq ▸ Q.snd.2))
          rw [if_neg hne]
  obtain ⟨LR, hpdLR, huLR, hecLR⟩ := hlift_list R hnot_xy_R hpd'.2
  -- Split `Pe` at `s(x', y')`!
  obtain ⟨pA', pB', wA', wB', hpAB', hpA', hpB', hdisjAB', _, hdisjE', hnotA', hnotB', hedgePe⟩ :=
    split_piece_at_edge Pe hePe
  obtain ⟨wA, hwA_p, hwA_e, hwA_s⟩ := hwalk_to_G wA' hnotA'
  obtain ⟨wB, hwB_p, hwB_e, hwB_s⟩ := hwalk_to_G wB' hnotB'
  refine ⟨LR, pA'.1, pB'.1, wA, wB, hpdLR, hwA_p hpA', hwB_p hpB',
    fun z hz => by obtain ⟨u, _, rfl⟩ := (hwA_s z).mp hz; exact u.2,
    fun z hz => by obtain ⟨u, _, rfl⟩ := (hwB_s z).mp hz; exact u.2,
    fun z hzA hzB => by
      obtain ⟨u, hu, rfl⟩ := (hwA_s z).mp hzA
      obtain ⟨v, hv, huv⟩ := (hwB_s u.1).mp hzB
      exact hdisjAB' u hu ((Subtype.ext huv) ▸ hv),
    ?_, ?_, ?_, ?_, fun z => ?_⟩
  · rw [Set.disjoint_left]; intro e heA heB
    rw [hwA_e] at heA; rw [hwB_e] at heB
    rcases heA with ⟨e1, h1, rfl⟩; rcases heB with ⟨e2, h2, heq⟩
    exact Set.disjoint_left.mp hdisjE' h1 ((Sym2.map.injective Subtype.val_injective heq) ▸ h2)
  · rw [Set.disjoint_left]; intro e heR heA
    rw [huLR] at heR; rw [hwA_e] at heA
    rcases heR with ⟨e1, h1, rfl⟩; rcases heA with ⟨e2, h2, heq⟩
    obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp h1
    have h2' : e1 ∈ Pe.walk.toSubgraph.edgeSet := by
      rw [hedgePe]; exact Or.inr (Or.inl ((Sym2.map.injective Subtype.val_injective heq) ▸ h2))
    exact Set.disjoint_left.mp (hpd'.1 Q hQR) h2' heQ
  · rw [Set.disjoint_left]; intro e heR heB
    rw [huLR] at heR; rw [hwB_e] at heB
    rcases heR with ⟨e1, h1, rfl⟩; rcases heB with ⟨e2, h2, heq⟩
    obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp h1
    have h2' : e1 ∈ Pe.walk.toSubgraph.edgeSet := by
      rw [hedgePe]; exact Or.inr (Or.inr ((Sym2.map.injective Subtype.val_injective heq) ▸ h2))
    exact Set.disjoint_left.mp (hpd'.1 Q hQR) h2' heQ
  · -- Edge union = `{e ∈ G.edgeSet | ∀ z ∈ e, p z}`!
    have hU' : edgeUnion R ∪ wA'.toSubgraph.edgeSet ∪ wB'.toSubgraph.edgeSet = G'.edgeSet \ {s(x', y')} := by
      have hU0 : Pe.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
        have := (edgeUnion_of_perm hperm).symm.trans hL'.2
        rw [edgeUnion_cons] at this; exact this
      ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ((hR | hA) | hB)
        · refine ⟨hU0 ▸ Or.inr hR, fun heq => ?_⟩
          obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp hR
          exact hnot_xy_R Q hQR (heq ▸ heQ)
        · exact ⟨hU0 ▸ Or.inl (hedgePe ▸ Or.inr (Or.inl hA)), fun heq => hnotA' (heq ▸ hA)⟩
        · exact ⟨hU0 ▸ Or.inl (hedgePe ▸ Or.inr (Or.inr hB)), fun heq => hnotB' (heq ▸ hB)⟩
      · rintro ⟨heG', hne⟩
        rcases hU0 ▸ heG' with hPe | hR
        · rw [hedgePe, Set.mem_insert_iff, Set.mem_union] at hPe
          rcases hPe with rfl | hA | hB
          · exact absurd rfl hne
          · exact Or.inl (Or.inr hA)
          · exact Or.inr hB
        · exact Or.inl (Or.inl hR)
    ext e
    rw [huLR, hwA_e, hwB_e, ← Set.image_union, ← Set.image_union, hU']
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    induction e using Sym2.ind with | _ a b =>
    constructor
    · rintro ⟨e', ⟨heG', hne'⟩, heq⟩
      induction e' using Sym2.ind with | _ u v =>
      simp only [Sym2.map_mk] at heq
      have huvG : G.Adj u.1 v.1 := ((hadj' u v).mp heG').elim id (fun h => absurd h hne')
      refine ⟨heq ▸ huvG, fun z hz => ?_⟩
      rw [← heq, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl; exact u.2; exact v.2
    · rintro ⟨habG, hpab⟩
      have ha : p a := hpab a (by simp)
      have hb : p b := hpab b (by simp)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨(hadj' _ _).mpr (Or.inl habG), fun heq => ?_⟩, rfl⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnadj ((congrArg Subtype.val h1) ▸ (congrArg Subtype.val h2) ▸ habG)
      · exact hnadj ((congrArg Subtype.val h1) ▸ (congrArg Subtype.val h2) ▸ habG.symm)
  · rw [hecLR z]
    by_cases hpz : p z
    · rw [dif_pos hpz, dif_pos hpz, endCount_of_perm hperm, endCount_cons_eq]
      have hpAB_ne : pA'.1 ≠ pB'.1 := fun h => by
        rcases hpAB' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Pe.ne_ends (h1 ▸ h2 ▸ Subtype.ext h)
        · exact Pe.ne_ends (h1 ▸ h2 ▸ (Subtype.ext h).symm)
      have hiff : (⟨z, hpz⟩ = Pe.fst ∨ ⟨z, hpz⟩ = Pe.snd) ↔ (z = pA'.1 ∨ z = pB'.1) := by
        rcases hpAB' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
          exact ⟨fun h => h.elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e)),
                 fun h => h.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e))⟩
        · rw [← h1, ← h2]
          exact ⟨fun h => h.elim (fun e => Or.inr (congrArg Subtype.val e)) (fun e => Or.inl (congrArg Subtype.val e)),
                 fun h => h.elim (fun e => Or.inr (Subtype.ext e)) (fun e => Or.inl (Subtype.ext e))⟩
      rw [if_congr hiff rfl rfl]
      by_cases h1 : z = pA'.1
      · subst h1; simp [hpAB_ne]
      · by_cases h2 : z = pB'.1
        · subst h2; simp [h1]
        · simp [h1, h2]
    · rw [dif_neg hpz, dif_neg hpz]
      have h1 : z ≠ pA'.1 := fun h => hpz (h ▸ pA'.2)
      have h2 : z ≠ pB'.1 := fun h => hpz (h ▸ pB'.2)
      simp [h1, h2]

-- Section 2: `C5_deg2` Case 5A (`d(a) = 2, d(b) = 4, d(c) = 2`)

/-- `C5_deg2` Case 5A: triangle `(a, b, c)` with `d(a) = 2, d(b) = 4, d(c) = 2` in a connected
graph of order `≥ 6` with `Δ ≤ 5`. Delete `{a, c}` → connected `G'` with `d'(b) = 2` (NOT exc!). -/
theorem halfClean_C5_deg2_5A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hda : G.degree a = 2) (hdb : G.degree b = 4) (hdc : G.degree c = 2)
    (hIH : ∀ (S : Finset V) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card V → (∀ w, H.degree w ≤ 5) → H.Connected → HalfCleanExc H) :
    HalfCleanAt G B₀ := by
  have hab_ne : a ≠ b := hab.ne
  have hac_ne : a ≠ c := hac.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hNa : G.neighborFinset a = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h1 | h2; · rw [h1]; exact (mem_neighborFinset G a b).mpr hab
      · rw [h2]; exact (mem_neighborFinset G a c).mpr hac
    · rw [G.card_neighborFinset_eq_degree, hda, Finset.card_pair hbc_ne]
  have hNc : G.neighborFinset c = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h1 | h2; · rw [h1]; exact (mem_neighborFinset G c a).mpr hac.symm
      · rw [h2]; exact (mem_neighborFinset G c b).mpr hbc.symm
    · rw [G.card_neighborFinset_eq_degree, hdc, Finset.card_pair hab_ne]
  let p : V → Prop := fun z => z ≠ a ∧ z ≠ c
  let G' : SimpleGraph {z : V // p z} :=
    { Adj := fun x y => G.Adj x.1 y.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
  let : DecidableRel G'.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))
  have hdeg' : ∀ x : {z : V // p z}, G'.degree x = if x.1 = b then 2 else G.degree x.1 := by
    intro x
    by_cases hxb : x.1 = b
    · rw [if_pos hxb]
      have hbij : (G'.neighborFinset x).card + 2 = (G.neighborFinset b).card := by
        have hdisj : Disjoint ((G'.neighborFinset x).image Subtype.val) ({a, c} : Finset V) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with h1 | h2; exact u.2.1 h1; exact u.2.2 h2
        have hun : (G'.neighborFinset x).image Subtype.val ∪ {a, c} = G.neighborFinset b := by
          ext z; simp only [Finset.mem_union, Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨u, hu, rfl⟩ | h1 | h2)
            · exact hxb ▸ hu
            · rw [h1]; exact hab.symm
            · rw [h2]; exact hbc
          · intro hbz
            by_cases hza : z = a; exact Or.inr (Or.inl hza)
            by_cases hzc : z = c; exact Or.inr (Or.inr hzc)
            exact Or.inl ⟨⟨z, hza, hzc⟩, show G.Adj x.1 z from hxb.symm ▸ hbz, rfl⟩
        rw [← hun, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_pair hac_ne]
      rw [G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hdb] at hbij; omega
    · rw [if_neg hxb]
      have hbij : (G'.neighborFinset x).image Subtype.val = G.neighborFinset x.1 := by
        ext z; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hxz
          have hza : z ≠ a := fun h => by
            rw [h] at hxz; have hm := hNa ▸ (mem_neighborFinset G a x.1).mpr hxz.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact hxb h1; exact x.2.2 h2
          have hzc : z ≠ c := fun h => by
            rw [h] at hxz; have hm := hNc ▸ (mem_neighborFinset G c x.1).mpr hxz.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact x.2.1 h1; exact hxb h2
          exact ⟨⟨z, hza, hzc⟩, hxz, rfl⟩
      rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hbij,
        Finset.card_image_of_injective _ Subtype.val_injective]
  have hconn' : G'.Connected :=
    connected_of_connected_portal hconn ⟨b, hab_ne.symm, hbc_ne⟩
      (fun _ _ h => Adj.reachable h)
      (fun u v hnv huv => by
        have hv : v = a ∨ v = c := by by_contra h; exact hnv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
        have hub : u.1 = b := by
          rcases hv with hv1 | hv2
          · rw [hv1] at huv; have hm := hNa ▸ (mem_neighborFinset G a u.1).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact h1; exact absurd h2 u.2.2
          · rw [hv2] at huv; have hm := hNc ▸ (mem_neighborFinset G c u.1).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact absurd h1 u.2.1; exact h2
        have : u = ⟨b, hab_ne.symm, hbc_ne⟩ := Subtype.ext hub
        rw [this])
  have hΔ' : ∀ w, G'.degree w ≤ 5 := by
    intro w
    rw [hdeg' w]
    by_cases h : w.1 = b
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact hΔ w.1
  have hcard' : 4 ≤ Fintype.card {z : V // p z} := by
    have hdisj : Disjoint (Finset.univ.filter p) ({a, c} : Finset V) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz2 with h1 | h2; exact hz1.2.1 h1; exact hz1.2.2 h2
    have hun : Finset.univ.filter p ∪ ({a, c} : Finset V) = Finset.univ := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, iff_true]
      by_cases h1 : z = a; exact Or.inr (Or.inl h1)
      by_cases h2 : z = c; exact Or.inr (Or.inr h2)
      exact Or.inl ⟨h1, h2⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hac_ne, Finset.card_univ] at hc
    have hcs : Fintype.card {z : V // p z} = (Finset.univ.filter p).card := Fintype.card_subtype p
    omega
  have hnot_exc : ¬IsExcGraph G' := by
    rintro (hK3 | hK5 | hK5m)
    · have := hK3.1; omega
    · have hd := isK5_degree hK5 ⟨b, hab_ne.symm, hbc_ne⟩
      have hb := hdeg' ⟨b, hab_ne.symm, hbc_ne⟩; simp only [↓reduceIte] at hb; omega
    · obtain ⟨hc5, oa, ob, hoab, hnadj, hfull⟩ := hK5m
      have hd := isK5MinusE_degree hc5 hoab hnadj hfull ⟨b, hab_ne.symm, hbc_ne⟩
      have hb := hdeg' ⟨b, hab_ne.symm, hbc_ne⟩; simp only [↓reduceIte] at hb
      split_ifs at hd <;> omega
  have hhc' : HalfCleanExc G' := halfCleanExc_of_IH_sub hIH ⟨a, fun h => h.1 rfl⟩ hΔ' hconn'
  let B₀' : Finset {z : V // p z} := Finset.univ.filter (fun z => z.1 ∈ B₀)
  have hB0'_ev : ∀ z ∈ B₀', Even (G'.degree z) := fun z hz => by
    rw [hdeg' z]; split_ifs; decide; exact hB₀ z.1 (Finset.mem_filter.mp hz).2
  obtain ⟨L', hcl', hbd'⟩ := (hhc' B₀' hB0'_ev).1 (fun h => hnot_exc h.1)
  -- Pick `z ∈ {a, c}` preferring `z ∉ B₀`, and `y` the other vertex of `{a, c}`!
  let z : V := if a ∉ B₀ then a else if c ∉ B₀ then c else a
  let y : V := if a ∉ B₀ then c else if c ∉ B₀ then a else c
  have hzy_cases : (z = a ∧ y = c) ∨ (z = c ∧ y = a) := by
    dsimp [z, y]; split_ifs <;> simp
  have hby : G.Adj b y := by
    rcases hzy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
    · rw [hy]; exact hbc
    · rw [hy]; exact hab.symm
  have hyz : G.Adj y z := by
    rcases hzy_cases with ⟨hz, hy⟩ | ⟨hz, hy⟩
    · rw [hy, hz]; exact hac.symm
    · rw [hy, hz]; exact hac
  have hbz : G.Adj b z := by
    rcases hzy_cases with ⟨hz, _⟩ | ⟨hz, _⟩
    · rw [hz]; exact hab.symm
    · rw [hz]; exact hbc
  have hby_ne : b ≠ y := hby.ne
  have hyz_ne : y ≠ z := hyz.ne
  have hbz_ne : b ≠ z := hbz.ne
  have hsub : ∀ u v : {w : V // p w}, G'.Adj u v → G.Adj u.1 v.1 := fun _ _ h => h
  have hpy : ¬p y := by rcases hzy_cases with ⟨_, hy⟩ | ⟨_, hy⟩ <;> intro h; exact h.2 hy; exact h.1 hy
  have hpz : ¬p z := by rcases hzy_cases with ⟨hz, _⟩ | ⟨hz, _⟩ <;> intro h; exact h.1 hz; exact h.2 hz
  let b' : {w : V // p w} := ⟨b, hab_ne.symm, hbc_ne⟩
  have hdb' : G'.degree b' = 2 := by have h := hdeg' b'; simp only [b', ↓reduceIte] at h; exact h
  -- Build the two walks `W1 = [b - y - z]` and `W2 = [b - z]`!
  let W1 : G.Walk b z := Walk.cons hby (Walk.cons hyz Walk.nil)
  let W2 : G.Walk b z := Walk.cons hbz Walk.nil
  have hW1_p : W1.IsPath := Walk.IsPath.mk' (by simp [W1, hby_ne, hbz_ne, hyz_ne])
  have hW2_p : W2.IsPath := Walk.IsPath.mk' (by simp [W2, hbz_ne])
  have hW1_e : W1.toSubgraph.edgeSet = {s(b, y), s(y, z)} := by
    ext e; simp [W1, or_comm]
  have hW2_e : W2.toSubgraph.edgeSet = {s(b, z)} := by
    ext e; simp [W2]
  have hW1_s : ∀ w, w ∈ W1.support ↔ w = b ∨ w = y ∨ w = z := fun w => by simp [W1]
  have hW2_s : ∀ w, w ∈ W2.support ↔ w = b ∨ w = z := fun w => by simp [W2]
  have hG_edges_split : G.edgeSet = (Sym2.map Subtype.val '' G'.edgeSet) ∪ ({s(b, y), s(y, z)} ∪ {s(b, z)}) := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro huv
      by_cases hpu : p u
      · by_cases hpv : p v
        · exact Or.inl ⟨s(⟨u, hpu⟩, ⟨v, hpv⟩), huv, rfl⟩
        · have hv : v = a ∨ v = c := by by_contra h; exact hpv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
          have hub : u = b := by
            rcases hv with hv1 | hv2
            · rw [hv1] at huv; have hm := hNa ▸ (mem_neighborFinset G a u).mpr huv.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h2; exact h1; exact absurd h2 hpu.2
            · rw [hv2] at huv; have hm := hNc ▸ (mem_neighborFinset G c u).mpr huv.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h2; exact absurd h1 hpu.1; exact h2
          rw [hub]
          rcases hzy_cases with ⟨hz, hy⟩ | ⟨hz, hy⟩ <;> rcases hv with hv | hv <;>
            simp [hz, hy, hv, Sym2.eq_swap]
      · have hu : u = a ∨ u = c := by by_contra h; exact hpu ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
        by_cases hpv : p v
        · have hvb : v = b := by
            rcases hu with hu1 | hu2
            · rw [hu1] at huv; have hm := hNa ▸ (mem_neighborFinset G a v).mpr huv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h2; exact h1; exact absurd h2 hpv.2
            · rw [hu2] at huv; have hm := hNc ▸ (mem_neighborFinset G c v).mpr huv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h2; exact absurd h1 hpv.1; exact h2
          rw [hvb]
          rcases hzy_cases with ⟨hz, hy⟩ | ⟨hz, hy⟩ <;> rcases hu with hu | hu <;>
            simp [hz, hy, hu, Sym2.eq_swap]
        · have hv : v = a ∨ v = c := by by_contra h; exact hpv ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
          have hne : u ≠ v := huv.ne
          rcases hzy_cases with ⟨hz, hy⟩ | ⟨hz, hy⟩ <;> rcases hu with hu | hu <;> rcases hv with hv | hv
          all_goals first | exact absurd (hu.trans hv.symm) hne | simp [hz, hy, hu, hv, Sym2.eq_swap]
    · rintro (⟨e', he', heq⟩ | (h1 | h2) | h3)
      · induction e' using Sym2.ind with | _ x w =>
        simp only [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1 ▸ h2 ▸ he'
        · exact h1 ▸ h2 ▸ he'.symm
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby; exact hby.symm
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyz; exact hyz.symm
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbz; exact hbz.symm
  have hsub_disj_W : ∀ (S : Set (Sym2 {w : V // p w})),
      Disjoint (Sym2.map Subtype.val '' S) ({s(b, y), s(y, z)} ∪ {s(b, z)}) := by
    intro S; rw [Set.disjoint_left]; rintro e ⟨e', _, rfl⟩ heW
    induction e' using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at heW
    rcases heW with (h | h) | h
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hpy (h2 ▸ v.2); exact hpy (h1 ▸ u.2)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hpy (h1 ▸ u.2); exact hpy (h2 ▸ v.2)
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hpz (h2 ▸ v.2); exact hpz (h1 ▸ u.2)
  have hW12_disj : Disjoint W1.toSubgraph.edgeSet W2.toSubgraph.edgeSet := by
    rw [hW1_e, hW2_e, Set.disjoint_left]
    rintro e (rfl | rfl) h2
    · simp only [Set.mem_singleton_iff] at h2
      rcases Sym2.eq_iff.mp h2 with ⟨_, h⟩ | ⟨h, _⟩; exact hyz_ne h; exact hbz_ne h
    · simp only [Set.mem_singleton_iff] at h2
      rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨_, h⟩; exact hby_ne.symm h; exact hbz_ne.symm h
  -- Construct `L : List (PathPiece G)` with `ec_G(b)=0, ec_G(y)=0, ec_G(z)=2` and unchanged elsewhere!
  have hex_L : ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      endCount L b = 0 ∧ endCount L y = 0 ∧ endCount L z = 2 ∧
      (∀ w : {w : V // p w}, w.1 ≠ b → endCount L w.1 = endCount L' w) := by
    rcases hcl'.2.2 b' (by rw [hdb']; decide) with hb0 | hb2
    · obtain ⟨P, R, hperm, hb_supp, hb_f, hb_s⟩ := exists_internal_piece_at hcl'.1 (by omega : 0 < G'.degree b') hb0
      have hpd' : PairwiseEdgeDisj (P :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
      obtain ⟨hpdR, huR, hecR⟩ := liftSub_list_props hsub R hpd'.2
      let PG := PathPiece.map (liftSubHom hsub) Subtype.val_injective P
      obtain ⟨hPG_f, hPG_s, hPG_e, hPG_supp⟩ := liftSub_piece_props hsub P
      obtain ⟨A, B, hAf, hAs, hBf, hBs, hAB_disj, hAB_u, hAB_int, hAB_supp, hAB_ec⟩ :=
        split_piece_at_vertex PG ((hPG_supp b).mpr ⟨b', hb_supp, rfl⟩)
          (fun h => hb_f (Subtype.ext (h.trans hPG_f))) (fun h => hb_s (Subtype.ext (h.trans hPG_s)))
      have hA_p : ∀ w ∈ A.walk.support, p w := fun w hw => by
        obtain ⟨u, _, rfl⟩ := (hPG_supp w).mp ((hAB_supp w).mpr (Or.inl hw)); exact u.2
      have hB_p : ∀ w ∈ B.walk.support, p w := fun w hw => by
        obtain ⟨u, _, rfl⟩ := (hPG_supp w).mp ((hAB_supp w).mpr (Or.inr hw)); exact u.2
      obtain ⟨M1, hM1_e, _, hM1_ec⟩ := extend_piece_by_walk A (Or.inr hAs.symm) W1 hW1_p hbz_ne
        (fun w hwA hwW => by
          rcases (hW1_s w).mp hwW with rfl | rfl | rfl
          · rfl
          · exact absurd (hA_p y hwA) hpy
          · exact absurd (hA_p z hwA) hpz)
      obtain ⟨M2, hM2_e, _, hM2_ec⟩ := extend_piece_by_walk B (Or.inl hBf.symm) W2 hW2_p hbz_ne
        (fun w hwB hwW => by
          rcases (hW2_s w).mp hwW with rfl | rfl
          · rfl
          · exact absurd (hB_p z hwB) hpz)
      let LR := R.map (PathPiece.map (liftSubHom hsub) Subtype.val_injective)
      have hLR_disj_PG : Disjoint (edgeUnion LR) PG.walk.toSubgraph.edgeSet := by
        rw [huR, hPG_e, Set.disjoint_left]; rintro e ⟨e1, h1, rfl⟩ ⟨e2, h2, heq⟩
        obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp h1
        exact Set.disjoint_left.mp (hpd'.1 Q hQR) ((Sym2.map.injective Subtype.val_injective heq) ▸ h2) heQ
      have hA_sub : A.walk.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
        rw [← hPG_e, ← hAB_u]; exact Set.subset_union_left
      have hB_sub : B.walk.toSubgraph.edgeSet ⊆ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
        rw [← hPG_e, ← hAB_u]; exact Set.subset_union_right
      have hdisj_M12 : Disjoint M1.walk.toSubgraph.edgeSet M2.walk.toSubgraph.edgeSet := by
        rw [hM1_e, hM2_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
        refine ⟨⟨hAB_disj, (hsub_disj_W P.walk.toSubgraph.edgeSet).mono hA_sub (by rw [hW2_e]; exact Set.subset_union_right)⟩,
          ⟨((hsub_disj_W P.walk.toSubgraph.edgeSet).mono hB_sub (by rw [hW1_e]; exact Set.subset_union_left)).symm, hW12_disj⟩⟩
      have hdisj_M1_R : ∀ Q ∈ LR, Disjoint M1.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := fun Q hQ => by
        rw [hM1_e, Set.disjoint_union_left]
        have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
        exact ⟨(hLR_disj_PG.mono hQsub (hAB_u ▸ Set.subset_union_left)).symm,
          ((hsub_disj_W (edgeUnion R)).mono (huR ▸ hQsub) (by rw [hW1_e]; exact Set.subset_union_left)).symm⟩
      have hdisj_M2_R : ∀ Q ∈ LR, Disjoint M2.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := fun Q hQ => by
        rw [hM2_e, Set.disjoint_union_left]
        have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
        exact ⟨(hLR_disj_PG.mono hQsub (hAB_u ▸ Set.subset_union_right)).symm,
          ((hsub_disj_W (edgeUnion R)).mono (huR ▸ hQsub) (by rw [hW2_e]; exact Set.subset_union_right)).symm⟩
      refine ⟨M1 :: M2 :: LR, ⟨?_, ?_⟩, ?_, ?_, ?_, fun w hwb => ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, ?_⟩
        · rcases List.mem_cons.mp hQ with rfl | hQR
          · exact hdisj_M12
          · exact hdisj_M1_R Q hQR
        · rw [List.pairwise_cons]; exact ⟨hdisj_M2_R, hpdR⟩
      · rw [edgeUnion_cons, edgeUnion_cons, hM1_e, hM2_e, hW1_e, hW2_e, huR, hG_edges_split]
        have hU' : P.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
          have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2; rw [edgeUnion_cons] at this; exact this
        rw [← hU', Set.image_union, ← hPG_e, ← hAB_u]
        ac_rfl
      all_goals
        have hec_all : ∀ u : V, endCount (M1 :: M2 :: LR) u + (if u = b then 2 else 0) =
            (if hu : p u then endCount L' ⟨u, hu⟩ else 0) + (if u = z then 2 else 0) + (if u = b then 2 else 0) := by
          intro u
          rw [endCount_cons_eq, endCount_cons_eq, hecR u]
          have h1 := hM1_ec u; have h2 := hM2_ec u
          have hAB := hAB_ec u; simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq] at hAB
          have hP_ec : (if u = PG.fst ∨ u = PG.snd then 1 else 0) + (if hu : p u then endCount R ⟨u, hu⟩ else 0) =
              if hu : p u then endCount L' ⟨u, hu⟩ else 0 := by
            by_cases hpu : p u
            · rw [dif_pos hpu, dif_pos hpu, endCount_of_perm hperm, endCount_cons_eq]
              have hiff : (u = PG.fst ∨ u = PG.snd) ↔ (⟨u, hpu⟩ = P.fst ∨ ⟨u, hpu⟩ = P.snd) := by
                rw [hPG_f, hPG_s]; constructor <;> rintro (h | h)
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (Subtype.ext h)
                · exact Or.inl (congrArg Subtype.val h)
                · exact Or.inr (congrArg Subtype.val h)
              rw [if_congr hiff rfl rfl, add_comm]
            · rw [dif_neg hpu, dif_neg hpu]
              have hne : ¬(u = PG.fst ∨ u = PG.snd) := fun h => by
                rw [hPG_f, hPG_s] at h; rcases h with rfl | rfl; exact hpu P.fst.2; exact hpu P.snd.2
              rw [if_neg hne]
          have hzz : (if u = z then 1 else 0) + (if u = z then 1 else 0) = if u = z then 2 else 0 := by
            by_cases h : u = z <;> simp [h]
          have hbb : (if u = b then 1 else 0) + (if u = b then 1 else 0) = if u = b then 2 else 0 := by
            by_cases h : u = b <;> simp [h]
          omega
      · have h := hec_all b; rw [dif_pos b'.2, hb0, if_neg hbz_ne] at h; omega
      · have h := hec_all y; rw [dif_neg hpy, if_neg hyz_ne, if_neg hby_ne.symm] at h; omega
      · have h := hec_all z; rw [dif_neg hpz, if_pos rfl, if_neg hbz_ne.symm] at h; omega
      · have h := hec_all w.1; rw [dif_pos w.2, if_neg (fun (heq : w.1 = z) => hpz (heq ▸ w.2)), if_neg hwb] at h; omega
    · -- `endCount L' b' = 2`!
      obtain ⟨P₁, P₂, R, hperm, hP1e, hP2e⟩ := exists_two_pieces_ending_at (by omega : 2 ≤ endCount L' b')
      have hpd' : PairwiseEdgeDisj (P₁ :: P₂ :: R) := pairwiseEdgeDisj_of_perm hperm hcl'.1.1
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
      have hpd2 := hpd'.2; rw [List.pairwise_cons] at hpd2
      obtain ⟨hpdR, huR, hecR⟩ := liftSub_list_props hsub R hpd2.2
      let P1G := PathPiece.map (liftSubHom hsub) Subtype.val_injective P₁
      let P2G := PathPiece.map (liftSubHom hsub) Subtype.val_injective P₂
      obtain ⟨hP1f, hP1s, hP1eG, hP1sup⟩ := liftSub_piece_props hsub P₁
      obtain ⟨hP2f, hP2s, hP2eG, hP2sup⟩ := liftSub_piece_props hsub P₂
      have hb_P1 : b = P1G.fst ∨ b = P1G.snd := by
        rw [hP1f, hP1s]; rcases hP1e with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
      have hb_P2 : b = P2G.fst ∨ b = P2G.snd := by
        rw [hP2f, hP2s]; rcases hP2e with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
      obtain ⟨M1, hM1_e, _, hM1_ec⟩ := extend_piece_by_walk P1G hb_P1 W1 hW1_p hbz_ne
        (fun w hw1 hwW => by
          obtain ⟨u, _, rfl⟩ := (hP1sup w).mp hw1
          rcases (hW1_s u.1).mp hwW with h | h | h
          · exact h
          · exact absurd (h ▸ u.2) hpy
          · exact absurd (h ▸ u.2) hpz)
      obtain ⟨M2, hM2_e, _, hM2_ec⟩ := extend_piece_by_walk P2G hb_P2 W2 hW2_p hbz_ne
        (fun w hw2 hwW => by
          obtain ⟨u, _, rfl⟩ := (hP2sup w).mp hw2
          rcases (hW2_s u.1).mp hwW with h | h
          · exact h
          · exact absurd (h ▸ u.2) hpz)
      let LR := R.map (PathPiece.map (liftSubHom hsub) Subtype.val_injective)
      have hdisj_12G : Disjoint P1G.walk.toSubgraph.edgeSet P2G.walk.toSubgraph.edgeSet := by
        rw [hP1eG, hP2eG, Set.disjoint_left]; rintro e ⟨e1, h1, rfl⟩ ⟨e2, h2, heq⟩
        exact Set.disjoint_left.mp (hpd'.1 P₂ List.mem_cons_self) h1 ((Sym2.map.injective Subtype.val_injective heq) ▸ h2)
      have hdisj_1R : Disjoint P1G.walk.toSubgraph.edgeSet (edgeUnion LR) := by
        rw [hP1eG, huR, Set.disjoint_left]; rintro e ⟨e1, h1, rfl⟩ ⟨e2, h2, heq⟩
        obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp h2
        exact Set.disjoint_left.mp (hpd'.1 Q (List.mem_cons_of_mem _ hQR)) h1 ((Sym2.map.injective Subtype.val_injective heq) ▸ heQ)
      have hdisj_2R : Disjoint P2G.walk.toSubgraph.edgeSet (edgeUnion LR) := by
        rw [hP2eG, huR, Set.disjoint_left]; rintro e ⟨e1, h1, rfl⟩ ⟨e2, h2, heq⟩
        obtain ⟨Q, hQR, heQ⟩ := Set.mem_iUnion₂.mp h2
        exact Set.disjoint_left.mp (hpd2.1 Q hQR) h1 ((Sym2.map.injective Subtype.val_injective heq) ▸ heQ)
      refine ⟨M1 :: M2 :: LR, ⟨?_, ?_⟩, ?_, ?_, ?_, fun w hwb => ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, ?_⟩
        · rcases List.mem_cons.mp hQ with rfl | hQR
          · rw [hM1_e, hM2_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
            exact ⟨⟨hdisj_12G, (hsub_disj_W _).mono (by rw [hP1eG]) (by rw [hW2_e]; exact Set.subset_union_right)⟩,
              ⟨((hsub_disj_W _).mono (by rw [hP2eG]) (by rw [hW1_e]; exact Set.subset_union_left)).symm, hW12_disj⟩⟩
          · rw [hM1_e, Set.disjoint_union_left]
            have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
            exact ⟨hdisj_1R.mono Set.Subset.rfl hQsub,
              ((hsub_disj_W _).mono (huR ▸ hQsub) (by rw [hW1_e]; exact Set.subset_union_left)).symm⟩
        · rw [List.pairwise_cons]
          refine ⟨fun Q hQR => ?_, hpdR⟩
          rw [hM2_e, Set.disjoint_union_left]
          have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
          exact ⟨hdisj_2R.mono Set.Subset.rfl hQsub,
            ((hsub_disj_W _).mono (huR ▸ hQsub) (by rw [hW2_e]; exact Set.subset_union_right)).symm⟩
      · rw [edgeUnion_cons, edgeUnion_cons, hM1_e, hM2_e, hW1_e, hW2_e, huR, hG_edges_split]
        have hU' : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet ∪ edgeUnion R = G'.edgeSet := by
          have := (edgeUnion_of_perm hperm).symm.trans hcl'.1.2
          rw [edgeUnion_cons, edgeUnion_cons] at this; rw [Set.union_assoc]; exact this
        rw [← hU', Set.image_union, Set.image_union, ← hP1eG, ← hP2eG]
        ac_rfl
      all_goals
        have hec_all : ∀ u : V, endCount (M1 :: M2 :: LR) u + (if u = b then 2 else 0) =
            (if hu : p u then endCount L' ⟨u, hu⟩ else 0) + (if u = z then 2 else 0) := by
          intro u
          rw [endCount_cons_eq, endCount_cons_eq, hecR u]
          have h1 := hM1_ec u; have h2 := hM2_ec u
          have hP_ec : (if u = P1G.fst ∨ u = P1G.snd then 1 else 0) + (if u = P2G.fst ∨ u = P2G.snd then 1 else 0) +
              (if hu : p u then endCount R ⟨u, hu⟩ else 0) = if hu : p u then endCount L' ⟨u, hu⟩ else 0 := by
            by_cases hpu : p u
            · rw [dif_pos hpu, dif_pos hpu, endCount_of_perm hperm, endCount_cons_eq, endCount_cons_eq]
              have hiff1 : (u = P1G.fst ∨ u = P1G.snd) ↔ (⟨u, hpu⟩ = P₁.fst ∨ ⟨u, hpu⟩ = P₁.snd) := by
                rw [hP1f, hP1s]; constructor <;> rintro (h | h)
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (Subtype.ext h)
                · exact Or.inl (congrArg Subtype.val h)
                · exact Or.inr (congrArg Subtype.val h)
              have hiff2 : (u = P2G.fst ∨ u = P2G.snd) ↔ (⟨u, hpu⟩ = P₂.fst ∨ ⟨u, hpu⟩ = P₂.snd) := by
                rw [hP2f, hP2s]; constructor <;> rintro (h | h)
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (Subtype.ext h)
                · exact Or.inl (congrArg Subtype.val h)
                · exact Or.inr (congrArg Subtype.val h)
              rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]; omega
            · rw [dif_neg hpu, dif_neg hpu]
              have hne1 : ¬(u = P1G.fst ∨ u = P1G.snd) := fun h => by
                rw [hP1f, hP1s] at h; rcases h with rfl | rfl; exact hpu P₁.fst.2; exact hpu P₁.snd.2
              have hne2 : ¬(u = P2G.fst ∨ u = P2G.snd) := fun h => by
                rw [hP2f, hP2s] at h; rcases h with rfl | rfl; exact hpu P₂.fst.2; exact hpu P₂.snd.2
              rw [if_neg hne1, if_neg hne2]
          have hzz : (if u = z then 1 else 0) + (if u = z then 1 else 0) = if u = z then 2 else 0 := by
            by_cases h : u = z <;> simp [h]
          have hbb : (if u = b then 1 else 0) + (if u = b then 1 else 0) = if u = b then 2 else 0 := by
            by_cases h : u = b <;> simp [h]
          omega
      · have h := hec_all b; rw [dif_pos b'.2, hb2, if_neg hbz_ne, if_pos rfl] at h; omega
      · have h := hec_all y; rw [dif_neg hpy, if_neg hyz_ne, if_neg hby_ne.symm] at h; omega
      · have h := hec_all z; rw [dif_neg hpz, if_pos rfl, if_neg hbz_ne.symm] at h; omega
      · have h := hec_all w.1; rw [dif_pos w.2, if_neg (fun (heq : w.1 = z) => hpz (heq ▸ w.2)), if_neg hwb] at h; omega
  obtain ⟨L, hL, hb0, hy0, hz2, hother⟩ := hex_L
  refine ⟨L, ⟨hL, ?_, ?_⟩, ?_⟩
  · intro w hodd
    have hwa : w ≠ a := fun h => by rw [h, hda] at hodd; exact absurd hodd (by decide)
    have hwc : w ≠ c := fun h => by rw [h, hdc] at hodd; exact absurd hodd (by decide)
    have hwb : w ≠ b := fun h => by rw [h, hdb] at hodd; exact absurd hodd (by decide)
    rw [hother ⟨w, hwa, hwc⟩ hwb]
    have hd' := hdeg' ⟨w, hwa, hwc⟩; rw [if_neg hwb] at hd'
    exact hcl'.2.1 ⟨w, hwa, hwc⟩ (hd' ▸ hodd)
  · intro w hev
    by_cases hwb : w = b; · rw [hwb, hb0]; exact Or.inl rfl
    by_cases hwy : w = y; · rw [hwy, hy0]; exact Or.inl rfl
    by_cases hwz : w = z; · rw [hwz, hz2]; exact Or.inr rfl
    have hpw : p w := by
      rcases hzy_cases with ⟨hz, hy⟩ | ⟨hz, hy⟩
      · exact ⟨hz ▸ hwz, hy ▸ hwy⟩
      · exact ⟨hy ▸ hwy, hz ▸ hwz⟩
    rw [hother ⟨w, hpw⟩ hwb]
    have hd' := hdeg' ⟨w, hpw⟩; rw [if_neg hwb] at hd'
    exact hcl'.2.2 ⟨w, hpw⟩ (hd' ▸ hev)
  · -- Budget: `B₀ ∩ S_G ⊆ (B₀' ∩ S').image Subtype.val ∪ {z}` (and `z ∈ B₀ → {a, c} ⊆ B₀`)!
    have hB0_card : B₀.card = B₀'.card + (if a ∈ B₀ then 1 else 0) + (if c ∈ B₀ then 1 else 0) := by
      have himg : B₀'.image Subtype.val = (B₀.erase a).erase c := by
        ext w; simp only [B₀', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨⟨x, hxa, hxc⟩, hxB, rfl⟩; exact ⟨hxc, hxa, hxB⟩
        · rintro ⟨hwc, hwa, hwB⟩; exact ⟨⟨w, hwa, hwc⟩, hwB, rfl⟩
      have h1 : B₀'.card = ((B₀.erase a).erase c).card := by
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      rw [h1]
      by_cases haB : a ∈ B₀ <;> by_cases hcB : c ∈ B₀
      · have hc_in : c ∈ B₀.erase a := Finset.mem_erase.mpr ⟨hac_ne.symm, hcB⟩
        rw [Finset.card_erase_of_mem hc_in, Finset.card_erase_of_mem haB, if_pos haB, if_pos hcB]
        have := Finset.card_pos.mpr ⟨a, haB⟩
        have hge2 : 2 ≤ B₀.card := by
          have hsub2 : ({a, c} : Finset V) ⊆ B₀ := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub2; rw [Finset.card_pair hac_ne] at this; exact this
        omega
      · have hc_n : c ∉ B₀.erase a := fun h => hcB (Finset.mem_erase.mp h).2
        rw [Finset.erase_eq_of_notMem hc_n, Finset.card_erase_of_mem haB, if_pos haB, if_neg hcB]
        have := Finset.card_pos.mpr ⟨a, haB⟩; omega
      · rw [Finset.erase_eq_of_notMem haB, Finset.card_erase_of_mem hcB, if_neg haB, if_pos hcB]
        have := Finset.card_pos.mpr ⟨c, hcB⟩; omega
      · rw [Finset.erase_eq_of_notMem haB, Finset.erase_eq_of_notMem hcB, if_neg haB, if_neg hcB]; omega
    have hS_sub : (B₀ ∩ evenSupport G L).erase z ⊆ (B₀' ∩ evenSupport G' L').image Subtype.val := by
      intro w hw
      obtain ⟨hwz, hwI⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwB, hwS⟩ := Finset.mem_inter.mp hwI
      have hwb : w ≠ b := fun h => by have := (mem_evenSupport.mp hwS).2; rw [h, hb0] at this; omega
      have hwy : w ≠ y := fun h => by have := (mem_evenSupport.mp hwS).2; rw [h, hy0] at this; omega
      have hpw : p w := by
        rcases hzy_cases with ⟨hz, hy⟩ | ⟨hz, hy⟩
        · exact ⟨hz ▸ hwz, hy ▸ hwy⟩
        · exact ⟨hy ▸ hwy, hz ▸ hwz⟩
      have hd' := hdeg' ⟨w, hpw⟩; rw [if_neg hwb] at hd'
      refine Finset.mem_image.mpr ⟨⟨w, hpw⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩,
        mem_evenSupport.mpr ⟨hd'.symm ▸ (mem_evenSupport.mp hwS).1, (hother ⟨w, hpw⟩ hwb).symm.trans (mem_evenSupport.mp hwS).2⟩⟩, rfl⟩
    have h1 := Finset.card_le_card hS_sub
    have h2 := Finset.card_image_le (f := Subtype.val) (s := B₀' ∩ evenSupport G' L')
    by_cases hz_in : z ∈ B₀ ∩ evenSupport G L
    · have hzB : z ∈ B₀ := (Finset.mem_inter.mp hz_in).1
      have hacB : a ∈ B₀ ∧ c ∈ B₀ := by
        by_cases haB : a ∈ B₀
        · by_cases hcB : c ∈ B₀
          · exact ⟨haB, hcB⟩
          · exfalso; have hzc : z = c := by dsimp [z]; rw [if_neg (not_not.mpr haB), if_pos hcB]
            exact hcB (hzc ▸ hzB)
        · exfalso; have hza : z = a := by dsimp [z]; rw [if_pos haB]
          exact haB (hza ▸ hzB)
      rw [Finset.card_erase_of_mem hz_in] at h1
      rw [if_pos hacB.1, if_pos hacB.2] at hB0_card; omega
    · rw [Finset.erase_eq_of_notMem hz_in] at h1; omega

/-- **Universal Two-Tail Surgery (`two_tail_surgery`):**
Given edge-disjoint `LR`, `wA : pA ⇝ x₁`, `wB : y₁ ⇝ pB`, and two edge-disjoint tails
`T1 : x₁ ⇝ a`, `T2 : y₁ ⇝ a` disjoint from the old edges and meeting `wA`/`wB` only at `x₁`/`y₁`,
returns `IsPathListDecomp G (M1 :: M2 :: LR)` with exact endpoint counts! -/
lemma two_tail_surgery {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {LR : List (PathPiece G)} (hpd : PairwiseEdgeDisj LR)
    {pA pB x₁ y₁ a : V}
    {wA : G.Walk pA x₁} (hwA : wA.IsPath)
    {wB : G.Walk y₁ pB} (hwB : wB.IsPath)
    (hdisj_AB : Disjoint wA.toSubgraph.edgeSet wB.toSubgraph.edgeSet)
    (hdisj_RA : Disjoint (edgeUnion LR) wA.toSubgraph.edgeSet)
    (hdisj_RB : Disjoint (edgeUnion LR) wB.toSubgraph.edgeSet)
    {T1 : G.Walk x₁ a} (hT1 : T1.IsPath) (hx1a : x₁ ≠ a)
    {T2 : G.Walk y₁ a} (hT2 : T2.IsPath) (hy1a : y₁ ≠ a)
    (hint1 : ∀ z, z ∈ wA.support → z ∈ T1.support → z = x₁)
    (hint2 : ∀ z, z ∈ wB.support → z ∈ T2.support → z = y₁)
    (hdisj_T12 : Disjoint T1.toSubgraph.edgeSet T2.toSubgraph.edgeSet)
    (hdisj_T1_old : Disjoint T1.toSubgraph.edgeSet (edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet))
    (hdisj_T2_old : Disjoint T2.toSubgraph.edgeSet (edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet))
    (hcover : edgeUnion LR ∪ wA.toSubgraph.edgeSet ∪ wB.toSubgraph.edgeSet ∪ T1.toSubgraph.edgeSet ∪ T2.toSubgraph.edgeSet = G.edgeSet)
    (hpA_ne_a : pA ≠ a) (hpB_ne_a : pB ≠ a) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      ∀ z : V, endCount L z =
        endCount LR z + (if z = pA then 1 else 0) + (if z = pB then 1 else 0) + (if z = a then 2 else 0) := by
  obtain ⟨M1, hM1f, hM1s, hM1e, _⟩ := walk_append_tail wA hwA T1 hT1 hx1a hint1
  have hwB_rev_p : wB.reverse.IsPath := hwB.reverse
  have hwB_rev_e : wB.reverse.toSubgraph.edgeSet = wB.toSubgraph.edgeSet := by
    ext e; simp
  obtain ⟨M2, hM2f, hM2s, hM2e, _⟩ := walk_append_tail wB.reverse hwB_rev_p T2 hT2 hy1a
    (fun z hz1 hz2 => hint2 z (by simpa [Walk.support_reverse] using hz1) hz2)
  rw [hwB_rev_e] at hM2e
  have hdisj_M12 : Disjoint M1.walk.toSubgraph.edgeSet M2.walk.toSubgraph.edgeSet := by
    rw [hM1e, hM2e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hdisj_AB, (hdisj_T2_old.mono Set.Subset.rfl (Set.subset_union_left.trans' Set.subset_union_right)).symm⟩,
      ⟨hdisj_T1_old.mono Set.Subset.rfl Set.subset_union_right, hdisj_T12⟩⟩
  have hdisj_M1R : ∀ Q ∈ LR, Disjoint M1.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := fun Q hQ => by
    have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
    rw [hM1e, Set.disjoint_union_left]
    exact ⟨(hdisj_RA.mono hQsub Set.Subset.rfl).symm,
      hdisj_T1_old.mono Set.Subset.rfl (hQsub.trans (Set.subset_union_left.trans Set.subset_union_left))⟩
  have hdisj_M2R : ∀ Q ∈ LR, Disjoint M2.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := fun Q hQ => by
    have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LR := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
    rw [hM2e, Set.disjoint_union_left]
    exact ⟨(hdisj_RB.mono hQsub Set.Subset.rfl).symm,
      hdisj_T2_old.mono Set.Subset.rfl (hQsub.trans (Set.subset_union_left.trans Set.subset_union_left))⟩
  refine ⟨M1 :: M2 :: LR, ⟨?_, ?_⟩, fun z => ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => ?_, ?_⟩
    · rcases List.mem_cons.mp hQ with rfl | hQR
      · exact hdisj_M12
      · exact hdisj_M1R Q hQR
    · rw [List.pairwise_cons]; exact ⟨hdisj_M2R, hpd⟩
  · rw [edgeUnion_cons, edgeUnion_cons, hM1e, hM2e, ← hcover]
    ac_rfl
  · rw [endCount_cons_eq, endCount_cons_eq, hM1f, hM1s, hM2f, hM2s]
    have h1 : (if z = pA ∨ z = a then (1 : ℕ) else 0) = (if z = pA then 1 else 0) + (if z = a then 1 else 0) := by
      by_cases hA : z = pA
      · subst hA; simp [hpA_ne_a]
      · by_cases ha : z = a <;> simp [hA, ha, hpA_ne_a.symm]
    have h2 : (if z = pB ∨ z = a then (1 : ℕ) else 0) = (if z = pB then 1 else 0) + (if z = a then 1 else 0) := by
      by_cases hB : z = pB
      · subst hB; simp [hpB_ne_a]
      · by_cases ha : z = a <;> simp [hB, ha, hpB_ne_a.symm]
    have ha2 : (if z = a then (1 : ℕ) else 0) + (if z = a then 1 else 0) = if z = a then 2 else 0 := by
      by_cases ha : z = a <;> simp [ha]
    omega

end Erdos583.C1HCC5
