import C5R2H1BridgeBase2

/-! Prototype for Section 4.6 of `c5_r2_h1_bridge.lean` (Component Assembly & `K₅ - e` Detachments). -/

namespace Erdos583.C5R2H1Bridge

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C5HalfCleanCore
open scoped Classical

/- ### 4.6 Component Assembly with Custom Per-Component Clean Lists -/

/-- Generalized component assembly: given an arbitrary clean decomposition `L_of c` on each
connected component `c` of `G` meeting its component budget, produces a clean decomposition `L`
of `G` preserving `endCount`, containing `liftInduce P` for every `P ∈ L_of c`, and meeting the
global `B₀` budget! -/
lemma c4_assemble_from_lists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₀ : Finset V) (_hB₀ : ∀ v ∈ B₀, Even (G.degree v))
    (L_of : ∀ c : G.ConnectedComponent,
      List (PathPiece (G.induce {x : V | G.connectedComponentMk x = c})))
    (hL_clean : ∀ c : G.ConnectedComponent,
      IsCleanDecomp (G.induce {x : V | G.connectedComponentMk x = c}) (L_of c))
    (hL_bud : ∀ c : G.ConnectedComponent,
      let S_of := {x : V | G.connectedComponentMk x = c}
      let H_of := G.induce S_of
      let B₀_of : Finset S_of := Finset.univ.filter (fun x : S_of => x.1 ∈ B₀)
      2 * (B₀_of ∩ evenSupport H_of (L_of c)).card ≤
        B₀_of.card + (if IsExcFull H_of B₀_of then 1 else 0)) :
    let S_of (c : G.ConnectedComponent) : Set V := {x | G.connectedComponentMk x = c}
    let H_of (c : G.ConnectedComponent) := G.induce (S_of c)
    let B₀_of (c : G.ConnectedComponent) : Finset (S_of c) :=
      Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀)
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      (∀ (c : G.ConnectedComponent) (x : S_of c), endCount L x.1 = endCount (L_of c) x) ∧
      (∀ (c : G.ConnectedComponent) (P : PathPiece (H_of c)), P ∈ L_of c → liftInduce P ∈ L) ∧
      2 * (B₀ ∩ evenSupport G L).card ≤
        B₀.card + (Finset.univ.filter (fun c : G.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card := by
  classical
  let S_of (c : G.ConnectedComponent) : Set V := {x | G.connectedComponentMk x = c}
  let H_of (c : G.ConnectedComponent) := G.induce (S_of c)
  let B₀_of (c : G.ConnectedComponent) : Finset (S_of c) :=
    Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀)
  let cs : List G.ConnectedComponent := Finset.univ.toList
  have hnd : cs.Nodup := Finset.nodup_toList Finset.univ
  have hcomb := combine_component_lists cs hnd L_of (fun c _ => (hL_clean c).1.1)
  let L : List (PathPiece G) := (cs.map (fun c => (L_of c).map liftInduce)).flatten
  have hL_dec : IsPathListDecomp G L := by
    refine ⟨hcomb.2.1, ?_⟩
    rw [hcomb.2.2]
    ext e; simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, _, e', he', rfl⟩
      rw [(hL_clean c).1.2] at he'
      induction e' using Sym2.ind with | _ x y => exact he'
    · intro heG
      induction e using Sym2.ind with | _ x y =>
      let c := G.connectedComponentMk x
      have hyc : G.connectedComponentMk y = c := (ConnectedComponent.sound heG.reachable).symm
      refine ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), s(⟨x, rfl⟩, ⟨y, hyc⟩), ?_, by simp [Sym2.map_mk]⟩
      rw [(hL_clean c).1.2]; exact heG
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
      intro ds hds; induction ds with
      | nil => simp [endCount]
      | cons d ds' ih =>
        have hnd' := List.nodup_cons.mp hds
        rw [List.map_cons, List.flatten_cons, endCount_append, hmap_ec d, ih hnd'.2]
        by_cases hdc : d = c
        · subst hdc; simp [hnd'.1]
        · simp [hdc, Ne.symm hdc]
    rw [hflat_ec cs hnd, if_pos (Finset.mem_toList.mpr (Finset.mem_univ c))]
  have hcl : IsCleanDecomp G L := by
    refine ⟨hL_dec, ?_, ?_⟩
    · intro x hx
      let c := G.connectedComponentMk x
      rw [hend_eq c ⟨x, rfl⟩]
      exact (hL_clean c).2.1 ⟨x, rfl⟩ (by rw [degree_induce_component c ⟨x, rfl⟩]; exact hx)
    · intro x hx
      let c := G.connectedComponentMk x
      rw [hend_eq c ⟨x, rfl⟩]
      exact (hL_clean c).2.2 ⟨x, rfl⟩ (by rw [degree_induce_component c ⟨x, rfl⟩]; exact hx)
  have hmem : ∀ (c : G.ConnectedComponent) (P : PathPiece (H_of c)), P ∈ L_of c → liftInduce P ∈ L := by
    intro c P hP
    rw [List.mem_flatten]
    exact ⟨(L_of c).map liftInduce, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩,
      List.mem_map.mpr ⟨P, hP, rfl⟩⟩
  have hbud : 2 * (B₀ ∩ evenSupport G L).card ≤
      B₀.card + (Finset.univ.filter (fun c : G.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card := by
    have hcard_split : ∀ (A : Finset V), A.card =
        ∑ c : G.ConnectedComponent, (Finset.univ.filter (fun x : S_of c => x.1 ∈ A)).card := by
      intro A
      have hbi : A = Finset.univ.biUnion (fun c : G.ConnectedComponent =>
          (Finset.univ.filter (fun x : S_of c => x.1 ∈ A)).image Subtype.val) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter, Subtype.exists]
        exact ⟨fun hv => ⟨G.connectedComponentMk v, v, rfl, hv, rfl⟩, fun ⟨_, _, _, hv, h⟩ => h ▸ hv⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => Finset.card_image_of_injective _ Subtype.val_injective
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x₂, _, hx⟩
        exact hne (x₁.2.symm.trans (by rw [← hx]; exact x₂.2))
    have hB0_sum : B₀.card = ∑ c : G.ConnectedComponent, (B₀_of c).card := hcard_split B₀
    have hS_sum : (B₀ ∩ evenSupport G L).card =
        ∑ c : G.ConnectedComponent, (B₀_of c ∩ evenSupport (H_of c) (L_of c)).card := by
      rw [hcard_split (B₀ ∩ evenSupport G L)]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext x
      simp only [B₀_of, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, mem_evenSupport]
      rw [degree_induce_component c x, hend_eq c x]
    rw [hB0_sum, hS_sum, Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => hL_bud c
  exact ⟨L, hcl, hend_eq, hmem, hbud⟩

/- ### 4.7 Universal Connectedness & Deg-2 Cut-Vertex Splitting Primitives -/

/-- If `G` is connected, `u, v ∉ S`, `G.Adj u v`, and every crossing edge between `S` and `Sᶜ`
has its `Sᶜ`-endpoint in `{u, v}`, then `G.induce Sᶜ` is connected! -/
lemma connected_induce_compl_of_attach_uv {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) {u v : V} (hu : u ∉ S) (_hv : v ∉ S) (huv : G.Adj u v)
    (hcross : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → b = u ∨ b = v) :
    (G.induce Sᶜ).Connected := by
  let R := G.induce Sᶜ
  have hreach_uv : ∀ a b : (Sᶜ : Set V), (a.1 = u ∨ a.1 = v) → (b.1 = u ∨ b.1 = v) → R.Reachable a b := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [show a = b from Subtype.ext (ha.trans hb.symm)]
    · exact (show R.Adj a b by change G.Adj a.1 b.1; rw [ha, hb]; exact huv).reachable
    · exact (show R.Adj a b by change G.Adj a.1 b.1; rw [ha, hb]; exact huv.symm).reachable
    · rw [show a = b from Subtype.ext (ha.trans hb.symm)]
  -- Strong induction on walk length in `G`:
  have hwalk : ∀ (k : ℕ) {a b : V} (w : G.Walk a b), w.length ≤ k →
      (ha : a ∉ S) → (hb : b ∉ S) → R.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro k; induction k with
    | zero =>
      intro a b w hlen ha hb
      cases w with
      | nil => exact Reachable.refl _
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a b w hlen ha hb
      cases w with
      | nil => exact Reachable.refl _
      | @cons a x b hax w' =>
        simp only [Walk.length_cons] at hlen
        by_cases hx : x ∈ S
        · -- `a ∉ S, x ∈ S, G.Adj a x` ⇒ `a ∈ {u, v}`!
          have ha_uv : a = u ∨ a = v := hcross x a hax.symm hx ha
          -- Find the FIRST step of `w'` exiting `S` into `Sᶜ`!
          have hexit : ∀ {p q : V} (wp : G.Walk p q), p ∈ S → q ∉ S →
              ∃ c : V, ∃ hc : c ∉ S, (c = u ∨ c = v) ∧ ∃ ws : G.Walk c q, ws.length ≤ wp.length := by
            intro p q wp; induction wp with
            | nil => intro hp hq; exact absurd hp hq
            | @cons p y q hpy wp' ihp =>
              intro hp hq
              by_cases hy : y ∈ S
              · obtain ⟨c, hc, hc_uv, ws, hws⟩ := ihp hy hq
                exact ⟨c, hc, hc_uv, ws, by simp; omega⟩
              · exact ⟨y, hy, hcross p y hpy hp hy, wp', by simp⟩
          obtain ⟨c, hc, hc_uv, ws, hws⟩ := hexit w' hx hb
          exact (hreach_uv ⟨a, ha⟩ ⟨c, hc⟩ ha_uv hc_uv).trans (ih ws (by omega) hc hb)
        · exact (show R.Adj ⟨a, ha⟩ ⟨x, hx⟩ from hax).reachable.trans (ih w' (by omega) hx hb)
  have : Nonempty (Sᶜ : Set V) := ⟨⟨u, hu⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨w⟩ := hconn x.1 y.1
  exact hwalk w.length w le_rfl x.2 y.2

/-- Given a clean decomposition `L` of `R` and a vertex `u` with `R.degree u = 2` (so `u` has
some neighbor `v` and `endCount L u ∈ {0, 2}`), produce `Q₁, Q₂ : PathPiece R` and `L_rest` such
that `PairwiseEdgeDisj (Q₁ :: Q₂ :: L_rest)`, `edgeUnion (Q₁ :: Q₂ :: L_rest) = R.edgeSet`,
both `Q₁, Q₂` end at `u`, `endCount L_rest u = 0`, and `∀ z ≠ u, endCount (Q₁ :: Q₂ :: L_rest) z = endCount L z`! -/
lemma cut_vertex_deg2_split {V : Type*} [Fintype V] [DecidableEq V]
    {R : SimpleGraph V} [DecidableRel R.Adj]
    {L : List (PathPiece R)} (hcl : IsCleanDecomp R L)
    {u v : V} (huv : R.Adj u v) (hdu : R.degree u = 2) :
    ∃ (Q₁ Q₂ : PathPiece R) (L_rest : List (PathPiece R)),
      PairwiseEdgeDisj (Q₁ :: Q₂ :: L_rest) ∧
      edgeUnion (Q₁ :: Q₂ :: L_rest) = R.edgeSet ∧
      (Q₁.fst = u ∨ Q₁.snd = u) ∧ (Q₂.fst = u ∨ Q₂.snd = u) ∧
      endCount L_rest u = 0 ∧
      (∀ z : V, z ≠ u → endCount (Q₁ :: Q₂ :: L_rest) z = endCount L z) := by
  classical
  have hu_ev : Even (R.degree u) := by rw [hdu]; exact ⟨1, rfl⟩
  rcases hcl.2.2 u hu_ev with hu0 | hu2
  · -- `endCount L u = 0`: find the piece `Q ∈ L` containing edge `s(u, v)` and split `Q` at `u`!
    have huv_in : s(u, v) ∈ edgeUnion L := by rw [hcl.1.2]; exact huv
    rcases Set.mem_iUnion₂.mp huv_in with ⟨Q, hQ_mem, hQ_uv⟩
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hQ_mem
    let L_rest := A ++ B
    have hperm : (A ++ Q :: B).Perm (Q :: L_rest) := List.perm_middle
    have hdisj_Q : PairwiseEdgeDisj (Q :: L_rest) := perm_pairwiseEdgeDisj hperm hcl.1.1
    have hQ_disj_rest := (List.pairwise_cons.mp hdisj_Q).1
    have hdisj_rest := (List.pairwise_cons.mp hdisj_Q).2
    have hun_Q : edgeUnion (A ++ Q :: B) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest := by
      rw [perm_edgeUnion hperm, edgeUnion_cons]
    have hec_Q : ∀ z, endCount (A ++ Q :: B) z = endCount [Q] z + endCount L_rest z := fun z => by
      rw [perm_endCount hperm z, endCount_cons_add, endCount_singleton_eq]
    have hu_not_ends : Q.fst ≠ u ∧ Q.snd ≠ u := by
      have h := hec_Q u; rw [hu0, endCount_singleton_eq] at h
      constructor <;> (intro heq; simp [heq] at h; omega)
    have hrest_u0 : endCount L_rest u = 0 := by have h := hec_Q u; rw [hu0] at h; omega
    have hu_supp : u ∈ Q.walk.support := by
      have he : s(u, v) ∈ Q.walk.edges := (Walk.mem_edges_toSubgraph _).mp hQ_uv
      exact Walk.fst_mem_support_of_mem_edges Q.walk he
    let w1 : R.Walk Q.fst u := Q.walk.takeUntil u hu_supp
    let w2 : R.Walk u Q.snd := Q.walk.dropUntil u hu_supp
    have hspec : w1.append w2 = Q.walk := Walk.take_spec Q.walk hu_supp
    have hw1_path : w1.IsPath := Q.isPath.takeUntil hu_supp
    have hw2_path : w2.IsPath := Q.isPath.dropUntil hu_supp
    let Q₁ : PathPiece R := ⟨Q.fst, u, w1, hw1_path, hu_not_ends.1⟩
    let Q₂ : PathPiece R := ⟨u, Q.snd, w2, hw2_path, hu_not_ends.2.symm⟩
    have hQ_edges_eq : Q.walk.toSubgraph.edgeSet = Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet := by
      ext e; simp only [Q₁, Q₂, Walk.mem_edges_toSubgraph, Set.mem_union]
      rw [← hspec, Walk.edges_append, List.mem_append]
    have hQ12_disj : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e he1 he2
      have hnd : (w1.edges ++ w2.edges).Nodup := by
        rw [← Walk.edges_append, hspec]; exact Q.isPath.edges_nodup
      rw [List.nodup_append] at hnd
      exact hnd.2.2 e ((Walk.mem_edges_toSubgraph _).mp he1) e ((Walk.mem_edges_toSubgraph _).mp he2) rfl
    refine ⟨Q₁, Q₂, L_rest, ?_, ?_, Or.inr rfl, Or.inl rfl, hrest_u0, ?_⟩
    · refine List.Pairwise.cons (fun P hP => ?_) (List.Pairwise.cons (fun P hP => ?_) hdisj_rest)
      · rcases List.mem_cons.mp hP with rfl | hP'
        · exact hQ12_disj
        · exact (hQ_disj_rest P hP').mono_left (by rw [hQ_edges_eq]; exact Set.subset_union_left)
      · exact (hQ_disj_rest P hP).mono_left (by rw [hQ_edges_eq]; exact Set.subset_union_right)
    · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, ← hQ_edges_eq, ← hun_Q, hcl.1.2]
    · intro z hzu
      rw [endCount_cons_add, endCount_cons_add, hec_Q z, endCount_singleton_eq]
      simp only [Q₁, Q₂, if_neg hzu.symm]; omega
  · -- `endCount L u = 2`: extract two distinct pieces `Q₁, Q₂` ending at `u`!
    obtain ⟨Q₁, L1, hQ1_end, hperm1⟩ := extract_piece_ending_at (by omega : 0 < endCount L u)
    have hQ1_ec : endCount [Q₁] u = 1 := by
      rw [endCount_singleton_eq]
      rcases hQ1_end with h1 | h2
      · rw [if_pos h1, if_neg (h1 ▸ Q₁.ne_ends.symm)]
      · rw [if_neg (h2 ▸ Q₁.ne_ends), if_pos h2]
    have hL1_ec : endCount L1 u = 1 := by
      have h := perm_endCount hperm1 u; rw [endCount_cons_add] at h
      have := endCount_singleton_eq Q₁ u; omega
    obtain ⟨Q₂, L_rest, hQ2_end, hperm2⟩ := extract_piece_ending_at (by omega : 0 < endCount L1 u)
    have hQ2_ec : endCount [Q₂] u = 1 := by
      rw [endCount_singleton_eq]
      rcases hQ2_end with h1 | h2
      · rw [if_pos h1, if_neg (h1 ▸ Q₂.ne_ends.symm)]
      · rw [if_neg (h2 ▸ Q₂.ne_ends), if_pos h2]
    have hperm : L.Perm (Q₁ :: Q₂ :: L_rest) := hperm1.trans (hperm2.cons Q₁)
    have hrest_u0 : endCount L_rest u = 0 := by
      have h := perm_endCount hperm2 u; rw [endCount_cons_add] at h
      have := endCount_singleton_eq Q₂ u; omega
    refine ⟨Q₁, Q₂, L_rest, perm_pairwiseEdgeDisj hperm hcl.1.1,
      (perm_edgeUnion hperm).symm.trans hcl.1.2, hQ1_end, hQ2_end, hrest_u0,
      fun z _ => (perm_endCount hperm z).symm⟩

/- ### 4.8 Direct 1-Shot `K₅ - e` Detachment Lemmas (Type 4 — ZERO `HasC5_444` Needed!) -/

/-- Explicit 3-path decomposition of `K₅ - e` (missing `a₀ - b₀`) with edge `x - a₀` subdivided
by `u`: `P₁ = u-x-y-z-b₀`, `P₂ = u-a₀-y`, `P₃ = a₀-z-x-b₀-y`. Hits ONLY ONE even vertex (`y`)! -/
private lemma k5e_subdiv_3paths_xa {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Set V} {u x y z a₀ b₀ : V}
    (hS : ∀ p : V, p ∈ S ↔ p = x ∨ p = y ∨ p = z ∨ p = a₀ ∨ p = b₀)
    (hu : u ∉ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxa : x ≠ a₀) (hxb : x ≠ b₀) (hya : y ≠ a₀) (hyb : y ≠ b₀)
    (hza : z ≠ a₀) (hzb : z ≠ b₀) (hab : a₀ ≠ b₀)
    (hux : G.Adj u x) (hua : G.Adj u a₀)
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → q = u ∧ (p = x ∨ p = a₀))
    (hreal : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q → (G.Adj p q ↔ s(p, q) ≠ s(a₀, b₀) ∧ s(p, q) ≠ s(x, a₀))) :
    ∃ (P₁ P₂ P₃ : PathPiece G),
      PairwiseEdgeDisj [P₁, P₂, P₃] ∧
      edgeUnion [P₁, P₂, P₃] = {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} ∧
      (∀ P ∈ [P₁, P₂, P₃], ∀ p ∈ P.walk.support, p ∈ S ∨ p = u) ∧
      (P₁.fst = u ∨ P₁.snd = u) ∧ (P₂.fst = u ∨ P₂.snd = u) ∧
      endCount [P₁, P₂, P₃] u = 2 ∧
      (∀ p ∈ S, endCount [P₁, P₂, P₃] p =
        if p = a₀ ∨ p = b₀ then 1 else if p = y then 2 else 0) := by
  have hxS : x ∈ S := (hS x).mpr (Or.inl rfl)
  have hyS : y ∈ S := (hS y).mpr (Or.inr (Or.inl rfl))
  have hzS : z ∈ S := (hS z).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have haS : a₀ ∈ S := (hS a₀).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hbS : b₀ ∈ S := (hS b₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hxu : x ≠ u := fun h => hu (h ▸ hxS)
  have hyu : y ≠ u := fun h => hu (h ▸ hyS)
  have hzu : z ≠ u := fun h => hu (h ▸ hzS)
  have hau : a₀ ≠ u := fun h => hu (h ▸ haS)
  have hbu : b₀ ≠ u := fun h => hu (h ▸ hbS)
  have hnp : ∀ p q r s : V, (p ≠ r ∧ p ≠ s) ∨ (q ≠ r ∧ q ≠ s) → s(p, q) ≠ s(r, s) := by
    intro p q r s h heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
  have e_xy : G.Adj x y := (hreal x y hxS hyS hxy).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hxa, hxb⟩), hnp _ _ _ _ (Or.inr ⟨hxy.symm, hya⟩)⟩
  have e_yz : G.Adj y z := (hreal y z hyS hzS hyz).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hya, hyb⟩), hnp _ _ _ _ (Or.inl ⟨hxy.symm, hya⟩)⟩
  have e_zb : G.Adj z b₀ := (hreal z b₀ hzS hbS hzb).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hza, hzb⟩), hnp _ _ _ _ (Or.inl ⟨hxz.symm, hza⟩)⟩
  have e_ay : G.Adj a₀ y := (hreal a₀ y haS hyS hya.symm).mpr ⟨hnp _ _ _ _ (Or.inr ⟨hya, hyb⟩), hnp _ _ _ _ (Or.inr ⟨hxy.symm, hya⟩)⟩
  have e_az : G.Adj a₀ z := (hreal a₀ z haS hzS hza.symm).mpr ⟨hnp _ _ _ _ (Or.inr ⟨hza, hzb⟩), hnp _ _ _ _ (Or.inr ⟨hxz.symm, hza⟩)⟩
  have e_zx : G.Adj z x := (hreal z x hzS hxS hxz.symm).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hza, hzb⟩), hnp _ _ _ _ (Or.inl ⟨hxz.symm, hza⟩)⟩
  have e_xb : G.Adj x b₀ := (hreal x b₀ hxS hbS hxb).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hxa, hxb⟩), hnp _ _ _ _ (Or.inr ⟨hxb.symm, hab.symm⟩)⟩
  have e_by : G.Adj b₀ y := (hreal b₀ y hbS hyS hyb.symm).mpr ⟨hnp _ _ _ _ (Or.inr ⟨hya, hyb⟩), hnp _ _ _ _ (Or.inl ⟨hxb.symm, hab.symm⟩)⟩
  let w1 : G.Walk u b₀ := Walk.cons hux (Walk.cons e_xy (Walk.cons e_yz (Walk.cons e_zb Walk.nil)))
  let w2 : G.Walk u y := Walk.cons hua (Walk.cons e_ay Walk.nil)
  let w3 : G.Walk a₀ y := Walk.cons e_az (Walk.cons e_zx (Walk.cons e_xb (Walk.cons e_by Walk.nil)))
  have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hxu.symm, hyu.symm, hzu.symm, hbu.symm, hxy, hxz, hxb, hyz, hyb, hzb]
  have hp2 : w2.IsPath := by rw [Walk.isPath_def]; simp [w2, hau.symm, hyu.symm, hya.symm]
  have hp3 : w3.IsPath := by rw [Walk.isPath_def]; simp [w3, hza.symm, hxa.symm, hab, hya.symm, hxz.symm, hzb, hyz.symm, hxb, hxy, hyb.symm]
  let P₁ : PathPiece G := ⟨u, b₀, w1, hp1, hbu.symm⟩
  let P₂ : PathPiece G := ⟨u, y, w2, hp2, hyu.symm⟩
  let P₃ : PathPiece G := ⟨a₀, y, w3, hp3, hya.symm⟩
  have hE1 : P₁.walk.toSubgraph.edgeSet = {s(u, x), s(x, y), s(y, z), s(z, b₀)} := by ext e; simp [P₁, w1]; tauto
  have hE2 : P₂.walk.toSubgraph.edgeSet = {s(u, a₀), s(a₀, y)} := by ext e; simp [P₂, w2]; tauto
  have hE3 : P₃.walk.toSubgraph.edgeSet = {s(a₀, z), s(z, x), s(x, b₀), s(b₀, y)} := by ext e; simp [P₃, w3]; tauto
  have hdisj : PairwiseEdgeDisj [P₁, P₂, P₃] := by
    have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
      rw [hE1, hE2, Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl) (h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    have h13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE1, hE3, Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    have h23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE2, hE3, Set.disjoint_left]; rintro e (rfl | rfl) (h | h | h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    exact List.Pairwise.cons (fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | h; exact h12; rcases List.mem_singleton.mp h with rfl; exact h13)
      (List.Pairwise.cons (fun Q hQ => by rcases List.mem_singleton.mp hQ with rfl; exact h23)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
  have hunion : edgeUnion [P₁, P₂, P₃] = {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} := by
    ext e; induction e using Sym2.ind with | _ p q =>
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, hE1, hE2, hE3]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ((h | h | h | h) | (h | h) | (h | h | h | h)) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
          first
          | exact ⟨hux, x, by simp, hxS⟩ | exact ⟨hux.symm, x, by simp, hxS⟩
          | exact ⟨e_xy, x, by simp, hxS⟩ | exact ⟨e_xy.symm, x, by simp, hxS⟩
          | exact ⟨e_yz, y, by simp, hyS⟩ | exact ⟨e_yz.symm, y, by simp, hyS⟩
          | exact ⟨e_zb, z, by simp, hzS⟩ | exact ⟨e_zb.symm, z, by simp, hzS⟩
          | exact ⟨hua, a₀, by simp, haS⟩ | exact ⟨hua.symm, a₀, by simp, haS⟩
          | exact ⟨e_ay, a₀, by simp, haS⟩ | exact ⟨e_ay.symm, a₀, by simp, haS⟩
          | exact ⟨e_az, a₀, by simp, haS⟩ | exact ⟨e_az.symm, a₀, by simp, haS⟩
          | exact ⟨e_zx, z, by simp, hzS⟩ | exact ⟨e_zx.symm, z, by simp, hzS⟩
          | exact ⟨e_xb, x, by simp, hxS⟩ | exact ⟨e_xb.symm, x, by simp, hxS⟩
          | exact ⟨e_by, b₀, by simp, hbS⟩ | exact ⟨e_by.symm, b₀, by simp, hbS⟩)
    · rintro ⟨hpq, r, hr, hrS⟩
      have hp_or_q : p ∈ S ∨ q ∈ S := by rcases Sym2.mem_iff.mp hr with rfl | rfl; exact Or.inl hrS; exact Or.inr hrS
      by_cases hpS : p ∈ S
      · by_cases hqS : q ∈ S
        · have ⟨hnab, hnxa⟩ := (hreal p q hpS hqS hpq.ne).mp hpq
          rcases (hS p).mp hpS with rfl | rfl | rfl | rfl | rfl <;>
            rcases (hS q).mp hqS with rfl | rfl | rfl | rfl | rfl
          all_goals try exact absurd rfl hpq.ne
          all_goals try exact absurd rfl hnab
          all_goals try exact absurd Sym2.eq_swap hnab
          all_goals try exact absurd rfl hnxa
          all_goals try exact absurd Sym2.eq_swap hnxa
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inl (Or.inr Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
        · have ⟨hqu, hpx⟩ := hcross p q hpq hpS hqS; rw [hqu]
          rcases hpx with h | h <;> rw [h]
          · left; left; exact Sym2.eq_swap
          · right; left; left; exact Sym2.eq_swap
      · have hqS : q ∈ S := hp_or_q.resolve_left hpS
        have ⟨hpu, hqx⟩ := hcross q p hpq.symm hqS hpS; rw [hpu]
        rcases hqx with h | h <;> rw [h]
        · left; left; rfl
        · right; left; left; rfl
  refine ⟨P₁, P₂, P₃, hdisj, hunion, ?_, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
  · intro P hP p hp
    rcases List.mem_cons.mp hP with rfl | hP'
    · simp only [P₁, w1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl hxS
      · exact Or.inl hyS
      · exact Or.inl hzS
      · exact Or.inl hbS
    · rcases List.mem_cons.mp hP' with rfl | hP''
      · simp only [P₂, w2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl haS
        · exact Or.inl hyS
      · rcases List.mem_singleton.mp hP'' with rfl
        simp only [P₃, w3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl haS
        · exact Or.inl hzS
        · exact Or.inl hxS
        · exact Or.inl hbS
        · exact Or.inl hyS
  · simp [P₁, P₂, P₃, endCount_cons_add, endCount_nil, hbu, hyu, hau]
  · intro p hpS
    simp only [P₁, P₂, P₃, endCount_cons_add, endCount_nil, add_zero]
    rcases (hS p).mp hpS with h | h | h | h | h <;> rw [h] <;>
      simp [hxu.symm, hyu.symm, hzu.symm, hau.symm, hbu.symm, hxy, hyz, hxa, hxb, hya, hyb, hza, hzb, hab,
        hxy.symm, hyz.symm, hxa.symm, hxb.symm, hya.symm, hyb.symm, hza.symm, hzb.symm, hab.symm]

/-- Explicit 3-path decomposition of `K₅ - e` (missing `a₀ - b₀`) with edge `x - y` subdivided
by `u`: `P₁ = u-y-b₀-x-z-a₀`, `P₂ = u-x`, `P₃ = b₀-z-y-a₀-x`. Hits ONLY ONE even vertex (`x`)! -/
private lemma k5e_subdiv_3paths_xy {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Set V} {u x y z a₀ b₀ : V}
    (hS : ∀ p : V, p ∈ S ↔ p = x ∨ p = y ∨ p = z ∨ p = a₀ ∨ p = b₀)
    (hu : u ∉ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxa : x ≠ a₀) (hxb : x ≠ b₀) (hya : y ≠ a₀) (hyb : y ≠ b₀)
    (hza : z ≠ a₀) (hzb : z ≠ b₀) (hab : a₀ ≠ b₀)
    (hux : G.Adj u x) (huy : G.Adj u y)
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → q = u ∧ (p = x ∨ p = y))
    (hreal : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q → (G.Adj p q ↔ s(p, q) ≠ s(a₀, b₀) ∧ s(p, q) ≠ s(x, y))) :
    ∃ (P₁ P₂ P₃ : PathPiece G),
      PairwiseEdgeDisj [P₁, P₂, P₃] ∧
      edgeUnion [P₁, P₂, P₃] = {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} ∧
      (∀ P ∈ [P₁, P₂, P₃], ∀ p ∈ P.walk.support, p ∈ S ∨ p = u) ∧
      (P₁.fst = u ∨ P₁.snd = u) ∧ (P₂.fst = u ∨ P₂.snd = u) ∧
      endCount [P₁, P₂, P₃] u = 2 ∧
      (∀ p ∈ S, endCount [P₁, P₂, P₃] p =
        if p = a₀ ∨ p = b₀ then 1 else if p = x then 2 else 0) := by
  have hxS : x ∈ S := (hS x).mpr (Or.inl rfl)
  have hyS : y ∈ S := (hS y).mpr (Or.inr (Or.inl rfl))
  have hzS : z ∈ S := (hS z).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have haS : a₀ ∈ S := (hS a₀).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hbS : b₀ ∈ S := (hS b₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hxu : x ≠ u := fun h => hu (h ▸ hxS)
  have hyu : y ≠ u := fun h => hu (h ▸ hyS)
  have hzu : z ≠ u := fun h => hu (h ▸ hzS)
  have hau : a₀ ≠ u := fun h => hu (h ▸ haS)
  have hbu : b₀ ≠ u := fun h => hu (h ▸ hbS)
  have hnp : ∀ p q r s : V, (p ≠ r ∧ p ≠ s) ∨ (q ≠ r ∧ q ≠ s) → s(p, q) ≠ s(r, s) := by
    intro p q r s h heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
  have e_yb : G.Adj y b₀ := (hreal y b₀ hyS hbS hyb).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hya, hyb⟩), hnp _ _ _ _ (Or.inr ⟨hxb.symm, hyb.symm⟩)⟩
  have e_bx : G.Adj b₀ x := (hreal b₀ x hbS hxS hxb.symm).mpr ⟨hnp _ _ _ _ (Or.inr ⟨hxa, hxb⟩), hnp _ _ _ _ (Or.inl ⟨hxb.symm, hyb.symm⟩)⟩
  have e_xz : G.Adj x z := (hreal x z hxS hzS hxz).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hxa, hxb⟩), hnp _ _ _ _ (Or.inr ⟨hxz.symm, hyz.symm⟩)⟩
  have e_za : G.Adj z a₀ := (hreal z a₀ hzS haS hza).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hza, hzb⟩), hnp _ _ _ _ (Or.inl ⟨hxz.symm, hyz.symm⟩)⟩
  have e_bz : G.Adj b₀ z := (hreal b₀ z hbS hzS hzb.symm).mpr ⟨hnp _ _ _ _ (Or.inr ⟨hza, hzb⟩), hnp _ _ _ _ (Or.inl ⟨hxb.symm, hyb.symm⟩)⟩
  have e_zy : G.Adj z y := (hreal z y hzS hyS hyz.symm).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hza, hzb⟩), hnp _ _ _ _ (Or.inl ⟨hxz.symm, hyz.symm⟩)⟩
  have e_ya : G.Adj y a₀ := (hreal y a₀ hyS haS hya).mpr ⟨hnp _ _ _ _ (Or.inl ⟨hya, hyb⟩), hnp _ _ _ _ (Or.inr ⟨hxa.symm, hya.symm⟩)⟩
  have e_ax : G.Adj a₀ x := (hreal a₀ x haS hxS hxa.symm).mpr ⟨hnp _ _ _ _ (Or.inr ⟨hxa, hxb⟩), hnp _ _ _ _ (Or.inl ⟨hxa.symm, hya.symm⟩)⟩
  let w1 : G.Walk u a₀ := Walk.cons huy (Walk.cons e_yb (Walk.cons e_bx (Walk.cons e_xz (Walk.cons e_za Walk.nil))))
  let w2 : G.Walk u x := Walk.cons hux Walk.nil
  let w3 : G.Walk b₀ x := Walk.cons e_bz (Walk.cons e_zy (Walk.cons e_ya (Walk.cons e_ax Walk.nil)))
  have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hxu.symm, hyu.symm, hzu.symm, hau.symm, hbu.symm, hyb, hxy.symm, hyz, hya, hxb.symm, hzb.symm, hab.symm, hxz, hxa, hza]
  have hp2 : w2.IsPath := by rw [Walk.isPath_def]; simp [w2, hxu.symm]
  have hp3 : w3.IsPath := by rw [Walk.isPath_def]; simp [w3, hzb.symm, hyb.symm, hab.symm, hxb.symm, hyz.symm, hza, hxz.symm, hya, hxy.symm, hxa.symm]
  let P₁ : PathPiece G := ⟨u, a₀, w1, hp1, hau.symm⟩
  let P₂ : PathPiece G := ⟨u, x, w2, hp2, hxu.symm⟩
  let P₃ : PathPiece G := ⟨b₀, x, w3, hp3, hxb.symm⟩
  have hE1 : P₁.walk.toSubgraph.edgeSet = {s(u, y), s(y, b₀), s(b₀, x), s(x, z), s(z, a₀)} := by ext e; simp [P₁, w1]; tauto
  have hE2 : P₂.walk.toSubgraph.edgeSet = {s(u, x)} := by ext e; simp [P₂, w2]
  have hE3 : P₃.walk.toSubgraph.edgeSet = {s(b₀, z), s(z, y), s(y, a₀), s(a₀, x)} := by ext e; simp [P₃, w3]; tauto
  have hdisj : PairwiseEdgeDisj [P₁, P₂, P₃] := by
    have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
      rw [hE1, hE2, Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl | rfl) h <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    have h13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE1, hE3, Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl | rfl) (h | h | h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    have h23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
      rw [hE2, hE3, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind)
    exact List.Pairwise.cons (fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | h; exact h12; rcases List.mem_singleton.mp h with rfl; exact h13)
      (List.Pairwise.cons (fun Q hQ => by rcases List.mem_singleton.mp hQ with rfl; exact h23)
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
  have hunion : edgeUnion [P₁, P₂, P₃] = {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} := by
    ext e; induction e using Sym2.ind with | _ p q =>
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, hE1, hE2, hE3]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ((h | h | h | h | h) | h | (h | h | h | h)) <;>
        (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
          first
          | exact ⟨huy, y, by simp, hyS⟩ | exact ⟨huy.symm, y, by simp, hyS⟩
          | exact ⟨e_yb, y, by simp, hyS⟩ | exact ⟨e_yb.symm, y, by simp, hyS⟩
          | exact ⟨e_bx, b₀, by simp, hbS⟩ | exact ⟨e_bx.symm, b₀, by simp, hbS⟩
          | exact ⟨e_xz, x, by simp, hxS⟩ | exact ⟨e_xz.symm, x, by simp, hxS⟩
          | exact ⟨e_za, z, by simp, hzS⟩ | exact ⟨e_za.symm, z, by simp, hzS⟩
          | exact ⟨hux, x, by simp, hxS⟩ | exact ⟨hux.symm, x, by simp, hxS⟩
          | exact ⟨e_bz, b₀, by simp, hbS⟩ | exact ⟨e_bz.symm, b₀, by simp, hbS⟩
          | exact ⟨e_zy, z, by simp, hzS⟩ | exact ⟨e_zy.symm, z, by simp, hzS⟩
          | exact ⟨e_ya, y, by simp, hyS⟩ | exact ⟨e_ya.symm, y, by simp, hyS⟩
          | exact ⟨e_ax, a₀, by simp, haS⟩ | exact ⟨e_ax.symm, a₀, by simp, haS⟩)
    · rintro ⟨hpq, r, hr, hrS⟩
      have hp_or_q : p ∈ S ∨ q ∈ S := by rcases Sym2.mem_iff.mp hr with rfl | rfl; exact Or.inl hrS; exact Or.inr hrS
      by_cases hpS : p ∈ S
      · by_cases hqS : q ∈ S
        · have ⟨hnab, hnxy⟩ := (hreal p q hpS hqS hpq.ne).mp hpq
          rcases (hS p).mp hpS with rfl | rfl | rfl | rfl | rfl <;>
            rcases (hS q).mp hqS with rfl | rfl | rfl | rfl | rfl
          all_goals try exact absurd rfl hpq.ne
          all_goals try exact absurd rfl hnab
          all_goals try exact absurd Sym2.eq_swap hnab
          all_goals try exact absurd rfl hnxy
          all_goals try exact absurd Sym2.eq_swap hnxy
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
          · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inl rfl))
        · have ⟨hqu, hpx⟩ := hcross p q hpq hpS hqS; rw [hqu]
          rcases hpx with h | h <;> rw [h]
          · right; left; exact Sym2.eq_swap
          · left; left; exact Sym2.eq_swap
      · have hqS : q ∈ S := hp_or_q.resolve_left hpS
        have ⟨hpu, hqx⟩ := hcross q p hpq.symm hqS hpS; rw [hpu]
        rcases hqx with h | h <;> rw [h]
        · right; left; rfl
        · left; left; rfl
  refine ⟨P₁, P₂, P₃, hdisj, hunion, ?_, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
  · intro P hP p hp
    rcases List.mem_cons.mp hP with rfl | hP'
    · simp only [P₁, w1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl hyS
      · exact Or.inl hbS
      · exact Or.inl hxS
      · exact Or.inl hzS
      · exact Or.inl haS
    · rcases List.mem_cons.mp hP' with rfl | hP''
      · simp only [P₂, w2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl hxS
      · rcases List.mem_singleton.mp hP'' with rfl
        simp only [P₃, w3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl hbS
        · exact Or.inl hzS
        · exact Or.inl hyS
        · exact Or.inl haS
        · exact Or.inl hxS
  · simp [P₁, P₂, P₃, endCount_cons_add, endCount_nil, hau, hxu, hbu]
  · intro p hpS
    simp only [P₁, P₂, P₃, endCount_cons_add, endCount_nil, add_zero]
    rcases (hS p).mp hpS with h | h | h | h | h <;> rw [h] <;>
      simp [hxu.symm, hyu.symm, hzu.symm, hau.symm, hbu.symm, hxy, hxz, hxa, hxb, hya, hyb, hza, hzb, hab,
        hxy.symm, hxz.symm, hxa.symm, hxb.symm, hya.symm, hyb.symm, hza.symm, hzb.symm, hab.symm]

/-- Merge two vertex-disjoint-except-at-`u` path pieces `QG` (in `Sᶜ`) and `P` (in `S ∪ {u}`)
both ending at `u` into a single path piece `M`. -/
private lemma merge_pieces_at_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Set V) {u : V} (QG P : PathPiece G)
    (hQend : QG.fst = u ∨ QG.snd = u) (hPend : P.fst = u ∨ P.snd = u)
    (hQsupp : ∀ z ∈ QG.walk.support, z ∉ S) (hPsupp : ∀ z ∈ P.walk.support, z ∈ S ∨ z = u) :
    ∃ M : PathPiece G,
      M.walk.toSubgraph.edgeSet = QG.walk.toSubgraph.edgeSet ∪ P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, endCount [M] z + (if z = u then 2 else 0) = endCount [QG] z + endCount [P] z) := by
  have step : ∀ {bP : V} (wp : G.Walk u bP), wp.IsPath →
      wp.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet →
      (∀ z, z ∈ wp.support ↔ z ∈ P.walk.support) →
      (∀ z, (if z = bP then 1 else 0) + (if z = u then 1 else 0) = endCount [P] z) →
      ∃ M : PathPiece G,
        M.walk.toSubgraph.edgeSet = QG.walk.toSubgraph.edgeSet ∪ P.walk.toSubgraph.edgeSet ∧
        (∀ z : V, endCount [M] z + (if z = u then 2 else 0) = endCount [QG] z + endCount [P] z) := by
    intro bP wp hwp_p hwp_e hwp_s hwp_ec
    obtain ⟨M, _, _, hMe, hMec⟩ := extendPieceByWalk QG hQend wp hwp_p (fun z hzQ hzw => by
      rcases hPsupp z ((hwp_s z).mp hzw) with hS | hzu; exact absurd hS (hQsupp z hzQ); exact hzu)
    rw [hwp_e] at hMe
    refine ⟨M, hMe, fun z => ?_⟩
    have h1 := hMec z; have h2 := hwp_ec z
    by_cases hzu : z = u <;> simp only [hzu, ↓reduceIte] at h1 h2 ⊢ <;> omega
  by_cases h1 : P.fst = u
  · subst h1
    refine step P.walk P.isPath rfl (fun _ => Iff.rfl) (fun z => ?_)
    rw [endCount_singleton_eq]
    have hA : (if z = P.snd then (1 : ℕ) else 0) = if P.snd = z then 1 else 0 := by by_cases h : z = P.snd; simp [h]; simp [h, Ne.symm h]
    have hB : (if z = P.fst then (1 : ℕ) else 0) = if P.fst = z then 1 else 0 := by by_cases h : z = P.fst; simp [h]; simp [h, Ne.symm h]
    omega
  · have h2 : P.snd = u := hPend.resolve_left h1; subst h2
    refine step P.walk.reverse P.isPath.reverse (by ext e; simp) (fun z => by simp [Walk.support_reverse]) (fun z => ?_)
    rw [endCount_singleton_eq]
    have hA : (if z = P.fst then (1 : ℕ) else 0) = if P.fst = z then 1 else 0 := by by_cases h : z = P.fst; simp [h]; simp [h, Ne.symm h]
    have hB : (if z = P.snd then (1 : ℕ) else 0) = if P.snd = z then 1 else 0 := by by_cases h : z = P.snd; simp [h]; simp [h, Ne.symm h]
    omega

/-- Dispatch `k5e_subdiv_3paths_xa` / `k5e_subdiv_3paths_xy` on any 5-element subtype `Sc`
whose vertices embed in `S ⊆ V` via `val`. -/
private lemma k5e_subdiv_3paths_any {V Sc : Type*} [Fintype Sc] [DecidableEq Sc] [DecidableEq V]
    {G : SimpleGraph V} {S : Set V} {u t₁ t₂ : V}
    (val : Sc → V) (hval_inj : Function.Injective val) (hval_mem : ∀ x : Sc, val x ∈ S)
    (hS_sub : ∀ p ∈ S, ∃ x : Sc, val x = p)
    (hcard5 : Fintype.card Sc = 5) (huS : u ∉ S)
    {a b t1c t2c : Sc} (hab : a ≠ b) (ht12c : t1c ≠ t2c) (ht12_not_ab : s(t1c, t2c) ≠ s(a, b))
    (ht1_val : val t1c = t₁) (ht2_val : val t2c = t₂)
    (hut₁ : G.Adj u t₁) (hut₂ : G.Adj u t₂)
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → q = u ∧ (p = t₁ ∨ p = t₂))
    (hreal_S : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q → (G.Adj p q ↔ s(p, q) ≠ s(val a, val b) ∧ s(p, q) ≠ s(t₁, t₂))) :
    ∃ (P₁ P₂ P₃ : PathPiece G) (hit : Sc),
      PairwiseEdgeDisj [P₁, P₂, P₃] ∧
      edgeUnion [P₁, P₂, P₃] = {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} ∧
      (∀ P ∈ [P₁, P₂, P₃], ∀ p ∈ P.walk.support, p ∈ S ∨ p = u) ∧
      (P₁.fst = u ∨ P₁.snd = u) ∧ (P₂.fst = u ∨ P₂.snd = u) ∧
      endCount [P₁, P₂, P₃] u = 2 ∧
      (∀ x : Sc, endCount [P₁, P₂, P₃] (val x) =
        if x = a ∨ x = b then 1 else if x = hit then 2 else 0) := by
  have h3_card : ((Finset.univ.erase a).erase b).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard5]
  have hS_five : ∀ (x y z a₀ b₀ : Sc),
      x ≠ y → x ≠ z → y ≠ z → x ≠ a₀ → x ≠ b₀ → y ≠ a₀ → y ≠ b₀ → z ≠ a₀ → z ≠ b₀ → a₀ ≠ b₀ →
      ∀ p : V, p ∈ S ↔ p = val x ∨ p = val y ∨ p = val z ∨ p = val a₀ ∨ p = val b₀ := by
    intro x y z a₀ b₀ hxy hxz hyz hxa hxb hya hyb hza hzb ha0b0 p
    constructor
    · intro hpS
      obtain ⟨pc, rfl⟩ := hS_sub p hpS
      have hall : pc = x ∨ pc = y ∨ pc = z ∨ pc = a₀ ∨ pc = b₀ := by
        by_contra h; push Not at h
        have h6 : ({pc, x, y, z, a₀, b₀} : Finset Sc).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]),
            Finset.card_insert_of_notMem (by simp [hxy, hxz, hxa, hxb]),
            Finset.card_insert_of_notMem (by simp [hyz, hya, hyb]),
            Finset.card_insert_of_notMem (by simp [hza, hzb]), Finset.card_pair ha0b0]
        have := Finset.card_le_univ ({pc, x, y, z, a₀, b₀} : Finset Sc); rw [h6, hcard5] at this; omega
      rcases hall with rfl | rfl | rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact hval_mem _
  have hneV : ∀ p q : Sc, p ≠ q → val p ≠ val q := fun _ _ h h' => h (hval_inj h')
  have use_xa : ∀ (x y z a₀ b₀ : Sc),
      x ≠ y → x ≠ z → y ≠ z → x ≠ a₀ → x ≠ b₀ → y ≠ a₀ → y ≠ b₀ → z ≠ a₀ → z ≠ b₀ → a₀ ≠ b₀ →
      s(a₀, b₀) = s(a, b) → s(x, a₀) = s(t1c, t2c) →
      ∃ (P₁ P₂ P₃ : PathPiece G) (hit : Sc),
        PairwiseEdgeDisj [P₁, P₂, P₃] ∧
        edgeUnion [P₁, P₂, P₃] = {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S} ∧
        (∀ P ∈ [P₁, P₂, P₃], ∀ p ∈ P.walk.support, p ∈ S ∨ p = u) ∧
        (P₁.fst = u ∨ P₁.snd = u) ∧ (P₂.fst = u ∨ P₂.snd = u) ∧
        endCount [P₁, P₂, P₃] u = 2 ∧
        (∀ p : Sc, endCount [P₁, P₂, P₃] (val p) =
          if p = a ∨ p = b then 1 else if p = hit then 2 else 0) := by
    intro x y z a₀ b₀ hxy hxz hyz hxa hxb hya hyb hza hzb ha0b0 hab_eq hxa_eq
    have hux : G.Adj u (val x) := by
      have hx_in : x ∈ s(t1c, t2c) := hxa_eq ▸ Sym2.mem_mk_left x a₀
      rcases Sym2.mem_iff.mp hx_in with h | h <;> rw [h]; rw [ht1_val]; exact hut₁; rw [ht2_val]; exact hut₂
    have hua : G.Adj u (val a₀) := by
      have ha_in : a₀ ∈ s(t1c, t2c) := hxa_eq ▸ Sym2.mem_mk_right x a₀
      rcases Sym2.mem_iff.mp ha_in with h | h <;> rw [h]; rw [ht1_val]; exact hut₁; rw [ht2_val]; exact hut₂
    have hsab_v : s(val a₀, val b₀) = s(val a, val b) := by
      rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Sym2.eq_swap
    have hsxa_v : s(val x, val a₀) = s(t₁, t₂) := by
      rcases Sym2.eq_iff.mp hxa_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ht1_val, ht2_val]
      · rw [ht1_val, ht2_val, Sym2.eq_swap]
    obtain ⟨P₁, P₂, P₃, hd, hun, hsupp, hp1, hp2, hu2, hec⟩ :=
      k5e_subdiv_3paths_xa (hS_five x y z a₀ b₀ hxy hxz hyz hxa hxb hya hyb hza hzb ha0b0) huS
        (hneV _ _ hxy) (hneV _ _ hxz) (hneV _ _ hyz) (hneV _ _ hxa) (hneV _ _ hxb)
        (hneV _ _ hya) (hneV _ _ hyb) (hneV _ _ hza) (hneV _ _ hzb) (hneV _ _ ha0b0)
        hux hua
        (fun p q hpq hpS hqS => by
          have ⟨hqu, hpt⟩ := hcross p q hpq hpS hqS
          refine ⟨hqu, ?_⟩
          have hp_in : p ∈ s(val x, val a₀) := by rw [hsxa_v]; rcases hpt with rfl | rfl <;> simp
          exact Sym2.mem_iff.mp hp_in)
        (fun p q hpS hqS hpq => by rw [hsab_v, hsxa_v]; exact hreal_S p q hpS hqS hpq)
    refine ⟨P₁, P₂, P₃, y, hd, hun, hsupp, hp1, hp2, hu2, fun p => ?_⟩
    rw [hec (val p) (hval_mem p)]
    have h1 : (val p = val a₀ ∨ val p = val b₀) ↔ (p = a ∨ p = b) := by
      have : p ∈ s(a₀, b₀) ↔ p ∈ s(a, b) := by rw [hab_eq]
      simp only [Sym2.mem_iff] at this
      rw [← this]; exact ⟨fun h => h.imp (fun h' => hval_inj h') (fun h' => hval_inj h'),
        fun h => h.imp (congrArg val) (congrArg val)⟩
    have h2 : val p = val y ↔ p = y := ⟨fun h => hval_inj h, congrArg val⟩
    simp only [h1, h2]
  by_cases ht1_ab : t1c = a ∨ t1c = b
  · have ht2_not_ab : t2c ≠ a ∧ t2c ≠ b := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases ht1_ab with h1 | h1
        · exact ht12c (h1.trans h.symm)
        · exact ht12_not_ab (by rw [h1, h, Sym2.eq_swap])
      · rcases ht1_ab with h1 | h1
        · exact ht12_not_ab (by rw [h1, h])
        · exact ht12c (h1.trans h.symm)
    have hc2 : (((Finset.univ.erase a).erase b).erase t2c).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht2_not_ab.2, Finset.mem_erase.mpr ⟨ht2_not_ab.1, Finset.mem_univ _⟩⟩), h3_card]
    obtain ⟨y, z, hyz, hS2⟩ := Finset.card_eq_two.mp hc2
    have hym : y ∈ (((Finset.univ.erase a).erase b).erase t2c) := hS2 ▸ Finset.mem_insert_self y {z}
    have hzm : z ∈ (((Finset.univ.erase a).erase b).erase t2c) := hS2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hym hzm
    rcases ht1_ab with h1 | h1
    · exact use_xa t2c y z a b hym.1.symm hzm.1.symm hyz ht2_not_ab.1 ht2_not_ab.2 hym.2.2 hym.2.1 hzm.2.2 hzm.2.1 hab rfl (by rw [h1, Sym2.eq_swap])
    · exact use_xa t2c y z b a hym.1.symm hzm.1.symm hyz ht2_not_ab.2 ht2_not_ab.1 hym.2.1 hym.2.2 hzm.2.1 hzm.2.2 hab.symm Sym2.eq_swap (by rw [h1, Sym2.eq_swap])
  · push Not at ht1_ab
    by_cases ht2_ab : t2c = a ∨ t2c = b
    · have hc2 : (((Finset.univ.erase a).erase b).erase t1c).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht1_ab.2, Finset.mem_erase.mpr ⟨ht1_ab.1, Finset.mem_univ _⟩⟩), h3_card]
      obtain ⟨y, z, hyz, hS2⟩ := Finset.card_eq_two.mp hc2
      have hym : y ∈ (((Finset.univ.erase a).erase b).erase t1c) := hS2 ▸ Finset.mem_insert_self y {z}
      have hzm : z ∈ (((Finset.univ.erase a).erase b).erase t1c) := hS2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hym hzm
      rcases ht2_ab with h2 | h2
      · exact use_xa t1c y z a b hym.1.symm hzm.1.symm hyz ht1_ab.1 ht1_ab.2 hym.2.2 hym.2.1 hzm.2.2 hzm.2.1 hab rfl (by rw [h2])
      · exact use_xa t1c y z b a hym.1.symm hzm.1.symm hyz ht1_ab.2 ht1_ab.1 hym.2.1 hym.2.2 hzm.2.1 hzm.2.2 hab.symm Sym2.eq_swap (by rw [h2])
    · push Not at ht2_ab
      have hc1 : ((((Finset.univ.erase a).erase b).erase t1c).erase t2c).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht12c.symm, Finset.mem_erase.mpr ⟨ht2_ab.2, Finset.mem_erase.mpr ⟨ht2_ab.1, Finset.mem_univ _⟩⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht1_ab.2, Finset.mem_erase.mpr ⟨ht1_ab.1, Finset.mem_univ _⟩⟩), h3_card]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc1
      have hzm : z ∈ ((((Finset.univ.erase a).erase b).erase t1c).erase t2c) := hz_eq ▸ Finset.mem_singleton_self z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hzm
      obtain ⟨P₁, P₂, P₃, hd, hun, hsupp, hp1, hp2, hu2, hec⟩ :=
        k5e_subdiv_3paths_xy (hS_five t1c t2c z a b ht12c hzm.2.1.symm hzm.1.symm ht1_ab.1 ht1_ab.2 ht2_ab.1 ht2_ab.2 hzm.2.2.2 hzm.2.2.1 hab) huS
          (hneV _ _ ht12c) (hneV _ _ hzm.2.1.symm) (hneV _ _ hzm.1.symm) (hneV _ _ ht1_ab.1) (hneV _ _ ht1_ab.2)
          (hneV _ _ ht2_ab.1) (hneV _ _ ht2_ab.2) (hneV _ _ hzm.2.2.2) (hneV _ _ hzm.2.2.1) (hneV _ _ hab)
          (ht1_val ▸ hut₁) (ht2_val ▸ hut₂)
          (by rw [ht1_val, ht2_val]; exact hcross) (by rw [ht1_val, ht2_val]; exact hreal_S)
      refine ⟨P₁, P₂, P₃, t1c, hd, hun, hsupp, hp1, hp2, hu2, fun p => ?_⟩
      rw [hec (val p) (hval_mem p)]
      have h1 : (val p = val a ∨ val p = val b) ↔ (p = a ∨ p = b) :=
        ⟨fun h => h.imp (fun h' => hval_inj h') (fun h' => hval_inj h'),
         fun h => h.imp (congrArg val) (congrArg val)⟩
      have h2 : val p = val t1c ↔ p = t1c := ⟨fun h => hval_inj h, congrArg val⟩
      simp only [h1, h2]

/-- Gluing + cleanliness + budget step for Type 4 detachment (`c4_k5e_detach_only_e1`),
factored cleanly out of `bpC4Graph` context to keep kernel heartbeats tiny. -/
private lemma c4_k5e_detach_only_e1_glue {V Sc : Type*} [Fintype V] [DecidableEq V]
    [Fintype Sc] [DecidableEq Sc]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype (Sᶜ : Set V)] {u : V} (huS : u ∉ S) (hdeg_u : G.degree u = 4)
    (val : Sc → V) (hval_inj : Function.Injective val) (hval_mem : ∀ x : Sc, val x ∈ S)
    (hS_sub : ∀ p ∈ S, ∃ x : Sc, val x = p)
    {a b hit : Sc} (h3_card : ((Finset.univ.erase a).erase b).card = 3)
    (hdeg_S : ∀ x : Sc, G.degree (val x) = if x = a ∨ x = b then 3 else 4)
    (hR_deg : ∀ z : (Sᶜ : Set V), (G.induce Sᶜ).degree z + (if z.1 = u then 2 else 0) = G.degree z.1)
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hfull : ∀ x : Sc, x ≠ a → x ≠ b → val x ∈ B₀)
    {B₀_R : Finset (Sᶜ : Set V)} (hB0_R_iff : ∀ z : (Sᶜ : Set V), z ∈ B₀_R ↔ z.1 ∈ B₀)
    {L_R : List (PathPiece (G.induce Sᶜ))} (hcl_R : IsCleanDecomp (G.induce Sᶜ) L_R)
    (hbud_R : 2 * (B₀_R ∩ evenSupport (G.induce Sᶜ) L_R).card ≤ B₀_R.card)
    {Q₁ Q₂ : PathPiece (G.induce Sᶜ)} {L_R_rest : List (PathPiece (G.induce Sᶜ))}
    (hdisj_R : PairwiseEdgeDisj (Q₁ :: Q₂ :: L_R_rest))
    (hun_R : edgeUnion (Q₁ :: Q₂ :: L_R_rest) = (G.induce Sᶜ).edgeSet)
    (hQ1_end : Q₁.fst = ⟨u, huS⟩ ∨ Q₁.snd = ⟨u, huS⟩)
    (hQ2_end : Q₂.fst = ⟨u, huS⟩ ∨ Q₂.snd = ⟨u, huS⟩)
    (hrest_u0 : endCount L_R_rest ⟨u, huS⟩ = 0)
    (hec_R_rest : ∀ z : (Sᶜ : Set V), z ≠ ⟨u, huS⟩ → endCount (Q₁ :: Q₂ :: L_R_rest) z = endCount L_R z)
    {P₁ P₂ P₃ : PathPiece G}
    (hP_disj : PairwiseEdgeDisj [P₁, P₂, P₃])
    (hP_un : edgeUnion [P₁, P₂, P₃] = {e ∈ G.edgeSet | ∃ p ∈ e, p ∈ S})
    (hP_supp : ∀ P ∈ [P₁, P₂, P₃], ∀ p ∈ P.walk.support, p ∈ S ∨ p = u)
    (hP1_end : P₁.fst = u ∨ P₁.snd = u) (hP2_end : P₂.fst = u ∨ P₂.snd = u)
    (hP_u2 : endCount [P₁, P₂, P₃] u = 2)
    (hP_ec : ∀ x : Sc, endCount [P₁, P₂, P₃] (val x) =
      if x = a ∨ x = b then 1 else if x = hit then 2 else 0) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let R := G.induce Sᶜ
  let Q₁G := liftSubPiece Q₁
  let Q₂G := liftSubPiece Q₂
  let LR_rest := L_R_rest.map liftSubPiece
  have hQ1G_end : Q₁G.fst = u ∨ Q₁G.snd = u := by rcases hQ1_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
  have hQ2G_end : Q₂G.fst = u ∨ Q₂G.snd = u := by rcases hQ2_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
  have hQ1G_supp : ∀ z ∈ Q₁G.walk.support, z ∉ S := fun z hz => by
    simp only [Q₁G, liftSubPiece, PathPiece.map, Walk.support_map, List.mem_map] at hz; rcases hz with ⟨w, _, rfl⟩; exact w.2
  have hQ2G_supp : ∀ z ∈ Q₂G.walk.support, z ∉ S := fun z hz => by
    simp only [Q₂G, liftSubPiece, PathPiece.map, Walk.support_map, List.mem_map] at hz; rcases hz with ⟨w, _, rfl⟩; exact w.2
  obtain ⟨M₁, hM1_e, hM1_ec⟩ := merge_pieces_at_cut S Q₁G P₁ hQ1G_end hP1_end hQ1G_supp (hP_supp P₁ (by simp))
  obtain ⟨M₂, hM2_e, hM2_ec⟩ := merge_pieces_at_cut S Q₂G P₂ hQ2G_end hP2_end hQ2G_supp (hP_supp P₂ (by simp))
  let L : List (PathPiece G) := M₁ :: M₂ :: P₃ :: LR_rest
  have hLR_all_disj : PairwiseEdgeDisj (Q₁G :: Q₂G :: LR_rest) := by
    have hmap : ((Q₁ :: Q₂ :: L_R_rest).map liftSubPiece) = Q₁G :: Q₂G :: LR_rest := rfl
    rw [← hmap, PairwiseEdgeDisj, List.pairwise_map]
    refine hdisj_R.imp fun {A B} hAB => ?_
    rw [liftSubPiece_edgeSet A, liftSubPiece_edgeSet B]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB
  have hLR_all_un : edgeUnion (Q₁G :: Q₂G :: LR_rest) = {e ∈ G.edgeSet | ∀ z ∈ e, z ∉ S} := by
    have := liftSubPiece_edgeUnion (S := Sᶜ) hun_R; simpa [Q₁G, Q₂G, LR_rest] using this
  have hR_P_disj : ∀ A ∈ (Q₁G :: Q₂G :: LR_rest), ∀ B ∈ [P₁, P₂, P₃],
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A hA B hB; rw [Set.disjoint_left]; intro e heA heB
    have h1 : e ∈ edgeUnion (Q₁G :: Q₂G :: LR_rest) := Set.mem_iUnion₂.mpr ⟨A, hA, heA⟩
    have h2 : e ∈ edgeUnion [P₁, P₂, P₃] := Set.mem_iUnion₂.mpr ⟨B, hB, heB⟩
    rw [hLR_all_un] at h1; rw [hP_un] at h2
    rcases h2.2 with ⟨z, hz, hzS⟩; exact h1.2 z hz hzS
  have hdisj_L : PairwiseEdgeDisj L := by
    have hQ12 := (List.pairwise_cons.mp hLR_all_disj).1 Q₂G List.mem_cons_self
    have hQ1r := fun Q hQ => (List.pairwise_cons.mp hLR_all_disj).1 Q (List.mem_cons_of_mem _ hQ)
    have hQ2r := (List.pairwise_cons.mp (List.pairwise_cons.mp hLR_all_disj).2).1
    have hrr := (List.pairwise_cons.mp (List.pairwise_cons.mp hLR_all_disj).2).2
    have hP12 := (List.pairwise_cons.mp hP_disj).1 P₂ List.mem_cons_self
    have hP13 := (List.pairwise_cons.mp hP_disj).1 P₃ (by simp)
    have hP23 := (List.pairwise_cons.mp (List.pairwise_cons.mp hP_disj).2).1 P₃ List.mem_cons_self
    refine List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun Q hQ => ?_) (List.Pairwise.cons (fun Q hQ => ?_) hrr))
    · rcases List.mem_cons.mp hQ with hQeq | hQ'
      · rw [hQeq, hM1_e, hM2_e]
        exact (hQ12.union_right (hR_P_disj Q₁G (by simp) P₂ (by simp))).union_left
          ((hR_P_disj Q₂G (by simp) P₁ (by simp)).symm.union_right hP12)
      · rcases List.mem_cons.mp hQ' with hQeq | hQ''
        · rw [hQeq, hM1_e]; exact (hR_P_disj Q₁G (by simp) P₃ (by simp)).union_left hP13
        · rw [hM1_e]; exact (hQ1r Q hQ'').union_left (hR_P_disj Q (by simp [hQ'']) P₁ (by simp)).symm
    · rcases List.mem_cons.mp hQ with hQeq | hQ'
      · rw [hQeq, hM2_e]; exact (hR_P_disj Q₂G (by simp) P₃ (by simp)).union_left hP23
      · rw [hM2_e]; exact (hQ2r Q hQ').union_left (hR_P_disj Q (by simp [hQ']) P₂ (by simp)).symm
    · exact (hR_P_disj Q (by simp [hQ]) P₃ (by simp)).symm
  have hcov_L : edgeUnion L = G.edgeSet := by
    have h1 : edgeUnion L = edgeUnion (Q₁G :: Q₂G :: LR_rest) ∪ edgeUnion [P₁, P₂, P₃] := by
      have hrearr : ∀ (A₁ A₂ A₃ B₁ B₂ B₃ : Set (Sym2 V)),
          (A₁ ∪ B₁) ∪ ((A₂ ∪ B₂) ∪ (B₃ ∪ A₃)) = (A₁ ∪ (A₂ ∪ A₃)) ∪ (B₁ ∪ (B₂ ∪ B₃)) := by
        intro A₁ A₂ A₃ B₁ B₂ B₃; ext e; simp only [Set.mem_union]
        constructor
        · rintro ((h | h) | ((h | h) | (h | h)))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl (Or.inr (Or.inr h))
        · rintro ((h | (h | h)) | (h | (h | h)))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
      rw [show edgeUnion L = _ from edgeUnion_cons M₁ (M₂ :: P₃ :: LR_rest),
        edgeUnion_cons M₂ (P₃ :: LR_rest), edgeUnion_cons P₃ LR_rest, hM1_e, hM2_e,
        edgeUnion_cons Q₁G (Q₂G :: LR_rest), edgeUnion_cons Q₂G LR_rest,
        edgeUnion_cons P₁ [P₂, P₃], edgeUnion_cons P₂ [P₃], edgeUnion_cons P₃ [],
        edgeUnion_nil, Set.union_empty]
      exact hrearr _ _ _ _ _ _
    rw [h1, hLR_all_un, hP_un]; ext e; simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h); exact h.1; exact h.1
    · intro he; by_cases h : ∃ z ∈ e, z ∈ S; exact Or.inr ⟨he, h⟩; push Not at h; exact Or.inl ⟨he, h⟩
  have hec_L_comb : ∀ z : V, endCount L z + (if z = u then 4 else 0) =
      endCount (Q₁G :: Q₂G :: LR_rest) z + endCount [P₁, P₂, P₃] z := fun z => by
    have h1 := hM1_ec z; have h2 := hM2_ec z
    rw [endCount_singleton_eq, endCount_singleton_eq, endCount_singleton_eq] at h1 h2
    simp only [L, endCount_cons_add, endCount_nil, add_zero]
    by_cases hzu : z = u <;> simp only [hzu, ↓reduceIte] at h1 h2 ⊢ <;> omega
  have hec_R_lift : ∀ z : V, endCount (Q₁G :: Q₂G :: LR_rest) z =
      if hz : z ∉ S then endCount (Q₁ :: Q₂ :: L_R_rest) ⟨z, hz⟩ else 0 := by
    intro z; have := liftSubPiece_endCount (S := Sᶜ) (Q₁ :: Q₂ :: L_R_rest) z
    simpa [Q₁G, Q₂G, LR_rest] using this
  have hec_u : endCount L u = 0 := by
    have h1 := hec_L_comb u; rw [if_pos rfl, hP_u2, hec_R_lift u, dif_pos huS] at h1
    have hQ1u : endCount [Q₁] ⟨u, huS⟩ = 1 := by
      rw [endCount_singleton_eq]; rcases hQ1_end with h | h
      · rw [if_pos h, if_neg (h ▸ Q₁.ne_ends.symm)]
      · rw [if_neg (h ▸ Q₁.ne_ends), if_pos h]
    have hQ2u : endCount [Q₂] ⟨u, huS⟩ = 1 := by
      rw [endCount_singleton_eq]; rcases hQ2_end with h | h
      · rw [if_pos h, if_neg (h ▸ Q₂.ne_ends.symm)]
      · rw [if_neg (h ▸ Q₂.ne_ends), if_pos h]
    have hQu2 : endCount (Q₁ :: Q₂ :: L_R_rest) ⟨u, huS⟩ = 2 := by
      rw [endCount_cons_add, endCount_cons_add, hrest_u0]
      rw [endCount_singleton_eq] at hQ1u hQ2u; omega
    omega
  have hec_Sc : ∀ z : (Sᶜ : Set V), z.1 ≠ u → endCount L z.1 = endCount L_R z := by
    intro z hzu
    have h1 := hec_L_comb z.1; rw [if_neg hzu, hec_R_lift z.1, dif_pos (show z.1 ∉ S from z.2)] at h1
    have hPz : endCount [P₁, P₂, P₃] z.1 = 0 := by
      have hnot : ∀ P ∈ [P₁, P₂, P₃], P.fst ≠ z.1 ∧ P.snd ≠ z.1 := fun P hP =>
        ⟨fun h => (hP_supp P hP z.1 (h ▸ P.walk.start_mem_support)).elim z.2 hzu,
         fun h => (hP_supp P hP z.1 (h ▸ P.walk.end_mem_support)).elim z.2 hzu⟩
      simp only [endCount_cons_add, endCount_nil, add_zero]
      simp [(hnot P₁ (by simp)).1, (hnot P₁ (by simp)).2, (hnot P₂ (by simp)).1, (hnot P₂ (by simp)).2,
        (hnot P₃ (by simp)).1, (hnot P₃ (by simp)).2]
    have h2 := hec_R_rest z (fun h => hzu (congrArg Subtype.val h))
    rw [show (⟨z.1, show z.1 ∉ S from z.2⟩ : (Sᶜ : Set V)) = z from Subtype.ext rfl] at h1
    omega
  have hec_S : ∀ x : Sc, endCount L (val x) = if x = a ∨ x = b then 1 else if x = hit then 2 else 0 := by
    intro x
    have h1 := hec_L_comb (val x)
    have hxu : val x ≠ u := fun h => huS (h ▸ hval_mem x)
    rw [if_neg hxu, hec_R_lift (val x), dif_neg (by push Not; exact hval_mem x), zero_add, hP_ec x] at h1
    omega
  have hcl : IsCleanDecomp G L := by
    refine ⟨⟨hdisj_L, hcov_L⟩, ?_, ?_⟩
    · intro z hz; by_cases hzS : z ∈ S
      · obtain ⟨xc, rfl⟩ := hS_sub z hzS
        have h1 := hec_S xc; have hd := hdeg_S xc
        by_cases hab_x : xc = a ∨ xc = b
        · rw [if_pos hab_x] at h1; exact h1
        · rw [if_neg hab_x] at hd; exact absurd (by rw [hd]; exact ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hz)
      · by_cases hzu : z = u
        · rw [hzu, hdeg_u] at hz; exact absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr hz)
        · rw [hec_Sc ⟨z, hzS⟩ hzu]
          have hd := hR_deg ⟨z, hzS⟩; rw [if_neg hzu, add_zero] at hd
          exact hcl_R.2.1 ⟨z, hzS⟩ (by rw [hd]; exact hz)
    · intro z hz; by_cases hzS : z ∈ S
      · obtain ⟨xc, rfl⟩ := hS_sub z hzS
        have h1 := hec_S xc; have hd := hdeg_S xc
        by_cases hab_x : xc = a ∨ xc = b
        · rw [if_pos hab_x] at hd; exact absurd (by rw [hd]; exact ⟨1, rfl⟩) (Nat.not_odd_iff_even.mpr hz)
        · rw [if_neg hab_x] at h1; split_ifs at h1; exact Or.inr h1; exact Or.inl h1
      · by_cases hzu : z = u
        · rw [hzu]; exact Or.inl hec_u
        · rw [hec_Sc ⟨z, hzS⟩ hzu]
          have hd := hR_deg ⟨z, hzS⟩; rw [if_neg hzu, add_zero] at hd
          exact hcl_R.2.2 ⟨z, hzS⟩ (by rw [hd]; exact hz)
  have hB0_card : B₀.card = B₀_R.card + 3 := by
    let B₀_S : Finset V := B₀.filter (fun z => z ∈ S)
    have hpart : B₀_S.card + (B₀.filter (fun z => z ∉ S)).card = B₀.card :=
      Finset.card_filter_add_card_filter_not (fun z => z ∈ S)
    have hR_eq : (B₀.filter (fun z => z ∉ S)).card = B₀_R.card := by
      have himg : B₀_R.image Subtype.val = B₀.filter (fun z => z ∉ S) := by
        ext z; simp only [Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨w, hw, h⟩ => h ▸ ⟨(hB0_R_iff w).mp hw, w.2⟩, fun ⟨hzB, hzS⟩ => ⟨⟨z, hzS⟩, (hB0_R_iff ⟨z, hzS⟩).mpr hzB, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hS_eq : B₀_S.card = 3 := by
      have himg : ((Finset.univ.erase a).erase b).image val = B₀_S := by
        ext z; simp only [B₀_S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxb, hxa⟩, rfl⟩; exact ⟨hfull x hxa hxb, hval_mem x⟩
        · rintro ⟨hzB, hzS⟩
          obtain ⟨xc, rfl⟩ := hS_sub z hzS
          have hxc_ev := hB₀ (val xc) hzB
          have hne : xc ≠ a ∧ xc ≠ b := by
            constructor <;> (intro h; have hd := hdeg_S xc; rw [h] at hd hxc_ev; simp at hd; rw [hd] at hxc_ev; exact absurd hxc_ev (by decide))
          exact ⟨xc, ⟨hne.2, hne.1⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hval_inj, h3_card]
    omega
  have hS_le : (B₀ ∩ evenSupport G L).card ≤ (B₀_R ∩ evenSupport R L_R).card + 1 := by
    have hsub : B₀ ∩ evenSupport G L ⊆ insert (val hit) ((B₀_R ∩ evenSupport R L_R).image Subtype.val) := by
      intro z hz
      have ⟨hzB, hzS_G⟩ := Finset.mem_inter.mp hz; have ⟨hzE, hz2⟩ := mem_evenSupport.mp hzS_G
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_inter]
      by_cases hzS : z ∈ S
      · left
        obtain ⟨xc, rfl⟩ := hS_sub z hzS
        have h1 := hec_S xc; rw [hz2] at h1
        by_cases h1ab : xc = a ∨ xc = b
        · rw [if_pos h1ab] at h1; omega
        · rw [if_neg h1ab] at h1
          by_cases hxh : xc = hit
          · exact congrArg val hxh
          · rw [if_neg hxh] at h1; omega
      · right
        have hzu : z ≠ u := fun h => by rw [h, hec_u] at hz2; omega
        refine ⟨⟨z, hzS⟩, ⟨(hB0_R_iff ⟨z, hzS⟩).mpr hzB, mem_evenSupport.mpr ⟨?_, ?_⟩⟩, rfl⟩
        · have hd := hR_deg ⟨z, hzS⟩; rw [if_neg hzu, add_zero] at hd; rw [hd]; exact hzE
        · rw [← hec_Sc ⟨z, hzS⟩ hzu]; exact hz2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (val hit) ((B₀_R ∩ evenSupport R L_R).image Subtype.val)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h2
    change 2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card at hbud_R
    omega
  exact ⟨L, hcl, by change 2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card at hbud_R; omega⟩

/-- Bridge any two `Fintype (H.neighborSet x)` instances on `H.degree x` in O(1) without `whnf`. -/
private lemma degree_eq_fintype {W : Type*} (H : SimpleGraph W) (x : W)
    (i₁ i₂ : Fintype (H.neighborSet x)) :
    @SimpleGraph.degree W H x i₁ = @SimpleGraph.degree W H x i₂ := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma even_degree_of_eq {W : Type*} (H : SimpleGraph W) (x : W)
    {i₁ i₂ : Fintype (H.neighborSet x)} {k : ℕ}
    (hk : @SimpleGraph.degree W H x i₁ = k) (hev : Even k) :
    Even (@SimpleGraph.degree W H x i₂) := by
  cases Subsingleton.elim i₁ i₂; rw [hk]; exact hev

/-- Construct the `hIH` decomposition on `R = G.induce Sᶜ` and split at deg-2 `u` for Type 4. -/
private lemma c4_k5e_detach_only_e1_R {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ z : V, G.degree z ≤ 5)
    {S : Set V} [Fintype (Sᶜ : Set V)] {u v t₁ t₂ t₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (huS : u ∉ S) (hvS : v ∉ S) (ht1S : t₁ ∈ S) (ht2S : t₂ ∈ S) (ht3S : t₃ ∉ S)
    (ht3_ne_v : t₃ ≠ v)
    (hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → q = u ∧ (p = t₁ ∨ p = t₂))
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hIH : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → (∀ z, H.degree z ≤ 5) →
        C3HalfCleanMasterSkeleton.HalfCleanExc H) :
    let R := G.induce Sᶜ
    (∀ z : (Sᶜ : Set V), R.degree z + (if z.1 = u then 2 else 0) = G.degree z.1) ∧
    ∃ (B₀_R : Finset (Sᶜ : Set V)) (L_R : List (PathPiece R))
      (Q₁ Q₂ : PathPiece R) (L_R_rest : List (PathPiece R)),
      (∀ z : (Sᶜ : Set V), z ∈ B₀_R ↔ z.1 ∈ B₀) ∧
      IsCleanDecomp R L_R ∧
      2 * (B₀_R ∩ evenSupport R L_R).card ≤ B₀_R.card ∧
      PairwiseEdgeDisj (Q₁ :: Q₂ :: L_R_rest) ∧
      edgeUnion (Q₁ :: Q₂ :: L_R_rest) = R.edgeSet ∧
      (Q₁.fst = ⟨u, huS⟩ ∨ Q₁.snd = ⟨u, huS⟩) ∧
      (Q₂.fst = ⟨u, huS⟩ ∨ Q₂.snd = ⟨u, huS⟩) ∧
      endCount L_R_rest ⟨u, huS⟩ = 0 ∧
      (∀ z : (Sᶜ : Set V), z ≠ ⟨u, huS⟩ → endCount (Q₁ :: Q₂ :: L_R_rest) z = endCount L_R z) := by
  let R := G.induce Sᶜ
  have hR_conn : R.Connected :=
    connected_induce_compl_of_attach_uv hconn S huS hvS huv (fun a b hab ha hb => Or.inl (hcross a b hab ha hb).1)
  have hcard_R_lt : Fintype.card (Sᶜ : Set V) < Fintype.card V := by
    have hpos : 0 < Fintype.card {z : V // z ∈ S} := Fintype.card_pos_iff.mpr ⟨⟨t₁, ht1S⟩⟩
    have hsum := Fintype.card_subtype_compl (fun z : V => z ∈ S)
    have hle := Fintype.card_subtype_le (fun z : V => z ∈ S)
    have h1 : Fintype.card (Sᶜ : Set V) = Fintype.card {z : V // ¬ z ∈ S} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  have hR_deg : ∀ z : (Sᶜ : Set V), R.degree z + (if z.1 = u then 2 else 0) = G.degree z.1 := by
    intro z; by_cases hzu : z.1 = u
    · rw [if_pos hzu, hzu, hdeg_u]
      have hN : R.neighborFinset z = {⟨v, hvS⟩, ⟨t₃, ht3S⟩} := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hm : w.1 ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u w.1).mpr (hzu ▸ hw)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact absurd (h ▸ ht1S) w.2
          · exact absurd (h ▸ ht2S) w.2
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · change G.Adj z.1 v; rw [hzu]; exact huv
          · change G.Adj z.1 t₃; rw [hzu]
            exact (G.mem_neighborFinset u t₃).mp (by rw [hNu]; simp)
      rw [← R.card_neighborFinset_eq_degree, hN, Finset.card_pair (fun h => ht3_ne_v (congrArg Subtype.val h).symm)]
    · rw [if_neg hzu, add_zero]
      have hN : (R.neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨w', hw', h⟩ => h ▸ hw', fun hw => ⟨⟨w, fun h => hzu (hcross w z.1 hw.symm h z.2).1⟩, hw, rfl⟩⟩
      rw [← R.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, ← hN,
        Finset.card_image_of_injective _ Subtype.val_injective]
  have hR_du : R.degree ⟨u, huS⟩ = 2 := by have h := hR_deg ⟨u, huS⟩; simp only [↓reduceIte] at h; omega
  have hR_dv : R.degree ⟨v, hvS⟩ = 4 := by have h := hR_deg ⟨v, hvS⟩; simp only [huv.ne.symm, ↓reduceIte, add_zero] at h; omega
  have hR_Δ : ∀ z : (Sᶜ : Set V), R.degree z ≤ 5 := fun z => by have h := hR_deg z; have := hΔ z.1; omega
  have hR_notExc : ¬ IsBPException R := by
    rintro (hK3 | hK5 | hK5eR)
    · have := (degree_ge_of_isBPException (Or.inl hK3) ⟨v, hvS⟩).1 hK3; omega
    · have := (degree_ge_of_isBPException (Or.inr (Or.inl hK5)) ⟨u, huS⟩).2.1 hK5; omega
    · have := (degree_ge_of_isBPException (Or.inr (Or.inr hK5eR)) ⟨u, huS⟩).2.2.1 hK5eR; omega
  let eR : (Sᶜ : Set V) ≃ Fin (Fintype.card (Sᶜ : Set V)) := Fintype.equivFin (Sᶜ : Set V)
  let Rfin : SimpleGraph (Fin (Fintype.card (Sᶜ : Set V))) := SimpleGraph.comap eR.symm R
  have hR_iso : R ≃g Rfin := { toEquiv := eR, map_rel_iff' := fun {a b} => by simp [Rfin] }
  have hR_hc : C3HalfCleanMasterSkeleton.HalfCleanExc R :=
    halfCleanExc_of_iso hR_iso.symm (hIH (Fin (Fintype.card (Sᶜ : Set V))) Rfin
      (by rw [Fintype.card_fin]; exact hcard_R_lt) (hR_iso.connected_iff.mp hR_conn)
      (fun x => by rw [← hR_iso.symm.degree_eq x]; exact hR_Δ _))
  let B₀_R : Finset (Sᶜ : Set V) := Finset.univ.filter (fun z : (Sᶜ : Set V) => z.1 ∈ B₀)
  have hB0_R_ev : ∀ z ∈ B₀_R, Even (R.degree z) := by
    intro z hz; have h1 := hB₀ z.1 (Finset.mem_filter.mp hz).2; have h2 := hR_deg z
    by_cases hzu : z.1 = u
    · rw [if_pos hzu] at h2; obtain ⟨k, hk⟩ := h1; exact ⟨k - 1, by omega⟩
    · rw [if_neg hzu] at h2; rw [show R.degree z = G.degree z.1 by omega]; exact h1
  obtain ⟨L_R, hcl_R, hbud_R⟩ := hR_hc B₀_R hB0_R_ev
  rw [if_neg (fun h => hR_notExc h.1), add_zero] at hbud_R
  obtain ⟨Q₁, Q₂, L_R_rest, hdisj_R, hun_R, hQ1_end, hQ2_end, hrest_u0, hec_R_rest⟩ :=
    cut_vertex_deg2_split hcl_R (show R.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv) hR_du
  exact ⟨hR_deg, B₀_R, L_R, Q₁, Q₂, L_R_rest, fun z => by simp [B₀_R], hcl_R, hbud_R,
    hdisj_R, hun_R, hQ1_end, hQ2_end, hrest_u0, hec_R_rest⟩

/-- **Type 4 Detachment (`c4_k5e_detach_only_e1`):**
If `H_of c = K₅ - e` contains `e₁ = s(t₁, t₂)` and avoids `e₂, t₃, w₃`, and `c ∈ E_full`,
then `G` is solved DIRECTLY via `hIH` on `G.induce Sᶜ` (`d(u) = 2, d(v) = 4`, `¬ IsBPException`)
plus our 3-path cut-vertex detachment at `u`! -/
lemma c4_k5e_detach_only_e1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ z : V, G.degree z ≤ 5)
    {u v t₁ t₂ t₃ w₁ w₂ w₃ : V}
    (huv : G.Adj u v) (hdeg_u : G.degree u = 4) (hdeg_v : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, t₁, t₂, t₃})
    (hNv : G.neighborFinset v = {u, w₁, w₂, w₃})
    (hnt : ¬ G.Adj t₁ t₂) (hnw : ¬ G.Adj w₁ w₂)
    (htw : t₃ ≠ w₃) (he12 : s(t₁, t₂) ≠ s(w₁, w₂))
    (ht₁₂ : t₁ ≠ t₂) (hw₁₂ : w₁ ≠ w₂)
    [DecidableRel (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).Adj]
    {B₀ : Finset V} (hB₀ : ∀ z ∈ B₀, Even (G.degree z))
    (hIH : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → (∀ z, H.degree z ≤ 5) →
        C3HalfCleanMasterSkeleton.HalfCleanExc H)
    (c : (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).ConnectedComponent)
    (hK5e : C5HalfCleanCore.IsK5MinusE ((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
      {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}))
    (hfull : ∀ x : {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c},
      Even (((bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).induce
        {x : {z : V // z ≠ u ∧ z ≠ v} | (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk x = c}).degree x) →
      x.1.1 ∈ B₀)
    (ht1_in : ∀ ht1 : t₁ ≠ u ∧ t₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₁, ht1⟩ = c)
    (ht2_in : ∀ ht2 : t₂ ≠ u ∧ t₂ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₂, ht2⟩ = c)
    (ht3_out : ∀ ht3 : t₃ ≠ u ∧ t₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨t₃, ht3⟩ ≠ c)
    (hw1_out : ∀ hw1 : w₁ ≠ u ∧ w₁ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₁, hw1⟩ ≠ c)
    (hw2_out : ∀ hw2 : w₂ ≠ u ∧ w₂ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₂, hw2⟩ ≠ c)
    (hw3_out : ∀ hw3 : w₃ ≠ u ∧ w₃ ≠ v, (bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂).connectedComponentMk ⟨w₃, hw3⟩ ≠ c) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let G' := bpC4Graph G u v t₁ t₂ w₁ w₂ ht₁₂ hw₁₂
  let Sc : Set {z : V // z ≠ u ∧ z ≠ v} := {x | G'.connectedComponentMk x = c}
  let Hc := G'.induce Sc
  let S : Set V := {z : V | ∃ hz : z ≠ u ∧ z ≠ v, G'.connectedComponentMk ⟨z, hz⟩ = c}
  obtain ⟨hut₁, hut₂, hut₃, hvw₁, hvw₂, hvw₃, ht1_ne, ht2_ne, ht3_ne, hw1_ne, hw2_ne, hw3_ne, _⟩ :=
    c4_distinct_facts huv hdeg_u hdeg_v hNu hNv
  have huS : u ∉ S := fun ⟨h, _⟩ => h.1 rfl
  have hvS : v ∉ S := fun ⟨h, _⟩ => h.2 rfl
  have ht1S : t₁ ∈ S := ⟨ht1_ne, ht1_in ht1_ne⟩
  have ht2S : t₂ ∈ S := ⟨ht2_ne, ht2_in ht2_ne⟩
  have ht3S : t₃ ∉ S := fun ⟨_, h⟩ => ht3_out ht3_ne h
  have hw1S : w₁ ∉ S := fun ⟨_, h⟩ => hw1_out hw1_ne h
  have hw2S : w₂ ∉ S := fun ⟨_, h⟩ => hw2_out hw2_ne h
  have hw3S : w₃ ∉ S := fun ⟨_, h⟩ => hw3_out hw3_ne h
  have hcross : ∀ p q : V, G.Adj p q → p ∈ S → q ∉ S → q = u ∧ (p = t₁ ∨ p = t₂) := by
    intro p q hpq hpS hqS
    by_cases hqu : q = u
    · refine ⟨hqu, ?_⟩
      have hp : p ∈ ({v, t₁, t₂, t₃} : Finset V) := hNu ▸ (G.mem_neighborFinset u p).mpr (hqu ▸ hpq.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact absurd hpS hvS
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hpS ht3S
    by_cases hqv : q = v
    · exfalso
      have hp : p ∈ ({u, w₁, w₂, w₃} : Finset V) := hNv ▸ (G.mem_neighborFinset v p).mpr (hqv ▸ hpq.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact huS hpS
      · exact hw1S hpS
      · exact hw2S hpS
      · exact hw3S hpS
    · exfalso; rcases hpS with ⟨hp_ne, hp_c⟩
      exact hqS ⟨⟨hqu, hqv⟩, (ConnectedComponent.sound (show G'.Adj ⟨p, hp_ne⟩ ⟨q, hqu, hqv⟩ from Or.inl hpq).reachable).symm.trans hp_c⟩
  obtain ⟨hR_deg, B₀_R, L_R, Q₁, Q₂, L_R_rest, hB0_R_iff, hcl_R, hbud_R,
      hdisj_R, hun_R, hQ1_end, hQ2_end, hrest_u0, hec_R_rest⟩ :=
    c4_k5e_detach_only_e1_R hconn hΔ huv hdeg_u hdeg_v hNu huS hvS ht1S ht2S ht3S
      ht3_ne.2 hcross hB₀ hIH
  obtain ⟨hcard5, a, b, hab, hadj_Hc⟩ := hK5e
  have hdeg_Hc := isK5MinusE_degree hcard5 hab hadj_Hc
  let t1c : Sc := ⟨⟨t₁, ht1_ne⟩, ht1_in ht1_ne⟩
  let t2c : Sc := ⟨⟨t₂, ht2_ne⟩, ht2_in ht2_ne⟩
  have ht12c : t1c ≠ t2c := fun h => ht₁₂ (congrArg (fun q : Sc => q.1.1) h)
  have ht12_not_ab : s(t1c, t2c) ≠ s(a, b) := (hadj_Hc t1c t2c ht12c).mp (Or.inr (Or.inl rfl))
  have h3_card : ((Finset.univ.erase a).erase b).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard5]
  have hreal_S : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q →
      (G.Adj p q ↔ s(p, q) ≠ s(a.1.1, b.1.1) ∧ s(p, q) ≠ s(t₁, t₂)) := by
    intro p q hpS hqS hpq
    let pc : Sc := ⟨⟨p, hpS.choose⟩, hpS.choose_spec⟩
    let qc : Sc := ⟨⟨q, hqS.choose⟩, hqS.choose_spec⟩
    have hpc_ne : pc ≠ qc := fun h => hpq (congrArg (fun k : Sc => k.1.1) h)
    have h1 := hadj_Hc pc qc hpc_ne
    have h_ab : s(p, q) = s(a.1.1, b.1.1) ↔ s(pc, qc) = s(a, b) := by
      constructor <;> (intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg (fun k : Sc => k.1.1) h1, congrArg (fun k : Sc => k.1.1) h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg (fun k : Sc => k.1.1) h1, congrArg (fun k : Sc => k.1.1) h2⟩)
    constructor
    · intro hG
      refine ⟨fun h => (h1.mp (Or.inl hG)) (h_ab.mp h), fun h => ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnt hG; exact hnt hG.symm
    · rintro ⟨hnab, hnt12⟩
      rcases h1.mpr (fun h => hnab (h_ab.mpr h)) with hG | he1 | he2
      · exact hG
      · exact absurd he1 hnt12
      · exfalso; rcases Sym2.eq_iff.mp he2 with ⟨h', _⟩ | ⟨h', _⟩
        · exact hw1S (h' ▸ hpS)
        · exact hw2S (h' ▸ hpS)
  obtain ⟨P₁, P₂, P₃, hit, hP_disj, hP_un, hP_supp, hP1_end, hP2_end, hP_u2, hP_ec⟩ :=
    k5e_subdiv_3paths_any (S := S) (fun x : Sc => x.1.1) (fun _ _ h => Subtype.ext (Subtype.ext h))
      (fun x => show x.1.1 ∈ S from ⟨x.1.2, x.2⟩) (fun p hpS => ⟨⟨⟨p, hpS.choose⟩, hpS.choose_spec⟩, rfl⟩)
      hcard5 huS hab ht12c ht12_not_ab rfl rfl hut₁ hut₂ hcross hreal_S
  have hdeg_S_eq : ∀ x : Sc, G.degree x.1.1 = if x = a ∨ x = b then 3 else 4 := fun x => by
    have hd := bpC4Graph_degree_eq huv hdeg_u hdeg_v hNu hNv hnt hnw htw he12 ht₁₂ hw₁₂ x.1
    have hxt : x.1.1 ≠ t₃ := fun h => ht3S (h ▸ ⟨x.1.2, x.2⟩)
    have hxw : x.1.1 ≠ w₃ := fun h => hw3S (h ▸ ⟨x.1.2, x.2⟩)
    change ((G'.degree x.1 + if x.1.1 = t₃ then 1 else 0) + if x.1.1 = w₃ then 1 else 0) = G.degree x.1.1 at hd
    rw [if_neg hxt, if_neg hxw, add_zero, add_zero] at hd
    rw [← hd, ← degree_induce_component c x]
    exact (degree_eq_fintype Hc x _ _).trans (hdeg_Hc x)
  have hfull' : ∀ x : Sc, x ≠ a → x ≠ b → x.1.1 ∈ B₀ := fun x hxa hxb => by
    have h := hdeg_Hc x; rw [if_neg (not_or.mpr ⟨hxa, hxb⟩)] at h
    exact hfull x (even_degree_of_eq Hc x h ⟨2, rfl⟩)
  exact c4_k5e_detach_only_e1_glue huS hdeg_u (fun x : Sc => x.1.1)
    (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun x => show x.1.1 ∈ S from ⟨x.1.2, x.2⟩)
    (fun p hpS => ⟨⟨⟨p, hpS.choose⟩, hpS.choose_spec⟩, rfl⟩)
    h3_card hdeg_S_eq hR_deg hB₀ hfull' hB0_R_iff
    hcl_R hbud_R hdisj_R hun_R hQ1_end hQ2_end hrest_u0 hec_R_rest
    hP_disj hP_un hP_supp hP1_end hP2_end hP_u2 hP_ec

end Erdos583.C5R2H1Bridge
