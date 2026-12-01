import C1SeriesInline

/-!
# Universal `PTree` Cut-Vertex Closure & Double-Degree-2 Contraction (`C1PTreeCut`)

Imports `C1SeriesInline` (and transitively `C5BlockExt`, `C5BlockReduction`).
Zero duplicated definitions. Works for ARBITRARY maximum degree `Δ` (both `H1` and `H2`)!

Main exported theorems:
1. `pTree_cutVertex`: Full `PTree` closure across ANY cut-vertex `G = G[S₁] ∪_c G[S₂]`.
2. `pTree_of_card_one`: Base case `PTree G` for `|V| = 1`.
3. `pTree_of_twoConn_induce`: Local block-cut theorem — if `G` is connected and every
   2-connected induced subgraph `G.induce S` satisfies `PTree`, then `G` satisfies FULL `PTree G`!
4. `pTree_of_twoConnected`: Global `Fin k` version — if every 2-connected `B : SimpleGraph (Fin k)`
   satisfies `PTree B`, then every connected finite graph `G` satisfies FULL `PTree G`.
5. `pDagger_of_double_contract`, `pTree_double_deg2`, `not_adj_of_triple_deg2`,
   `pTree_double_deg2_fin`: Unconditional `PTree` lift when two adjacent degree-2 vertices
   `a - w - b` (`x - a - w - b`, `¬Adj a b`, `¬Adj x b`) are contracted twice (`B''` on `n - 2`
   vertices), solving `PDagger B w` (and hence full `PTree B`) for ALL `Δ` and EVEN/ODD `n`!
-/

namespace Erdos583.C1PTreeCut

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C1SeriesInline

/- ## 1. Pure Arithmetic Helpers for Cut-Vertex `PTree` Propagation -/

/-- Exact demand `t₁(c) ∈ {0, 1, 2}` queried on side `S₁` given root endpoint count `e₂`
on side `S₂` and target demand `tc ∈ {0, 1, 2}` at cut-vertex `c`. -/
def cutVertexTarget (e₂ tc : ℕ) : ℕ :=
  if e₂ = 0 then tc
  else if e₂ = 1 then (if tc = 1 then 0 else 1)
  else 2 - tc

lemma cutVertexTarget_le_two (e₂ tc : ℕ) (htc : tc ≤ 2) : cutVertexTarget e₂ tc ≤ 2 := by
  unfold cutVertexTarget
  split_ifs <;> omega

/-- Universal merge-count witness `m ≤ min e₁ e₂` achieving
`|e₁ + e₂ - 2m - tc| ≤ |e₁ - cutVertexTarget e₂ tc| + (e₂ - 2)` for ALL `e₁, e₂` and `tc ≤ 2`. -/
lemma cutVertex_merge_bound (e₁ e₂ tc : ℕ) (htc : tc ≤ 2) :
    let m := min (min e₁ e₂) ((e₁ + e₂ - tc) / 2)
    m ≤ e₁ ∧ m ≤ e₂ ∧
      Nat.dist (e₁ + e₂ - 2 * m) tc ≤ Nat.dist e₁ (cutVertexTarget e₂ tc) + (e₂ - 2) := by
  dsimp only
  refine ⟨le_trans (min_le_left _ _) (min_le_left _ _),
          le_trans (min_le_left _ _) (min_le_right _ _), ?_⟩
  unfold cutVertexTarget Nat.dist
  split_ifs <;> omega

/- ## 2. `pTree_cutVertex`: Full `PTree` Propagation Across a Cut-Vertex -/

/-- Inclusion graph homomorphism `G.induce S →g G`. -/
private def indHom {V : Type*} (G : SimpleGraph V) (S : Set V) : G.induce S →g G where
  toFun := Subtype.val
  map_rel' := id

@[simp] private lemma indHom_apply {V : Type*} (G : SimpleGraph V) (S : Set V) (x : S) :
    indHom G S x = x.1 := rfl

private lemma indHom_injective {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Function.Injective (indHom G S) :=
  Subtype.val_injective

private lemma image_indHom_edgeSet_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (a b : V) :
    s(a, b) ∈ Sym2.map (indHom G S) '' (G.induce S).edgeSet ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  constructor
  · rintro ⟨e, he, heq⟩
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    simp only [Sym2.map_mk, indHom_apply, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he, u.2, v.2⟩
    · exact ⟨he.symm, v.2, u.2⟩
  · rintro ⟨hab, ha, hb⟩
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩

/-- Endpoint count of `M = L.map (indHom G S)` vanishes outside `S`. -/
private lemma endCount_map_indHom_eq_zero_of_notMem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (L : List (PathPiece (G.induce S)))
    {v : V} (hv : v ∉ S) :
    endCount (L.map (PathPiece.map (indHom G S) (indHom_injective G S))) v = 0 := by
  induction L with
  | nil => simp [endCount]
  | cons P tl ih =>
    simp only [List.map_cons, endCount_cons]
    have hne1 : v ≠ P.fst.1 := fun h => hv (h ▸ P.fst.2)
    have hne2 : v ≠ P.snd.1 := fun h => hv (h ▸ P.snd.2)
    simp [PathPiece.map, indHom_apply, hne1, hne2, ih]

/-- Cardinality identity `|S₁| + |S₂| = |V| + 1` for a cut-vertex split `S₁ ∩ S₂ = {c}`,
`S₁ ∪ S₂ = univ`. -/
private lemma card_add_card_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (S₁ S₂ : Set V) [Fintype S₁] [Fintype S₂]
    (hc₁ : c ∈ S₁) (hc₂ : c ∈ S₂)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = c)
    (hcover : ∀ v, v ∈ S₁ ∨ v ∈ S₂) :
    Fintype.card S₁ + Fintype.card S₂ = Fintype.card V + 1 := by
  classical
  have h1 : Fintype.card S₁ = (Finset.univ.filter (· ∈ S₁)).card :=
    Fintype.card_of_subtype (Finset.univ.filter (· ∈ S₁)) (by simp)
  have h2 : Fintype.card S₂ = (Finset.univ.filter (· ∈ S₂)).card :=
    Fintype.card_of_subtype (Finset.univ.filter (· ∈ S₂)) (by simp)
  rw [h1, h2, ← Finset.card_union_add_card_inter]
  have hu : Finset.univ.filter (· ∈ S₁) ∪ Finset.univ.filter (· ∈ S₂) = Finset.univ := by
    ext v; simp [hcover v]
  have hi : Finset.univ.filter (· ∈ S₁) ∩ Finset.univ.filter (· ∈ S₂) = {c} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨hv1, hv2⟩ => hinter v hv1 hv2, fun h => h ▸ ⟨hc₁, hc₂⟩⟩
  rw [hu, hi, Finset.card_univ, Finset.card_singleton]

/-- Lift `L₁, L₂` from `G[S₁], G[S₂]` and merge `m` pairs at cut-vertex `c`. -/
private lemma lift_and_merge_cutVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (c : V) (S₁ S₂ : Set V)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = c)
    (hedges : ∀ u v, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    {L₁ : List (PathPiece (G.induce S₁))} {L₂ : List (PathPiece (G.induce S₂))}
    (hdec₁ : IsPathListDecomp (G.induce S₁) L₁)
    (hdec₂ : IsPathListDecomp (G.induce S₂) L₂)
    (hc₁ : c ∈ S₁) (hc₂ : c ∈ S₂)
    (m : ℕ) (hm₁ : m ≤ endCount L₁ ⟨c, hc₁⟩) (hm₂ : m ≤ endCount L₂ ⟨c, hc₂⟩) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L c = endCount L₁ ⟨c, hc₁⟩ + endCount L₂ ⟨c, hc₂⟩ - 2 * m ∧
      (∀ v : S₁, v.1 ≠ c → endCount L v.1 = endCount L₁ v) ∧
      (∀ v : S₂, v.1 ≠ c → endCount L v.1 = endCount L₂ v) := by
  let M₁ := L₁.map (PathPiece.map (indHom G S₁) (indHom_injective G S₁))
  let M₂ := L₂.map (PathPiece.map (indHom G S₂) (indHom_injective G S₂))
  have hpd₁ : PairwiseEdgeDisj M₁ := hdec₁.1.map _ _
  have hpd₂ : PairwiseEdgeDisj M₂ := hdec₂.1.map _ _
  have hsupp₁ : ∀ P ∈ M₁, ∀ v ∈ P.walk.support, v ∈ S₁ := by
    intro P hP v hv
    rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
    rw [PathPiece.map_support, List.mem_map] at hv
    rcases hv with ⟨u, _, rfl⟩
    exact u.2
  have hsupp₂ : ∀ Q ∈ M₂, ∀ v ∈ Q.walk.support, v ∈ S₂ := by
    intro Q hQ v hv
    rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
    rw [PathPiece.map_support, List.mem_map] at hv
    rcases hv with ⟨u, _, rfl⟩
    exact u.2
  have hdisj₁₂ : Disjoint (edgeUnion M₁) (edgeUnion M₂) := by
    rw [edgeUnion_map, edgeUnion_map, hdec₁.2, hdec₂.2, Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ a b =>
    rw [image_indHom_edgeSet_iff] at he₁ he₂
    exact he₁.1.ne ((hinter a he₁.2.1 he₂.2.1).trans (hinter b he₁.2.2 he₂.2.2).symm)
  have hunion : edgeUnion M₁ ∪ edgeUnion M₂ = G.edgeSet := by
    rw [edgeUnion_map, edgeUnion_map, hdec₁.2, hdec₂.2]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, image_indHom_edgeSet_iff, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1),
      fun hab => (hedges a b hab).elim (fun h1 => Or.inl ⟨hab, h1⟩) (fun h2 => Or.inr ⟨hab, h2⟩)⟩
  have he₁ : endCount M₁ c = endCount L₁ ⟨c, hc₁⟩ :=
    endCount_map_apply (indHom G S₁) (indHom_injective G S₁) L₁ ⟨c, hc₁⟩
  have he₂ : endCount M₂ c = endCount L₂ ⟨c, hc₂⟩ :=
    endCount_map_apply (indHom G S₂) (indHom_injective G S₂) L₂ ⟨c, hc₂⟩
  obtain ⟨L, hpdL, hunionL, _, _, hendc, hendne⟩ :=
    exists_merge_at c S₁ S₂ hinter M₁ M₂ hpd₁ hpd₂ hdisj₁₂ hsupp₁ hsupp₂ m
      (he₁.symm ▸ hm₁) (he₂.symm ▸ hm₂)
  refine ⟨L, ⟨hpdL, hunionL.trans hunion⟩, ?_, ?_, ?_⟩
  · omega
  · intro v hvc
    have hv1 : endCount M₁ v.1 = endCount L₁ v :=
      endCount_map_apply (indHom G S₁) (indHom_injective G S₁) L₁ v
    have hv2 : endCount M₂ v.1 = 0 :=
      endCount_map_indHom_eq_zero_of_notMem G S₂ L₂ (fun h2 => hvc (hinter v.1 v.2 h2))
    rw [hendne v.1 hvc, hv1, hv2, add_zero]
  · intro v hvc
    have hv1 : endCount M₁ v.1 = 0 :=
      endCount_map_indHom_eq_zero_of_notMem G S₁ L₁ (fun h1 => hvc (hinter v.1 h1 v.2))
    have hv2 : endCount M₂ v.1 = endCount L₂ v :=
      endCount_map_apply (indHom G S₂) (indHom_injective G S₂) L₂ v
    rw [hendne v.1 hvc, hv1, hv2, zero_add]

/-- Partition of `∑_{v ∈ univ.erase c} f v` across `S₁ \ {c}` and `S₂ \ {c}`. -/
private lemma sum_erase_cutVertex_split {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (S₁ S₂ : Set V) [Fintype S₁] [Fintype S₂]
    (hc₁ : c ∈ S₁) (hc₂ : c ∈ S₂)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = c)
    (hcover : ∀ v, v ∈ S₁ ∨ v ∈ S₂)
    (f : V → ℕ) :
    (∑ v ∈ Finset.univ.erase c, f v) =
      (∑ u ∈ Finset.univ.erase (⟨c, hc₁⟩ : S₁), f u.1) +
      (∑ u ∈ Finset.univ.erase (⟨c, hc₂⟩ : S₂), f u.1) := by
  classical
  let A₁ : Finset V := (Finset.univ.erase c).filter (· ∈ S₁)
  let A₂ : Finset V := (Finset.univ.erase c).filter (· ∈ S₂)
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [A₁, A₂, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hv1 hv2
    exact hv1.1 (hinter v hv1.2 hv2.2)
  have hunion : A₁ ∪ A₂ = Finset.univ.erase c := by
    ext v
    simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun h => h.elim And.left And.left,
      fun hne => (hcover v).elim (fun h1 => Or.inl ⟨hne, h1⟩) (fun h2 => Or.inr ⟨hne, h2⟩)⟩
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · refine (Finset.sum_bij (fun (u : S₁) _ => u.1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro u hu
      simp only [A₁, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h), u.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro v hv
      simp only [A₁, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hv
      exact ⟨⟨v, hv.2⟩, Finset.mem_erase.mpr ⟨fun h => hv.1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
  · refine (Finset.sum_bij (fun (u : S₂) _ => u.1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro u hu
      simp only [A₂, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h), u.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro v hv
      simp only [A₂, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hv
      exact ⟨⟨v, hv.2⟩, Finset.mem_erase.mpr ⟨fun h => hv.1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩

/-- Helper for `pTree_cutVertex` when the root `y` lies in `S₁ \ {c}`. -/
private lemma pTree_cutVertex_mem_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V) (S₁ S₂ : Set V) [Fintype S₁] [Fintype S₂]
    (hc₁ : c ∈ S₁) (hc₂ : c ∈ S₂)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = c)
    (hcover : ∀ v, v ∈ S₁ ∨ v ∈ S₂)
    (hedges : ∀ u v, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    (h₁ : PTree (G.induce S₁)) (h₂ : PTree (G.induce S₂))
    (y : V) (hy₁ : y ∈ S₁) (hyc : y ≠ c)
    (t : V → ℕ) (ht : ∀ v ≠ y, t v ≤ 2) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card V ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card V + 1 := by
  have hcard_sum := card_add_card_cutVertex c S₁ S₂ hc₁ hc₂ hinter hcover
  -- Step 1: Query PTree(G[S₂]) at root c with demand t|_{S₂}
  have ht₂ : ∀ u : S₂, u ≠ ⟨c, hc₂⟩ → t u.1 ≤ 2 := by
    intro u huc
    exact ht u.1 (fun huy => huc (Subtype.ext (hinter u.1 (huy ▸ hy₁) u.2)))
  obtain ⟨L₂, hdec₂, hPhi₂, hPsi₂⟩ := h₂ ⟨c, hc₂⟩ (fun u => t u.1) ht₂
  set e₂ := endCount L₂ ⟨c, hc₂⟩ with he₂_def
  -- Step 2: Query PTree(G[S₁]) at root y with modified target at c
  let c₁ : S₁ := ⟨c, hc₁⟩
  let y₁ : S₁ := ⟨y, hy₁⟩
  have hyc₁ : y₁ ≠ c₁ := fun h => hyc (congrArg Subtype.val h)
  have htc_le : t c ≤ 2 := ht c hyc.symm
  let t₁ : S₁ → ℕ := fun u => if u = c₁ then cutVertexTarget e₂ (t c) else t u.1
  have ht₁ : ∀ u : S₁, u ≠ y₁ → t₁ u ≤ 2 := by
    intro u huy
    dsimp only [t₁]
    split_ifs with huc
    · exact cutVertexTarget_le_two e₂ (t c) htc_le
    · exact ht u.1 (fun h => huy (Subtype.ext h))
  obtain ⟨L₁, hdec₁, hPhi₁, hPsi₁⟩ := h₁ y₁ t₁ ht₁
  set e₁ := endCount L₁ c₁ with he₁_def
  -- Step 3: Merge optimal m pairs at c!
  obtain ⟨hm₁, hm₂, hdist_c⟩ := cutVertex_merge_bound e₁ e₂ (t c) htc_le
  set m := min (min e₁ e₂) ((e₁ + e₂ - t c) / 2) with hm_def
  obtain ⟨L, hdecL, hendc, hend₁, hend₂⟩ :=
    lift_and_merge_cutVertex G c S₁ S₂ hinter hedges hdec₁ hdec₂ hc₁ hc₂ m hm₁ hm₂
  -- Step 4: Reindex ∑_{v ≠ y} dist (endCount L v) (t v)
  have hc_mem_ey : c ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hyc.symm, Finset.mem_univ _⟩
  have hc₁_mem_ey₁ : c₁ ∈ Finset.univ.erase y₁ :=
    Finset.mem_erase.mpr ⟨hyc₁.symm, Finset.mem_univ _⟩
  have hy_mem_ec : y ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hyc, Finset.mem_univ _⟩
  have hy₁_mem_ec₁ : y₁ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hyc₁, Finset.mem_univ _⟩
  have hsum_L :
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
        Nat.dist (endCount L c) (t c) +
        (∑ u ∈ (Finset.univ.erase y₁).erase c₁, Nat.dist (endCount L₁ u) (t₁ u)) +
        (∑ u ∈ Finset.univ.erase (⟨c, hc₂⟩ : S₂), Nat.dist (endCount L₂ u) (t u.1)) := by
    rw [← Finset.add_sum_erase _ _ hc_mem_ey]
    have hsplit_all := sum_erase_cutVertex_split c S₁ S₂ hc₁ hc₂ hinter hcover
      (fun v => Nat.dist (endCount L v) (t v))
    rw [← Finset.add_sum_erase _ _ hy_mem_ec] at hsplit_all
    rw [← Finset.add_sum_erase (Finset.univ.erase c₁)
      (fun u : S₁ => Nat.dist (endCount L u.1) (t u.1)) hy₁_mem_ec₁] at hsplit_all
    have hrest :
        (∑ v ∈ (Finset.univ.erase y).erase c, Nat.dist (endCount L v) (t v)) =
          (∑ u ∈ (Finset.univ.erase y₁).erase c₁, Nat.dist (endCount L u.1) (t u.1)) +
          (∑ u ∈ Finset.univ.erase (⟨c, hc₂⟩ : S₂), Nat.dist (endCount L u.1) (t u.1)) := by
      rw [Finset.erase_right_comm (a := c) (b := y),
          Finset.erase_right_comm (a := c₁) (b := y₁)] at hsplit_all
      exact Nat.add_left_cancel (by simpa only [y₁, add_assoc] using hsplit_all)
    have hS1_eq :
        (∑ u ∈ (Finset.univ.erase y₁).erase c₁, Nat.dist (endCount L u.1) (t u.1)) =
        (∑ u ∈ (Finset.univ.erase y₁).erase c₁, Nat.dist (endCount L₁ u) (t₁ u)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huc₁ : u ≠ c₁ := (Finset.mem_erase.mp hu).1
      have huc : u.1 ≠ c := fun h => huc₁ (Subtype.ext h)
      rw [hend₁ u huc]
      simp [t₁, huc₁]
    have hS2_eq :
        (∑ u ∈ Finset.univ.erase (⟨c, hc₂⟩ : S₂), Nat.dist (endCount L u.1) (t u.1)) =
        (∑ u ∈ Finset.univ.erase (⟨c, hc₂⟩ : S₂), Nat.dist (endCount L₂ u) (t u.1)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huc : u.1 ≠ c := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
      rw [hend₂ u huc]
    rw [hrest, hS1_eq, hS2_eq, add_assoc]
  have hPhi₁_split :
      (∑ u ∈ Finset.univ.erase y₁, Nat.dist (endCount L₁ u) (t₁ u)) =
        Nat.dist e₁ (cutVertexTarget e₂ (t c)) +
        (∑ u ∈ (Finset.univ.erase y₁).erase c₁, Nat.dist (endCount L₁ u) (t₁ u)) := by
    rw [← Finset.add_sum_erase _ _ hc₁_mem_ey₁]
    simp [t₁, e₁]
  have hey : endCount L y = endCount L₁ y₁ := hend₁ y₁ hyc
  -- Name sums cleanly so omega sees identical atoms!
  set R₁ := ∑ u ∈ (Finset.univ.erase y₁).erase c₁, Nat.dist (endCount L₁ u) (t₁ u)
  set P₂ := ∑ u ∈ Finset.univ.erase (⟨c, hc₂⟩ : S₂), Nat.dist (endCount L₂ u) (t u.1)
  have hPhi₁' : Nat.dist e₁ (cutVertexTarget e₂ (t c)) + R₁ + 1 ≤ Fintype.card S₁ := by
    simpa only [hPhi₁_split] using hPhi₁
  have hPsi₁' : endCount L₁ y₁ + (Nat.dist e₁ (cutVertexTarget e₂ (t c)) + R₁) ≤
      Fintype.card S₁ + 1 := by
    simpa only [hPhi₁_split] using hPsi₁
  have hPhi₂' : P₂ + 1 ≤ Fintype.card S₂ := hPhi₂
  have hPsi₂' : e₂ + P₂ ≤ Fintype.card S₂ + 1 := hPsi₂
  have hendc' : endCount L c = e₁ + e₂ - 2 * m := hendc
  refine ⟨L, hdecL, ?_, ?_⟩
  · rw [hsum_L, hendc']
    have hdist_c' : Nat.dist (e₁ + e₂ - 2 * m) (t c) ≤
        Nat.dist e₁ (cutVertexTarget e₂ (t c)) + (e₂ - 2) := hdist_c
    omega
  · rw [hey, hsum_L, hendc']
    have hdist_c' : Nat.dist (e₁ + e₂ - 2 * m) (t c) ≤
        Nat.dist e₁ (cutVertexTarget e₂ (t c)) + (e₂ - 2) := hdist_c
    omega

/-- **Theorem 1 (`pTree_cutVertex` — Universal Full `PTree` Closure Across a Cut-Vertex):**
If `G` splits at cut-vertex `c` into `G[S₁]` and `G[S₂]` (`S₁ ∩ S₂ = {c}`, `S₁ ∪ S₂ = univ`,
`E(G) = E(G[S₁]) ∪ E(G[S₂])`), then `PTree (G.induce S₁) ∧ PTree (G.induce S₂) → PTree G`!
Works for ARBITRARY maximum degree `Δ` (both `H1` and `H2`)! -/
theorem pTree_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V) (S₁ S₂ : Set V) [Fintype S₁] [Fintype S₂]
    (hc₁ : c ∈ S₁) (hc₂ : c ∈ S₂)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = c)
    (hcover : ∀ v, v ∈ S₁ ∨ v ∈ S₂)
    (hedges : ∀ u v, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    (h₁ : PTree (G.induce S₁))
    (h₂ : PTree (G.induce S₂)) :
    PTree G := by
  intro y t ht
  by_cases hyc : y = c
  · subst hyc
    have hcard_sum := card_add_card_cutVertex y S₁ S₂ hc₁ hc₂ hinter hcover
    have ht₁ : ∀ u : S₁, u ≠ ⟨y, hc₁⟩ → t u.1 ≤ 2 :=
      fun u hu => ht u.1 (fun h => hu (Subtype.ext h))
    have ht₂ : ∀ u : S₂, u ≠ ⟨y, hc₂⟩ → t u.1 ≤ 2 :=
      fun u hu => ht u.1 (fun h => hu (Subtype.ext h))
    obtain ⟨L₁, hdec₁, hPhi₁, hPsi₁⟩ := h₁ ⟨y, hc₁⟩ (fun u => t u.1) ht₁
    obtain ⟨L₂, hdec₂, hPhi₂, hPsi₂⟩ := h₂ ⟨y, hc₂⟩ (fun u => t u.1) ht₂
    set e₁ := endCount L₁ ⟨y, hc₁⟩
    set e₂ := endCount L₂ ⟨y, hc₂⟩
    set m := min e₁ e₂
    obtain ⟨L, hdecL, hendy, hend₁, hend₂⟩ :=
      lift_and_merge_cutVertex G y S₁ S₂ hinter hedges hdec₁ hdec₂ hc₁ hc₂ m
        (min_le_left _ _) (min_le_right _ _)
    set P₁ := ∑ u ∈ Finset.univ.erase (⟨y, hc₁⟩ : S₁), Nat.dist (endCount L₁ u) (t u.1)
    set P₂ := ∑ u ∈ Finset.univ.erase (⟨y, hc₂⟩ : S₂), Nat.dist (endCount L₂ u) (t u.1)
    have hsum : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) = P₁ + P₂ := by
      rw [sum_erase_cutVertex_split y S₁ S₂ hc₁ hc₂ hinter hcover]
      congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        rw [hend₁ u (fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h))]
      · refine Finset.sum_congr rfl fun u hu => ?_
        rw [hend₂ u (fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h))]
    have hPhi₁' : P₁ + 1 ≤ Fintype.card S₁ := hPhi₁
    have hPsi₁' : e₁ + P₁ ≤ Fintype.card S₁ + 1 := hPsi₁
    have hPhi₂' : P₂ + 1 ≤ Fintype.card S₂ := hPhi₂
    have hPsi₂' : e₂ + P₂ ≤ Fintype.card S₂ + 1 := hPsi₂
    refine ⟨L, hdecL, ?_, ?_⟩
    · rw [hsum]; omega
    · rw [hendy, hsum]; omega
  · rcases hcover y with hy₁ | hy₂
    · exact pTree_cutVertex_mem_left G c S₁ S₂ hc₁ hc₂ hinter hcover hedges h₁ h₂ y hy₁ hyc t ht
    · exact pTree_cutVertex_mem_left G c S₂ S₁ hc₂ hc₁
        (fun v h2 h1 => hinter v h1 h2)
        (fun v => (hcover v).symm)
        (fun u v huv => (hedges u v huv).symm)
        h₂ h₁ y hy₂ hyc t ht

/- ## 3. `pTree_of_twoConn_induce` & `pTree_of_twoConnected`: Full `PTree` on All Connected Graphs -/

/-- Base case `|V| = 1`: `PTree G` holds trivially with `L = []`. -/
theorem pTree_of_card_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 1) :
    PTree G := by
  intro y t _
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  have herase : (Finset.univ.erase y : Finset V) = ∅ := by
    ext v; simp [Subsingleton.elim v y]
  refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, ?_, ?_⟩
  · ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [edgeUnion_nil, Set.mem_empty_iff_false, SimpleGraph.mem_edgeSet, false_iff]
    intro hab
    exact hab.ne (Subsingleton.elim a b)
  · simp [herase, hcard]
  · simp [herase, hcard, endCount]

/-- Graph isomorphism between a nested induced subgraph `(G.induce S).induce T` and
`G.induce (Subtype.val '' T)`. -/
private def induce_induce_iso {V : Type*} (G : SimpleGraph V) (S : Set V) (T : Set S) :
    (G.induce S).induce T ≃g G.induce (Subtype.val '' T) where
  toEquiv :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, by rcases y.2 with ⟨x, _, hxy⟩; exact hxy ▸ x.2⟩,
         by
           rcases y.2 with ⟨x, hx, hxy⟩
           have heq : (⟨y.1, hxy ▸ x.2⟩ : S) = x := Subtype.ext hxy.symm
           simpa only [heq] using hx⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := by intro _ _; rfl

/-- Graph isomorphism between `G` and `G.induce Set.univ`. -/
private def iso_induce_univ {V : Type*} (G : SimpleGraph V) : G ≃g G.induce (Set.univ : Set V) where
  toEquiv :=
    { toFun := fun v => ⟨v, trivial⟩
      invFun := fun v => v.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := by intro _ _; rfl

/-- **Theorem 2a (`pTree_of_twoConn_induce` — Local Block-Cut Closure of Full `PTree`):**
If `G` is connected and EVERY 2-connected induced subgraph `G.induce S` satisfies `PTree`,
then `G` ITSELF satisfies FULL `PTree G`!
*(Because every induced subgraph of `G` inherits `Δ ≤ Δ(G)` and `|S| ≤ |V(G)|`, this snaps
directly into bounded-degree and order-induction proofs for `H1` and `H2`!)* -/
theorem pTree_of_twoConn_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hBlocks : ∀ (S : Set V) [Fintype S], IsTwoConnected (G.induce S) → PTree (G.induce S)) :
    PTree G := by
  classical
  have hMain : ∀ n : ℕ, ∀ (S : Set V) [Fintype S],
      Fintype.card S = n → (G.induce S).Connected → PTree (G.induce S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S _ hcard hS
      by_cases h1 : n ≤ 1
      · have hn1 : Fintype.card S = 1 := by
          have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr hS.nonempty
          omega
        exact pTree_of_card_one (G.induce S) hn1
      by_cases h2 : n = 2
      · exact pTree_of_card_two (G.induce S) (by omega) hS
      have hge3 : 3 ≤ Fintype.card S := by omega
      by_cases h2c : ∀ c : S, ((G.induce S).induce ({c}ᶜ : Set S)).Connected
      · exact hBlocks S ⟨hge3, hS, h2c⟩
      · push Not at h2c
        rcases h2c with ⟨c, hc_not_conn⟩
        obtain ⟨T₁, T₂, hc₁, hc₂, hinter, hcover, hedges, hconn₁, hconn₂, hlt₁, hlt₂⟩ :=
          exists_cutVertex_split (G.induce S) hS hge3 c hc_not_conn
        let iso₁ := induce_induce_iso G S T₁
        let iso₂ := induce_induce_iso G S T₂
        have hcard₁ : Fintype.card (Subtype.val '' T₁ : Set V) = Fintype.card T₁ :=
          (Fintype.card_congr iso₁.toEquiv).symm
        have hcard₂ : Fintype.card (Subtype.val '' T₂ : Set V) = Fintype.card T₂ :=
          (Fintype.card_congr iso₂.toEquiv).symm
        have hPT₁ : PTree ((G.induce S).induce T₁) :=
          pTree_of_iso iso₁
            (ih (Fintype.card T₁) (hcard ▸ hlt₁) (Subtype.val '' T₁) hcard₁
              (hconn₁.map iso₁.toHom iso₁.surjective))
        have hPT₂ : PTree ((G.induce S).induce T₂) :=
          pTree_of_iso iso₂
            (ih (Fintype.card T₂) (hcard ▸ hlt₂) (Subtype.val '' T₂) hcard₂
              (hconn₂.map iso₂.toHom iso₂.surjective))
        exact pTree_cutVertex (G.induce S) c T₁ T₂ hc₁ hc₂ hinter hcover hedges hPT₁ hPT₂
  exact pTree_of_iso (iso_induce_univ G)
    (hMain (Fintype.card (Set.univ : Set V)) Set.univ rfl
      (hG.map (iso_induce_univ G).toHom (iso_induce_univ G).surjective))

/-- **Theorem 2b (`pTree_of_twoConnected` — Global `Fin k` Block-Cut Closure of Full `PTree`):**
If every 2-connected graph `B : SimpleGraph (Fin k)` satisfies `PTree B`, then EVERY finite
connected graph `G` satisfies FULL `PTree G`! -/
theorem pTree_of_twoConnected.{u}
    (hTwoConn : ∀ (k : ℕ) (B : SimpleGraph (Fin k)), IsTwoConnected B → PTree B) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → PTree G := by
  intro V _ _ G hG
  refine pTree_of_twoConn_induce G hG fun S _ h2c => ?_
  let eqv : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let Bfin : SimpleGraph (Fin (Fintype.card S)) := (G.induce S).comap eqv.symm
  let iso : G.induce S ≃g Bfin :=
    { toEquiv := eqv
      map_rel_iff' := by intro a b; simp [Bfin] }
  exact pTree_of_iso iso (hTwoConn (Fintype.card S) Bfin (isTwoConnected_of_iso iso h2c))

/- ## 4. Double Degree-2 Contraction (`pTree_double_deg2` — Works for ALL `Δ`, EVEN & ODD `n`!) -/

/-- Helper: subdividing a single non-triangle degree-2 vertex preserves `2 * L.length`. -/
private lemma two_mul_length_subdivide_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {L' : List (PathPiece (contractDeg2 B w a b haw hbw hab))}
    {L : List (PathPiece B)}
    (hew : endCount L w = 0)
    (hL_eq : ∀ x : {u : V // u ≠ w}, endCount L x.val = endCount L' x) :
    2 * L.length = 2 * L'.length := by
  rw [← sum_endCount_eq_two_mul_length L, ← sum_endCount_eq_two_mul_length L',
      ← Finset.add_sum_erase _ _ (Finset.mem_univ w), hew, zero_add]
  exact (Finset.sum_bij (fun (x : {u : V // u ≠ w}) _ => x.val)
    (fun x _ => Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.val_injective h)
    (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ => (hL_eq x).symm)).symm

/-- **Unconditional `PDagger B w` from Double Degree-2 Contraction:**
If `x - a - w - b` has `deg_B(w) = 2` (`N(w) = {a, b}`, `¬B.Adj a b`) and `deg_B(a) = 2`
(`N(a) = {w, x}`, `¬B.Adj x b`), then `PTree` on the doubly-contracted graph
`B'' = contractDeg2 (contractDeg2 B w a b) a' x' b'` (`|V(B'')| = |V| - 2`)
UNCONDITIONALLY yields `PDagger B w` (for EVEN and ODD `|V|`, and ARBITRARY `Δ`)! -/
theorem pDagger_of_double_contract {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b x : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {hxw : x ≠ w} {hxa : x ≠ a} {hxb : x ≠ b}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg_w : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hax : B.Adj a x) (hnxb : ¬B.Adj x b)
    (hdeg_a : ∀ z : V, B.Adj a z → z = w ∨ z = x)
    (hPT'' : PTree (contractDeg2 (contractDeg2 B w a b haw hbw hab)
      ⟨a, haw⟩ ⟨x, hxw⟩ ⟨b, hbw⟩
      (fun h => hxa (congrArg Subtype.val h))
      (fun h => hab.symm (congrArg Subtype.val h))
      (fun h => hxb (congrArg Subtype.val h)))) :
    PDagger B w := by
  let B' := contractDeg2 B w a b haw hbw hab
  let a' : {u : V // u ≠ w} := ⟨a, haw⟩
  let x' : {u : V // u ≠ w} := ⟨x, hxw⟩
  let b' : {u : V // u ≠ w} := ⟨b, hbw⟩
  have hx'a' : x' ≠ a' := fun h => hxa (congrArg Subtype.val h)
  have hb'a' : b' ≠ a' := fun h => hab.symm (congrArg Subtype.val h)
  have hx'b' : x' ≠ b' := fun h => hxb (congrArg Subtype.val h)
  -- Verify a' is a non-triangle degree-2 vertex in B' with neighbors x', b'
  have ha'x' : B'.Adj a' x' := Or.inl hax
  have ha'b' : B'.Adj a' b' := Or.inr rfl
  have hnx'b' : ¬B'.Adj x' b' := by
    rintro (h | h)
    · exact hnxb h
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxa (congrArg Subtype.val h1)
      · exact hxb (congrArg Subtype.val h1)
  have hdeg_a' : ∀ z : {u : V // u ≠ w}, B'.Adj a' z → z = x' ∨ z = b' := by
    intro z hz
    rcases hz with h | h
    · rcases hdeg_a z.1 h with hzw | hzx
      · exact absurd hzw z.2
      · exact Or.inl (Subtype.ext hzx)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact absurd (congrArg Subtype.val h1) hab
  -- Query PTree B'' at root ⟨b', hb'a'⟩ with t'' ≡ 0!
  let b'' : {u : {v : V // v ≠ w} // u ≠ a'} := ⟨b', hb'a'⟩
  obtain ⟨L'', hDec'', _, hPsi''⟩ := hPT'' b'' (fun _ => 0) (fun _ _ => Nat.zero_le 2)
  have hPsi''_len : 2 * L''.length ≤ Fintype.card {u : {v : V // v ≠ w} // u ≠ a'} + 1 := by
    have hsum'' : endCount L'' b'' +
        (∑ u ∈ Finset.univ.erase b'', Nat.dist (endCount L'' u) 0) = 2 * L''.length := by
      have h1 : (∑ u ∈ Finset.univ.erase b'', Nat.dist (endCount L'' u) 0) =
          ∑ u ∈ Finset.univ.erase b'', endCount L'' u :=
        Finset.sum_congr rfl fun u _ => Nat.dist_zero_right _
      rw [h1, Finset.add_sum_erase _ _ (Finset.mem_univ b''), sum_endCount_eq_two_mul_length]
    linarith [hPsi'']
  -- Cardinality: |V''| + 2 = |V|
  have hcard' : Fintype.card {u : V // u ≠ w} + 1 = Fintype.card V := by
    rw [card_subtype_ne w]; have := Fintype.card_pos_iff.mpr ⟨w⟩; omega
  have hcard'' : Fintype.card {u : {v : V // v ≠ w} // u ≠ a'} + 1 =
      Fintype.card {u : V // u ≠ w} := by
    rw [card_subtype_ne a']; have := Fintype.card_pos_iff.mpr ⟨a'⟩; omega
  -- Subdivide twice: B'' -> B' -> B!
  obtain ⟨L', hDec', hea', hL'_eq⟩ := subdivide_deg2_list ha'x' ha'b' hnx'b' hdeg_a' hDec''
  obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg_w hDec'
  have hlen1 := two_mul_length_subdivide_deg2 hea' hL'_eq
  have hlen2 := two_mul_length_subdivide_deg2 hew hL_eq
  refine ⟨L, hDec, ?_, ?_⟩ <;> omega

/-- **Unconditional Full `PTree B` from Double Degree-2 Contraction (ALL `Δ`, EVEN & ODD `n`!):** -/
theorem pTree_double_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b x : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {hxw : x ≠ w} {hxa : x ≠ a} {hxb : x ≠ b}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg_w : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hax : B.Adj a x) (hnxb : ¬B.Adj x b)
    (hdeg_a : ∀ z : V, B.Adj a z → z = w ∨ z = x)
    (hnoiso' : ∀ z : {u : V // u ≠ w}, ∃ u : {u : V // u ≠ w},
      (contractDeg2 B w a b haw hbw hab).Adj z u)
    (hPT' : PTree (contractDeg2 B w a b haw hbw hab))
    (hPT'' : PTree (contractDeg2 (contractDeg2 B w a b haw hbw hab)
      ⟨a, haw⟩ ⟨x, hxw⟩ ⟨b, hbw⟩
      (fun h => hxa (congrArg Subtype.val h))
      (fun h => hab.symm (congrArg Subtype.val h))
      (fun h => hxb (congrArg Subtype.val h)))) :
    PTree B :=
  pTree_series_of_pDagger_w hwa hwb hnab hdeg_w hnoiso' hPT'
    (pDagger_of_double_contract hwa hwb hnab hdeg_w hax hnxb hdeg_a hPT'')

/-- **Triple Degree-2 Chain Non-Adjacency Lemma:**
In any 2-connected graph `B` of order `≥ 5`, if `a - w - b` are THREE consecutive degree-2
vertices (`N(w) = {a, b}`, `N(a) = {w, x}`, `N(b) = {w, x}`), that is impossible
(since `x` would be a cut-vertex separating `{a, w, b}` from the rest of `B`!). -/
lemma not_adj_of_triple_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} (h2c : IsTwoConnected B) (hcard5 : 5 ≤ Fintype.card V)
    {w a b x : V}
    (hdeg_w : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hdeg_a : ∀ z : V, B.Adj a z → z = w ∨ z = x)
    (hdeg_b : ∀ z : V, B.Adj b z → z = w ∨ z = x)
    (hxw : x ≠ w) :
    False := by
  have hcard_S : ({w, a, b, x} : Finset V).card ≤ 4 := by
    calc ({w, a, b, x} : Finset V).card
        ≤ ({a, b, x} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({b, x} : Finset V).card + 1 + 1 := by
          linarith [Finset.card_insert_le a ({b, x} : Finset V)]
      _ ≤ ({x} : Finset V).card + 1 + 1 + 1 := by
          linarith [Finset.card_insert_le b ({x} : Finset V)]
      _ = 4 := by simp
  have hex : ∃ z : V, z ∉ ({w, a, b, x} : Finset V) := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ ({w, a, b, x} : Finset V) := fun v _ => hall v
    have hle : Fintype.card V ≤ ({w, a, b, x} : Finset V).card := Finset.card_le_card huniv
    omega
  rcases hex with ⟨z, hz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨hzw, hza, hzb, hzx⟩ := hz
  have hconn := h2c.2.2 x
  obtain ⟨p⟩ := hconn ⟨w, hxw.symm⟩ ⟨z, hzx⟩
  have htrap : ∀ {u v : ({x}ᶜ : Set V)}, (B.induce ({x}ᶜ : Set V)).Walk u v →
      (u.1 = w ∨ u.1 = a ∨ u.1 = b) → (v.1 = w ∨ v.1 = a ∨ v.1 = b) := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u₀ u₁ u₂ hadj _ ih =>
      intro hu
      apply ih
      have hu1x : u₁.1 ≠ x := u₁.2
      have hadjB : B.Adj u₀.1 u₁.1 := hadj
      rcases hu with h0 | h0 | h0
      · rw [h0] at hadjB
        rcases hdeg_w u₁.1 hadjB with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rw [h0] at hadjB
        rcases hdeg_a u₁.1 hadjB with h | h
        · exact Or.inl h
        · exact absurd h hu1x
      · rw [h0] at hadjB
        rcases hdeg_b u₁.1 hadjB with h | h
        · exact Or.inl h
        · exact absurd h hu1x
  rcases htrap p (Or.inl rfl) with h | h | h
  · exact hzw h
  · exact hza h
  · exact hzb h

/-- **Strong-Induction Ready `Fin k` Theorem for Double Degree-2 Contraction (ALL `Δ`, EVEN & ODD `k`!):**
For ANY `k ≥ 5` and 2-connected `B : SimpleGraph (Fin k)` having adjacent degree-2 vertices
`a, w` (`x - a - w - b`, `¬B.Adj a b`, `¬B.Adj x b`), if `PTree` holds for all 2-connected graphs
of order `k - 1` and `k - 2`, then `PTree B` holds! -/
theorem pTree_double_deg2_fin {k : ℕ} (hk5 : 5 ≤ k)
    (B : SimpleGraph (Fin k)) [DecidableRel B.Adj] (h2c : IsTwoConnected B)
    (w a b x : Fin k)
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : a ≠ b) (hnab : ¬B.Adj a b)
    (hdeg_w : ∀ z : Fin k, B.Adj w z → z = a ∨ z = b)
    (hax : B.Adj a x) (hxw : x ≠ w) (hnxb : ¬B.Adj x b)
    (hdeg_a : ∀ z : Fin k, B.Adj a z → z = w ∨ z = x)
    (hIH : ∀ m < k, ∀ B' : SimpleGraph (Fin m), IsTwoConnected B' → PTree B') :
    PTree B := by
  have haw : a ≠ w := hwa.ne.symm
  have hbw : b ≠ w := hwb.ne.symm
  have hxa : x ≠ a := hax.ne.symm
  have hxb : x ≠ b := fun h => hnab (h ▸ hax)
  let B' := contractDeg2 B w a b haw hbw hab
  have h2c' : IsTwoConnected B' :=
    isTwoConnected_contractDeg2 B h2c (by simpa using (by omega : 4 ≤ k)) w a b haw hbw hab hdeg_w
  let a' : {u : Fin k // u ≠ w} := ⟨a, haw⟩
  let x' : {u : Fin k // u ≠ w} := ⟨x, hxw⟩
  let b' : {u : Fin k // u ≠ w} := ⟨b, hbw⟩
  have hx'a' : x' ≠ a' := fun h => hxa (congrArg Subtype.val h)
  have hb'a' : b' ≠ a' := fun h => hab.symm (congrArg Subtype.val h)
  have hx'b' : x' ≠ b' := fun h => hxb (congrArg Subtype.val h)
  have hdeg_a' : ∀ z : {u : Fin k // u ≠ w}, B'.Adj a' z → z = x' ∨ z = b' := by
    intro z hz
    rcases hz with h | h
    · rcases hdeg_a z.1 h with hzw | hzx
      · exact absurd hzw z.2
      · exact Or.inl (Subtype.ext hzx)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact absurd (congrArg Subtype.val h1) hab
  let B'' := contractDeg2 B' a' x' b' hx'a' hb'a' hx'b'
  have hcard' : Fintype.card {u : Fin k // u ≠ w} = k - 1 := by
    rw [card_subtype_ne w, Fintype.card_fin]
  have h2c'' : IsTwoConnected B'' :=
    isTwoConnected_contractDeg2 B' h2c' (by omega) a' x' b' hx'a' hb'a' hx'b' hdeg_a'
  have hcard'' : Fintype.card {u : {v : Fin k // v ≠ w} // u ≠ a'} = k - 2 := by
    rw [card_subtype_ne a', hcard']; omega
  -- Transfer PTree from Fin (k - 1) and Fin (k - 2)
  let eqv' : {u : Fin k // u ≠ w} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard'
  let Bfin' : SimpleGraph (Fin (k - 1)) := B'.comap eqv'.symm
  let iso' : B' ≃g Bfin' := { toEquiv := eqv', map_rel_iff' := by intro u v; simp [Bfin'] }
  have hPT' : PTree B' :=
    pTree_of_iso iso' (hIH (k - 1) (by omega) Bfin' (isTwoConnected_of_iso iso' h2c'))
  let eqv'' : {u : {v : Fin k // v ≠ w} // u ≠ a'} ≃ Fin (k - 2) := Fintype.equivFinOfCardEq hcard''
  let Bfin'' : SimpleGraph (Fin (k - 2)) := B''.comap eqv''.symm
  let iso'' : B'' ≃g Bfin'' := { toEquiv := eqv'', map_rel_iff' := by intro u v; simp [Bfin''] }
  have hPT'' : PTree B'' :=
    pTree_of_iso iso'' (hIH (k - 2) (by omega) Bfin'' (isTwoConnected_of_iso iso'' h2c''))
  have hnoiso' : ∀ z : {u : Fin k // u ≠ w}, ∃ u : {u : Fin k // u ≠ w}, B'.Adj z u := by
    intro z
    obtain ⟨y, hyz⟩ := Fintype.exists_ne_of_one_lt_card
      (by omega : 1 < Fintype.card {u : Fin k // u ≠ w}) z
    obtain ⟨p⟩ := h2c'.2.1 z y
    cases p with
    | nil => exact absurd rfl hyz.symm
    | cons hadj _ => exact ⟨_, hadj⟩
  exact pTree_double_deg2 (hxa := hxa) (hxb := hxb) hwa hwb hnab hdeg_w hax hnxb hdeg_a hnoiso'
    hPT' hPT''

end Erdos583.C1PTreeCut
