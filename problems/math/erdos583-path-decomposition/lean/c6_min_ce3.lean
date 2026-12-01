import C6MinCE2

/-!
# Erdős Problem 583 — Theorems A8 & A9 (2-Vertex Cut & Deg-2/Deg-3 Adjacency) (Coworker 6)

Builds on `C6MinCE2.olean` to prove with ZERO sorry:
1. `hasPathDecomp_of_card_le_three`: unconditional Gallai path decomposition for all connected
   graphs on `n ≤ 3` vertices (so `n = 3` needs no separate assumption in A8/A9!).
2. `split_path_at_vertex_and_attach`: universal +1-path absorption lemma splitting a path `P ∈ D''`
   at `x` into `(P₁, P₂)` with `y ∉ P₁.support` and attaching two edge-disjoint paths `(Q₁, Q₂)`.
3. **Theorem A8 (`two_vertex_cut_component_reduces`)**:
   If `u ≠ v`, `2 ≤ G.degree u`, `2 ≤ G.degree v`, `(N(u) ∪ N(v)) \ {u, v} ⊆ {x, y}`, and
   `G - {u, v}` is connected, then `G` reduces unconditionally to strictly smaller orders!
   (Covers adjacent deg-2, deg-2 false twins `C_4`, triangle+tail, AND diamond `K_4 - xy`!)
4. **Theorem A9 (`deg_two_adj_deg_three_reduces`)**:
   If `G.Adj u v`, `G.degree u = 2`, `G.degree v = 3`, `G - {u, v}` is connected, and EITHER
   `u, v` share a common neighbor OR any external neighbor of `{u, v}` has EVEN degree in `G`,
   then `G` reduces unconditionally to strictly smaller orders!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C6MinCE Erdos583.C6MinCE2

namespace Erdos583.C6MinCE3

/-! ## 1. Base Case: All Graphs on `n ≤ 3` Vertices -/

/-- Any graph `G` with at most `k` edges decomposes into at most `k` single-edge paths. -/
lemma hasPathDecomp_of_card_edges_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : G.edgeFinset.card ≤ k) :
    HasPathDecomp G k := by
  classical
  have hsingle : ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ H : G.Subgraph,
      Erdos583.IsPathSubgraph H ∧ H.edgeSet = {e} := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := he
    let p : G.Walk a b := Walk.cons hab Walk.nil
    have hp : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne])
    refine ⟨p.toSubgraph, ⟨a, b, p, hp, rfl⟩, ?_⟩
    ext x
    simp [p]
  choose mkH hmkH_P hmkH_edge using fun (e : {e // e ∈ G.edgeFinset}) =>
    hsingle e.val (mem_edgeFinset.mp e.property)
  let D : Finset G.Subgraph := G.edgeFinset.attach.image mkH
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨e, _, rfl⟩
    exact hmkH_P e
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and] at hH₁ hH₂
    rcases hH₁ with ⟨e₁, rfl⟩
    rcases hH₂ with ⟨e₂, rfl⟩
    have hene : e₁.val ≠ e₂.val := fun h => hne (by congr 1; exact Subtype.ext h)
    change Disjoint (mkH e₁).edgeSet (mkH e₂).edgeSet
    rw [hmkH_edge e₁, hmkH_edge e₂, Set.disjoint_singleton]
    exact hene
  · ext e
    simp only [D, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
    constructor
    · rintro ⟨_, ⟨e₀, rfl⟩, he⟩
      rw [hmkH_edge e₀, Set.mem_singleton_iff] at he
      subst he
      exact mem_edgeFinset.mp e₀.property
    · intro he
      let e₀ : {e // e ∈ G.edgeFinset} := ⟨e, mem_edgeFinset.mpr he⟩
      refine ⟨mkH e₀, ⟨e₀, rfl⟩, ?_⟩
      rw [hmkH_edge e₀]
      exact Set.mem_singleton _
  · calc D.card ≤ G.edgeFinset.attach.card := Finset.card_image_le
      _ = G.edgeFinset.card := Finset.card_attach
      _ ≤ k := hk

/-- Unconditional Gallai bound for EVERY graph on `n ≤ 3` vertices (including `K_3`). -/
theorem hasPathDecomp_of_card_le_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : Fintype.card V ≤ 3) :
    HasPathDecomp G ((Fintype.card V + 1) / 2) := by
  classical
  by_cases he : G.edgeFinset.card ≤ (Fintype.card V + 1) / 2
  · exact hasPathDecomp_of_card_edges_le G he
  · -- The ONLY graph on `n ≤ 3` vertices with `|E| > (n + 1) / 2` is `K_3` (`n = 3, |E| = 3`)!
    have hmax : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
            Finset.sum_le_sum fun v _ => G.degree_lt_card_verts v |> Nat.le_sub_one_of_lt
        _ = Fintype.card V * (Fintype.card V - 1) := by simp
    have hn3 : Fintype.card V = 3 := by
      have hcases : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
      rcases hcases with h | h | h | h <;> rw [h] at hmax he <;> omega
    have he3 : G.edgeFinset.card = 3 := by rw [hn3] at hmax he; omega
    -- Extract the 3 distinct vertices `a, b, c` of `V`!
    obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ :
        ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (Finset.univ : Finset V) = {a, b, c} := by
      have hcard3 : (Finset.univ : Finset V).card = 3 := hn3
      rw [Finset.card_eq_three] at hcard3
      rcases hcard3 with ⟨a, b, c, hab, hac, hbc, heq⟩
      exact ⟨a, b, c, hab, hac, hbc, heq⟩
    -- Every pair among `{a, b, c}` must be adjacent (since there are only 3 possible edges)!
    have hsub : G.edgeFinset ⊆ {s(a, b), s(b, c), s(a, c)} := by
      intro e he
      induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp he
      have hx : x ∈ ({a, b, c} : Finset V) := by rw [← huniv]; exact Finset.mem_univ x
      have hy : y ∈ ({a, b, c} : Finset V) := by rw [← huniv]; exact Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy.ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl hxy.ne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact absurd rfl hxy.ne
    have hcard_tri : ({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 V)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
    have hEq_edges : G.edgeFinset = {s(a, b), s(b, c), s(a, c)} :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hadj_ab : G.Adj a b := mem_edgeFinset.mp (show s(a, b) ∈ G.edgeFinset by rw [hEq_edges]; simp)
    have hadj_bc : G.Adj b c := mem_edgeFinset.mp (show s(b, c) ∈ G.edgeFinset by rw [hEq_edges]; simp)
    have hadj_ac : G.Adj a c := mem_edgeFinset.mp (show s(a, c) ∈ G.edgeFinset by rw [hEq_edges]; simp)
    let p₁ : G.Walk a c := Walk.cons hadj_ab (Walk.cons hadj_bc Walk.nil)
    let p₂ : G.Walk a c := Walk.cons hadj_ac Walk.nil
    have hp₁ : p₁.IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hbc]), by simp [hab, hac]⟩
    have hp₂ : p₂.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hac])
    have hdisj : Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]
      intro e he1 he2
      simp only [p₁, p₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at he1 he2
      rw [he2] at he1
      rcases he1 with h | h
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, hcb⟩ | ⟨hab', _⟩
        · exact hbc hcb.symm
        · exact hab hab'
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨hab', _⟩ | ⟨_, hcb⟩
        · exact hab hab'
        · exact hbc hcb.symm
    refine ⟨{p₁.toSubgraph, p₂.toSubgraph}, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro H hH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl
      · exact ⟨a, c, p₁, hp₁, rfl⟩
      · exact ⟨a, c, p₂, hp₂, rfl⟩
    · intro H₁ hH₁ H₂ hH₂ hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hH₁ hH₂
      rcases hH₁ with rfl | rfl <;> rcases hH₂ with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hne
    · ext e
      have hmemG : e ∈ G.edgeSet ↔ e ∈ G.edgeFinset := mem_edgeFinset.symm
      rw [hmemG, hEq_edges]
      simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
      have hp1_e : ∀ x, x ∈ p₁.toSubgraph.edgeSet ↔ x = s(a, b) ∨ x = s(b, c) := by
        intro x; simp [p₁, or_comm]
      have hp2_e : ∀ x, x ∈ p₂.toSubgraph.edgeSet ↔ x = s(a, c) := by
        intro x; simp [p₂]
      constructor
      · rintro ⟨_, rfl | rfl, h⟩
        · rw [hp1_e] at h; rcases h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rw [hp2_e] at h; exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | rfl)
        · exact ⟨p₁.toSubgraph, Or.inl rfl, (hp1_e _).mpr (Or.inl rfl)⟩
        · exact ⟨p₁.toSubgraph, Or.inl rfl, (hp1_e _).mpr (Or.inr rfl)⟩
        · exact ⟨p₂.toSubgraph, Or.inr rfl, (hp2_e _).mpr rfl⟩
    · rw [hn3]
      exact Finset.card_le_two

/-! ## 2. Universal Path-Splitting & Attachment Lemma -/

/-- Given a connected graph `H` on `≥ 2` vertices with a path decomposition `D`, every vertex `x`
lies in the support of some simple path in `D`. -/
lemma exists_path_containing_vertex {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hH : H.Connected) (h2 : 2 ≤ Fintype.card W)
    {D : Finset H.Subgraph}
    (hP : ∀ K ∈ D, Erdos583.IsPathSubgraph K)
    (hDec : IsDecomposition H D) (x : W) :
    ∃ K ∈ D, ∃ (a b : W) (p : H.Walk a b), p.IsPath ∧ x ∈ p.support ∧ K = p.toSubgraph := by
  have hlt : 1 < Fintype.card W := by omega
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hlt x
  obtain ⟨walk⟩ := hH x w
  cases walk with
  | nil => exact absurd rfl hw.symm
  | @cons _ mid _ hadj _ =>
    have he : s(x, mid) ∈ H.edgeSet := hadj
    rw [← hDec.2] at he
    rcases Set.mem_iUnion₂.mp he with ⟨K, hKD, heK⟩
    rcases hP K hKD with ⟨a, b, p, hp, rfl⟩
    rw [Walk.mem_edges_toSubgraph] at heK
    exact ⟨p.toSubgraph, hKD, a, b, p, hp, Walk.fst_mem_support_of_mem_edges p heK, rfl⟩

/-- **Universal Split-and-Attach Lemma (+1 path net)**:
Let `S = {w : V | w ≠ u ∧ w ≠ v}` (`u ≠ v`), `G'' = G.induce S` connected with `2 ≤ Fintype.card S`,
and let `D''` be a path decomposition of `G''`.
Given `x ∈ S`, `y ∈ S` (possibly `y = x`), and TWO edge-disjoint simple paths in `G`:
  - `q₁ : G.Walk x w₁` with `q₁.support.tail ⊆ {u, v, y}` (if `y ≠ x`), or `⊆ {u, v}` (if `y = x`),
  - `q₂ : G.Walk x w₂` with `q₂.support.tail ⊆ {u, v}`,
whose edge sets partition the external edges `{e ∈ G.edgeSet | ¬ both endpoints in S}`,
splitting any path `P₀ ∈ D''` containing `x` at `x` (choosing the side avoiding `y` for `q₁`)
yields `HasPathDecomp G (D''.card + 1)`! -/
lemma not_both_avoid_of_sym2_eq {V : Type*} {u v a b c d : V}
    (h : s(a, b) = s(c, d)) (hc : c = u ∨ c = v ∨ d = u ∨ d = v) :
    ¬((a ≠ u ∧ a ≠ v) ∧ (b ≠ u ∧ b ≠ v)) := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  rintro ⟨⟨hau, hav⟩, ⟨hbu, hbv⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with rfl | rfl | rfl | rfl <;>
    first | exact hau rfl | exact hav rfl | exact hbu rfl | exact hbv rfl

lemma sym2_ne_of_ne {V : Type*} {a b c d : V}
    (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h1 with h | h <;> exact h rfl
  · rcases h2 with h | h <;> exact h rfl

theorem split_path_at_vertex_and_attach {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v x y : V)
    (_huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hconn : (G.induce {w : V | w ≠ u ∧ w ≠ v}).Connected)
    (h2 : 2 ≤ Fintype.card {w : V | w ≠ u ∧ w ≠ v})
    {D'' : Finset (G.induce {w : V | w ≠ u ∧ w ≠ v}).Subgraph}
    (hP'' : ∀ K ∈ D'', Erdos583.IsPathSubgraph K)
    (hDec'' : IsDecomposition (G.induce {w : V | w ≠ u ∧ w ≠ v}) D'')
    {w₁ w₂ : V} (q₁ : G.Walk x w₁) (q₂ : G.Walk x w₂)
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hq_disj : Disjoint q₁.toSubgraph.edgeSet q₂.toSubgraph.edgeSet)
    (hq₁_tail : ∀ z ∈ q₁.support.tail, z = u ∨ z = v ∨ z = y)
    (hq₂_tail : ∀ z ∈ q₂.support.tail, z = u ∨ z = v)
    (hq_ext : ∀ e ∈ q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet,
      ∀ a b : V, e = s(a, b) → ¬((a ≠ u ∧ a ≠ v) ∧ (b ≠ u ∧ b ≠ v)))
    (hq_cover : ∀ a b : V, G.Adj a b → ¬((a ≠ u ∧ a ≠ v) ∧ (b ≠ u ∧ b ≠ v)) →
      s(a, b) ∈ q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet) :
    HasPathDecomp G (D''.card + 1) := by
  classical
  let S : Set V := {w : V | w ≠ u ∧ w ≠ v}
  let f : G.induce S →g G := indHom G S
  have hf : Function.Injective f := indHom_injective G S
  have hxS : x ∈ S := ⟨hxu, hxv⟩
  -- Pick a path `P₀ ∈ D''` containing `⟨x, hxS⟩`.
  obtain ⟨P₀, hP₀_mem, a₀, b₀, p₀, hp₀, hx_sup, hP₀_eq⟩ :=
    exists_path_containing_vertex (G.induce S) hconn h2 hP'' hDec'' ⟨x, hxS⟩
  -- Split `p₀` at `⟨x, hxS⟩` into `pL := p₀.takeUntil x` and `pR := p₀.dropUntil x`.
  -- Since `p₀.support` is Nodup, `y` (if `y ≠ x`) can lie in AT MOST ONE of `pL.support` or
  -- `pR.support`! Orient `(pA, pB)` so that `y ∉ pA.support` (if `y ≠ x`).
  have hsplit_orient : ∃ (a b : S) (pA : (G.induce S).Walk a ⟨x, hxS⟩)
      (pB : (G.induce S).Walk b ⟨x, hxS⟩),
      pA.IsPath ∧ pB.IsPath ∧
      Disjoint pA.toSubgraph.edgeSet pB.toSubgraph.edgeSet ∧
      pA.toSubgraph.edgeSet ∪ pB.toSubgraph.edgeSet = P₀.edgeSet ∧
      (y ≠ x → (⟨y, ⟨hyu, hyv⟩⟩ : S) ∉ pA.support) := by
    have hsp := path_split_at_vertex p₀ hp₀ hx_sup
    let pL := p₀.takeUntil ⟨x, hxS⟩ hx_sup
    let pR := p₀.dropUntil ⟨x, hxS⟩ hx_sup
    by_cases hyL : (⟨y, ⟨hyu, hyv⟩⟩ : S) ∈ pL.support
    · -- Then `y` cannot be in `pR.support` unless `y = x`! Put `pA := pR.reverse`, `pB := pL`!
      refine ⟨b₀, a₀, pR.reverse, pL, hsp.2.1.reverse, hsp.1, ?_, ?_, ?_⟩
      · rw [Walk.toSubgraph_reverse]; exact hsp.2.2.1.symm
      · rw [Walk.toSubgraph_reverse, Set.union_comm, hsp.2.2.2, hP₀_eq]
      · intro hyx hyR
        rw [Walk.support_reverse, List.mem_reverse] at hyR
        have hnodup : p₀.support.Nodup := hp₀.support_nodup
        rw [← p₀.take_spec hx_sup, Walk.support_append, List.nodup_append] at hnodup
        -- `y ∈ pR.support` and `y ≠ x = head(pR.support)` implies `y ∈ pR.support.tail`!
        have hyR_tail : (⟨y, ⟨hyu, hyv⟩⟩ : S) ∈ pR.support.tail := by
          cases hsup : pR.support with
          | nil => simp [hsup] at hyR
          | cons hd tl =>
            have hhd : hd = ⟨x, hxS⟩ := by
              have h1 : pR.support.head? = some hd := by rw [hsup]; rfl
              have h2 : pR.support.head? = some ⟨x, hxS⟩ := by
                rw [List.head?_eq_some_head (Walk.support_ne_nil pR), Walk.head_support]
              exact Option.some.inj (h1.symm.trans h2)
            rw [hsup, List.mem_cons] at hyR
            rcases hyR with heq | htl
            · exact absurd (congrArg Subtype.val (heq.trans hhd)) hyx
            · simpa [hsup] using htl
        exact hnodup.2.2 _ hyL _ hyR_tail rfl
    · -- `y ∉ pL.support`: put `pA := pL`, `pB := pR.reverse`!
      refine ⟨a₀, b₀, pL, pR.reverse, hsp.1, hsp.2.1.reverse, ?_, ?_, fun _ => hyL⟩
      · rw [Walk.toSubgraph_reverse]; exact hsp.2.2.1
      · rw [Walk.toSubgraph_reverse, hsp.2.2.2, hP₀_eq]
  rcases hsplit_orient with ⟨a, b, pA, pB, hpA, hpB, hAB_disj, hAB_union, hy_not_A⟩
  -- Map `pA` and `pB` into `G` and append `q₁` and `q₂`!
  let pAG : G.Walk (f a) (f ⟨x, hxS⟩) := pA.map f
  let pBG : G.Walk (f b) (f ⟨x, hxS⟩) := pB.map f
  have hpAG : pAG.IsPath := hpA.map hf
  have hpBG : pBG.IsPath := hpB.map hf
  have hdisj_A_q1 : pAG.support.Disjoint q₁.support.tail := by
    intro z hzA hzq
    dsimp only [pAG] at hzA
    rw [Walk.support_map, List.mem_map] at hzA
    rcases hzA with ⟨z', hz'A, rfl⟩
    rcases hq₁_tail z'.val hzq with hzu | hzv | hzy
    · exact z'.property.1 hzu
    · exact z'.property.2 hzv
    · by_cases hyx : y = x
      · -- `z' = y = x`, impossible because `x` is the head of `q₁.support` (Nodup)!
        have hzx : z'.val = x := hzy.trans hyx
        have hnodup := hq₁.support_nodup
        cases hsup : q₁.support with
        | nil => simp [hsup] at hzq
        | cons hd tl =>
          have hhd : hd = x := by
            have h1 : q₁.support.head? = some hd := by rw [hsup]; rfl
            have h2 : q₁.support.head? = some x := by
              rw [List.head?_eq_some_head (Walk.support_ne_nil q₁), Walk.head_support]
            exact Option.some.inj (h1.symm.trans h2)
          rw [hsup, hhd, List.nodup_cons] at hnodup
          rw [hsup, List.tail_cons] at hzq
          change z'.val ∈ tl at hzq
          rw [hzx] at hzq
          exact hnodup.1 hzq
      · have hz'_eq : z' = ⟨y, ⟨hyu, hyv⟩⟩ := Subtype.ext hzy
        exact hy_not_A hyx (hz'_eq ▸ hz'A)
  have hdisj_B_q2 : pBG.support.Disjoint q₂.support.tail := by
    intro z hzB hzq
    dsimp only [pBG] at hzB
    rw [Walk.support_map, List.mem_map] at hzB
    rcases hzB with ⟨z', _, rfl⟩
    rcases hq₂_tail z'.val hzq with hzu | hzv
    · exact z'.property.1 hzu
    · exact z'.property.2 hzv
  have hM₁ := path_merge_at_common_endpoint hpAG hq₁ hdisj_A_q1
  have hM₂ := path_merge_at_common_endpoint hpBG hq₂ hdisj_B_q2
  let M₁ : G.Subgraph := (pAG.append q₁).toSubgraph
  let M₂ : G.Subgraph := (pBG.append q₂).toSubgraph
  have hM₁_edge : M₁.edgeSet = (pA.toSubgraph.map f).edgeSet ∪ q₁.toSubgraph.edgeSet := by
    dsimp only [M₁]; rw [hM₁.2]
    have h1 : pAG.toSubgraph.edgeSet = (pA.toSubgraph.map f).edgeSet := by
      dsimp only [pAG]; rw [Walk.toSubgraph_map]
    exact congrArg (· ∪ q₁.toSubgraph.edgeSet) h1
  have hM₂_edge : M₂.edgeSet = (pB.toSubgraph.map f).edgeSet ∪ q₂.toSubgraph.edgeSet := by
    dsimp only [M₂]; rw [hM₂.2]
    have h1 : pBG.toSubgraph.edgeSet = (pB.toSubgraph.map f).edgeSet := by
      dsimp only [pBG]; rw [Walk.toSubgraph_map]
    exact congrArg (· ∪ q₂.toSubgraph.edgeSet) h1
  -- Disjointness helper between mapped `G.induce S` edges and external `q₁ ∪ q₂` edges:
  have hmap_disj_ext : ∀ (K : (G.induce S).Subgraph),
      Disjoint (K.map f).edgeSet (q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet) := by
    intro K
    rw [Subgraph.edgeSet_map, Set.disjoint_left]
    rintro e ⟨e₀, _, rfl⟩ he_ext
    induction e₀ using Sym2.ind with | _ r s =>
    exact hq_ext _ he_ext r.val s.val rfl ⟨r.property, s.property⟩
  let E_rest : Finset G.Subgraph := (D''.erase P₀).image (Subgraph.map f)
  have hM₁_disj_M₂ : Disjoint M₁.edgeSet M₂.edgeSet := by
    rw [hM₁_edge, hM₂_edge]
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ hq_disj)
    · rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hf) hAB_disj
    · exact (hmap_disj_ext pA.toSubgraph).mono_right Set.subset_union_right
    · exact ((hmap_disj_ext pB.toSubgraph).mono_right Set.subset_union_left).symm
  have hM₁_disj_rest : ∀ H ∈ E_rest, Disjoint M₁.edgeSet H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨K, hK, rfl⟩
    rcases Finset.mem_erase.mp hK with ⟨hKne, hKD⟩
    rw [hM₁_edge]
    refine Disjoint.union_left ?_ ((hmap_disj_ext K).mono_right Set.subset_union_left).symm
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    have hd : Disjoint pA.toSubgraph.edgeSet K.edgeSet :=
      (hDec''.1 hP₀_mem hKD hKne.symm).mono_left (by dsimp only; rw [← hAB_union]; exact Set.subset_union_left)
    exact Set.disjoint_image_of_injective (sym2_map_injective hf) hd
  have hM₂_disj_rest : ∀ H ∈ E_rest, Disjoint M₂.edgeSet H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨K, hK, rfl⟩
    rcases Finset.mem_erase.mp hK with ⟨hKne, hKD⟩
    rw [hM₂_edge]
    refine Disjoint.union_left ?_ ((hmap_disj_ext K).mono_right Set.subset_union_right).symm
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    have hd : Disjoint pB.toSubgraph.edgeSet K.edgeSet :=
      (hDec''.1 hP₀_mem hKD hKne.symm).mono_left (by dsimp only; rw [← hAB_union]; exact Set.subset_union_right)
    exact Set.disjoint_image_of_injective (sym2_map_injective hf) hd
  refine ⟨insert M₁ (insert M₂ E_rest), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    simp only [Finset.mem_insert] at hH
    rcases hH with rfl | rfl | hrest
    · exact ⟨f a, w₁, pAG.append q₁, hM₁.1, rfl⟩
    · exact ⟨f b, w₂, pBG.append q₂, hM₂.1, rfl⟩
    · rcases Finset.mem_image.mp hrest with ⟨K, hK, rfl⟩
      exact IsPathSubgraph.map_induce G S (hP'' K (Finset.mem_of_mem_erase hK))
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with rfl | rfl | h1 <;> rcases hH₂ with rfl | rfl | h2
    · exact absurd rfl hne
    · exact hM₁_disj_M₂
    · exact hM₁_disj_rest H₂ h2
    · exact hM₁_disj_M₂.symm
    · exact absurd rfl hne
    · exact hM₂_disj_rest H₂ h2
    · exact (hM₁_disj_rest H₁ h1).symm
    · exact (hM₂_disj_rest H₁ h1).symm
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map f).edgeSet (K₂.map f).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hf)
        (hDec''.1 (Finset.mem_of_mem_erase hK₁) (Finset.mem_of_mem_erase hK₂) hKne)
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
    constructor
    · rintro ⟨H, rfl | rfl | hrest, he⟩
      · rw [hM₁_edge] at he
        rcases he with heA | heq
        · rw [Subgraph.edgeSet_map] at heA
          rcases heA with ⟨e₀, he₀, rfl⟩
          induction e₀ using Sym2.ind with | _ r s => exact pA.toSubgraph.adj_sub he₀
        · induction e using Sym2.ind with | _ r s => exact q₁.toSubgraph.adj_sub heq
      · rw [hM₂_edge] at he
        rcases he with heB | heq
        · rw [Subgraph.edgeSet_map] at heB
          rcases heB with ⟨e₀, he₀, rfl⟩
          induction e₀ using Sym2.ind with | _ r s => exact pB.toSubgraph.adj_sub he₀
        · induction e using Sym2.ind with | _ r s => exact q₂.toSubgraph.adj_sub heq
      · rcases Finset.mem_image.mp hrest with ⟨K, _, rfl⟩
        rw [Subgraph.edgeSet_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ r s => exact K.adj_sub he₀
    · intro heG
      induction e using Sym2.ind with | _ r s =>
      by_cases hrs : (r ≠ u ∧ r ≠ v) ∧ (s ≠ u ∧ s ≠ v)
      · have heS : s((⟨r, hrs.1⟩ : S), ⟨s, hrs.2⟩) ∈ (G.induce S).edgeSet := heG
        rw [← hDec''.2] at heS
        rcases Set.mem_iUnion₂.mp heS with ⟨K, hKD, heK⟩
        by_cases hKP : K = P₀
        · subst hKP
          rw [← hAB_union] at heK
          rcases heK with heA | heB
          · refine ⟨M₁, Or.inl rfl, ?_⟩
            rw [hM₁_edge]; left; rw [Subgraph.edgeSet_map]
            exact ⟨s(⟨r, hrs.1⟩, ⟨s, hrs.2⟩), heA, rfl⟩
          · refine ⟨M₂, Or.inr (Or.inl rfl), ?_⟩
            rw [hM₂_edge]; left; rw [Subgraph.edgeSet_map]
            exact ⟨s(⟨r, hrs.1⟩, ⟨s, hrs.2⟩), heB, rfl⟩
        · refine ⟨K.map f, Or.inr (Or.inr (Finset.mem_image.mpr ⟨K, Finset.mem_erase.mpr ⟨hKP, hKD⟩, rfl⟩)), ?_⟩
          rw [Subgraph.edgeSet_map]
          exact ⟨s(⟨r, hrs.1⟩, ⟨s, hrs.2⟩), heK, rfl⟩
      · rcases hq_cover r s heG hrs with h1 | h2
        · refine ⟨M₁, Or.inl rfl, ?_⟩
          rw [hM₁_edge]; exact Or.inr h1
        · refine ⟨M₂, Or.inr (Or.inl rfl), ?_⟩
          rw [hM₂_edge]; exact Or.inr h2
  · have hE : E_rest.card ≤ D''.card - 1 :=
      le_trans Finset.card_image_le (by rw [Finset.card_erase_of_mem hP₀_mem])
    have hDpos : 1 ≤ D''.card := Finset.one_le_card.mpr ⟨P₀, hP₀_mem⟩
    have h1 := Finset.card_insert_le M₁ (insert M₂ E_rest)
    have h2 := Finset.card_insert_le M₂ E_rest
    omega

/-! ## 3. Theorem A8: No 2-Vertex Component Behind a 2-Vertex Cut -/

/-- Helper: cardinality of `{w : V | w ≠ u ∧ w ≠ v}` is `Fintype.card V - 2` when `u ≠ v`. -/
lemma card_delTwoVerts {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {w : V | w ≠ u ∧ w ≠ v} = Fintype.card V - 2 := by
  have h1 : Fintype.card {w : V | w ≠ u ∧ w ≠ v} =
      (Finset.univ.filter (fun w : V => w ≠ u ∧ w ≠ v)).card := Fintype.card_subtype _
  have h2 : Finset.univ.filter (fun w : V => w ≠ u ∧ w ≠ v) =
      (Finset.univ.erase u).erase v := by
    ext w; simp [Finset.mem_erase, and_comm]
  rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- Helper for Theorem A8: Triangle `{x, u, v}` plus optional edges `{y-u, y-v}` is ALWAYS
absorbed into `D''` with `+1` net path (handles masks 21, 23, 29, 31 in one unified lemma!). -/
lemma absorb_triangle_and_opt_y {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v x y : V)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hconn : (G.induce {w : V | w ≠ u ∧ w ≠ v}).Connected)
    (h2 : 2 ≤ Fintype.card {w : V | w ≠ u ∧ w ≠ v})
    {D'' : Finset (G.induce {w : V | w ≠ u ∧ w ≠ v}).Subgraph}
    (hP'' : ∀ K ∈ D'', Erdos583.IsPathSubgraph K)
    (hDec'' : IsDecomposition (G.induce {w : V | w ≠ u ∧ w ≠ v}) D'')
    (hxu_adj : G.Adj x u) (hxv_adj : G.Adj x v) (huv_adj : G.Adj u v)
    (hnbr : ∀ a b : V, G.Adj a b → ¬((a ≠ u ∧ a ≠ v) ∧ (b ≠ u ∧ b ≠ v)) →
      s(a, b) = s(x, u) ∨ s(a, b) = s(x, v) ∨ s(a, b) = s(u, v) ∨
      s(a, b) = s(y, u) ∨ s(a, b) = s(y, v)) :
    HasPathDecomp G (D''.card + 1) := by
  classical
  -- Helper to prove edge-disjointness of two explicit lists of `Sym2 V` via distinct vertices:
  have hne_xu_xv : s(x, u) ≠ s(x, v) := by
    intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact huv h
    · exact hxv h
  have hne_xu_uv : s(x, u) ≠ s(u, v) := by
    intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hxu h
    · exact hxv h
  have hne_xv_uv : s(x, v) ≠ s(u, v) := by
    intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · exact hxu h
    · exact huv h.symm
  -- Split on whether `G.Adj y u` and `G.Adj y v` (with `y ≠ x`)!
  by_cases hxy : x = y
  · -- Only `{xu, xv, uv}` exist! Take `q₁ = x - u`, `q₂ = x - v - u`!
    subst hxy
    let q₁ : G.Walk x u := Walk.cons hxu_adj Walk.nil
    let q₂ : G.Walk x u := Walk.cons hxv_adj (Walk.cons huv_adj.symm Walk.nil)
    refine split_path_at_vertex_and_attach G u v x x huv hxu hxv hxu hxv hconn h2 hP'' hDec''
      q₁ q₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hxu])
    · rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.symm]), by simp [hxv, hxu]⟩
    · rw [Set.disjoint_left]; intro e h1 h2
      simp only [q₁, q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rw [h1] at h2
      rcases h2 with h | h
      · exact hne_xu_xv h
      · rw [Sym2.eq_swap (a := v) (b := u)] at h; exact hne_xu_uv h
    · intro z hz; simp only [q₁, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_singleton] at hz; exact Or.inl hz
    · intro z hz; simp only [q₂, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro e he a b hab
      simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rw [hab] at he
      rcases he with h | h | h
      · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
      · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
      · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl))
    · intro a b hab hnot
      have hm := hnbr a b hab hnot
      simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      rw [Sym2.eq_swap (a := v) (b := u)]
      rcases hm with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · -- Now `x ≠ y`! Check the 4 cases of `(G.Adj y u, G.Adj y v)`:
    have hyx : y ≠ x := Ne.symm hxy
    have hne_yu_xv : s(y, u) ≠ s(x, v) := sym2_ne_of_ne (Or.inl hyx) (Or.inl hyv)
    have hne_yu_uv : s(y, u) ≠ s(u, v) := sym2_ne_of_ne (Or.inl hyu) (Or.inl hyv)
    have hne_yv_xv : s(y, v) ≠ s(x, v) := sym2_ne_of_ne (Or.inl hyx) (Or.inl hyv)
    have hne_yv_uv : s(y, v) ≠ s(u, v) := sym2_ne_of_ne (Or.inl hyu) (Or.inr huv.symm)
    by_cases hyu_adj : G.Adj y u <;> by_cases hyv_adj : G.Adj y v
    · -- Case 1 (Mask 31, `K_4 - xy`): `q₁ = x - u - y - v`, `q₂ = x - v - u`!
      let q₁ : G.Walk x v := Walk.cons hxu_adj (Walk.cons hyu_adj.symm (Walk.cons hyv_adj Walk.nil))
      let q₂ : G.Walk x u := Walk.cons hxv_adj (Walk.cons huv_adj.symm Walk.nil)
      refine split_path_at_vertex_and_attach G u v x y huv hxu hxv hyu hyv hconn h2 hP'' hDec''
        q₁ q₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        exact ⟨⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hyv]),
          by simp [hyu.symm, huv]⟩, by simp [hxu, hxy, hxv]⟩
      · rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.symm]), by simp [hxv, hxu]⟩
      · rw [Set.disjoint_left]; intro e h1 h2
        simp only [q₁, q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rw [Sym2.eq_swap (a := u) (b := y)] at h1
        rw [Sym2.eq_swap (a := v) (b := u)] at h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
        · exact hne_xu_xv h
        · exact hne_xu_uv h
        · exact hne_yu_xv h
        · exact hne_yu_uv h
        · exact hne_yv_xv h
        · exact hne_yv_uv h
      · intro z hz; simp only [q₁, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · intro z hz; simp only [q₂, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · intro e he a b hab
        simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rw [hab] at he
        rcases he with (h | h | h) | (h | h)
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
        · exact not_both_avoid_of_sym2_eq h (Or.inl rfl)
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl))
      · intro a b hab hnot
        have hm := hnbr a b hab hnot
        simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rw [Sym2.eq_swap (a := u) (b := y), Sym2.eq_swap (a := v) (b := u)]
        rcases hm with h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
    · -- Case 2 (Mask 23, triangle + `yu`): `q₁ = x - u - y`, `q₂ = x - v - u`!
      let q₁ : G.Walk x y := Walk.cons hxu_adj (Walk.cons hyu_adj.symm Walk.nil)
      let q₂ : G.Walk x u := Walk.cons hxv_adj (Walk.cons huv_adj.symm Walk.nil)
      refine split_path_at_vertex_and_attach G u v x y huv hxu hxv hyu hyv hconn h2 hP'' hDec''
        q₁ q₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hyu.symm]), by simp [hxu, hxy]⟩
      · rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.symm]), by simp [hxv, hxu]⟩
      · rw [Set.disjoint_left]; intro e h1 h2
        simp only [q₁, q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rw [Sym2.eq_swap (a := u) (b := y)] at h1
        rw [Sym2.eq_swap (a := v) (b := u)] at h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact hne_xu_xv h
        · exact hne_xu_uv h
        · exact hne_yu_xv h
        · exact hne_yu_uv h
      · intro z hz; simp only [q₁, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · intro z hz; simp only [q₂, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · intro e he a b hab
        simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rw [hab] at he
        rcases he with (h | h) | (h | h)
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
        · exact not_both_avoid_of_sym2_eq h (Or.inl rfl)
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl))
      · intro a b hab hnot
        have hm := hnbr a b hab hnot
        simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rw [Sym2.eq_swap (a := u) (b := y), Sym2.eq_swap (a := v) (b := u)]
        rcases hm with h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr h)
        · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact hyv_adj this
    · -- Case 3 (Mask 29, triangle + `yv`): `q₁ = x - u - v - y`, `q₂ = x - v`!
      let q₁ : G.Walk x y := Walk.cons hxu_adj (Walk.cons huv_adj (Walk.cons hyv_adj.symm Walk.nil))
      let q₂ : G.Walk x v := Walk.cons hxv_adj Walk.nil
      refine split_path_at_vertex_and_attach G u v x y huv hxu hxv hyu hyv hconn h2 hP'' hDec''
        q₁ q₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        exact ⟨⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hyv.symm]),
          by simp [huv, hyu.symm]⟩, by simp [hxu, hxv, hxy]⟩
      · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hxv])
      · rw [Set.disjoint_left]; intro e h1 h2
        simp only [q₁, q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rw [Sym2.eq_swap (a := v) (b := y)] at h1
        rw [h2] at h1
        rcases h1 with h | h | h
        · exact hne_xu_xv h.symm
        · exact hne_xv_uv h
        · exact hne_yv_xv h.symm
      · intro z hz; simp only [q₁, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · intro z hz; simp only [q₂, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hz; exact Or.inr hz
      · intro e he a b hab
        simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rw [hab] at he
        rcases he with (h | h | h) | h
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
        · exact not_both_avoid_of_sym2_eq h (Or.inl rfl)
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl))
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
      · intro a b hab hnot
        have hm := hnbr a b hab hnot
        simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rw [Sym2.eq_swap (a := v) (b := y)]
        rcases hm with h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr (Or.inl h))
        · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact hyu_adj this
        · exact Or.inl (Or.inr (Or.inr h))
    · -- Case 4 (Mask 21, pure triangle `xu, xv, uv`, neither `yu` nor `yv`): `q₁ = x - u`, `q₂ = x - v - u`!
      let q₁ : G.Walk x u := Walk.cons hxu_adj Walk.nil
      let q₂ : G.Walk x u := Walk.cons hxv_adj (Walk.cons huv_adj.symm Walk.nil)
      refine split_path_at_vertex_and_attach G u v x y huv hxu hxv hyu hyv hconn h2 hP'' hDec''
        q₁ q₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hxu])
      · rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.symm]), by simp [hxv, hxu]⟩
      · rw [Set.disjoint_left]; intro e h1 h2
        simp only [q₁, q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rw [h1] at h2
        rcases h2 with h | h
        · exact hne_xu_xv h
        · rw [Sym2.eq_swap (a := v) (b := u)] at h; exact hne_xu_uv h
      · intro z hz; simp only [q₁, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hz; exact Or.inl hz
      · intro z hz; simp only [q₂, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · intro e he a b hab
        simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rw [hab] at he
        rcases he with h | (h | h)
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
        · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl))
      · intro a b hab hnot
        have hm := hnbr a b hab hnot
        simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rw [Sym2.eq_swap (a := v) (b := u)]
        rcases hm with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact hyu_adj this
        · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact hyv_adj this

/-- **Theorem A8 (No 2-Vertex Component Behind a 2-Vertex Cut)**:
For ANY connected graph `G` (even OR odd order!), if distinct vertices `u ≠ v` both have degree `≥ 2`,
all their neighbors outside `{u, v}` lie in `{x, y}` (with `x, y ∉ {u, v}`), and `G - {u, v}` is
connected, then `G` reduces unconditionally to strictly smaller connected orders! -/
theorem two_vertex_cut_component_reduces {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v x y : V) (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hdu : 2 ≤ G.degree u) (hdv : 2 ≤ G.degree v)
    (hnbr_u : ∀ w : V, G.Adj u w → w = v ∨ w = x ∨ w = y)
    (hnbr_v : ∀ w : V, G.Adj v w → w = u ∨ w = x ∨ w = y)
    (hconn : (G.induce {w : V | w ≠ u ∧ w ≠ v}).Connected)
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)), H.Connected →
      HasPathDecomp H ((m + 1) / 2)) :
    HasPathDecomp G ((Fintype.card V + 1) / 2) := by
  by_cases hn3 : Fintype.card V ≤ 3
  · exact hasPathDecomp_of_card_le_three G hn3
  · have hcardS : Fintype.card {w : V | w ≠ u ∧ w ≠ v} = Fintype.card V - 2 :=
      card_delTwoVerts huv
    have h2 : 2 ≤ Fintype.card {w : V | w ≠ u ∧ w ≠ v} := by omega
    have hlt : Fintype.card {w : V | w ≠ u ∧ w ≠ v} < Fintype.card V := by omega
    obtain ⟨D'', hP'', hDec'', hC''⟩ :=
      hasPathDecomp_of_ih (G.induce {w : V | w ≠ u ∧ w ≠ v}) hconn hlt hIH
    have hbud : D''.card + 1 ≤ (Fintype.card V + 1) / 2 := by omega
    -- Every edge not inside `G - {u, v}` is one of `{xu, xv, uv, yu, yv}`!
    have hnbr_ext : ∀ a b : V, G.Adj a b → ¬((a ≠ u ∧ a ≠ v) ∧ (b ≠ u ∧ b ≠ v)) →
        s(a, b) = s(x, u) ∨ s(a, b) = s(x, v) ∨ s(a, b) = s(u, v) ∨
        s(a, b) = s(y, u) ∨ s(a, b) = s(y, v) := by
      intro a b hab hnot
      have hcases : a = u ∨ a = v ∨ b = u ∨ b = v := by
        by_contra h; push Not at h; exact hnot ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
      rcases hcases with rfl | rfl | rfl | rfl
      · rcases hnbr_u b hab with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · rcases hnbr_v b hab with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · rcases hnbr_u a hab.symm with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rcases hnbr_v a hab.symm with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    -- Split on whether `G.Adj u v`!
    by_cases huv_adj : G.Adj u v
    · -- Since `deg u ≥ 2` and `deg v ≥ 2`, `u` has a neighbor in `{x, y}` and `v` has a neighbor in `{x, y}`!
      have hu_xy : G.Adj x u ∨ G.Adj y u := by
        by_contra h; push Not at h
        have hsub : G.neighborFinset u ⊆ {v} := by
          intro w hw
          have hadj := (mem_neighborFinset G u w).mp hw
          rcases hnbr_u w hadj with hwv | hwx | hwy
          · rw [hwv]; simp
          · exact absurd (hwx ▸ hadj).symm h.1
          · exact absurd (hwy ▸ hadj).symm h.2
        have : G.degree u ≤ 1 := by
          rw [← G.card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub) (by simp)
        omega
      have hv_xy : G.Adj x v ∨ G.Adj y v := by
        by_contra h; push Not at h
        have hsub : G.neighborFinset v ⊆ {u} := by
          intro w hw
          have hadj := (mem_neighborFinset G v w).mp hw
          rcases hnbr_v w hadj with hwu | hwx | hwy
          · rw [hwu]; simp
          · exact absurd (hwx ▸ hadj).symm h.1
          · exact absurd (hwy ▸ hadj).symm h.2
        have : G.degree v ≤ 1 := by
          rw [← G.card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub) (by simp)
        omega
      by_cases hboth_x : G.Adj x u ∧ G.Adj x v
      · obtain ⟨D, hP, hDec, hC⟩ := absorb_triangle_and_opt_y G u v x y huv hxu hxv hyu hyv
          hconn h2 hP'' hDec'' hboth_x.1 hboth_x.2 huv_adj hnbr_ext
        exact ⟨D, hP, hDec, le_trans hC hbud⟩
      · by_cases hboth_y : G.Adj y u ∧ G.Adj y v
        · have hnbr_ext' : ∀ a b : V, G.Adj a b → ¬((a ≠ u ∧ a ≠ v) ∧ (b ≠ u ∧ b ≠ v)) →
              s(a, b) = s(y, u) ∨ s(a, b) = s(y, v) ∨ s(a, b) = s(u, v) ∨
              s(a, b) = s(x, u) ∨ s(a, b) = s(x, v) := by
            intro a b hab hnot
            rcases hnbr_ext a b hab hnot with h | h | h | h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          obtain ⟨D, hP, hDec, hC⟩ := absorb_triangle_and_opt_y G u v y x huv hyu hyv hxu hxv
            hconn h2 hP'' hDec'' hboth_y.1 hboth_y.2 huv_adj hnbr_ext'
          exact ⟨D, hP, hDec, le_trans hC hbud⟩
        · -- Otherwise one is adjacent ONLY to `x` and the other ONLY to `y`! Single 3-edge path!
          have hxy_ne : x ≠ y := by
            intro heq; subst heq
            rcases hu_xy with h1 | h1 <;> rcases hv_xy with h2 | h2 <;> exact hboth_x ⟨h1, h2⟩
          by_cases hxu_adj : G.Adj x u
          · have hxv_not : ¬G.Adj x v := fun h => hboth_x ⟨hxu_adj, h⟩
            have hyv_adj : G.Adj y v := hv_xy.resolve_left hxv_not
            have hyu_not : ¬G.Adj y u := fun h => hboth_y ⟨h, hyv_adj⟩
            let p : G.Walk x y := Walk.cons hxu_adj (Walk.cons huv_adj (Walk.cons hyv_adj.symm Walk.nil))
            have hp : p.IsPath := by
              rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
              exact ⟨⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hyv.symm]),
                by simp [huv, hyu.symm]⟩, by simp [hxu, hxv, hxy_ne]⟩
            obtain ⟨D, hP, hDec, hC⟩ := extend_induce_decomp_by_one_path
              (S := {w : V | w ≠ u ∧ w ≠ v}) hP'' hDec'' p hp
              (by
                intro e he a b hab
                simp only [p, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at he
                rw [hab] at he
                rcases he with h | h | h
                · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
                · exact not_both_avoid_of_sym2_eq h (Or.inl rfl)
                · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl)))
              (by
                intro a b hab hnot
                simp only [p, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
                  List.mem_cons, List.not_mem_nil, or_false]
                rw [Sym2.eq_swap (a := v) (b := y)]
                rcases hnbr_ext a b hab hnot with h | h | h | h | h
                · exact Or.inl h
                · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact hxv_not this
                · exact Or.inr (Or.inl h)
                · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact hyu_not this
                · exact Or.inr (Or.inr h))
            exact ⟨D, hP, hDec, le_trans hC hbud⟩
          · have hyu_adj : G.Adj y u := hu_xy.resolve_left hxu_adj
            have hyv_not : ¬G.Adj y v := fun h => hboth_y ⟨hyu_adj, h⟩
            have hxv_adj : G.Adj x v := hv_xy.resolve_right hyv_not
            let p : G.Walk y x := Walk.cons hyu_adj (Walk.cons huv_adj (Walk.cons hxv_adj.symm Walk.nil))
            have hp : p.IsPath := by
              rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
              exact ⟨⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hxv.symm]),
                by simp [huv, hxu.symm]⟩, by simp [hyu, hyv, hxy_ne.symm]⟩
            obtain ⟨D, hP, hDec, hC⟩ := extend_induce_decomp_by_one_path
              (S := {w : V | w ≠ u ∧ w ≠ v}) hP'' hDec'' p hp
              (by
                intro e he a b hab
                simp only [p, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at he
                rw [hab] at he
                rcases he with h | h | h
                · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
                · exact not_both_avoid_of_sym2_eq h (Or.inl rfl)
                · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl)))
              (by
                intro a b hab hnot
                simp only [p, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
                  List.mem_cons, List.not_mem_nil, or_false]
                rw [Sym2.eq_swap (a := v) (b := x)]
                rcases hnbr_ext a b hab hnot with h | h | h | h | h
                · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact hxu_adj this
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact hyv_not this)
            exact ⟨D, hP, hDec, le_trans hC hbud⟩
    · -- `¬ G.Adj u v`: since `deg u ≥ 2` and `deg v ≥ 2` with neighbors in `{x, y}`, we MUST have
      -- `x ≠ y` and ALL FOUR edges `xu, yu, xv, yv` (Mask 15, `C_4` false twins)!
      have hsub_u : G.neighborFinset u ⊆ {x, y} := by
        intro w hw
        have hadj := (mem_neighborFinset G u w).mp hw
        rcases hnbr_u w hadj with hwv | hwx | hwy
        · exact absurd (hwv ▸ hadj) huv_adj
        · rw [hwx]; simp
        · rw [hwy]; simp
      have hsub_v : G.neighborFinset v ⊆ {x, y} := by
        intro w hw
        have hadj := (mem_neighborFinset G v w).mp hw
        rcases hnbr_v w hadj with hwu | hwx | hwy
        · exact absurd (hwu ▸ hadj).symm huv_adj
        · rw [hwx]; simp
        · rw [hwy]; simp
      have hcard_u : 2 ≤ (G.neighborFinset u).card := by rwa [G.card_neighborFinset_eq_degree]
      have hcard_v : 2 ≤ (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree]
      have hxy_ne : x ≠ y := by
        intro heq; subst heq
        have : ({x, x} : Finset V).card = 1 := by simp
        have := Finset.card_le_card hsub_u; omega
      have hEq_u : G.neighborFinset u = {x, y} :=
        Finset.eq_of_subset_of_card_le hsub_u (by rw [Finset.card_pair hxy_ne]; exact hcard_u)
      have hEq_v : G.neighborFinset v = {x, y} :=
        Finset.eq_of_subset_of_card_le hsub_v (by rw [Finset.card_pair hxy_ne]; exact hcard_v)
      have hxu_adj : G.Adj x u := ((mem_neighborFinset G u x).mp (by rw [hEq_u]; simp)).symm
      have hyu_adj : G.Adj y u := ((mem_neighborFinset G u y).mp (by rw [hEq_u]; simp)).symm
      have hxv_adj : G.Adj x v := ((mem_neighborFinset G v x).mp (by rw [hEq_v]; simp)).symm
      have hyv_adj : G.Adj y v := ((mem_neighborFinset G v y).mp (by rw [hEq_v]; simp)).symm
      -- Split at `x` with `q₁ = x - u - y - v` and `q₂ = x - v`!
      let q₁ : G.Walk x v := Walk.cons hxu_adj (Walk.cons hyu_adj.symm (Walk.cons hyv_adj Walk.nil))
      let q₂ : G.Walk x v := Walk.cons hxv_adj Walk.nil
      obtain ⟨D, hP, hDec, hC⟩ :=
        split_path_at_vertex_and_attach G u v x y huv hxu hxv hyu hyv hconn h2 hP'' hDec''
          q₁ q₂
          (by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            exact ⟨⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hyv]),
              by simp [hyu.symm, huv]⟩, by simp [hxu, hxy_ne, hxv]⟩)
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxv]))
          (by
            rw [Set.disjoint_left]; intro e h1 h2
            simp only [q₁, q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
              List.mem_cons, List.not_mem_nil, or_false] at h1 h2
            rw [h2] at h1
            rcases h1 with h | h | h
            · exact sym2_ne_of_ne (Or.inr huv.symm) (Or.inl hxu) h
            · exact sym2_ne_of_ne (Or.inl hxu) (Or.inl hxy_ne) h
            · exact sym2_ne_of_ne (Or.inl hxy_ne) (Or.inl hxv) h)
          (by
            intro z hz; simp only [q₁, Walk.support_cons, Walk.support_nil, List.tail_cons,
              List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl))
          (by
            intro z hz; simp only [q₂, Walk.support_cons, Walk.support_nil, List.tail_cons,
              List.mem_singleton] at hz; exact Or.inr hz)
          (by
            intro e he a b hab
            simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
              Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
            rw [hab] at he
            rcases he with (h | h | h) | h
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
            · exact not_both_avoid_of_sym2_eq h (Or.inl rfl)
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl))))
          (by
            intro a b hab hnot
            simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
              Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
            rw [Sym2.eq_swap (a := u) (b := y)]
            rcases hnbr_ext a b hab hnot with h | h | h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exfalso; have : s(a, b) ∈ G.edgeSet := hab; rw [h] at this; exact huv_adj this
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inl (Or.inr (Or.inr h)))
      exact ⟨D, hP, hDec, le_trans hC hbud⟩

/-! ## 4. Theorem A9: Degree-2 Adjacent to Degree-3 -/

/-- Helper: extending one endpoint path `P₀ ∈ D''` (ending at `t ∈ S`) by a path `q₁` into `{u, v}`
AND adding one fresh path `q₂` covering the remaining edges outside `G[S]` gives `D''.card + 1`! -/
lemma extend_endpoint_and_add_path {V : Type*}
    (G : SimpleGraph V) (u v t : V) (_huv : u ≠ v) (htu : t ≠ u) (htv : t ≠ v)
    {D'' : Finset (G.induce {w : V | w ≠ u ∧ w ≠ v}).Subgraph}
    (hP'' : ∀ K ∈ D'', Erdos583.IsPathSubgraph K)
    (hDec'' : IsDecomposition (G.induce {w : V | w ≠ u ∧ w ≠ v}) D'')
    {a : {w : V | w ≠ u ∧ w ≠ v}} (p₀ : (G.induce {w : V | w ≠ u ∧ w ≠ v}).Walk a ⟨t, ⟨htu, htv⟩⟩)
    (hp₀ : p₀.IsPath) (hp₀_mem : p₀.toSubgraph ∈ D'')
    {w₁ w₂ w₃ : V} (q₁ : G.Walk t w₁) (q₂ : G.Walk w₂ w₃)
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hq_disj : Disjoint q₁.toSubgraph.edgeSet q₂.toSubgraph.edgeSet)
    (hq₁_tail : ∀ z ∈ q₁.support.tail, z = u ∨ z = v)
    (hq_ext : ∀ e ∈ q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet,
      ∀ r s : V, e = s(r, s) → ¬((r ≠ u ∧ r ≠ v) ∧ (s ≠ u ∧ s ≠ v)))
    (hq_cover : ∀ r s : V, G.Adj r s → ¬((r ≠ u ∧ r ≠ v) ∧ (s ≠ u ∧ s ≠ v)) →
      s(r, s) ∈ q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet) :
    HasPathDecomp G (D''.card + 1) := by
  classical
  let S : Set V := {w : V | w ≠ u ∧ w ≠ v}
  let f : G.induce S →g G := indHom G S
  have hf : Function.Injective f := indHom_injective G S
  let p₀G := p₀.map f
  have hp₀G : p₀G.IsPath := hp₀.map hf
  have hdisj_sup : p₀G.support.Disjoint q₁.support.tail := by
    intro z hzA hzq
    dsimp only [p₀G] at hzA
    rw [Walk.support_map, List.mem_map] at hzA
    rcases hzA with ⟨z', _, rfl⟩
    rcases hq₁_tail z'.val hzq with hzu | hzv
    · exact z'.property.1 hzu
    · exact z'.property.2 hzv
  have hM := path_merge_at_common_endpoint hp₀G hq₁ hdisj_sup
  let M : G.Subgraph := (p₀G.append q₁).toSubgraph
  have hM_edge : M.edgeSet = (p₀.toSubgraph.map f).edgeSet ∪ q₁.toSubgraph.edgeSet := by
    dsimp only [M]; rw [hM.2]
    have h1 : p₀G.toSubgraph.edgeSet = (p₀.toSubgraph.map f).edgeSet := by
      dsimp only [p₀G]; rw [Walk.toSubgraph_map]
    exact congrArg (· ∪ q₁.toSubgraph.edgeSet) h1
  have hmap_disj_ext : ∀ (K : (G.induce S).Subgraph),
      Disjoint (K.map f).edgeSet (q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet) := by
    intro K
    rw [Subgraph.edgeSet_map, Set.disjoint_left]
    rintro e ⟨e₀, _, rfl⟩ he_ext
    induction e₀ using Sym2.ind with | _ r s =>
    exact hq_ext _ he_ext r.val s.val rfl ⟨r.property, s.property⟩
  let Q : G.Subgraph := q₂.toSubgraph
  let E_rest : Finset G.Subgraph := (D''.erase p₀.toSubgraph).image (Subgraph.map f)
  have hM_disj_Q : Disjoint M.edgeSet Q.edgeSet := by
    rw [hM_edge]
    exact Disjoint.union_left
      ((hmap_disj_ext p₀.toSubgraph).mono_right Set.subset_union_right) hq_disj
  have hM_disj_rest : ∀ H ∈ E_rest, Disjoint M.edgeSet H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨K, hK, rfl⟩
    rcases Finset.mem_erase.mp hK with ⟨hKne, hKD⟩
    rw [hM_edge]
    refine Disjoint.union_left ?_ ((hmap_disj_ext K).mono_right Set.subset_union_left).symm
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (sym2_map_injective hf) (hDec''.1 hp₀_mem hKD hKne.symm)
  have hQ_disj_rest : ∀ H ∈ E_rest, Disjoint Q.edgeSet H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨K, _, rfl⟩
    exact ((hmap_disj_ext K).mono_right Set.subset_union_right).symm
  refine ⟨insert M (insert Q E_rest), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    simp only [Finset.mem_insert] at hH
    rcases hH with rfl | rfl | hrest
    · exact ⟨f a, w₁, p₀G.append q₁, hM.1, rfl⟩
    · exact ⟨w₂, w₃, q₂, hq₂, rfl⟩
    · rcases Finset.mem_image.mp hrest with ⟨K, hK, rfl⟩
      exact IsPathSubgraph.map_induce G S (hP'' K (Finset.mem_of_mem_erase hK))
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with rfl | rfl | h1 <;> rcases hH₂ with rfl | rfl | h2
    · exact absurd rfl hne
    · exact hM_disj_Q
    · exact hM_disj_rest H₂ h2
    · exact hM_disj_Q.symm
    · exact absurd rfl hne
    · exact hQ_disj_rest H₂ h2
    · exact (hM_disj_rest H₁ h1).symm
    · exact (hQ_disj_rest H₁ h1).symm
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map f).edgeSet (K₂.map f).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hf)
        (hDec''.1 (Finset.mem_of_mem_erase hK₁) (Finset.mem_of_mem_erase hK₂) hKne)
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
    constructor
    · rintro ⟨H, rfl | rfl | hrest, he⟩
      · rw [hM_edge] at he
        rcases he with he0 | heq
        · rw [Subgraph.edgeSet_map] at he0
          rcases he0 with ⟨e₀, he₀, rfl⟩
          induction e₀ using Sym2.ind with | _ r s => exact p₀.toSubgraph.adj_sub he₀
        · induction e using Sym2.ind with | _ r s => exact q₁.toSubgraph.adj_sub heq
      · induction e using Sym2.ind with | _ r s => exact q₂.toSubgraph.adj_sub he
      · rcases Finset.mem_image.mp hrest with ⟨K, _, rfl⟩
        rw [Subgraph.edgeSet_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ r s => exact K.adj_sub he₀
    · intro heG
      induction e using Sym2.ind with | _ r s =>
      by_cases hrs : (r ≠ u ∧ r ≠ v) ∧ (s ≠ u ∧ s ≠ v)
      · have heS : s((⟨r, hrs.1⟩ : S), ⟨s, hrs.2⟩) ∈ (G.induce S).edgeSet := heG
        rw [← hDec''.2] at heS
        rcases Set.mem_iUnion₂.mp heS with ⟨K, hKD, heK⟩
        by_cases hKP : K = p₀.toSubgraph
        · subst hKP
          refine ⟨M, Or.inl rfl, ?_⟩
          rw [hM_edge]; left; rw [Subgraph.edgeSet_map]
          exact ⟨s(⟨r, hrs.1⟩, ⟨s, hrs.2⟩), heK, rfl⟩
        · refine ⟨K.map f, Or.inr (Or.inr (Finset.mem_image.mpr ⟨K, Finset.mem_erase.mpr ⟨hKP, hKD⟩, rfl⟩)), ?_⟩
          rw [Subgraph.edgeSet_map]
          exact ⟨s(⟨r, hrs.1⟩, ⟨s, hrs.2⟩), heK, rfl⟩
      · rcases hq_cover r s heG hrs with h1 | h2
        · refine ⟨M, Or.inl rfl, ?_⟩
          rw [hM_edge]; exact Or.inr h1
        · exact ⟨Q, Or.inr (Or.inl rfl), h2⟩
  · have hE : E_rest.card ≤ D''.card - 1 :=
      le_trans Finset.card_image_le (by rw [Finset.card_erase_of_mem hp₀_mem])
    have hDpos : 1 ≤ D''.card := Finset.one_le_card.mpr ⟨p₀.toSubgraph, hp₀_mem⟩
    have h1 := Finset.card_insert_le M (insert Q E_rest)
    have h2 := Finset.card_insert_le Q E_rest
    omega

/-- Degree of a vertex `w ∈ S = {w | w ≠ u ∧ w ≠ v}` in `G.induce S` when `w` is adjacent to
EXACTLY ONE of `{u, v}` in `G` is `G.degree w - 1`! -/
lemma degree_delTwoVerts_of_one_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (_huv : u ≠ v)
    (w : {z : V | z ≠ u ∧ z ≠ v})
    (h1 : (G.Adj w.val u ∧ ¬G.Adj w.val v) ∨ (¬G.Adj w.val u ∧ G.Adj w.val v)) :
    (G.induce {z : V | z ≠ u ∧ z ≠ v}).degree w + 1 = G.degree w.val := by
  have hbij : ((G.induce {z : V | z ≠ u ∧ z ≠ v}).neighborFinset w).card =
      (((G.neighborFinset w.val).erase u).erase v).card := by
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨y.property.2,
        Finset.mem_erase.mpr ⟨y.property.1, (mem_neighborFinset G w.val y.val).mpr hy⟩⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzv, hz'⟩
      rcases Finset.mem_erase.mp hz' with ⟨hzu, hzw⟩
      exact ⟨⟨z, ⟨hzu, hzv⟩⟩, (mem_neighborFinset _ w ⟨z, ⟨hzu, hzv⟩⟩).mpr
        ((mem_neighborFinset G w.val z).mp hzw), rfl⟩
  rw [← (G.induce _).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hbij]
  rcases h1 with ⟨hwu, hwv⟩ | ⟨hwu, hwv⟩
  · have hv_not : v ∉ (G.neighborFinset w.val).erase u := by
      rw [Finset.mem_erase, mem_neighborFinset]; exact fun h => hwv h.2
    rw [Finset.erase_eq_of_notMem hv_not]
    exact Finset.card_erase_add_one ((mem_neighborFinset G w.val u).mpr hwu)
  · have hu_not : u ∉ G.neighborFinset w.val := by
      rw [mem_neighborFinset]; exact hwu
    rw [Finset.erase_eq_of_notMem hu_not]
    exact Finset.card_erase_add_one ((mem_neighborFinset G w.val v).mpr hwv)

/-- **Theorem A9 (Degree-2 Adjacent to Degree-3)**:
If `G.Adj u v`, `G.degree u = 2`, `G.degree v = 3`, `G - {u, v}` is connected, and EITHER:
  (a) `u` and `v` share a common neighbor, OR
  (b) at least one external neighbor of `{u, v}` has EVEN degree in `G`,
then `G` reduces unconditionally to strictly smaller connected orders! -/
theorem deg_two_adj_deg_three_reduces {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (huv_adj : G.Adj u v)
    (hdu : G.degree u = 2) (hdv : G.degree v = 3)
    (hconn : (G.induce {w : V | w ≠ u ∧ w ≠ v}).Connected)
    (hcond : (∃ x : V, G.Adj u x ∧ G.Adj v x) ∨
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ (G.Adj u w ∨ G.Adj v w) ∧ Even (G.degree w)))
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)), H.Connected →
      HasPathDecomp H ((m + 1) / 2)) :
    HasPathDecomp G ((Fintype.card V + 1) / 2) := by
  have huv : u ≠ v := huv_adj.ne
  -- Extract the exact neighbor sets: `N(u) = {v, x}` and `N(v) = {u, y, z}`!
  have hu_erase : ((G.neighborFinset u).erase v).card = 1 := by
    have h1 : (G.neighborFinset u).card = 2 := by rwa [G.card_neighborFinset_eq_degree]
    have hv_mem : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv_adj
    have := Finset.card_erase_add_one hv_mem; omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hu_erase
  have hx_mem : x ∈ (G.neighborFinset u).erase v := by rw [hx_eq]; simp
  have hxv : x ≠ v := (Finset.mem_erase.mp hx_mem).1
  have hux_adj : G.Adj u x := (mem_neighborFinset G u x).mp (Finset.mem_erase.mp hx_mem).2
  have hxu : x ≠ u := hux_adj.ne.symm
  have hnbr_u : ∀ w : V, G.Adj u w → w = v ∨ w = x := by
    intro w hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      have : w ∈ (G.neighborFinset u).erase v :=
        Finset.mem_erase.mpr ⟨hwv, (mem_neighborFinset G u w).mpr hw⟩
      rw [hx_eq, Finset.mem_singleton] at this; exact this
  have hv_erase : ((G.neighborFinset v).erase u).card = 2 := by
    have h1 : (G.neighborFinset v).card = 3 := by rwa [G.card_neighborFinset_eq_degree]
    have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv_adj.symm
    have := Finset.card_erase_add_one hu_mem; omega
  obtain ⟨y, z, hyz_ne, hyz_eq⟩ := Finset.card_eq_two.mp hv_erase
  have hy_mem : y ∈ (G.neighborFinset v).erase u := by rw [hyz_eq]; simp
  have hz_mem : z ∈ (G.neighborFinset v).erase u := by rw [hyz_eq]; simp
  have hyu : y ≠ u := (Finset.mem_erase.mp hy_mem).1
  have hzu : z ≠ u := (Finset.mem_erase.mp hz_mem).1
  have hvy_adj : G.Adj v y := (mem_neighborFinset G v y).mp (Finset.mem_erase.mp hy_mem).2
  have hvz_adj : G.Adj v z := (mem_neighborFinset G v z).mp (Finset.mem_erase.mp hz_mem).2
  have hyv : y ≠ v := hvy_adj.ne.symm
  have hzv : z ≠ v := hvz_adj.ne.symm
  have hnbr_v : ∀ w : V, G.Adj v w → w = u ∨ w = y ∨ w = z := by
    intro w hw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      have : w ∈ (G.neighborFinset v).erase u :=
        Finset.mem_erase.mpr ⟨hwu, (mem_neighborFinset G v w).mpr hw⟩
      rw [hyz_eq, Finset.mem_insert, Finset.mem_singleton] at this; exact this
  -- Case 1: `u` and `v` share a common neighbor (`x = y` or `x = z`): direct from Theorem A8!
  by_cases hxy : x = y
  · subst hxy
    exact two_vertex_cut_component_reduces G u v x z huv hxu hxv hzu hzv (by omega) (by omega)
      (fun w hw => by rcases hnbr_u w hw with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (fun w hw => by rcases hnbr_v w hw with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl))
      hconn hIH
  · by_cases hxz : x = z
    · subst hxz
      exact two_vertex_cut_component_reduces G u v x y huv hxu hxv hyu hyv (by omega) (by omega)
        (fun w hw => by rcases hnbr_u w hw with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
        (fun w hw => by rcases hnbr_v w hw with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl))
        hconn hIH
    · -- Now `x, y, z` are 3 distinct external neighbors, disjoint from `{u, v}`!
      -- So `u, v` share NO common neighbor, hence `hcond` must give an EVEN-degree vertex in `{x, y, z}`!
      have hno_common : ¬ (∃ c : V, G.Adj u c ∧ G.Adj v c) := by
        rintro ⟨c, huc, hvc⟩
        rcases hnbr_u c huc with hcv | hcx
        · exact G.loopless.irrefl v (hcv ▸ hvc)
        · rcases hnbr_v c hvc with hcu | hcy | hcz
          · exact hxu (hcx.symm.trans hcu)
          · exact hxy (hcx.symm.trans hcy)
          · exact hxz (hcx.symm.trans hcz)
      have heven_xyz : Even (G.degree x) ∨ Even (G.degree y) ∨ Even (G.degree z) := by
        rcases hcond with hcom | ⟨w, hwu, hwv, huw_or_vw, hev⟩
        · exact absurd hcom hno_common
        · rcases huw_or_vw with huw | hvw
          · rcases hnbr_u w huw with rfl | rfl
            · exact absurd rfl hwv
            · exact Or.inl hev
          · rcases hnbr_v w hvw with rfl | rfl | rfl
            · exact absurd rfl hwu
            · exact Or.inr (Or.inl hev)
            · exact Or.inr (Or.inr hev)
      -- Apply IH to `G'' = G.induce S` (which has `n - 2` vertices)!
      have hcardS : Fintype.card {w : V | w ≠ u ∧ w ≠ v} = Fintype.card V - 2 :=
        card_delTwoVerts huv
      have hlt : Fintype.card {w : V | w ≠ u ∧ w ≠ v} < Fintype.card V := by
        have hpos : 2 ≤ Fintype.card V := by
          have : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
          exact this ▸ Finset.card_le_univ _
        omega
      obtain ⟨D'', hP'', hDec'', hC''⟩ :=
        hasPathDecomp_of_ih (G.induce {w : V | w ≠ u ∧ w ≠ v}) hconn hlt hIH
      have hbud : D''.card + 1 ≤ (Fintype.card V + 1) / 2 := by
        have hpos : 2 ≤ Fintype.card V := by
          have : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
          exact this ▸ Finset.card_le_univ _
        omega
      -- Every external edge is one of `{s(x, u), s(u, v), s(y, v), s(z, v)}`:
      have hnbr_ext : ∀ r s : V, G.Adj r s → ¬((r ≠ u ∧ r ≠ v) ∧ (s ≠ u ∧ s ≠ v)) →
          s(r, s) = s(x, u) ∨ s(r, s) = s(u, v) ∨ s(r, s) = s(y, v) ∨ s(r, s) = s(z, v) := by
        intro r s hrs hnot
        have hcases : r = u ∨ r = v ∨ s = u ∨ s = v := by
          by_contra h; push Not at h; exact hnot ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
        rcases hcases with rfl | rfl | rfl | rfl
        · rcases hnbr_u s hrs with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl Sym2.eq_swap
        · rcases hnbr_v s hrs with rfl | rfl | rfl
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
        · rcases hnbr_u r hrs.symm with rfl | rfl
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inl rfl
        · rcases hnbr_v r hrs.symm with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      have hvx_not : ¬G.Adj x v := fun h => hno_common ⟨x, hux_adj, h.symm⟩
      have huy_not : ¬G.Adj y u := fun h => hno_common ⟨y, h.symm, hvy_adj⟩
      have huz_not : ¬G.Adj z u := fun h => hno_common ⟨z, h.symm, hvz_adj⟩
      -- Helper to absorb when `Even (G.degree y)` (reused symmetrically for `z`!):
      have habsorb_y : ∀ (y' z' : V), y' ≠ z' → y' ≠ u → y' ≠ v → z' ≠ u → z' ≠ v →
          x ≠ y' → x ≠ z' → G.Adj v y' → G.Adj v z' → ¬G.Adj y' u →
          Even (G.degree y') →
          (∀ r s : V, G.Adj r s → ¬((r ≠ u ∧ r ≠ v) ∧ (s ≠ u ∧ s ≠ v)) →
            s(r, s) = s(x, u) ∨ s(r, s) = s(u, v) ∨ s(r, s) = s(y', v) ∨ s(r, s) = s(z', v)) →
          HasPathDecomp G (D''.card + 1) := by
        intro y' z' hyz' hyu' hyv' hzu' hzv' hxy' hxz' hvy' hvz' huy'_not hevy' hnbr'
        have hodd_y' : Odd ((G.induce {w : V | w ≠ u ∧ w ≠ v}).degree ⟨y', ⟨hyu', hyv'⟩⟩) := by
          have hd := degree_delTwoVerts_of_one_adj G huv ⟨y', ⟨hyu', hyv'⟩⟩
            (Or.inr ⟨huy'_not, hvy'.symm⟩)
          dsimp only at hd
          rcases hevy' with ⟨m, hm⟩
          have hm1 : 1 ≤ m := by omega
          exact ⟨m - 1, by omega⟩
        obtain ⟨P₀, hP₀_mem, a₀, p₀, hp₀, _, rfl⟩ :=
          exists_path_endpoint_of_odd_degree (fun K hK => Or.inl (hP'' K hK)) hDec'' hodd_y'
        -- Extend `p₀.reverse` (ending at `y'`) by `q₁ = y' - v`, and add `q₂ = x - u - v - z'`!
        let q₁ : G.Walk y' v := Walk.cons hvy'.symm Walk.nil
        let q₂ : G.Walk x z' := Walk.cons hux_adj.symm (Walk.cons huv_adj (Walk.cons hvz' Walk.nil))
        exact extend_endpoint_and_add_path G u v y' huv hyu' hyv' hP'' hDec''
          p₀.reverse hp₀.reverse (by rwa [Walk.toSubgraph_reverse]) q₁ q₂
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [hyv']))
          (by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            exact ⟨⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hzv'.symm]),
              by simp [huv, hzu'.symm]⟩, by simp [hxu, hxv, hxz']⟩)
          (by
            rw [Set.disjoint_left]; intro e h1 h2
            simp only [q₁, q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
              List.mem_cons, List.not_mem_nil, or_false] at h1 h2
            rw [h1] at h2
            rcases h2 with h | h | h
            · exact sym2_ne_of_ne (Or.inl hxy'.symm) (Or.inl hyu') h
            · exact sym2_ne_of_ne (Or.inl hyu') (Or.inr huv.symm) h
            · exact sym2_ne_of_ne (Or.inl hyv') (Or.inl hyz') h)
          (by
            intro w hw; simp only [q₁, Walk.support_cons, Walk.support_nil, List.tail_cons,
              List.mem_singleton] at hw; exact Or.inr hw)
          (by
            intro e he r s hrs
            simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
              Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
            rw [hrs] at he
            rcases he with h | (h | h | h)
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
            · exact not_both_avoid_of_sym2_eq h (Or.inl rfl)
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl)))
          (by
            intro r s hrs hnot
            simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
              Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
            rw [Sym2.eq_swap (a := v) (b := z')]
            rcases hnbr' r s hrs hnot with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h)))
      rcases heven_xyz with hevx | hevy | hevz
      · -- `Even (G.degree x)`! Extend endpoint path at `x` by `q₁ = x - u - v`, add `q₂ = y - v - z`!
        have hodd_x : Odd ((G.induce {w : V | w ≠ u ∧ w ≠ v}).degree ⟨x, ⟨hxu, hxv⟩⟩) := by
          have hd := degree_delTwoVerts_of_one_adj G huv ⟨x, ⟨hxu, hxv⟩⟩
            (Or.inl ⟨hux_adj.symm, hvx_not⟩)
          dsimp only at hd
          rcases hevx with ⟨m, hm⟩
          have hm1 : 1 ≤ m := by omega
          exact ⟨m - 1, by omega⟩
        obtain ⟨P₀, hP₀_mem, a₀, p₀, hp₀, _, rfl⟩ :=
          exists_path_endpoint_of_odd_degree (fun K hK => Or.inl (hP'' K hK)) hDec'' hodd_x
        let q₁ : G.Walk x v := Walk.cons hux_adj.symm (Walk.cons huv_adj Walk.nil)
        let q₂ : G.Walk y z := Walk.cons hvy_adj.symm (Walk.cons hvz_adj Walk.nil)
        obtain ⟨D, hP, hDec, hC⟩ := extend_endpoint_and_add_path G u v x huv hxu hxv hP'' hDec''
          p₀.reverse hp₀.reverse (by rwa [Walk.toSubgraph_reverse]) q₁ q₂
          (by
            rw [Walk.cons_isPath_iff]
            exact ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [huv]), by simp [hxu, hxv]⟩)
          (by
            rw [Walk.cons_isPath_iff]
            exact ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hzv.symm]), by simp [hyv, hyz_ne]⟩)
          (by
            rw [Set.disjoint_left]; intro e h1 h2
            simp only [q₁, q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
              List.mem_cons, List.not_mem_nil, or_false] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · exact sym2_ne_of_ne (Or.inl hxy) (Or.inl hxv) h
            · exact sym2_ne_of_ne (Or.inl hxv) (Or.inl hxz) h
            · exact sym2_ne_of_ne (Or.inl hyu.symm) (Or.inl huv) h
            · exact sym2_ne_of_ne (Or.inl huv) (Or.inl hzu.symm) h)
          (by
            intro w hw; simp only [q₁, Walk.support_cons, Walk.support_nil, List.tail_cons,
              List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl)
          (by
            intro e he r s hrs
            simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
              Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
            rw [hrs] at he
            rcases he with (h | h) | (h | h)
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inl rfl)))
            · exact not_both_avoid_of_sym2_eq h (Or.inl rfl)
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inr (Or.inr rfl)))
            · exact not_both_avoid_of_sym2_eq h (Or.inr (Or.inl rfl)))
          (by
            intro r s hrs hnot
            simp only [q₁, q₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
              Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
            rw [Sym2.eq_swap (a := v) (b := z)]
            rcases hnbr_ext r s hrs hnot with h | h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        exact ⟨D, hP, hDec, le_trans hC hbud⟩
      · -- `Even (G.degree y)`!
        obtain ⟨D, hP, hDec, hC⟩ := habsorb_y y z hyz_ne hyu hyv hzu hzv hxy hxz hvy_adj hvz_adj
          huy_not hevy hnbr_ext
        exact ⟨D, hP, hDec, le_trans hC hbud⟩
      · -- `Even (G.degree z)`!
        obtain ⟨D, hP, hDec, hC⟩ := habsorb_y z y hyz_ne.symm hzu hzv hyu hyv hxz hxy hvz_adj hvy_adj
          huz_not hevz (fun r s hrs hnot => by
            rcases hnbr_ext r s hrs hnot with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr (Or.inl h)))
        exact ⟨D, hP, hDec, le_trans hC hbud⟩

end Erdos583.C6MinCE3
