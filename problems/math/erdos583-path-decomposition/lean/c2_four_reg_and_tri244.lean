import C2CleanLifts
import C3CycleKill

/-!
# Erdős Problem 583 — Internal Pósa Cycle-Killing (`S4_internal`), Petersen 2-Factors (`4`-Regular),
  Hamiltonian 2-Factor `HasCleanPair`, and `{2, 4, 4}` Triangle Reduction (Coworker 2)

Proves (0 `sorry`, 0 warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **`cycle_path_internal_posa` (`S4_internal`, arbitrary `Δ`):**
   Generalizes `C3CycleKill.cycle_path_endpoint_posa` from endpoints to ANY internal first hit `x`
   of a simple path `P` on an edge-disjoint cycle `c`, replacing `{P, c}` by two edge-disjoint simple
   paths `P₁, P₂` with `endCount [P₁, P₂] v = endCount [P] v + (if v = w then 2 else 0)`.
2. **`triangle_absorb_any_path` (arbitrary `Δ`):**
   ANY edge-disjoint triangle intersecting ANY simple path `P` is unconditionally absorbed into `P`
   via `S1` or `S4_internal` with `+1` even-support vertex (`endCount` increases by `+2` at one vertex).
3. **`two_cycle_triangle_support` (arbitrary `Δ`) & `hasCleanPair_of_two_ham_cycles` (`n ≥ 6`):**
   Every 4-regular graph `B` on `n ≥ 6` vertices decomposing into two edge-disjoint Hamiltonian
   cycles `c₁, c₂` unconditionally satisfies **`HasCleanPair B`** (with `|S₁| = |S₂| = 3`),
   **`PTreeStrong B`**, and **`PTree B`**!
4. **`petersen_four_regular_two_factors`:**
   Petersen's 2-Factor Theorem for ALL connected finite 4-regular simple graphs: every connected
   4-regular graph admits an even-length Eulerian closed trail (`length = 2 * |V|`) and hence an
   edge-partition `B = F₁ ⊔ F₂` into two edge-disjoint 2-regular spanning subgraphs!
5. **`hasCleanPair_tri244_of_non_adj_nbrs` (arbitrary `Δ`):**
   For ANY `{2, 4, 4}` triangle `{w, a, b}` where `a` has outer neighbors `x₁, x₂` with `¬B.Adj x₁ x₂`,
   contracting `a` in `B - w - ab` gives a graph `B₁` on `n - 2` vertices (`Δ(B₁) ≤ Δ(B)`) such that
   **`HasCleanPair B₁ → HasCleanPair B`** unconditionally!
-/

set_option linter.style.moduleDocstring false
set_option linter.style.existsImplication false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C1SeriesInline Erdos583.C3Deg2Inline Erdos583.C6AllOdd
open Erdos583.C2H1Subcubic Erdos583.C5CleanPair Erdos583.C2CleanLifts Erdos583.C3CycleKill

namespace Erdos583.C2FourRegTri244

/-! ## 1. Internal Pósa Cycle-Killing (`S4_internal`) & Unconditional Triangle Absorption -/

/-- Helper: appending two simple paths that meet ONLY at their join vertex yields a simple path. -/
private lemma isPath_append_of_meet_eq {V : Type*} {G : SimpleGraph V} {a x b : V}
    {p : G.Walk a x} {q : G.Walk x b}
    (hp : p.IsPath) (hq : q.IsPath)
    (hmeet : ∀ u, u ∈ p.support → u ∈ q.support → u = x) :
    (p.append q).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun u hu v hv huv => ?_⟩
  subst huv
  have hv_q : u ∈ q.support := List.mem_of_mem_tail hv
  have hux : u = x := hmeet u hu hv_q
  subst hux
  have hnd := hq.support_nodup
  rw [← Walk.cons_tail_support q, List.nodup_cons] at hnd
  exact hnd.1 hv

/-- Helper: concat of a simple path with an edge to a fresh vertex is a simple path. -/
private lemma isPath_concat_fresh {V : Type*} {G : SimpleGraph V} {a u v : V}
    {p : G.Walk a u} (hp : p.IsPath) (huv : G.Adj u v) (hv : v ∉ p.support) :
    (p.concat huv).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_concat, List.nodup_append]
  refine ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
  simp only [List.mem_singleton] at hy
  subst hy; subst hxy
  exact hv hx

/-- Helper: edge set of `p.append q` as a subgraph edge set. -/
private lemma edgeSet_append {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    (p.append q).toSubgraph.edgeSet = p.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]

/-- Helper: edge set of `p.concat h` as a subgraph edge set. -/
private lemma edgeSet_concat {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (h : G.Adj b c) :
    (p.concat h).toSubgraph.edgeSet = p.toSubgraph.edgeSet ∪ {s(b, c)} := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
    List.mem_append, List.mem_singleton, Set.mem_union, Set.mem_singleton_iff]

/-- Helper: edge set of `Walk.cons h p` as a subgraph edge set. -/
private lemma edgeSet_cons {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h : G.Adj a b) (p : G.Walk b c) :
    (Walk.cons h p).toSubgraph.edgeSet = insert s(a, b) p.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]

/-- Helper: edge set of `p.reverse` equals edge set of `p`. -/
private lemma edgeSet_reverse {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.reverse.toSubgraph.edgeSet = p.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]

/-- **Theorem 1 (`cycle_path_internal_posa` — `S4_internal`, Arbitrary `Δ`!):**
Generalizes `C3CycleKill.cycle_path_endpoint_posa` to ANY internal first hit `x` of `P` on `c`.
Given `P.walk = p₀.append (p₁.append (Walk.cons hwy p₂))` where `p₀ : P.fst ⇝ x` hits `c` only at
`x`, `s(x, y) ∈ c.edges`, and `w ∉ c.support`, replaces `{P, c}` by two edge-disjoint simple paths
`P₁, P₂` covering `P ∪ c` with `endCount [P₁, P₂] v = endCount [P] v + (if v = w then 2 else 0)`. -/
theorem cycle_path_internal_posa {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {v₀ x w y : V}
    (p₀ : G.Walk P.fst x) (p₁ : G.Walk x w) (hwy : G.Adj w y) (p₂ : G.Walk y P.snd)
    (hP_eq : P.walk = p₀.append (p₁.append (Walk.cons hwy p₂)))
    (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hfirst : ∀ u ∈ p₀.support, u ∈ c.support → u = x)
    (he : s(x, y) ∈ c.edges) (hw_not : w ∉ c.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      (∀ v : V, endCount [P₁, P₂] v = endCount [P] v + (if v = w then 2 else 0)) := by
  have hx_c : x ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
  have hwx : w ≠ x := fun h => hw_not (h ▸ hx_c)
  -- Decompose path simplicity & support disjointness from `P.isPath`
  have hP_path : (p₀.append (p₁.append (Walk.cons hwy p₂))).IsPath := hP_eq ▸ P.isPath
  have hp₀ : p₀.IsPath := hP_path.of_append_left
  have hp₁₂ : (p₁.append (Walk.cons hwy p₂)).IsPath := hP_path.of_append_right
  have hp₁ : p₁.IsPath := hp₁₂.of_append_left
  have hp₂ : p₂.IsPath := (hp₁₂.of_append_right).of_cons
  have hnd_all : (p₀.support ++ (p₁.append (Walk.cons hwy p₂)).support.tail).Nodup := by
    rw [← Walk.support_append]; exact hP_path.support_nodup
  have hnd_12 : (p₁.support ++ p₂.support).Nodup := by
    have h1 := hp₁₂.support_nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons] at h1
    exact h1
  have hp₁_p₂_disj : ∀ u, u ∈ p₁.support → u ∉ p₂.support := fun u hu1 hu2 =>
    List.disjoint_of_nodup_append hnd_12 hu1 hu2
  have hw_in_p₁_tail : w ∈ p₁.support.tail := by
    cases hp₁_c : p₁ with
    | nil => exact absurd rfl hwx
    | cons hadj r => simp [Walk.end_mem_support r]
  have hw_in_12_tail : w ∈ (p₁.append (Walk.cons hwy p₂)).support.tail := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    have hp₁_ne : p₁.support ≠ [] := Walk.support_ne_nil p₁
    rw [List.tail_append_of_ne_nil hp₁_ne]
    exact List.mem_append_left _ hw_in_p₁_tail
  have hw_not_p₀ : w ∉ p₀.support := fun h =>
    List.disjoint_of_nodup_append hnd_all h hw_in_12_tail
  -- Edge disjointness among `p₀, p₁, {s(w, y)}, p₂` from `P.isPath.isTrail.edges_nodup`
  have hed_nd : (p₀.edges ++ (p₁.edges ++ s(w, y) :: p₂.edges)).Nodup := by
    have h := hP_path.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_append, Walk.edges_cons] at h
    exact h
  have hdisj_p₀_rest : ∀ e ∈ p₀.edges, e ∉ p₁.edges ++ s(w, y) :: p₂.edges :=
    fun e he => List.disjoint_of_nodup_append hed_nd he
  have hed_nd_12 : (p₁.edges ++ s(w, y) :: p₂.edges).Nodup := (List.nodup_append.mp hed_nd).2.1
  have hdisj_p₁_rest : ∀ e ∈ p₁.edges, e ∉ s(w, y) :: p₂.edges :=
    fun e he => List.disjoint_of_nodup_append hed_nd_12 he
  have hwy_not_p₂ : s(w, y) ∉ p₂.edges :=
    (List.nodup_cons.mp (List.nodup_append.mp hed_nd_12).2.1).1
  -- Open `c` at `s(x, y)`
  obtain ⟨hxy, q, hq_path, hxy_not_q, hq_edges, hq_supp⟩ := cycle_split_edge c hc he
  let q' : G.Walk x y := q.reverse
  have hq'_path : q'.IsPath := hq_path.reverse
  have hq'_supp : ∀ u, u ∈ q'.support ↔ u ∈ c.support := fun u => by
    rw [Walk.support_reverse, List.mem_reverse, hq_supp u]
  have hq'_edges : q'.toSubgraph.edgeSet = c.toSubgraph.edgeSet \ {s(x, y)} := by
    rw [edgeSet_reverse, hq_edges]
  -- Construct `P₁ : P.fst ⇝ w` via `p₀ ++ (q' ++ (y — w))`
  let w₁ : G.Walk P.fst w := p₀.append (q'.concat hwy.symm)
  have hw₁_path : w₁.IsPath := by
    refine isPath_append_of_meet_eq hp₀
      (isPath_concat_fresh hq'_path hwy.symm (by rwa [hq'_supp])) ?_
    intro u hu0 huq
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at huq
    rcases huq with huq' | rfl
    · exact hfirst u hu0 ((hq'_supp u).mp huq')
    · exact absurd hu0 hw_not_p₀
  have hfst_ne_w : P.fst ≠ w := fun h => hw_not_p₀ (h ▸ Walk.start_mem_support p₀)
  let P₁ : PathPiece G := ⟨P.fst, w, w₁, hw₁_path, hfst_ne_w⟩
  -- Construct `P₂ : w ⇝ P.snd` via `p₁.reverse ++ (x — y) ++ p₂`
  let w₂ : G.Walk w P.snd := p₁.reverse.append (Walk.cons hxy p₂)
  have hx_not_p₂ : x ∉ p₂.support := hp₁_p₂_disj x (Walk.start_mem_support p₁)
  have hw₂_path : w₂.IsPath := by
    refine isPath_append_of_meet_eq hp₁.reverse (Walk.IsPath.cons hp₂ hx_not_p₂) ?_
    intro u hu1 hu2
    rw [Walk.support_reverse, List.mem_reverse] at hu1
    rw [Walk.support_cons, List.mem_cons] at hu2
    rcases hu2 with rfl | hu2'
    · rfl
    · exact absurd hu2' (hp₁_p₂_disj u hu1)
  have hw_ne_snd : w ≠ P.snd := fun h =>
    hp₁_p₂_disj w (Walk.end_mem_support p₁) (h ▸ Walk.end_mem_support p₂)
  let P₂ : PathPiece G := ⟨w, P.snd, w₂, hw₂_path, hw_ne_snd⟩
  -- Edge sets of `P`, `P₁`, `P₂`
  have hP_e : P.walk.toSubgraph.edgeSet =
      p₀.toSubgraph.edgeSet ∪ p₁.toSubgraph.edgeSet ∪ {s(w, y)} ∪ p₂.toSubgraph.edgeSet := by
    rw [hP_eq, edgeSet_append, edgeSet_append, edgeSet_cons]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hP₁_e : P₁.walk.toSubgraph.edgeSet =
      p₀.toSubgraph.edgeSet ∪ (c.toSubgraph.edgeSet \ {s(x, y)}) ∪ {s(w, y)} := by
    change w₁.toSubgraph.edgeSet = _
    rw [edgeSet_append, edgeSet_concat, hq'_edges, Sym2.eq_swap (a := y) (b := w)]
    ext e; simp only [Set.mem_union, Set.mem_singleton_iff]; tauto
  have hP₂_e : P₂.walk.toSubgraph.edgeSet =
      p₁.toSubgraph.edgeSet ∪ {s(x, y)} ∪ p₂.toSubgraph.edgeSet := by
    change w₂.toSubgraph.edgeSet = _
    rw [edgeSet_append, edgeSet_reverse, edgeSet_cons]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  -- Prove edge-disjointness of `P₁` and `P₂`
  have he_c : s(x, y) ∈ c.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c).mpr he
  have hP₁₂_disj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [hP₁_e, hP₂_e, Set.disjoint_left]
    intro e he1 he2
    have hP_disj_c : ∀ e', e' ∈ P.walk.toSubgraph.edgeSet → e' ∉ c.toSubgraph.edgeSet :=
      fun e' h1 h2 => Set.disjoint_left.mp hdisj h1 h2
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with (hp0 | ⟨hc_e, hne_xy⟩) | rfl
    · rcases he2 with (hp1 | rfl) | hp2
      · exact hdisj_p₀_rest e ((Walk.mem_edges_toSubgraph p₀).mp hp0)
          (List.mem_append_left _ ((Walk.mem_edges_toSubgraph p₁).mp hp1))
      · exact hP_disj_c s(x, y) (by rw [hP_e]; exact Or.inl (Or.inl (Or.inl hp0))) he_c
      · exact hdisj_p₀_rest e ((Walk.mem_edges_toSubgraph p₀).mp hp0)
          (List.mem_append_right _ (List.mem_cons_of_mem _ ((Walk.mem_edges_toSubgraph p₂).mp hp2)))
    · rcases he2 with (hp1 | rfl) | hp2
      · exact hP_disj_c e (by rw [hP_e]; exact Or.inl (Or.inl (Or.inr hp1))) hc_e
      · exact hne_xy rfl
      · exact hP_disj_c e (by rw [hP_e]; exact Or.inr hp2) hc_e
    · rcases he2 with (hp1 | hxy_eq) | hp2
      · exact hdisj_p₁_rest s(w, y) ((Walk.mem_edges_toSubgraph p₁).mp hp1) List.mem_cons_self
      · exact hP_disj_c s(w, y) (by rw [hP_e]; exact Or.inl (Or.inr rfl)) (hxy_eq ▸ he_c)
      · exact hwy_not_p₂ ((Walk.mem_edges_toSubgraph p₂).mp hp2)
  -- Prove edge union equals `P ∪ c`
  have hP₁₂_union : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet := by
    rw [hP₁_e, hP₂_e, hP_e]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (((h | ⟨h, _⟩) | rfl) | ((h | rfl) | h))
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr he_c
      · exact Or.inl (Or.inr h)
    · rintro ((((h | h) | rfl) | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr h)
      · by_cases hxy_e : e = s(x, y)
        · exact Or.inr (Or.inl (Or.inr hxy_e))
        · exact Or.inl (Or.inl (Or.inr ⟨h, hxy_e⟩))
  -- Prove exact `endCount` formula
  refine ⟨P₁, P₂, hP₁₂_disj, hP₁₂_union, fun v => ?_⟩
  simp only [endCount, List.countP_cons, List.countP_nil, P₁, P₂]
  by_cases hvw : v = w
  · subst hvw
    simp [hfst_ne_w.symm, hw_ne_snd]
  · by_cases hvf : v = P.fst
    · subst hvf; simp [hvw, P.ne_ends]
    · by_cases hvs : v = P.snd
      · subst hvs; simp [hvw, hvf]
      · simp [hvw, hvf, hvs]

/-- Helper: decomposing a non-nil walk `p : x ⇝ b` at its FIRST hit `y ∈ S` (`x ∉ S`) gives
`p = p₁.append (Walk.cons hwy p₂)` with `w ∉ S` and `p₁ : x ⇝ w`, `p₂ : y ⇝ b`! -/
private lemma split_at_first_hit_avoiding_start {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x b : V} (p : G.Walk x b) (S : Set V) (hx : x ∉ S) (hex : ∃ u ∈ p.support, u ∈ S) :
    ∃ (w y : V) (p₁ : G.Walk x w) (hwy : G.Adj w y) (p₂ : G.Walk y b),
      y ∈ S ∧ w ∉ S ∧ p = p₁.append (Walk.cons hwy p₂) := by
  induction p with
  | nil =>
    rcases hex with ⟨u, hu, huS⟩
    simp only [Walk.support_nil, List.mem_singleton] at hu
    exact absurd (hu ▸ huS) hx
  | @cons a r b har p' ih =>
    by_cases hrS : r ∈ S
    · exact ⟨a, r, Walk.nil, har, p', hrS, hx, rfl⟩
    · have hex' : ∃ u ∈ p'.support, u ∈ S := by
        rcases hex with ⟨u, hu, huS⟩
        rw [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact absurd huS hx
        · exact ⟨u, hu', huS⟩
      obtain ⟨w, y, p₁, hwy, p₂, hyS, hwS, hp'_eq⟩ := ih hrS hex'
      exact ⟨w, y, Walk.cons har p₁, hwy, p₂, hyS, hwS, by rw [hp'_eq]; rfl⟩

/-- **Theorem 2 (`triangle_absorb_any_path` — Arbitrary `Δ`!):**
Given ANY simple path `P` and ANY edge-disjoint triangle `c = [a — b — d — a]` intersecting `P`,
there exists a vertex `z` (`z ∈ {a, b, d}` via `S1`, OR `z ∈ P.walk.support \ {a, b, d}` via
`S4_internal`!) and two edge-disjoint simple paths `P₁, P₂` replacing `{P, c}` with
`endCount [P₁, P₂] v = endCount [P] v + (if v = z then 2 else 0)`. -/
theorem triangle_absorb_any_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {a b d : V}
    (hab : G.Adj a b) (hbd : G.Adj b d) (hda : G.Adj d a)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet
      (Walk.cons hab (Walk.cons hbd (Walk.cons hda Walk.nil))).toSubgraph.edgeSet)
    (hhit : a ∈ P.walk.support ∨ b ∈ P.walk.support ∨ d ∈ P.walk.support) :
    ∃ (z : V) (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪
          (Walk.cons hab (Walk.cons hbd (Walk.cons hda Walk.nil))).toSubgraph.edgeSet ∧
      (∀ v : V, endCount [P₁, P₂] v = endCount [P] v + (if v = z then 2 else 0)) := by
  let c : G.Walk a a := Walk.cons hab (Walk.cons hbd (Walk.cons hda Walk.nil))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]; simp [hbd.ne, hda.ne, hab.ne.symm]
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hda.ne.symm h1
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hda.ne.symm h1; exact hbd.ne h2
  have hc_supp : ∀ u : V, u ∈ c.support ↔ u = a ∨ u = b ∨ u = d := fun u => by
    simp [c, or_comm, or_left_comm]
  have hex_hit : ∃ u ∈ P.walk.support, u ∈ c.support := by
    rcases hhit with ha | hb | hd
    · exact ⟨a, ha, (hc_supp a).mpr (Or.inl rfl)⟩
    · exact ⟨b, hb, (hc_supp b).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨d, hd, (hc_supp d).mpr (Or.inr (Or.inr rfl))⟩
  obtain ⟨x, hx, hx_c, hfirst⟩ := exists_first_hit P.walk {u | u ∈ c.support} hex_hit
  -- Find the other two vertices `y₁, y₂` of the triangle `{a, b, d}` adjacent to `x` on `c`
  have htwo_nbrs : ∃ y₁ y₂ : V,
      y₁ ≠ x ∧ y₂ ≠ x ∧ s(x, y₁) ∈ c.edges ∧ s(x, y₂) ∈ c.edges ∧
      ∀ u : V, u ∈ c.support → u = x ∨ u = y₁ ∨ u = y₂ := by
    rcases (hc_supp x).mp hx_c with hxa | hxb | hxd
    · rw [hxa]
      refine ⟨b, d, hab.ne.symm, hda.ne, ?_, ?_, fun u hu => (hc_supp u).mp hu⟩
      · simp [c]
      · simp [c, Sym2.eq_swap (a := d) (b := a)]
    · rw [hxb]
      refine ⟨d, a, hbd.ne.symm, hab.ne, ?_, ?_, fun u hu => by
          rcases (hc_supp u).mp hu with h | h | h <;> tauto⟩
      · simp [c]
      · simp [c, Sym2.eq_swap (a := a) (b := b)]
    · rw [hxd]
      refine ⟨a, b, hda.ne.symm, hbd.ne, ?_, ?_, fun u hu => by
          rcases (hc_supp u).mp hu with h | h | h <;> tauto⟩
      · simp [c]
      · simp [c, Sym2.eq_swap (a := b) (b := d)]
  obtain ⟨y₁, y₂, hy₁x, hy₂x, he₁, he₂, htri_eq⟩ := htwo_nbrs
  by_cases h1 : y₁ ∉ (P.walk.dropUntil x hx).support
  · obtain ⟨P₁, P₂, hd, hu, hec⟩ :=
      cycle_path_first_hit_split P c hc hdisj hx hfirst he₁ h1
    exact ⟨y₁, P₁, P₂, hd, hu, hec⟩
  · push Not at h1
    by_cases h2 : y₂ ∉ (P.walk.dropUntil x hx).support
    · obtain ⟨P₁, P₂, hd, hu, hec⟩ :=
        cycle_path_first_hit_split P c hc hdisj hx hfirst he₂ h2
      exact ⟨y₂, P₁, P₂, hd, hu, hec⟩
    · push Not at h2
      -- Both `y₁, y₂` lie in `P.walk.dropUntil x hx`: take first hit of `dropUntil` on `{y₁, y₂}`!
      let p₀ := P.walk.takeUntil x hx
      let p_drop := P.walk.dropUntil x hx
      have hP_split : P.walk = p₀.append p_drop := (Walk.take_spec P.walk hx).symm
      have hx_not_S : x ∉ ({y₁, y₂} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hy₁x.symm, hy₂x.symm⟩
      obtain ⟨w, y, p₁, hwy, p₂, hyS, hwS, hdrop_eq⟩ :=
        split_at_first_hit_avoiding_start p_drop {y₁, y₂} hx_not_S ⟨y₁, h1, Or.inl rfl⟩
      have he_xy : s(x, y) ∈ c.edges := by
        rcases hyS with rfl | rfl; exact he₁; exact he₂
      have hw_not_c : w ∉ c.support := by
        intro hwc
        rcases htri_eq w hwc with hwx | hwy1 | hwy2
        · -- `w = x`: `s(w, y) = s(x, y) ∈ P.walk.toSubgraph.edgeSet`, contradicting `hdisj`!
          have hwy_in_P : s(x, y) ∈ P.walk.toSubgraph.edgeSet := by
            rw [← hwx, hP_split, hdrop_eq, edgeSet_append, edgeSet_append, edgeSet_cons]
            exact Or.inr (Or.inr (Or.inl rfl))
          exact Set.disjoint_left.mp hdisj hwy_in_P ((Walk.mem_edges_toSubgraph c).mpr he_xy)
        · exact hwS (Or.inl hwy1)
        · exact hwS (Or.inr hwy2)
      obtain ⟨P₁, P₂, hd, hu, hec⟩ :=
        cycle_path_internal_posa P p₀ p₁ hwy p₂ (by rw [hP_split, hdrop_eq])
          c hc hdisj hfirst he_xy hw_not_c
      exact ⟨w, P₁, P₂, hd, hu, hec⟩

/-! ## 2. `two_cycle_triangle_support` & `HasCleanPair` for All `C₁ ∪ C₂` (`n ≥ 6`) -/

/-- **Two-Cycle Triangle-Support Lemma (Arbitrary `Δ`):**
Given two edge-disjoint simple cycles `c₁, c₂` sharing vertex `u` with `s(u, v) ∈ c₁.edges` and
`s(u, w) ∈ c₂.edges`, replaces `{c₁, c₂}` by 3 pairwise edge-disjoint simple paths `[P₁, P₂, P₃]`
covering `c₁ ∪ c₂` with `endCount [P₁, P₂, P₃] x = (if x = u then 2 else 0) + (if x = v then 2 else 0) + (if x = w then 2 else 0)`. -/
theorem two_cycle_triangle_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ u v w : V}
    (c₁ : G.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (he₁ : s(u, v) ∈ c₁.edges) (he₂ : s(u, w) ∈ c₂.edges) :
    ∃ (P₁ P₂ P₃ : PathPiece G),
      PairwiseEdgeDisj [P₁, P₂, P₃] ∧
      edgeUnion [P₁, P₂, P₃] = c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet ∧
      (∀ x : V, endCount [P₁, P₂, P₃] x =
        (if x = u then 2 else 0) + (if x = v then 2 else 0) + (if x = w then 2 else 0)) := by
  obtain ⟨huv, q₁, hq₁, _, hq₁_e, _⟩ := cycle_split_edge c₁ hc₁ he₁
  obtain ⟨huw, q₂, hq₂, _, hq₂_e, _⟩ := cycle_split_edge c₂ hc₂ he₂
  have hvw : v ≠ w := by
    intro h; subst h
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph c₁).mpr he₁)
      ((Walk.mem_edges_toSubgraph c₂).mpr he₂)
  let P₁ : PathPiece G := ⟨v, u, q₁, hq₁, huv.ne.symm⟩
  let P₂ : PathPiece G := ⟨w, u, q₂, hq₂, huw.ne.symm⟩
  let P₃ : PathPiece G := ⟨v, w, Walk.cons huv.symm (Walk.cons huw Walk.nil),
    by rw [Walk.isPath_def]; simp [huv.ne.symm, hvw, huw.ne], hvw⟩
  have hP₃_e : P₃.walk.toSubgraph.edgeSet = {s(u, v), s(u, w)} := by
    ext e
    simp only [P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_swap (a := v) (b := u)]
  have he₁_s : s(u, v) ∈ c₁.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c₁).mpr he₁
  have he₂_s : s(u, w) ∈ c₂.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c₂).mpr he₂
  have hpd : PairwiseEdgeDisj [P₁, P₂, P₃] := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
    · intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · change Disjoint q₁.toSubgraph.edgeSet q₂.toSubgraph.edgeSet
        rw [hq₁_e, hq₂_e]
        exact hdisj.mono Set.sdiff_subset Set.sdiff_subset
      · change Disjoint q₁.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet
        rw [hq₁_e, hP₃_e, Set.disjoint_insert_right, Set.disjoint_singleton_right]
        exact ⟨fun h => h.2 rfl, fun h => Set.disjoint_left.mp hdisj h.1 he₂_s⟩
    · intro Q hQ
      simp only [List.mem_singleton] at hQ; subst hQ
      change Disjoint q₂.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet
      rw [hq₂_e, hP₃_e, Set.disjoint_insert_right, Set.disjoint_singleton_right]
      exact ⟨fun h => Set.disjoint_left.mp hdisj he₁_s h.1, fun h => h.2 rfl⟩
  have hunion : edgeUnion [P₁, P₂, P₃] = c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty]
    change q₁.toSubgraph.edgeSet ∪ (q₂.toSubgraph.edgeSet ∪ P₃.walk.toSubgraph.edgeSet) = _
    rw [hq₁_e, hq₂_e, hP₃_e]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩ | rfl | rfl)
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inl he₁_s
      · exact Or.inr he₂_s
    · rintro (h1 | h2)
      · by_cases h : e = s(u, v)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl ⟨h1, h⟩
      · by_cases h : e = s(u, w)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl ⟨h2, h⟩)
  refine ⟨P₁, P₂, P₃, hpd, hunion, fun x => ?_⟩
  simp only [endCount, List.countP_cons, List.countP_nil, P₁, P₂, P₃]
  by_cases hxu : x = u
  · subst hxu; simp [huv.ne, huw.ne]
  · by_cases hxv : x = v
    · subst hxv; simp [hxu, hvw]
    · by_cases hxw : x = w
      · subst hxw; simp [hxu, hxv]
      · simp [hxu, hxv, hxw]

/-- Helper: every vertex on a simple cycle `c` has exactly 2 incident edges in `c.edges` (in fact
its incident edge finset has card 2, and `c.edges.toFinset.card = c.length`). -/
private lemma cycle_incident_edges_card_eq_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    (c.edges.toFinset.filter (fun e => x ∈ e)).card = 2 := by
  let c₁ : G.Walk x x := c.rotate x hx
  have hc₁ : c₁.IsCycle := hc.rotate hx
  have htoF : c₁.edges.toFinset = c.edges.toFinset := by
    ext e; simp only [List.mem_toFinset, ← Walk.mem_edges_toSubgraph]
    rw [congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c hx)]
  rw [← htoF]
  cases hcons : c₁ with
  | nil => exact absurd (hcons ▸ hc₁) Walk.not_isCycle_nil
  | @cons _ y _ hxy p =>
    have hiff := (Walk.cons_isCycle_iff p hxy).mp (hcons ▸ hc₁)
    have hp : p.IsPath := hiff.1
    -- `p : y ⇝ x` is non-nil since `y ≠ x` (`hxy.ne.symm`); reverse `p` to extract the edge at `x`!
    cases hrev : p.reverse with
    | nil => exact absurd rfl hxy.ne
    | @cons _ z _ hxz r =>
      have hp_rev : (Walk.cons hxz r).IsPath := hrev ▸ hp.reverse
      have hyz : y ≠ z := by
        intro h; subst h
        have hxy_in_p : s(x, y) ∈ p.edges := by
          rw [← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons]
          exact List.mem_cons_self
        exact hiff.2 hxy_in_p
      have hne_e : s(x, y) ≠ s(x, z) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hyz h2; exact hxz.ne h1
      have hfilt : ((Walk.cons hxy p).edges.toFinset.filter (fun e => x ∈ e)) = {s(x, y), s(x, z)} := by
        ext e
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
          Walk.edges_cons, List.mem_cons]
        constructor
        · rintro ⟨rfl | hep, hxe⟩
          · exact Or.inl rfl
          · right
            rw [← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons, List.mem_cons] at hep
            rcases hep with rfl | her
            · rfl
            · exfalso
              have hx_r : x ∈ r.support := by
                induction e using Sym2.ind with | _ a b =>
                simp only [Sym2.mem_iff] at hxe
                rcases hxe with rfl | rfl
                · exact Walk.fst_mem_support_of_mem_edges r her
                · exact Walk.snd_mem_support_of_mem_edges r her
              have hnd := hp_rev.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 hx_r
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Sym2.mem_mk_left x y⟩
          · refine ⟨Or.inr ?_, Sym2.mem_mk_left x z⟩
            rw [← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons]
            exact List.mem_cons_self
      rw [hfilt, Finset.card_pair hne_e]

/-- Helper: every vertex on a simple cycle `c` has a neighbor `v` with `s(u, v) ∈ c.edges`. -/
private lemma cycle_exists_edge_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle) {u : V} (hu : u ∈ c.support) :
    ∃ v : V, s(u, v) ∈ c.edges := by
  have h2 := cycle_incident_edges_card_eq_two c hc hu
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (c.edges.toFinset.filter (fun e => u ∈ e)).card)
  rw [Finset.mem_filter, List.mem_toFinset] at he
  induction e using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_iff] at he
  rcases he.2 with rfl | rfl
  · exact ⟨b, he.1⟩
  · exact ⟨a, Sym2.eq_swap ▸ he.1⟩

/-- Helper: for a Hamiltonian cycle `c` on `V`, `c.edges.toFinset.card = Fintype.card V`. -/
private lemma ham_cycle_edges_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hham : ∀ x : V, x ∈ c.support) :
    c.edges.toFinset.card = Fintype.card V := by
  rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges]
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  have huniv : c.support.tail.toFinset = Finset.univ := by
    ext x; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    have hx := hham x
    cases hcons : c with
    | nil => exact absurd (hcons ▸ hc) Walk.not_isCycle_nil
    | @cons _ y _ hxy p =>
      rw [Walk.support_cons, List.tail_cons]
      rw [hcons, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Walk.end_mem_support p
      · exact hx'
  rw [huniv, Finset.card_univ]

/-- Helper: every vertex in a Hamiltonian cycle `c` has degree 2 in the subgraph `c.toSubgraph`. -/
private lemma degree_of_two_ham_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] {v₁ v₂ : V}
    (c₁ : B.Walk v₁ v₁) (hc₁ : c₁.IsCycle) (hham₁ : ∀ x : V, x ∈ c₁.support)
    (c₂ : B.Walk v₂ v₂) (hc₂ : c₂.IsCycle) (hham₂ : ∀ x : V, x ∈ c₂.support)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hunion : c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet = B.edgeSet) (x : V) :
    B.degree x = 4 := by
  have hinc : B.degree x = ((c₁.edges.toFinset.filter (fun e => x ∈ e)) ∪
      (c₂.edges.toFinset.filter (fun e => x ∈ e))).card := by
    rw [← B.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
    · intro y hy
      have hxy : B.Adj x y := (mem_neighborFinset B x y).mp hy
      have hm : s(x, y) ∈ c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := hunion.symm ▸ hxy
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      rcases hm with h1 | h2
      · exact Or.inl ⟨(Walk.mem_edges_toSubgraph c₁).mp h1, Sym2.mem_mk_left x y⟩
      · exact Or.inr ⟨(Walk.mem_edges_toSubgraph c₂).mp h2, Sym2.mem_mk_left x y⟩
    · intro y₁ _ y₂ _ heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at he
      induction e using Sym2.ind with | _ a b =>
      have hab : B.Adj a b := by
        have hm : s(a, b) ∈ c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet :=
          he.elim (fun h => Or.inl ((Walk.mem_edges_toSubgraph c₁).mpr h.1))
            (fun h => Or.inr ((Walk.mem_edges_toSubgraph c₂).mpr h.1))
        rw [hunion] at hm; exact hm
      have hxm : x ∈ s(a, b) := he.elim (fun h => h.2) (fun h => h.2)
      simp only [Sym2.mem_iff] at hxm
      rcases hxm with rfl | rfl
      · exact ⟨b, (mem_neighborFinset B x b).mpr hab, rfl⟩
      · exact ⟨a, (mem_neighborFinset B x a).mpr hab.symm, Sym2.eq_swap⟩
  have hdj : Disjoint (c₁.edges.toFinset.filter (fun e => x ∈ e))
      (c₂.edges.toFinset.filter (fun e => x ∈ e)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph c₁).mpr h1.1)
      ((Walk.mem_edges_toSubgraph c₂).mpr h2.1)
  rw [hinc, Finset.card_union_of_disjoint hdj,
    cycle_incident_edges_card_eq_two c₁ hc₁ (hham₁ x),
    cycle_incident_edges_card_eq_two c₂ hc₂ (hham₂ x)]

/-- **Theorem 3 (`hasCleanPair_of_two_ham_cycles` — ALL `C₁ ∪ C₂`, `n ≥ 6`!):**
Every 4-regular graph `B` on `n ≥ 6` vertices that is the edge-disjoint union of two Hamiltonian
cycles `c₁, c₂` unconditionally satisfies **`HasCleanPair B`** (with `|S₁| = |S₂| = 3`)! -/
theorem hasCleanPair_of_two_ham_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (hn6 : 6 ≤ Fintype.card V)
    {v₁ v₂ : V}
    (c₁ : B.Walk v₁ v₁) (hc₁ : c₁.IsCycle) (hham₁ : ∀ x : V, x ∈ c₁.support)
    (c₂ : B.Walk v₂ v₂) (hc₂ : c₂.IsCycle) (hham₂ : ∀ x : V, x ∈ c₂.support)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hunion : c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet = B.edgeSet) :
    HasCleanPair B := by
  have hdeg4 : ∀ x : V, B.degree x = 4 :=
    degree_of_two_ham_cycles B c₁ hc₁ hham₁ c₂ hc₂ hham₂ hdisj hunion
  -- Step 1: Pick `u₁ = v₁`, `s(u₁, y₁) ∈ c₁.edges`, `s(u₁, w₁) ∈ c₂.edges` → `S₁ = {u₁, y₁, w₁}`!
  let u₁ : V := v₁
  obtain ⟨y₁, hy₁⟩ := cycle_exists_edge_at c₁ hc₁ (hham₁ u₁)
  obtain ⟨w₁, hw₁⟩ := cycle_exists_edge_at c₂ hc₂ (hham₂ u₁)
  obtain ⟨P₁, P₂, P₃, hpd₁, hu₁, hec₁⟩ := two_cycle_triangle_support c₁ hc₁ c₂ hc₂ hdisj hy₁ hw₁
  -- Step 2: Find an edge `s(u₂, y₂) ∈ c₁.edges` completely avoiding `S₁ = {u₁, y₁, w₁}`!
  -- Counting: at most `2 + 2 + 2 - 1 = 5 < 6 ≤ n` edges of `c₁` touch `{u₁, y₁, w₁}`!
  let E_u₁ := c₁.edges.toFinset.filter (fun e => u₁ ∈ e)
  let E_y₁ := c₁.edges.toFinset.filter (fun e => y₁ ∈ e)
  let E_w₁ := c₁.edges.toFinset.filter (fun e => w₁ ∈ e)
  have hhit_le5 : (E_u₁ ∪ E_y₁ ∪ E_w₁).card ≤ 5 := by
    have h12_mem : s(u₁, y₁) ∈ E_u₁ ∩ E_y₁ := by
      simp only [E_u₁, E_y₁, Finset.mem_inter, Finset.mem_filter, List.mem_toFinset]
      exact ⟨⟨hy₁, Sym2.mem_mk_left u₁ y₁⟩, ⟨hy₁, Sym2.mem_mk_right u₁ y₁⟩⟩
    have h12_inter : 1 ≤ (E_u₁ ∩ E_y₁).card := Finset.card_pos.mpr ⟨s(u₁, y₁), h12_mem⟩
    have h12 : (E_u₁ ∪ E_y₁).card ≤ 3 := by
      have h := Finset.card_union_add_card_inter E_u₁ E_y₁
      rw [cycle_incident_edges_card_eq_two c₁ hc₁ (hham₁ u₁),
          cycle_incident_edges_card_eq_two c₁ hc₁ (hham₁ y₁)] at h
      omega
    have h123 : (E_u₁ ∪ E_y₁ ∪ E_w₁).card ≤ (E_u₁ ∪ E_y₁).card + E_w₁.card :=
      Finset.card_union_le _ _
    rw [cycle_incident_edges_card_eq_two c₁ hc₁ (hham₁ w₁)] at h123
    omega
  have hrem_pos : 0 < (c₁.edges.toFinset \ (E_u₁ ∪ E_y₁ ∪ E_w₁)).card := by
    have hsub : E_u₁ ∪ E_y₁ ∪ E_w₁ ⊆ c₁.edges.toFinset := by
      intro e he
      simp only [E_u₁, E_y₁, E_w₁, Finset.mem_union, Finset.mem_filter] at he
      rcases he with (h | h) | h <;> exact h.1
    rw [Finset.card_sdiff_of_subset hsub, ham_cycle_edges_card c₁ hc₁ hham₁]
    omega
  obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp hrem_pos
  rw [Finset.mem_sdiff, List.mem_toFinset] at he₂
  induction e₂ using Sym2.ind with | _ u₂ y₂ =>
  have he₂_c₁ : s(u₂, y₂) ∈ c₁.edges := he₂.1
  have hu₂_not : u₂ ≠ u₁ ∧ u₂ ≠ y₁ ∧ u₂ ≠ w₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; apply he₂.2; simp only [E_u₁, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      exact Or.inl (Or.inl ⟨he₂_c₁, Sym2.mem_mk_left u₂ y₂⟩)
    · rintro rfl; apply he₂.2; simp only [E_y₁, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      exact Or.inl (Or.inr ⟨he₂_c₁, Sym2.mem_mk_left u₂ y₂⟩)
    · rintro rfl; apply he₂.2; simp only [E_w₁, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      exact Or.inr ⟨he₂_c₁, Sym2.mem_mk_left u₂ y₂⟩
  have hy₂_not : y₂ ≠ u₁ ∧ y₂ ≠ y₁ ∧ y₂ ≠ w₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; apply he₂.2; simp only [E_u₁, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      exact Or.inl (Or.inl ⟨he₂_c₁, Sym2.mem_mk_right u₂ y₂⟩)
    · rintro rfl; apply he₂.2; simp only [E_y₁, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      exact Or.inl (Or.inr ⟨he₂_c₁, Sym2.mem_mk_right u₂ y₂⟩)
    · rintro rfl; apply he₂.2; simp only [E_w₁, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      exact Or.inr ⟨he₂_c₁, Sym2.mem_mk_right u₂ y₂⟩
  have hu₂y₂_ne : u₂ ≠ y₂ := (Walk.adj_of_mem_edges c₁ he₂_c₁).ne
  -- Step 3: Show `{u₂, y₂}` has a `c₂`-neighbor `w₂ ∉ {u₁, y₁, w₁, u₂, y₂}`!
  -- By contradiction: if all `c₂`-edges at `u₂, y₂` go into `S₁ = {u₁, y₁, w₁}`, then since
  -- `e_{c₂}(S₁, V \ S₁) ≤ 4` (as `s(u₁, w₁) ∈ c₂.edges`), NO `c₂`-edge leaves `T = {u₁, y₁, w₁, u₂, y₂}`!
  -- Contradicts `c₂` visiting some `z ∉ T` (`|T| ≤ 5 < 6 ≤ n`)!
  let T : Finset V := {u₁, y₁, w₁, u₂, y₂}
  have hex_w₂ : ∃ w₂ : V, w₂ ∉ T ∧ (s(u₂, w₂) ∈ c₂.edges ∨ s(y₂, w₂) ∈ c₂.edges) := by
    by_contra hnone
    push Not at hnone
    -- Every `c₂`-edge incident to `u₂` or `y₂` has its other endpoint in `S₁ = {u₁, y₁, w₁}`
    -- (since `s(u₂, y₂) ∉ c₂.edges` by edge-disjointness!)
    have hnot_u₂y₂ : s(u₂, y₂) ∉ c₂.edges := fun h =>
      Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph c₁).mpr he₂_c₁)
        ((Walk.mem_edges_toSubgraph c₂).mpr h)
    let F_S₁ := (c₂.edges.toFinset.filter (fun e => u₁ ∈ e)) ∪
      (c₂.edges.toFinset.filter (fun e => y₁ ∈ e)) ∪
      (c₂.edges.toFinset.filter (fun e => w₁ ∈ e))
    let F_u₂ := c₂.edges.toFinset.filter (fun e => u₂ ∈ e)
    let F_y₂ := c₂.edges.toFinset.filter (fun e => y₂ ∈ e)
    let F_out_S₁ := F_S₁.erase s(u₁, w₁)
    have hF_u₂y₂_disj : Disjoint F_u₂ F_y₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [F_u₂, F_y₂, Finset.mem_filter, List.mem_toFinset] at h1 h2
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff] at h1 h2
      rcases h1.2 with rfl | rfl <;> rcases h2.2 with rfl | rfl
      · exact hu₂y₂_ne rfl
      · exact hnot_u₂y₂ h1.1
      · exact hnot_u₂y₂ (Sym2.eq_swap ▸ h1.1)
      · exact hu₂y₂_ne rfl
    have hF_sub : F_u₂ ∪ F_y₂ ⊆ F_out_S₁ := by
      intro e he
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro heq; subst heq
        simp only [F_u₂, F_y₂, Finset.mem_union, Finset.mem_filter, Sym2.mem_iff] at he
        rcases he with ⟨_, h | h⟩ | ⟨_, h | h⟩
        · exact hu₂_not.1 h
        · exact hu₂_not.2.2 h
        · exact hy₂_not.1 h
        · exact hy₂_not.2.2 h
      · induction e using Sym2.ind with | _ a b =>
        simp only [F_u₂, F_y₂, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, Sym2.mem_iff] at he
        have hmem_S₁ : ∀ z, z ∈ T → z ≠ u₂ → z ≠ y₂ → z = u₁ ∨ z = y₁ ∨ z = w₁ := by
          intro z hz h1 h2; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz; tauto
        have hgo : ∀ z, (s(u₂, z) ∈ c₂.edges ∨ s(y₂, z) ∈ c₂.edges) → z ∈ T := by
          intro z hz; by_contra hzT
          rcases hz with h | h; exact (hnone z hzT).1 h; exact (hnone z hzT).2 h
        have hadd_S₁ : ∀ x z : V, s(x, z) ∈ c₂.edges → (z = u₁ ∨ z = y₁ ∨ z = w₁) → s(x, z) ∈ F_S₁ := by
          intro x z hxz hz
          simp only [F_S₁, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, Sym2.mem_iff]
          rcases hz with rfl | rfl | rfl
          · exact Or.inl (Or.inl ⟨hxz, Or.inr rfl⟩)
          · exact Or.inl (Or.inr ⟨hxz, Or.inr rfl⟩)
          · exact Or.inr ⟨hxz, Or.inr rfl⟩
        rcases he with ⟨hc2, rfl | rfl⟩ | ⟨hc2, rfl | rfl⟩
        · have hbT := hgo b (Or.inl hc2)
          have hbu₂ : b ≠ u₂ := (Walk.adj_of_mem_edges c₂ hc2).ne.symm
          have hby₂ : b ≠ y₂ := fun h => hnot_u₂y₂ (h ▸ hc2)
          exact hadd_S₁ u₂ b hc2 (hmem_S₁ b hbT hbu₂ hby₂)
        · have haT := hgo a (Or.inl (Sym2.eq_swap ▸ hc2))
          have hau₂ : a ≠ u₂ := (Walk.adj_of_mem_edges c₂ hc2).ne
          have hay₂ : a ≠ y₂ := fun h => hnot_u₂y₂ (by rw [Sym2.eq_swap, ← h]; exact hc2)
          rw [Sym2.eq_swap]; exact hadd_S₁ u₂ a (Sym2.eq_swap ▸ hc2) (hmem_S₁ a haT hau₂ hay₂)
        · have hbT := hgo b (Or.inr hc2)
          have hby₂ : b ≠ y₂ := (Walk.adj_of_mem_edges c₂ hc2).ne.symm
          have hbu₂ : b ≠ u₂ := fun h => hnot_u₂y₂ (by rw [Sym2.eq_swap, ← h]; exact hc2)
          exact hadd_S₁ y₂ b hc2 (hmem_S₁ b hbT hbu₂ hby₂)
        · have haT := hgo a (Or.inr (Sym2.eq_swap ▸ hc2))
          have hay₂ : a ≠ y₂ := (Walk.adj_of_mem_edges c₂ hc2).ne
          have hau₂ : a ≠ u₂ := fun h => hnot_u₂y₂ (h ▸ hc2)
          rw [Sym2.eq_swap]; exact hadd_S₁ y₂ a (Sym2.eq_swap ▸ hc2) (hmem_S₁ a haT hau₂ hay₂)
    have hF_out_card : F_out_S₁.card ≤ 4 := by
      have h13_mem : s(u₁, w₁) ∈ (c₂.edges.toFinset.filter (fun e => u₁ ∈ e)) ∩
          (c₂.edges.toFinset.filter (fun e => w₁ ∈ e)) := by
        simp only [Finset.mem_inter, Finset.mem_filter, List.mem_toFinset]
        exact ⟨⟨hw₁, Sym2.mem_mk_left u₁ w₁⟩, ⟨hw₁, Sym2.mem_mk_right u₁ w₁⟩⟩
      have h13_pos : 1 ≤ ((c₂.edges.toFinset.filter (fun e => u₁ ∈ e)) ∩
          (c₂.edges.toFinset.filter (fun e => w₁ ∈ e))).card := Finset.card_pos.mpr ⟨_, h13_mem⟩
      have h13 : ((c₂.edges.toFinset.filter (fun e => u₁ ∈ e)) ∪
          (c₂.edges.toFinset.filter (fun e => w₁ ∈ e))).card ≤ 3 := by
        have h := Finset.card_union_add_card_inter
          (c₂.edges.toFinset.filter (fun e => u₁ ∈ e))
          (c₂.edges.toFinset.filter (fun e => w₁ ∈ e))
        rw [cycle_incident_edges_card_eq_two c₂ hc₂ (hham₂ u₁),
            cycle_incident_edges_card_eq_two c₂ hc₂ (hham₂ w₁)] at h
        omega
      have hFS_le5 : F_S₁.card ≤ 5 := by
        have hre : F_S₁ = ((c₂.edges.toFinset.filter (fun e => u₁ ∈ e)) ∪
            (c₂.edges.toFinset.filter (fun e => w₁ ∈ e))) ∪
            (c₂.edges.toFinset.filter (fun e => y₁ ∈ e)) := by
          ext e; simp only [F_S₁, Finset.mem_union]; tauto
        rw [hre]
        have := Finset.card_union_le
          ((c₂.edges.toFinset.filter (fun e => u₁ ∈ e)) ∪ (c₂.edges.toFinset.filter (fun e => w₁ ∈ e)))
          (c₂.edges.toFinset.filter (fun e => y₁ ∈ e))
        rw [cycle_incident_edges_card_eq_two c₂ hc₂ (hham₂ y₁)] at this
        omega
      have hmem_FS : s(u₁, w₁) ∈ F_S₁ := by simp [F_S₁, hw₁]
      rw [Finset.card_erase_of_mem hmem_FS]; omega
    have hF_eq : F_u₂ ∪ F_y₂ = F_out_S₁ := by
      refine Finset.eq_of_subset_of_card_le hF_sub ?_
      rw [Finset.card_union_of_disjoint hF_u₂y₂_disj,
        cycle_incident_edges_card_eq_two c₂ hc₂ (hham₂ u₂),
        cycle_incident_edges_card_eq_two c₂ hc₂ (hham₂ y₂)]
      exact hF_out_card
    -- Therefore EVERY `c₂`-edge touching `T` has BOTH endpoints in `T`!
    have hT_closed : ∀ a b : V, s(a, b) ∈ c₂.edges → a ∈ T → b ∈ T := by
      intro a b hab haT
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at haT
      have hfrom_S₁ : a = u₁ ∨ a = y₁ ∨ a = w₁ → b ∈ T := by
        intro haS
        by_cases heq : s(a, b) = s(u₁, w₁)
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb] <;> simp [T]
        · have hmem_FS : s(a, b) ∈ F_S₁ := by
            simp only [F_S₁, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, Sym2.mem_iff]
            rcases haS with rfl | rfl | rfl
            · exact Or.inl (Or.inl ⟨hab, Or.inl rfl⟩)
            · exact Or.inl (Or.inr ⟨hab, Or.inl rfl⟩)
            · exact Or.inr ⟨hab, Or.inl rfl⟩
          have hm : s(a, b) ∈ F_u₂ ∪ F_y₂ := by
            rw [hF_eq, Finset.mem_erase]; exact ⟨heq, hmem_FS⟩
          simp only [F_u₂, F_y₂, Finset.mem_union, Finset.mem_filter, Sym2.mem_iff] at hm
          rcases hm with ⟨_, h | h⟩ | ⟨_, h | h⟩
          · exfalso; rcases haS with h1 | h1 | h1
            · exact hu₂_not.1 (h.trans h1)
            · exact hu₂_not.2.1 (h.trans h1)
            · exact hu₂_not.2.2 (h.trans h1)
          · rw [← h]; simp [T]
          · exfalso; rcases haS with h1 | h1 | h1
            · exact hy₂_not.1 (h.trans h1)
            · exact hy₂_not.2.1 (h.trans h1)
            · exact hy₂_not.2.2 (h.trans h1)
          · rw [← h]; simp [T]
      rcases haT with ha | ha | ha | ha | ha
      · exact hfrom_S₁ (Or.inl ha)
      · exact hfrom_S₁ (Or.inr (Or.inl ha))
      · exact hfrom_S₁ (Or.inr (Or.inr ha))
      · rw [ha] at hab; by_contra hbT; exact (hnone b hbT).1 hab
      · rw [ha] at hab; by_contra hbT; exact (hnone b hbT).2 hab
    -- Pick `z ∉ T` (`T.card ≤ 5 < 6 ≤ Fintype.card V`)!
    have hT_le5 : T.card ≤ 5 := by
      have h1 : T.card ≤ ({y₁, w₁, u₂, y₂} : Finset V).card + 1 := Finset.card_insert_le u₁ _
      have h2 := Finset.card_insert_le y₁ ({w₁, u₂, y₂} : Finset V)
      have h3 := Finset.card_insert_le w₁ ({u₂, y₂} : Finset V)
      have h4 := Finset.card_insert_le u₂ ({y₂} : Finset V)
      simp only [Finset.card_singleton] at h4; omega
    have hT_ne : T ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
    obtain ⟨z, hz_not⟩ : ∃ z : V, z ∉ T := by
      by_contra h; push Not at h; exact hT_ne (Finset.eq_univ_iff_forall.mpr h)
    -- Walk along `c₂.rotate u₁` from `u₁ ∈ T` to `z ∉ T` — impossible since `hT_closed`!
    let c₂' := c₂.rotate u₁ (hham₂ u₁)
    have hstay : ∀ {a b : V} (p : B.Walk a b), (∀ e ∈ p.edges, e ∈ c₂.edges) → a ∈ T → b ∈ T := by
      intro a b p; induction p with
      | nil => intro _ ha; exact ha
      | @cons a r b har p' ih =>
        intro hsub ha
        exact ih (fun e he => hsub e (List.mem_cons_of_mem _ he))
          (hT_closed a r (hsub s(a, r) List.mem_cons_self) ha)
    have hz_in_c₂' : z ∈ c₂'.support := (Walk.mem_support_rotate_iff c₂ u₁ (hham₂ u₁)).mpr (hham₂ z)
    have hsub_take : ∀ e ∈ (c₂'.takeUntil z hz_in_c₂').edges, e ∈ c₂.edges := by
      intro e he
      have hm : e ∈ c₂'.edges := Walk.edges_takeUntil_subset_edges c₂' hz_in_c₂' he
      rw [← Walk.mem_edges_toSubgraph, congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c₂ (hham₂ u₁)),
        Walk.mem_edges_toSubgraph] at hm
      exact hm
    exact hz_not (hstay (c₂'.takeUntil z hz_in_c₂') hsub_take (by simp [T]))
  -- Step 4: Build `L₂` on `{u₂, y₂, w₂}` (disjoint from `{u₁, y₁, w₁}`)!
  obtain ⟨w₂, hw₂T, hw₂_edge⟩ := hex_w₂
  have hw₂_not_all : w₂ ≠ u₁ ∧ w₂ ≠ y₁ ∧ w₂ ≠ w₁ ∧ w₂ ≠ u₂ ∧ w₂ ≠ y₂ := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₂T
    exact ⟨hw₂T.1, hw₂T.2.1, hw₂T.2.2.1, hw₂T.2.2.2.1, hw₂T.2.2.2.2⟩
  have hw₂_not : w₂ ≠ u₁ ∧ w₂ ≠ y₁ ∧ w₂ ≠ w₁ := ⟨hw₂_not_all.1, hw₂_not_all.2.1, hw₂_not_all.2.2.1⟩
  have hL₂_exists : ∃ L₂ : List (PathPiece B),
      PairwiseEdgeDisj L₂ ∧ edgeUnion L₂ = B.edgeSet ∧
      ∀ x : V, endCount L₂ x =
        (if x = u₂ then 2 else 0) + (if x = y₂ then 2 else 0) + (if x = w₂ then 2 else 0) := by
    rcases hw₂_edge with hw₂_u₂ | hw₂_y₂
    · obtain ⟨Q₁, Q₂, Q₃, hpd₂, hu₂, hec₂⟩ := two_cycle_triangle_support c₁ hc₁ c₂ hc₂ hdisj he₂_c₁ hw₂_u₂
      exact ⟨[Q₁, Q₂, Q₃], hpd₂, hu₂.trans hunion, hec₂⟩
    · obtain ⟨Q₁, Q₂, Q₃, hpd₂, hu₂, hec₂⟩ :=
        two_cycle_triangle_support c₁ hc₁ c₂ hc₂ hdisj (by rwa [Sym2.eq_swap]) hw₂_y₂
      refine ⟨[Q₁, Q₂, Q₃], hpd₂, hu₂.trans hunion, fun x => ?_⟩
      have := hec₂ x; omega
  obtain ⟨L₂, hpd₂, hu₂, hec₂⟩ := hL₂_exists
  -- Step 5: Verify `IsCleanDecomp` and disjoint `evenSupport`s!
  have hclean₁ : IsCleanDecomp B [P₁, P₂, P₃] := by
    refine ⟨⟨hpd₁, hu₁.trans hunion⟩, ?_, ?_⟩
    · intro x hodd; rw [hdeg4 x] at hodd; exact absurd hodd (by decide)
    · intro x _
      have hu₁y₁ : u₁ ≠ y₁ := (Walk.adj_of_mem_edges c₁ hy₁).ne
      have hu₁w₁ : u₁ ≠ w₁ := (Walk.adj_of_mem_edges c₂ hw₁).ne
      have hy₁w₁ : y₁ ≠ w₁ := fun h =>
        Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph c₁).mpr hy₁)
          ((Walk.mem_edges_toSubgraph c₂).mpr (h ▸ hw₁))
      have := hec₁ x
      by_cases h1 : x = u₁
      · right; rw [h1] at this ⊢; simp [hu₁y₁, hu₁w₁] at this; exact this
      · by_cases h2 : x = y₁
        · right; rw [h2] at this ⊢; simp [hu₁y₁.symm, hy₁w₁] at this; exact this
        · by_cases h3 : x = w₁
          · right; rw [h3] at this ⊢; simp [hu₁w₁.symm, hy₁w₁.symm] at this; exact this
          · left; simp [h1, h2, h3] at this; exact this
  have hclean₂ : IsCleanDecomp B L₂ := by
    refine ⟨⟨hpd₂, hu₂⟩, ?_, ?_⟩
    · intro x hodd; rw [hdeg4 x] at hodd; exact absurd hodd (by decide)
    · intro x _
      have hu₂w₂ : u₂ ≠ w₂ := hw₂_not_all.2.2.2.1.symm
      have hy₂w₂ : y₂ ≠ w₂ := hw₂_not_all.2.2.2.2.symm
      have := hec₂ x
      by_cases h1 : x = u₂
      · right; subst h1; simp [hu₂y₂_ne, hu₂w₂] at this; exact this
      · by_cases h2 : x = y₂
        · right; subst h2; simp [h1, hy₂w₂] at this; exact this
        · by_cases h3 : x = w₂
          · right; subst h3; simp [h1, h2] at this; exact this
          · left; simp [h1, h2, h3] at this; exact this
  refine ⟨[P₁, P₂, P₃], L₂, hclean₁, hclean₂, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_evenSupport] at hx₁ hx₂
  have h1 := hec₁ x; rw [hx₁.2] at h1
  have h2 := hec₂ x; rw [hx₂.2] at h2
  have hxS₁ : x = u₁ ∨ x = y₁ ∨ x = w₁ := by
    by_contra h; push Not at h; simp [h.1, h.2.1, h.2.2] at h1
  have hxS₂ : x = u₂ ∨ x = y₂ ∨ x = w₂ := by
    by_contra h; push Not at h; simp [h.1, h.2.1, h.2.2] at h2
  rcases hxS₂ with rfl | rfl | rfl <;> rcases hxS₁ with h | h | h
  · exact hu₂_not.1 h
  · exact hu₂_not.2.1 h
  · exact hu₂_not.2.2 h
  · exact hy₂_not.1 h
  · exact hy₂_not.2.1 h
  · exact hy₂_not.2.2 h
  · exact hw₂_not.1 h
  · exact hw₂_not.2.1 h
  · exact hw₂_not.2.2 h

/-- Immediate `PTreeStrong` corollary for all `C₁ ∪ C₂` (`n ≥ 6`). -/
theorem pTreeStrong_of_two_ham_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (hn6 : 6 ≤ Fintype.card V)
    {v₁ v₂ : V}
    (c₁ : B.Walk v₁ v₁) (hc₁ : c₁.IsCycle) (hham₁ : ∀ x : V, x ∈ c₁.support)
    (c₂ : B.Walk v₂ v₂) (hc₂ : c₂.IsCycle) (hham₂ : ∀ x : V, x ∈ c₂.support)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hunion : c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet = B.edgeSet) :
    PTreeStrong B := by
  refine hasCleanPair_implies_pTreeStrong ?_
    (hasCleanPair_of_two_ham_cycles B hn6 c₁ hc₁ hham₁ c₂ hc₂ hham₂ hdisj hunion)
  intro x _
  obtain ⟨y, hy⟩ := cycle_exists_edge_at c₁ hc₁ (hham₁ x)
  exact ⟨y, Walk.adj_of_mem_edges c₁ hy⟩

/-! ## 3. Petersen's 2-Factor Theorem for ALL Connected 4-Regular Graphs (`B = F₁ ⊔ F₂`) -/

/-- Helper: in any trail `q : a ⇝ b`, the number of edges of `q` incident to `z` is odd iff
`a ≠ b` and `z ∈ {a, b}`! -/
private lemma trail_incident_edges_odd_iff {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a b : V} (q : H.Walk a b) (hq : q.IsTrail) (z : V) :
    Odd ((q.edges.toFinset.filter (fun e => z ∈ e)).card) ↔ (a ≠ b ∧ (z = a ∨ z = b)) := by
  induction q with
  | nil => simp
  | @cons a r b har q' ih =>
    have hnot : s(a, r) ∉ q'.edges := (List.nodup_cons.mp hq.edges_nodup).1
    have hcard : ((Walk.cons har q').edges.toFinset.filter (fun e => z ∈ e)).card =
        (q'.edges.toFinset.filter (fun e => z ∈ e)).card + (if z = a ∨ z = r then 1 else 0) := by
      rw [Walk.edges_cons, List.toFinset_cons]
      by_cases hz : z = a ∨ z = r
      · have hzm : z ∈ s(a, r) := by simp [Sym2.mem_iff, hz]
        rw [Finset.filter_insert, if_pos hzm, Finset.card_insert_of_notMem]
        · simp [hz]
        · simp [hnot]
      · have hzm : z ∉ s(a, r) := by simp [Sym2.mem_iff, hz]
        rw [Finset.filter_insert, if_neg hzm]; simp [hz]
    rw [hcard]
    have hih := ih hq.of_cons
    have har_ne : a ≠ r := har.ne
    set k := (q'.edges.toFinset.filter (fun e => z ∈ e)).card
    by_cases hza : z = a
    · simp only [hza, true_or, ↓reduceIte]
      have hih' : Odd k ↔ r ≠ b ∧ (a = r ∨ a = b) := by simpa [hza] using hih
      by_cases hrb : r = b
      · have hk_ev : Even k := Nat.not_odd_iff_even.mp (fun h => (hih'.mp h).1 hrb)
        have hab : a ≠ b := hrb ▸ har_ne
        simp [hab, hk_ev.add_odd odd_one]
      · by_cases hab : a = b
        · have hk_odd : Odd k := hih'.mpr ⟨hrb, Or.inr hab⟩
          have hnot_odd : ¬Odd (k + 1) := by rw [Nat.not_odd_iff_even]; exact hk_odd.add_odd odd_one
          simp [hab, hnot_odd]
        · have hk_ev : Even k := Nat.not_odd_iff_even.mp (fun h => by
            rcases (hih'.mp h).2 with h1 | h1; exact har_ne h1; exact hab h1)
          simp [hab, hk_ev.add_odd odd_one]
    · by_cases hzr : z = r
      · simp only [hzr, or_true, ↓reduceIte]
        have hih' : Odd k ↔ r ≠ b ∧ (r = r ∨ r = b) := by simpa [hzr] using hih
        by_cases hrb : r = b
        · have hk_ev : Even k := Nat.not_odd_iff_even.mp (fun h => (hih'.mp h).1 hrb)
          have hab : a ≠ b := hrb ▸ har_ne
          simp [hab, hrb, hk_ev.add_odd odd_one]
        · have hk_odd : Odd k := hih'.mpr ⟨hrb, Or.inl rfl⟩
          have hnot_odd : ¬Odd (k + 1) := by rw [Nat.not_odd_iff_even]; exact hk_odd.add_odd odd_one
          have h1' : r ≠ a := fun h => hza (hzr.trans h)
          simp [hnot_odd, h1', hrb]
      · simp only [hza, hzr, or_self, ↓reduceIte, add_zero]
        rw [hih]
        by_cases hzb : z = b
        · have hrb : r ≠ b := fun h => hzr (hzb.trans h.symm)
          have hab : a ≠ b := fun h => hza (hzb.trans h.symm)
          simp [hzb, hrb, hab]
        · simp [hzr, hzb]

/-- Helper: in any finite simple graph where EVERY vertex has EVEN degree, any maximal-length
closed trail starting at `v₀` covers the entire connected component of `v₀`!
Specifically, if `G` is connected and all degrees are even, `G` admits an Eulerian closed trail
`W : G.Walk v₀ v₀` (`W.IsTrail` and `W.toSubgraph.edgeSet = G.edgeSet`). -/
theorem exists_euler_trail_of_even_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : ∀ v : V, Even (G.degree v)) (v₀ : V) :
    ∃ W : G.Walk v₀ v₀, W.IsTrail ∧ W.toSubgraph.edgeSet = G.edgeSet := by
  classical
  -- Step 1: Any even-degree graph with an edge incident to `u` has a non-empty closed trail at `u`!
  have hex_closed_trail : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v : V, Even (H.degree v)) →
      ∀ (u : V), 0 < H.degree u →
      ∃ C : H.Walk u u, C.IsTrail ∧ 0 < C.length := by
    intro H _ hHev u hu_pos
    let P_len : ℕ → Prop := fun k => ∃ (w : V) (p : H.Walk u w), p.IsTrail ∧ p.length = k
    let S : Finset ℕ := (Finset.range (Fintype.card (Sym2 V) + 1)).filter P_len
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, P_len]
      exact ⟨by omega, u, Walk.nil, Walk.IsTrail.nil, rfl⟩
    obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S id ⟨0, h0S⟩
    have hmP : P_len m := (Finset.mem_filter.mp hmS).2
    obtain ⟨w, p, hp_trail, hp_len⟩ := hmP
    -- Helper: if `w` has strictly fewer than `H.degree w` incident edges in `p`, extend!
    have hextend_false : (p.edges.toFinset.filter (fun e => w ∈ e)).card < H.degree w → False := by
      intro hlt
      have hcard_all : ((H.neighborFinset w).image (fun y => s(w, y))).card = H.degree w := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_image_of_injOn fun y₁ _ y₂ _ heq => ?_
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hsub : p.edges.toFinset.filter (fun e => w ∈ e) ⊆ (H.neighborFinset w).image (fun y => s(w, y)) := by
        intro e he
        rw [Finset.mem_filter, List.mem_toFinset] at he
        induction e using Sym2.ind with | _ a b =>
        have hab : H.Adj a b := Walk.adj_of_mem_edges p he.1
        simp only [Sym2.mem_iff] at he
        rcases he.2 with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, (mem_neighborFinset H w b).mpr hab, rfl⟩
        · exact Finset.mem_image.mpr ⟨a, (mem_neighborFinset H w a).mpr hab.symm, Sym2.eq_swap⟩
      have hsdiff_pos : 0 < (((H.neighborFinset w).image (fun y => s(w, y))) \
          (p.edges.toFinset.filter (fun e => w ∈ e))).card := by
        rw [Finset.card_sdiff_of_subset hsub, hcard_all]; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hsdiff_pos
      rw [Finset.mem_sdiff, Finset.mem_image] at he
      obtain ⟨⟨y, hy_nb, rfl⟩, hnot_p⟩ := he
      have hxy : H.Adj w y := (mem_neighborFinset H w y).mp hy_nb
      have hnot_e : s(w, y) ∉ p.edges := fun hm =>
        hnot_p (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm, Sym2.mem_mk_left w y⟩)
      let p' : H.Walk u y := p.concat hxy
      have hp'_tr : p'.IsTrail := by
        rw [Walk.isTrail_def, Walk.edges_concat, List.concat_eq_append, List.nodup_append]
        refine ⟨hp_trail.edges_nodup, List.nodup_singleton _, fun e1 he1 e2 he2 heq => ?_⟩
        simp only [List.mem_singleton] at he2; subst he2; subst heq; exact hnot_e he1
      have hp'_len : p'.length = m + 1 := by rw [Walk.length_concat, hp_len]
      have hle_card : p'.length ≤ Fintype.card (Sym2 V) := by
        rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hp'_tr.edges_nodup]
        exact Finset.card_le_univ _
      have hm1S : m + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, P_len]
        exact ⟨by omega, y, p', hp'_tr, hp'_len⟩
      have hle_m := hm_max (m + 1) hm1S
      dsimp only [id] at hle_m
      omega
    have hwu : w = u := by
      by_contra hne
      have hodd : Odd ((p.edges.toFinset.filter (fun e => w ∈ e)).card) :=
        (trail_incident_edges_odd_iff p hp_trail w).mpr ⟨Ne.symm hne, Or.inr rfl⟩
      have hle : (p.edges.toFinset.filter (fun e => w ∈ e)).card ≤ H.degree w := by
        have hcard_all : ((H.neighborFinset w).image (fun y => s(w, y))).card = H.degree w := by
          rw [← H.card_neighborFinset_eq_degree]
          refine Finset.card_image_of_injOn fun y₁ _ y₂ _ heq => ?_
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        rw [← hcard_all]
        refine Finset.card_le_card fun e he => ?_
        rw [Finset.mem_filter, List.mem_toFinset] at he
        induction e using Sym2.ind with | _ a b =>
        have hab : H.Adj a b := Walk.adj_of_mem_edges p he.1
        simp only [Sym2.mem_iff] at he
        rcases he.2 with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, (mem_neighborFinset H w b).mpr hab, rfl⟩
        · exact Finset.mem_image.mpr ⟨a, (mem_neighborFinset H w a).mpr hab.symm, Sym2.eq_swap⟩
      have hlt : (p.edges.toFinset.filter (fun e => w ∈ e)).card < H.degree w := by
        have hne_eq : (p.edges.toFinset.filter (fun e => w ∈ e)).card ≠ H.degree w := fun h =>
          (Nat.not_even_iff_odd.mpr hodd) (h ▸ hHev w)
        omega
      exact hextend_false hlt
    obtain rfl : w = u := hwu
    have hpos : 0 < p.length := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hpnil : p.edges = [] := by
        have := Walk.length_edges p; rw [hp_len, hm0] at this; exact List.eq_nil_of_length_eq_zero this
      have hcard0 : (p.edges.toFinset.filter (fun e => w ∈ e)).card = 0 := by simp [hpnil]
      exact hextend_false (by omega)
    exact ⟨p, hp_trail, hpos⟩
  -- Step 2: Pick a longest closed trail `W : G.Walk v₀ v₀`! If `W` misses any edge, splice a closed trail!
  let Q_len : ℕ → Prop := fun k => ∃ W : G.Walk v₀ v₀, W.IsTrail ∧ W.length = k
  let Tset : Finset ℕ := (Finset.range (Fintype.card (Sym2 V) + 1)).filter Q_len
  have h0T : 0 ∈ Tset := by
    simp only [Tset, Finset.mem_filter, Finset.mem_range, Q_len]
    exact ⟨by omega, Walk.nil, Walk.IsTrail.nil, rfl⟩
  obtain ⟨m, hmT, hm_max⟩ := Finset.exists_max_image Tset id ⟨0, h0T⟩
  obtain ⟨W, hW_tr, hW_len⟩ := (Finset.mem_filter.mp hmT).2
  refine ⟨W, hW_tr, ?_⟩
  by_contra hne_all
  have hsub_all : W.toSubgraph.edgeSet ⊆ G.edgeSet := fun e he => by
    induction e using Sym2.ind with | _ a b => exact Walk.adj_of_mem_edges W ((Walk.mem_edges_toSubgraph W).mp he)
  have hex_miss : ∃ e ∈ G.edgeSet, e ∉ W.toSubgraph.edgeSet := by
    by_contra h; push Not at h; exact hne_all (Set.Subset.antisymm hsub_all h)
  let H : SimpleGraph V := delEdges G W.toSubgraph.edgeSet
  have hH_ev : ∀ z : V, Even (H.degree z) := by
    intro z
    have hsplit : H.degree z + (W.edges.toFinset.filter (fun e => z ∈ e)).card = G.degree z := by
      rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      have hW_card : (W.edges.toFinset.filter (fun e => z ∈ e)).card =
          ((G.neighborFinset z).filter (fun y => s(z, y) ∈ W.edges)).card := by
        refine (Finset.card_bij (fun y _ => s(z, y)) ?_ ?_ ?_).symm
        · intro y hy; rw [Finset.mem_filter] at hy
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy.2, Sym2.mem_mk_left z y⟩
        · intro y₁ _ y₂ _ heq
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · intro e he; rw [Finset.mem_filter, List.mem_toFinset] at he
          induction e using Sym2.ind with | _ a b =>
          have hab := Walk.adj_of_mem_edges W he.1
          simp only [Sym2.mem_iff] at he
          rcases he.2 with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨(mem_neighborFinset G z b).mpr hab, he.1⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨(mem_neighborFinset G z a).mpr hab.symm, by
              rw [Sym2.eq_swap]; exact he.1⟩, Sym2.eq_swap⟩
      have hH_nb : H.neighborFinset z = (G.neighborFinset z).filter (fun y => s(z, y) ∉ W.edges) := by
        ext y
        rw [mem_neighborFinset, Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hm => h2 ((Walk.mem_edges_toSubgraph W).mpr hm)⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun hm => h2 ((Walk.mem_edges_toSubgraph W).mp hm)⟩⟩
      rw [hW_card, hH_nb]
      have := Finset.card_filter_add_card_filter_not (s := G.neighborFinset z) (p := fun y => s(z, y) ∈ W.edges)
      omega
    have hW_ev : Even ((W.edges.toFinset.filter (fun e => z ∈ e)).card) :=
      Nat.not_odd_iff_even.mp (fun h => ((trail_incident_edges_odd_iff W hW_tr z).mp h).1 rfl)
    rcases heven z with ⟨a, ha⟩; rcases hW_ev with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  have hex_u : ∃ u ∈ W.support, 0 < H.degree u := by
    obtain ⟨e, heG, heW⟩ := hex_miss
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨p⟩ := hconn v₀ a
    by_cases haW : a ∈ W.support
    · refine ⟨a, haW, ?_⟩
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset H a b).mpr ⟨heG, heW⟩⟩
    · have hex_out : ∃ x ∈ p.support, x ∉ W.support := ⟨a, Walk.end_mem_support p, haW⟩
      obtain ⟨w, y, _, hwy, _, hy_not, hw_in, _⟩ :=
        split_at_first_hit_avoiding_start p {x | x ∉ W.support}
          (by simp [Walk.start_mem_support W]) hex_out
      have hwy_notW : s(w, y) ∉ W.toSubgraph.edgeSet := fun hm =>
        hy_not (Walk.snd_mem_support_of_mem_edges W ((Walk.mem_edges_toSubgraph W).mp hm))
      refine ⟨w, of_not_not hw_in, ?_⟩
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset H w y).mpr ⟨hwy, hwy_notW⟩⟩
  obtain ⟨u, huW, hu_pos⟩ := hex_u
  obtain ⟨C, hC_tr, hC_pos⟩ := hex_closed_trail H hH_ev u hu_pos
  let fH : H →g G := ⟨id, fun h => h.1⟩
  let C_G : G.Walk u u := C.map fH
  have hC_G_tr : C_G.IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_map]
    exact hC_tr.edges_nodup.map (Sym2.map.injective Function.injective_id)
  have hC_G_disj : ∀ e ∈ C_G.edges, e ∉ W.edges := by
    intro e he
    rw [Walk.edges_map, List.mem_map] at he
    rcases he with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with | _ a b =>
    have hab : H.Adj a b := Walk.adj_of_mem_edges C he0
    simpa [fH, Walk.mem_edges_toSubgraph] using hab.2
  let W_new : G.Walk v₀ v₀ := (W.takeUntil u huW).append (C_G.append (W.dropUntil u huW))
  have hW_new_tr : W_new.IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, Walk.edges_append]
    have hW_ed : (W.takeUntil u huW).edges ++ (W.dropUntil u huW).edges = W.edges := by
      rw [← Walk.edges_append, Walk.take_spec]
    have hnd_W : ((W.takeUntil u huW).edges ++ (W.dropUntil u huW).edges).Nodup :=
      hW_ed ▸ hW_tr.edges_nodup
    rw [List.nodup_append, List.nodup_append]
    refine ⟨(List.nodup_append.mp hnd_W).1, ⟨hC_G_tr.edges_nodup, (List.nodup_append.mp hnd_W).2.1,
      fun e1 he1 e2 he2 heq => ?_⟩, fun e1 he1 e2 he2 heq => ?_⟩
    · subst heq; exact hC_G_disj e1 he1 (hW_ed ▸ List.mem_append_right _ he2)
    · subst heq
      rw [List.mem_append] at he2
      rcases he2 with hC | hD
      · exact hC_G_disj e1 hC (hW_ed ▸ List.mem_append_left _ he1)
      · exact List.disjoint_of_nodup_append hnd_W he1 hD
  have hW_new_len : W_new.length = m + C.length := by
    have h1 : (W.takeUntil u huW).length + (W.dropUntil u huW).length = W.length := by
      rw [← Walk.length_append, Walk.take_spec]
    simp only [W_new, Walk.length_append, C_G, Walk.length_map]
    omega
  have hle_card : W_new.length ≤ Fintype.card (Sym2 V) := by
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hW_new_tr.edges_nodup]
    exact Finset.card_le_univ _
  have hm_new_T : m + C.length ∈ Tset := by
    simp only [Tset, Finset.mem_filter, Finset.mem_range, Q_len]
    exact ⟨by omega, W_new, hW_new_tr, hW_new_len⟩
  have hle_m := hm_max (m + C.length) hm_new_T
  dsimp only [id] at hle_m
  omega

/-- Helper: alternating even/odd edge-index balance along any trail `q : a ⇝ b`. -/
private lemma trail_parity_balance {V : Type*} [DecidableEq V] {B : SimpleGraph V}
    {a b : V} (q : B.Walk a b) (hq : q.IsTrail) (par : Bool) (z : V) :
    (({i : Fin q.edges.length | (i.val % 2 == 0) = par ∧ z ∈ q.edges[i.val]}).toFinset.card : ℤ) -
    (({i : Fin q.edges.length | (i.val % 2 == 0) = !par ∧ z ∈ q.edges[i.val]}).toFinset.card : ℤ) =
      (if z = a then (if par then 1 else -1) else 0) +
      (if z = b then (if (q.length % 2 == 0) = !par then 1 else -1) else 0) := by
  classical
  induction q generalizing par with
  | @nil u =>
    have h1 : ({i : Fin (Walk.nil : B.Walk u u).edges.length |
        (i.val % 2 == 0) = par ∧ z ∈ (Walk.nil : B.Walk u u).edges[i.val]}).toFinset = ∅ := by
      ext i; exact Fin.elim0 i
    have h2 : ({i : Fin (Walk.nil : B.Walk u u).edges.length |
        (i.val % 2 == 0) = !par ∧ z ∈ (Walk.nil : B.Walk u u).edges[i.val]}).toFinset = ∅ := by
      ext i; exact Fin.elim0 i
    rw [h1, h2]
    simp only [Finset.card_empty, Nat.cast_zero, sub_self, Walk.length_nil, Nat.zero_mod, beq_self_eq_true]
    by_cases hzu : z = u <;> cases par <;> simp [hzu]
  | @cons a r b har q' ih =>
    have hih := ih hq.of_cons (!par)
    have hsplit : ∀ (t : Bool),
        ({i : Fin (Walk.cons har q').edges.length |
          (i.val % 2 == 0) = t ∧ z ∈ (Walk.cons har q').edges[i.val]}).toFinset.card =
        (if true = t ∧ z ∈ s(a, r) then 1 else 0) +
        ({j : Fin q'.edges.length | (j.val % 2 == 0) = !t ∧ z ∈ q'.edges[j.val]}).toFinset.card := by
      intro t
      let S_all := ({i : Fin (Walk.cons har q').edges.length |
          (i.val % 2 == 0) = t ∧ z ∈ (Walk.cons har q').edges[i.val]}).toFinset
      let S_tail := ({j : Fin q'.edges.length |
          (j.val % 2 == 0) = !t ∧ z ∈ q'.edges[j.val]}).toFinset
      let f_succ : Fin q'.edges.length → Fin (Walk.cons har q').edges.length :=
        fun j => ⟨j.val + 1, by simp only [Walk.edges_cons, List.length_cons]; exact Nat.succ_lt_succ j.isLt⟩
      have hf_inj : Function.Injective f_succ := fun j₁ j₂ h =>
        Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      let z0 : Fin (Walk.cons har q').edges.length := ⟨0, by simp [Walk.edges_cons]⟩
      have hnot0 : z0 ∉ S_tail.image f_succ := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j _ heq; exact Nat.succ_ne_zero j.val (congrArg Fin.val heq)
      have hpar_succ : ∀ n : ℕ, ((n + 1) % 2 == 0) = !(n % 2 == 0) := fun n => by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 : (k + k + 1) % 2 = 1 := by omega
          have h2 : (k + k) % 2 = 0 := by omega
          simp [h1, h2]
        · have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
          have h2 : (2 * k + 1) % 2 = 1 := by omega
          simp [h1, h2]
      change S_all.card = (if true = t ∧ z ∈ s(a, r) then 1 else 0) + S_tail.card
      by_cases h0 : true = t ∧ z ∈ s(a, r)
      · have heq : S_all = insert z0 (S_tail.image f_succ) := by
          ext i
          simp only [S_all, S_tail, Finset.mem_insert, Finset.mem_image, Set.mem_toFinset,
            Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hp, hm⟩
            cases hi : i.val with
            | zero => exact Or.inl (Fin.ext hi)
            | succ k =>
              right
              have hk : k < q'.edges.length := by
                have := i.isLt; simp only [Walk.edges_cons, List.length_cons] at this; omega
              refine ⟨⟨k, hk⟩, ⟨?_, ?_⟩, Fin.ext (by simp [f_succ, hi])⟩
              · simp only [hi, hpar_succ] at hp; rw [← hp, Bool.not_not]
              · simpa [Walk.edges_cons, hi] using hm
          · rintro (rfl | ⟨j, ⟨hp, hm⟩, rfl⟩)
            · simpa [z0, Walk.edges_cons] using h0
            · refine ⟨?_, ?_⟩
              · simp only [f_succ, hpar_succ, hp, Bool.not_not]
              · simpa [f_succ, Walk.edges_cons] using hm
        rw [heq, Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hf_inj, if_pos h0]
        omega
      · have heq : S_all = S_tail.image f_succ := by
          ext i
          simp only [S_all, S_tail, Finset.mem_image, Set.mem_toFinset, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hp, hm⟩
            cases hi : i.val with
            | zero =>
              exfalso; apply h0
              simpa [hi, Walk.edges_cons] using And.intro hp hm
            | succ k =>
              have hk : k < q'.edges.length := by
                have := i.isLt; simp only [Walk.edges_cons, List.length_cons] at this; omega
              refine ⟨⟨k, hk⟩, ⟨?_, ?_⟩, Fin.ext (by simp [f_succ, hi])⟩
              · simp only [hi, hpar_succ] at hp; rw [← hp, Bool.not_not]
              · simpa [Walk.edges_cons, hi] using hm
          · rintro ⟨j, ⟨hp, hm⟩, rfl⟩
            refine ⟨?_, ?_⟩
            · simp only [f_succ, hpar_succ, hp, Bool.not_not]
            · simpa [f_succ, Walk.edges_cons] using hm
        rw [heq, Finset.card_image_of_injective _ hf_inj, if_neg h0, zero_add]
    rw [hsplit par, hsplit (!par), Bool.not_not]
    have hlen_mod : ((Walk.cons har q').length % 2 == 0) = !((q'.length % 2 == 0)) := by
      rw [Walk.length_cons]
      rcases Nat.even_or_odd q'.length with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : (q'.length + 1) % 2 = 1 := by omega
        have h2 : q'.length % 2 = 0 := by omega
        simp [h1, h2]
      · have h1 : (q'.length + 1) % 2 = 0 := by omega
        have h2 : q'.length % 2 = 1 := by omega
        simp [h1, h2]
    rw [hlen_mod]
    have har_ne : a ≠ r := har.ne
    have hmem_ar : z ∈ s(a, r) ↔ z = a ∨ z = r := Sym2.mem_iff
    have hset_eq : ({j : Fin q'.edges.length | (j.val % 2 == 0) = !!par ∧ z ∈ q'.edges[j.val]}).toFinset =
        ({j : Fin q'.edges.length | (j.val % 2 == 0) = par ∧ z ∈ q'.edges[j.val]}).toFinset := by
      ext j; simp
    rw [hset_eq, Bool.not_not] at hih
    push_cast
    generalize ({j : Fin q'.edges.length | (j.val % 2 == 0) = !par ∧ z ∈ q'.edges[j.val]}).toFinset.card = c_not at hih ⊢
    generalize ({j : Fin q'.edges.length | (j.val % 2 == 0) = par ∧ z ∈ q'.edges[j.val]}).toFinset.card = c_par at hih ⊢
    generalize (q'.length % 2 == 0) = qm at hih ⊢
    by_cases hza : z = a
    · subst hza
      by_cases hzb : z = b
      · cases qm <;> cases par <;> simp [har_ne, if_pos hzb, hmem_ar] at hih ⊢ <;> omega
      · cases qm <;> cases par <;> simp [har_ne, hzb, hmem_ar] at hih ⊢ <;> omega
    · by_cases hzr : z = r
      · subst hzr
        by_cases hzb : z = b
        · cases qm <;> cases par <;> simp [hza, if_pos hzb, hmem_ar] at hih ⊢ <;> omega
        · cases qm <;> cases par <;> simp [hza, hzb, hmem_ar] at hih ⊢ <;> omega
      · by_cases hzb : z = b
        · cases qm <;> cases par <;> simp [hza, hzr, if_pos hzb, hmem_ar] at hih ⊢ <;> omega
        · cases qm <;> cases par <;> simp [hza, hzr, hzb, hmem_ar] at hih ⊢ <;> omega

/-- **Theorem 4 (`petersen_four_regular_two_factors` — Petersen's 2-Factor Theorem for 4-Regular Graphs!):**
Every connected finite 4-regular simple graph `B` decomposes into TWO edge-disjoint 2-regular
spanning subgraphs `F₁, F₂` (`F₁ ⊔ F₂ = B`, `Disjoint F₁.edgeSet F₂.edgeSet`,
`∀ v, F₁.degree v = 2 ∧ F₂.degree v = 2`)! -/
theorem petersen_four_regular_two_factors {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hconn : B.Connected) (h4reg : ∀ v : V, B.degree v = 4) :
    ∃ F₁ F₂ : SimpleGraph V,
      F₁ ⊔ F₂ = B ∧
      Disjoint F₁.edgeSet F₂.edgeSet ∧
      (∀ [DecidableRel F₁.Adj] (v : V), F₁.degree v = 2) ∧
      (∀ [DecidableRel F₂.Adj] (v : V), F₂.degree v = 2) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨W, hW_tr, hW_edges⟩ :=
    exists_euler_trail_of_even_deg B hconn (fun v => ⟨2, by rw [h4reg v]⟩) v₀
  -- Total number of edges `W.length = 2 * Fintype.card V` (EVEN!)
  have hW_len_even : Even W.length := by
    have hsum := B.sum_degrees_eq_twice_card_edges
    have hdeg_sum : ∑ v : V, B.degree v = 4 * Fintype.card V := by
      simp [h4reg, mul_comm]
    have hcard_e : W.edges.toFinset.card = B.edgeFinset.card := by
      congr 1; ext e
      simp only [List.mem_toFinset, mem_edgeFinset, ← hW_edges, Walk.mem_edges_toSubgraph]
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hW_tr.edges_nodup, hcard_e]
    exact ⟨Fintype.card V, by omega⟩
  -- Split `W.edges` into even-indexed edges (`E₁`) and odd-indexed edges (`E₂`)!
  let E₁ : Set (Sym2 V) := {e | ∃ i : Fin W.edges.length, Even i.val ∧ W.edges[i.val] = e}
  let E₂ : Set (Sym2 V) := {e | ∃ i : Fin W.edges.length, Odd i.val ∧ W.edges[i.val] = e}
  have hE₁₂_disj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro e ⟨i, hi_ev, hi_eq⟩ ⟨j, hj_odd, hj_eq⟩
    have hij : i.val = j.val :=
      (List.Nodup.getElem_inj_iff hW_tr.edges_nodup).mp (hi_eq.trans hj_eq.symm)
    rw [hij] at hi_ev; exact (Nat.not_even_iff_odd.mpr hj_odd) hi_ev
  have hE₁₂_union : E₁ ∪ E₂ = B.edgeSet := by
    ext e
    simp only [Set.mem_union, E₁, E₂, Set.mem_ofPred_eq, ← hW_edges, Walk.mem_edges_toSubgraph]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
      · exact List.getElem_mem i.isLt
      · exact List.getElem_mem i.isLt
    · intro he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      rcases Nat.even_or_odd i with hev | hodd
      · exact Or.inl ⟨⟨i, hi⟩, hev, rfl⟩
      · exact Or.inr ⟨⟨i, hi⟩, hodd, rfl⟩
  let F₁ : SimpleGraph V := {
    Adj := fun u v => B.Adj u v ∧ s(u, v) ∈ E₁
    symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩
  }
  let F₂ : SimpleGraph V := {
    Adj := fun u v => B.Adj u v ∧ s(u, v) ∈ E₂
    symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩
  }
  -- Apply `trail_parity_balance W hW_tr true v`: since `W.length` is EVEN and `a = b = v₀`, the RHS is `0`,
  -- so `F₁.degree v = F₂.degree v`! Combined with `F₁.degree v + F₂.degree v = B.degree v = 4`, both = `2`!
  have hF_deg_eq : ∀ v : V, F₁.degree v = F₂.degree v := by
    intro v
    have h := trail_parity_balance W hW_tr true v
    rcases hW_len_even with ⟨k, hk⟩
    have hmod : (W.length % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    simp only [hmod, Bool.not_true, Bool.true_eq_false, ↓reduceIte] at h
    have hrhs0 : (if v = v₀ then (1 : ℤ) else 0) + (if v = v₀ then (-1 : ℤ) else 0) = 0 := by
      split_ifs <;> omega
    rw [hrhs0] at h
    -- Relate `F₁.degree v` and `F₂.degree v` to the even/odd index counts cleanly!
    have hcard_gen : ∀ (t : Bool) (E : Set (Sym2 V)) (F : SimpleGraph V) [DecidableRel F.Adj],
        (∀ u w, F.Adj u w ↔ B.Adj u w ∧ s(u, w) ∈ E) →
        (∀ e, e ∈ E ↔ ∃ i : Fin W.edges.length, (i.val % 2 == 0) = t ∧ W.edges[i.val] = e) →
        F.degree v = ({i : Fin W.edges.length | (i.val % 2 == 0) = t ∧ v ∈ W.edges[i.val]}).toFinset.card := by
      intro t E F _ hF_adj hE_iff
      rw [← F.card_neighborFinset_eq_degree]
      refine Finset.card_bij
        (fun y hy => Classical.choose ((hE_iff s(v, y)).mp ((hF_adj v y).mp ((mem_neighborFinset F v y).mp hy)).2))
        ?_ ?_ ?_
      · intro y hy
        have hspec := Classical.choose_spec
          ((hE_iff s(v, y)).mp ((hF_adj v y).mp ((mem_neighborFinset F v y).mp hy)).2)
        rw [Set.mem_toFinset]
        exact ⟨hspec.1, hspec.2.symm ▸ Sym2.mem_mk_left v y⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have hs₁ := (Classical.choose_spec
          ((hE_iff s(v, y₁)).mp ((hF_adj v y₁).mp ((mem_neighborFinset F v y₁).mp hy₁)).2)).2
        have hs₂ := (Classical.choose_spec
          ((hE_iff s(v, y₂)).mp ((hF_adj v y₂).mp ((mem_neighborFinset F v y₂).mp hy₂)).2)).2
        have hvy₂ : B.Adj v y₂ := ((hF_adj v y₂).mp ((mem_neighborFinset F v y₂).mp hy₂)).1
        have hsame : s(v, y₁) = s(v, y₂) := by rw [← hs₁, heq, hs₂]
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsame
        rcases hsame with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact absurd h1 hvy₂.ne
      · intro i hi
        rw [Set.mem_toFinset] at hi
        obtain ⟨ht, hvm⟩ := hi
        have hadj_i : ∀ e : Sym2 V, W.edges[i.val] = e → v ∈ e → ∃ y : V, W.edges[i.val] = s(v, y) := by
          intro e he hve
          induction e using Sym2.ind with | _ a b =>
          simp only [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl; exact ⟨b, he⟩; exact ⟨a, he.trans Sym2.eq_swap⟩
        obtain ⟨y, hy_eq⟩ := hadj_i W.edges[i.val] rfl hvm
        have hby : B.Adj v y := Walk.adj_of_mem_edges W (hy_eq ▸ List.getElem_mem i.isLt)
        have hyE : s(v, y) ∈ E := (hE_iff s(v, y)).mpr ⟨i, ht, hy_eq⟩
        have hy_nb : y ∈ F.neighborFinset v := (mem_neighborFinset F v y).mpr ((hF_adj v y).mpr ⟨hby, hyE⟩)
        refine ⟨y, hy_nb, ?_⟩
        have hs := (Classical.choose_spec
          ((hE_iff s(v, y)).mp ((hF_adj v y).mp ((mem_neighborFinset F v y).mp hy_nb)).2)).2
        exact Fin.ext ((List.Nodup.getElem_inj_iff hW_tr.edges_nodup).mp (hs.trans hy_eq.symm))
    have hcard₁ : F₁.degree v =
        ({i : Fin W.edges.length | (i.val % 2 == 0) = true ∧ v ∈ W.edges[i.val]}).toFinset.card :=
      hcard_gen true E₁ F₁ (fun _ _ => Iff.rfl) (fun e => by
        simp only [E₁, Set.mem_ofPred_eq, beq_iff_eq, Nat.even_iff])
    have hcard₂ : F₂.degree v =
        ({i : Fin W.edges.length | (i.val % 2 == 0) = false ∧ v ∈ W.edges[i.val]}).toFinset.card :=
      hcard_gen false E₂ F₂ (fun _ _ => Iff.rfl) (fun e => by
        simp only [E₂, Set.mem_ofPred_eq, beq_eq_false_iff_ne, Nat.odd_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩)
    rw [hcard₁, hcard₂]
    omega
  have hF_sum : ∀ v : V, F₁.degree v + F₂.degree v = B.degree v := by
    intro v
    rw [← F₁.card_neighborFinset_eq_degree, ← F₂.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    have hdj : Disjoint (F₁.neighborFinset v) (F₂.neighborFinset v) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      rw [mem_neighborFinset] at h1 h2
      exact Set.disjoint_left.mp hE₁₂_disj h1.2 h2.2
    have hun : F₁.neighborFinset v ∪ F₂.neighborFinset v = B.neighborFinset v := by
      ext y; simp only [Finset.mem_union, mem_neighborFinset]
      constructor
      · rintro (h | h); exact h.1; exact h.1
      · intro hby
        have hm : s(v, y) ∈ E₁ ∪ E₂ := hE₁₂_union.symm ▸ hby
        rcases hm with h1 | h2; exact Or.inl ⟨hby, h1⟩; exact Or.inr ⟨hby, h2⟩
    rw [← Finset.card_union_of_disjoint hdj, hun]
  have hF₁_deg2 : ∀ v : V, F₁.degree v = 2 := fun v => by
    have := hF_deg_eq v; have := hF_sum v; have := h4reg v; omega
  have hF₂_deg2 : ∀ v : V, F₂.degree v = 2 := fun v => by
    have := hF_deg_eq v; have := hF_sum v; have := h4reg v; omega
  refine ⟨F₁, F₂, ?_, ?_, ?_, ?_⟩
  · ext u v
    simp only [sup_adj, F₁, F₂]
    constructor
    · rintro (h | h); exact h.1; exact h.1
    · intro huv
      have hm : s(u, v) ∈ E₁ ∪ E₂ := hE₁₂_union.symm ▸ huv
      rcases hm with h1 | h2; exact Or.inl ⟨huv, h1⟩; exact Or.inr ⟨huv, h2⟩
  · rw [Set.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with | _ u v =>
    exact Set.disjoint_left.mp hE₁₂_disj h1.2 h2.2
  · intro inst1 v; convert hF₁_deg2 v
  · intro inst2 v; convert hF₂_deg2 v

/-! ## 4. `{2, 4, 4}` Triangle Reduction (`HasCleanPair`, Arbitrary `Δ`!) -/

/-- Helper: extending a path `P` ending at `b` by a 2-edge path `b — w — a` where `a, w ∉ P.support`. -/
private lemma extend_piece_two_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {b w a : V} (hb : b = P.fst ∨ b = P.snd)
    (hbw : G.Adj b w) (hwa : G.Adj w a) (hab : a ≠ b)
    (hw_not : w ∉ P.walk.support) (ha_not : a ∉ P.walk.support) :
    ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = insert s(b, w) (insert s(w, a) P.walk.toSubgraph.edgeSet) ∧
      ∀ v : V, (if v = Q.fst ∨ v = Q.snd then (1 : ℕ) else 0) + (if v = b then 1 else 0) =
        (if v = P.fst ∨ v = P.snd then 1 else 0) + (if v = a then 1 else 0) := by
  rcases hb with rfl | rfl
  · -- `b = P.fst`: prepend `a — w — P.fst`!
    let w' : G.Walk a P.snd := Walk.cons hwa.symm (Walk.cons hbw.symm P.walk)
    have hw'_path : w'.IsPath := by
      refine Walk.IsPath.cons (Walk.IsPath.cons P.isPath hw_not) ?_
      rw [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hwa.ne.symm, ha_not⟩
    have ha_ne_snd : a ≠ P.snd := fun h => ha_not (h ▸ Walk.end_mem_support P.walk)
    refine ⟨⟨a, P.snd, w', hw'_path, ha_ne_snd⟩, ?_, fun v => ?_⟩
    · ext e; simp only [w', Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons,
        Set.mem_insert_iff, Sym2.eq_swap (a := a) (b := w), Sym2.eq_swap (a := w) (b := P.fst)]
      tauto
    · by_cases hv1 : v = P.fst
      · subst hv1; simp [hab.symm, P.ne_ends]
      · by_cases hv2 : v = a
        · subst hv2; simp [hv1, ha_ne_snd]
        · by_cases hv3 : v = P.snd
          · subst hv3; simp [hv1, hv2]
          · simp [hv1, hv2, hv3]
  · -- `b = P.snd`: append `P.snd — w — a`!
    let w' : G.Walk P.fst a := (P.walk.concat hbw).concat hwa
    have hw'_path : w'.IsPath := by
      refine isPath_concat_fresh (isPath_concat_fresh P.isPath hbw hw_not) hwa ?_
      rw [Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
      exact ⟨ha_not, hwa.ne.symm⟩
    have hfst_ne_a : P.fst ≠ a := fun h => ha_not (h ▸ Walk.start_mem_support P.walk)
    refine ⟨⟨P.fst, a, w', hw'_path, hfst_ne_a⟩, ?_, fun v => ?_⟩
    · ext e; simp only [w', edgeSet_concat, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · by_cases hv1 : v = P.snd
      · subst hv1; simp [hab.symm, P.ne_ends.symm]
      · by_cases hv2 : v = a
        · subst hv2; simp [hv1, hfst_ne_a.symm]
        · by_cases hv3 : v = P.fst
          · subst hv3; simp [hv1, hv2]
          · simp [hv1, hv2, hv3]

/-- Helper: in any path decomposition `L` of `G` where `G.degree a = 2` and `endCount L a = 0`,
at most ONE path `P ∈ L` contains `a` in `P.walk.support`! -/
private lemma at_most_one_piece_contains_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hpd : PairwiseEdgeDisj L)
    {a : V} (ha_deg2 : G.degree a = 2) (ha_end0 : endCount L a = 0) :
    ∀ {P₁ P₂ : PathPiece G}, P₁ ∈ L → P₂ ∈ L → P₁ ≠ P₂ →
      a ∈ P₁.walk.support → a ∉ P₂.walk.support := by
  intro P₁ P₂ h1 h2 hne ha1 ha2
  -- Each of `P₁, P₂` has `a` strictly internal (`a ≠ fst, a ≠ snd`), so each uses `≥ 2` edges at `a`!
  -- By edge-disjointness of `P₁` and `P₂`, that gives `≥ 4` distinct edges at `a`, contradicting `deg a = 2`!
  have hnot_end : ∀ P ∈ L, a ≠ P.fst ∧ a ≠ P.snd := by
    intro P hP
    by_contra h
    have hpos : 0 < endCount L a := by
      rw [endCount, List.countP_pos_iff]
      refine ⟨P, hP, decide_eq_true ?_⟩
      tauto
    omega
  have htwo_at : ∀ P : PathPiece G, a ∈ P.walk.support → a ≠ P.fst → a ≠ P.snd →
      2 ≤ (P.walk.edges.toFinset.filter (fun e => a ∈ e)).card := by
    intro P haP haf has
    have hsplit : P.walk = (P.walk.takeUntil a haP).append (P.walk.dropUntil a haP) :=
      (Walk.take_spec P.walk haP).symm
    let pL := P.walk.takeUntil a haP
    let pR := P.walk.dropUntil a haP
    have hpL_e : ∃ u₁, s(a, u₁) ∈ pL.edges := by
      cases hr : pL.reverse with
      | nil => exact absurd rfl haf
      | @cons _ u₁ _ hau₁ _ =>
        refine ⟨u₁, ?_⟩
        rw [← List.mem_reverse, ← Walk.edges_reverse, hr, Walk.edges_cons]
        exact List.mem_cons_self
    have hpR_e : ∃ u₂, s(a, u₂) ∈ pR.edges := by
      cases hr : pR with
      | nil => exact absurd rfl has
      | @cons _ u₂ _ hau₂ _ => exact ⟨u₂, by rw [Walk.edges_cons]; exact List.mem_cons_self⟩
    obtain ⟨u₁, hu₁⟩ := hpL_e
    obtain ⟨u₂, hu₂⟩ := hpR_e
    have hnd : (pL.edges ++ pR.edges).Nodup := by
      rw [← Walk.edges_append, ← hsplit]; exact P.isPath.isTrail.edges_nodup
    have hne_e : s(a, u₁) ≠ s(a, u₂) := fun h =>
      List.disjoint_of_nodup_append hnd hu₁ (h ▸ hu₂)
    have hsub : ({s(a, u₁), s(a, u₂)} : Finset (Sym2 V)) ⊆ P.walk.edges.toFinset.filter (fun e => a ∈ e) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Finset.mem_filter, List.mem_toFinset, hsplit, Walk.edges_append, List.mem_append]
      rcases he with rfl | rfl
      · exact ⟨Or.inl hu₁, Sym2.mem_mk_left a u₁⟩
      · exact ⟨Or.inr hu₂, Sym2.mem_mk_left a u₂⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hne_e] at hle
  have h_c1 := htwo_at P₁ ha1 (hnot_end P₁ h1).1 (hnot_end P₁ h1).2
  have h_c2 := htwo_at P₂ ha2 (hnot_end P₂ h2).1 (hnot_end P₂ h2).2
  -- Extract edge-disjointness of `P₁` and `P₂` from `PairwiseEdgeDisj L`
  have hdisj12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    have hpw : ∀ (M : List (PathPiece G)), PairwiseEdgeDisj M →
        ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
      intro M; induction M with
      | nil => intro _ _ h; simp at h
      | cons Q rest ih =>
        intro hpdM A hA B hB hAB
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpdM
        rcases List.mem_cons.mp hA with rfl | hAr <;> rcases List.mem_cons.mp hB with rfl | hBr
        · exact absurd rfl hAB
        · exact hpdM.1 B hBr
        · exact (hpdM.1 A hAr).symm
        · exact ih hpdM.2 A hAr B hBr hAB
    exact hpw L hpd P₁ h1 P₂ h2 hne
  have hfdj : Disjoint (P₁.walk.edges.toFinset.filter (fun e => a ∈ e))
      (P₂.walk.edges.toFinset.filter (fun e => a ∈ e)) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    simp only [Finset.mem_filter, List.mem_toFinset] at he1 he2
    exact Set.disjoint_left.mp hdisj12 ((Walk.mem_edges_toSubgraph P₁.walk).mpr he1.1)
      ((Walk.mem_edges_toSubgraph P₂.walk).mpr he2.1)
  have hsub_all : (P₁.walk.edges.toFinset.filter (fun e => a ∈ e)) ∪
      (P₂.walk.edges.toFinset.filter (fun e => a ∈ e)) ⊆
      (G.neighborFinset a).image (fun y => s(a, y)) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he.elim (fun h => Walk.adj_of_mem_edges P₁.walk h.1)
      (fun h => Walk.adj_of_mem_edges P₂.walk h.1)
    have ham : a ∈ s(u, v) := he.elim (fun h => h.2) (fun h => h.2)
    simp only [Sym2.mem_iff] at ham
    rcases ham with rfl | rfl
    · exact Finset.mem_image.mpr ⟨v, (mem_neighborFinset G a v).mpr huv, rfl⟩
    · exact Finset.mem_image.mpr ⟨u, (mem_neighborFinset G a u).mpr huv.symm, Sym2.eq_swap⟩
  have hcard_nb : ((G.neighborFinset a).image (fun y => s(a, y))).card ≤ 2 := by
    calc ((G.neighborFinset a).image (fun y => s(a, y))).card
        ≤ (G.neighborFinset a).card := Finset.card_image_le
      _ = G.degree a := G.card_neighborFinset_eq_degree a
      _ = 2 := ha_deg2
  have hle := Finset.card_le_card hsub_all
  rw [Finset.card_union_of_disjoint hfdj] at hle
  omega

/-- Helper: if `endCount L b = 2` (and `L` is pairwise edge-disjoint), then there exist TWO DISTINCT
pieces `R₁, R₂ ∈ L` ending at `b`! -/
private lemma exists_two_pieces_ending_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hpd : PairwiseEdgeDisj L)
    {b : V} (hb2 : endCount L b = 2) :
    ∃ R₁ R₂ : PathPiece G, R₁ ∈ L ∧ R₂ ∈ L ∧ R₁ ≠ R₂ ∧
      (b = R₁.fst ∨ b = R₁.snd) ∧ (b = R₂.fst ∨ b = R₂.snd) := by
  have hpos1 : 0 < L.countP (fun P => decide (b = P.fst ∨ b = P.snd)) := by
    change 0 < endCount L b; omega
  obtain ⟨R₁, L1, hR1_b, hL1_sub, hR1_L, hpd1_fn, _, _, hend1⟩ := extract_piece L _ hpos1
  have hR1_end : b = R₁.fst ∨ b = R₁.snd := of_decide_eq_true hR1_b
  have hpos2 : 0 < L1.countP (fun P => decide (b = P.fst ∨ b = P.snd)) := by
    have h1 := hend1 b; rw [hb2, if_pos hR1_end] at h1
    change 0 < endCount L1 b; omega
  obtain ⟨R₂, _, hR2_b, _, hR2_L1, _, _, _, _⟩ := extract_piece L1 _ hpos2
  have hR2_end : b = R₂.fst ∨ b = R₂.snd := of_decide_eq_true hR2_b
  have hdisj : Disjoint R₁.walk.toSubgraph.edgeSet R₂.walk.toSubgraph.edgeSet := by
    have h1 := (hpd1_fn hpd).2
    have hsub : R₂.walk.toSubgraph.edgeSet ⊆ edgeUnion L1 :=
      fun e he => Set.mem_iUnion₂.mpr ⟨R₂, hR2_L1, he⟩
    exact h1.mono_right hsub
  have hne : R₁ ≠ R₂ := by
    intro h; subst h
    have hne_e : R₁.walk.edges ≠ [] := by
      intro h0; exact R₁.ne_ends (Walk.eq_of_length_eq_zero (by rw [← Walk.length_edges, h0]; rfl))
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil R₁.walk.edges hne_e
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph R₁.walk).mpr he)
      ((Walk.mem_edges_toSubgraph R₁.walk).mpr he)
  exact ⟨R₁, R₂, hR1_L, hL1_sub R₂ hR2_L1, hne, hR1_end, hR2_end⟩

/-- Helper: graph `B - w - ab` on `{v | v ≠ w}` for a `{2, 4, 4}` triangle `{w, a, b}`. -/
abbrev tri244Del {V : Type*} (B : SimpleGraph V) (w a b : V) (haw : a ≠ w) (hbw : b ≠ w) :
    SimpleGraph {v : V // v ≠ w} :=
  delEdges (B.induce ({v : V | v ≠ w})) {s(⟨a, haw⟩, ⟨b, hbw⟩)}

/-- Helper: graph `contractDeg2 (B - w - ab) a x₁ x₂` on `n - 2` vertices. -/
abbrev tri244Contract {V : Type*} (B : SimpleGraph V) (w a b x₁ x₂ : V)
    (haw : a ≠ w) (hbw : b ≠ w) (hx₁w : x₁ ≠ w) (hx₂w : x₂ ≠ w)
    (hax₁ : a ≠ x₁) (hax₂ : a ≠ x₂) (hx₁₂ : x₁ ≠ x₂) :
    SimpleGraph {z : {v : V // v ≠ w} // z ≠ ⟨a, haw⟩} :=
  contractDeg2 (tri244Del B w a b haw hbw) ⟨a, haw⟩ ⟨x₁, hx₁w⟩ ⟨x₂, hx₂w⟩
    (fun h => hax₁.symm (congrArg Subtype.val h))
    (fun h => hax₂.symm (congrArg Subtype.val h))
    (fun h => hx₁₂ (congrArg Subtype.val h))

/-- **Theorem 5 (`hasCleanPair_tri244_of_non_adj_nbrs` — `{2, 4, 4}` Triangle Reduction, Arbitrary `Δ`!):**
Let `{w, a, b}` be a `{2, 4, 4}` triangle in `B` (`N_B(w) = {a, b}`, `B.Adj a b`, `deg_B(a) = 4`
with `N_B(a) = {w, b, x₁, x₂}`, `deg_B(b) = 4`), where **`¬B.Adj x₁ x₂`**!
Let `B₁ = tri244Contract B w a b x₁ x₂ ...` (`n - 2` vertices, `Δ(B₁) ≤ Δ(B)`). Then:
**`HasCleanPair B₁ → HasCleanPair B`** unconditionally! -/
theorem hasCleanPair_tri244_of_non_adj_nbrs {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    {w a b x₁ x₂ : V}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : B.Adj a b)
    (hNw : ∀ z, B.Adj w z → z = a ∨ z = b)
    (hax₁ : B.Adj a x₁) (hax₂ : B.Adj a x₂)
    (hx₁w : x₁ ≠ w) (hx₂w : x₂ ≠ w) (hx₁b : x₁ ≠ b) (hx₂b : x₂ ≠ b) (hx₁₂ : x₁ ≠ x₂)
    (hNa : ∀ z, B.Adj a z → z = w ∨ z = b ∨ z = x₁ ∨ z = x₂)
    (hnx₁₂ : ¬B.Adj x₁ x₂)
    (hb_deg4 : B.degree b = 4)
    [DecidableRel (tri244Del B w a b hwa.ne.symm hwb.ne.symm).Adj]
    [DecidableRel (tri244Contract B w a b x₁ x₂ hwa.ne.symm hwb.ne.symm hx₁w hx₂w hax₁.ne hax₂.ne hx₁₂).Adj]
    (hcp₁ : HasCleanPair (tri244Contract B w a b x₁ x₂ hwa.ne.symm hwb.ne.symm hx₁w hx₂w hax₁.ne hax₂.ne hx₁₂)) :
    HasCleanPair B := by
  let S : Set V := {v : V | v ≠ w}
  let a' : S := ⟨a, hwa.ne.symm⟩
  let b' : S := ⟨b, hwb.ne.symm⟩
  let x₁' : S := ⟨x₁, hx₁w⟩
  let x₂' : S := ⟨x₂, hx₂w⟩
  let B'' : SimpleGraph S := tri244Del B w a b hwa.ne.symm hwb.ne.symm
  have ha'x₁' : B''.Adj a' x₁' := ⟨hax₁, by
    intro h; simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hx₁b (congrArg Subtype.val h2)
    · exact hab.ne (congrArg Subtype.val h1)⟩
  have ha'x₂' : B''.Adj a' x₂' := ⟨hax₂, by
    intro h; simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hx₂b (congrArg Subtype.val h2)
    · exact hab.ne (congrArg Subtype.val h1)⟩
  have hnx₁'x₂' : ¬B''.Adj x₁' x₂' := fun h => hnx₁₂ h.1
  have hNa' : ∀ z : S, B''.Adj a' z → z = x₁' ∨ z = x₂' := by
    intro z hz
    rcases hNa z.val hz.1 with h | h | h | h
    · exact absurd h z.property
    · exfalso; apply hz.2; exact congrArg (s(a', ·)) (Subtype.ext h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  -- Step 1: Un-suppress `a'` in BOTH clean decompositions of `B₁` via `subdivide_deg2_list`!
  -- This produces `(L₁'', L₂'')` clean of `B''` with `endCount L₁'' a' = 0` AND `endCount L₂'' a' = 0`!
  let B₁ := tri244Contract B w a b x₁ x₂ hwa.ne.symm hwb.ne.symm hx₁w hx₂w hax₁.ne hax₂.ne hx₁₂
  have hdeg_a'' : B''.degree a' = 2 := by
    rw [← B''.card_neighborFinset_eq_degree]
    have hnb : B''.neighborFinset a' = {x₁', x₂'} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNa' z, fun h => h.elim (fun h => h ▸ ha'x₁') (fun h => h ▸ ha'x₂')⟩
    rw [hnb, Finset.card_pair (fun h => hx₁₂ (congrArg Subtype.val h))]
  have lift_B₁_to_B'' : ∀ L₁ : List (PathPiece B₁), IsCleanDecomp B₁ L₁ →
      ∃ L'' : List (PathPiece B''),
        IsCleanDecomp B'' L'' ∧ endCount L'' a' = 0 ∧
        ∀ u : {z : S // z ≠ a'}, endCount L'' u.val = endCount L₁ u := by
    intro L₁ hc₁
    obtain ⟨L'', hL'', hLa', hLu⟩ := subdivide_deg2_list ha'x₁' ha'x₂' hnx₁'x₂' hNa' hc₁.1
    refine ⟨L'', ⟨hL'', ?_, ?_⟩, hLa', hLu⟩
    · intro v hodd
      have hva' : v ≠ a' := fun h => by rw [h, hdeg_a''] at hodd; exact absurd hodd (by decide)
      rw [hLu ⟨v, hva'⟩]
      exact hc₁.2.1 ⟨v, hva'⟩ (by rw [degree_contractDeg2 ha'x₁' ha'x₂' hnx₁'x₂' hNa' ⟨v, hva'⟩]; exact hodd)
    · intro v hev
      by_cases hva' : v = a'
      · subst hva'; exact Or.inl hLa'
      · rw [hLu ⟨v, hva'⟩]
        exact hc₁.2.2 ⟨v, hva'⟩ (by rw [degree_contractDeg2 ha'x₁' ha'x₂' hnx₁'x₂' hNa' ⟨v, hva'⟩]; exact hev)
  obtain ⟨K₁, K₂, hK₁, hK₂, hK_disj⟩ := hcp₁
  obtain ⟨M₁'', hM₁'', hM₁a', hM₁u⟩ := lift_B₁_to_B'' K₁ hK₁
  obtain ⟨M₂'', hM₂'', hM₂a', hM₂u⟩ := lift_B₁_to_B'' K₂ hK₂
  have hM_disj : Disjoint (evenSupport B'' M₁'') (evenSupport B'' M₂'') := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rw [mem_evenSupport] at hv1 hv2
    have hva' : v ≠ a' := fun h => by rw [h, hM₁a'] at hv1; omega
    have h1 : (⟨v, hva'⟩ : {z : S // z ≠ a'}) ∈ evenSupport B₁ K₁ :=
      mem_evenSupport.mpr ⟨by rw [degree_contractDeg2 ha'x₁' ha'x₂' hnx₁'x₂' hNa' ⟨v, hva'⟩]; exact hv1.1,
        by rw [← hM₁u ⟨v, hva'⟩]; exact hv1.2⟩
    have h2 : (⟨v, hva'⟩ : {z : S // z ≠ a'}) ∈ evenSupport B₁ K₂ :=
      mem_evenSupport.mpr ⟨by rw [degree_contractDeg2 ha'x₁' ha'x₂' hnx₁'x₂' hNa' ⟨v, hva'⟩]; exact hv2.1,
        by rw [← hM₂u ⟨v, hva'⟩]; exact hv2.2⟩
    exact Finset.disjoint_left.mp hK_disj h1 h2
  -- Degrees in `B''` vs `B`:
  have hdeg_w : B.degree w = 2 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hnb : B.neighborFinset w = {a, b} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNw z, fun h => h.elim (fun h => h ▸ hwa) (fun h => h ▸ hwb)⟩
    rw [hnb, Finset.card_pair hab.ne]
  have hdeg_a : B.degree a = 4 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hnb : B.neighborFinset a = {w, b, x₁, x₂} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNa z, by rintro (rfl | rfl | rfl | rfl); exact hwa.symm; exact hab; exact hax₁; exact hax₂⟩
    rw [hnb, Finset.card_insert_of_notMem (by simp [hwb.ne, hx₁w.symm, hx₂w.symm]),
      Finset.card_insert_of_notMem (by simp [hx₁b.symm, hx₂b.symm]),
      Finset.card_pair hx₁₂]
  have hdeg_B'' : ∀ u : S, B''.degree u + (if u = a' ∨ u = b' then 2 else 0) = B.degree u.val := by
    intro u
    rw [← B''.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    by_cases hua : u = a'
    · subst hua; rw [B''.card_neighborFinset_eq_degree, hdeg_a'', B.card_neighborFinset_eq_degree, hdeg_a]; simp
    · by_cases hub : u = b'
      · subst hub
        have hnb : (B''.neighborFinset b').image Subtype.val = ((B.neighborFinset b).erase w).erase a := by
          ext z
          simp only [Finset.mem_image, Finset.mem_erase, mem_neighborFinset]
          constructor
          · rintro ⟨v, ⟨hbv, hne⟩, rfl⟩
            refine ⟨?_, v.property, hbv⟩
            intro hza; apply hne
            have hv_a : v = a' := Subtype.ext hza
            rw [hv_a]; exact Set.mem_singleton_iff.mpr Sym2.eq_swap
          · rintro ⟨hza, hzw, hbz⟩
            refine ⟨⟨z, hzw⟩, ⟨hbz, ?_⟩, rfl⟩
            intro heq
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hab.ne.symm (congrArg Subtype.val h1)
            · exact hza (congrArg Subtype.val h2)
        have hwa_in : w ∈ B.neighborFinset b := (mem_neighborFinset B b w).mpr hwb.symm
        have ha_in : a ∈ (B.neighborFinset b).erase w :=
          Finset.mem_erase.mpr ⟨hwa.ne.symm, (mem_neighborFinset B b a).mpr hab.symm⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hnb,
          Finset.card_erase_of_mem ha_in, Finset.card_erase_of_mem hwa_in,
          B.card_neighborFinset_eq_degree, hb_deg4]
        simp
      · have hnb : (B''.neighborFinset u).image Subtype.val = B.neighborFinset u.val := by
          ext z; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨v, ⟨huv, _⟩, rfl⟩; exact huv
          · intro huz
            have hzw : z ≠ w := fun h => by
              subst h
              rcases hNw u.val huz.symm with h1 | h1
              · exact hua (Subtype.ext h1)
              · exact hub (Subtype.ext h1)
            refine ⟨⟨z, hzw⟩, ⟨huz, ?_⟩, rfl⟩
            intro heq
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hua h1
            · exact hub h1
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hnb]
        simp [hua, hub]
  have hdeg_b'' : B''.degree b' = 2 := by
    have := hdeg_B'' b'; rw [if_pos (Or.inr rfl), show b'.val = b from rfl, hb_deg4] at this; omega
  have hb'_ev : Even (B''.degree b') := ⟨1, hdeg_b''⟩
  -- Step 2: WLOG `endCount L₁'' b' = 0` (since `evenSupport M₁''` and `evenSupport M₂''` are disjoint)!
  have hwlog : ∃ L₁'' L₂'' : List (PathPiece B''),
      IsCleanDecomp B'' L₁'' ∧ IsCleanDecomp B'' L₂'' ∧
      Disjoint (evenSupport B'' L₁'') (evenSupport B'' L₂'') ∧
      endCount L₁'' a' = 0 ∧ endCount L₂'' a' = 0 ∧ endCount L₁'' b' = 0 := by
    rcases hM₁''.2.2 b' hb'_ev with h0 | h2
    · exact ⟨M₁'', M₂'', hM₁'', hM₂'', hM_disj, hM₁a', hM₂a', h0⟩
    · rcases hM₂''.2.2 b' hb'_ev with h0' | h2'
      · exact ⟨M₂'', M₁'', hM₂'', hM₁'', hM_disj.symm, hM₂a', hM₁a', h0'⟩
      · exfalso
        exact Finset.disjoint_left.mp hM_disj
          (mem_evenSupport.mpr ⟨hb'_ev, h2⟩) (mem_evenSupport.mpr ⟨hb'_ev, h2'⟩)
  obtain ⟨L₁'', L₂'', hc₁'', hc₂'', hdisj'', hL₁a', hL₂a', hL₁b'⟩ := hwlog
  -- Embedding `f : B'' →g B` (injective on vertices, covers `B.edgeSet \ {s(a,b), s(a,w), s(b,w)}`, avoids `w`)
  let f : B'' →g B := ⟨Subtype.val, fun h => h.1⟩
  have hf : Function.Injective f := Subtype.val_injective
  have hmap_B'' : ∀ L'' : List (PathPiece B''), IsPathListDecomp B'' L'' →
      let M : List (PathPiece B) := L''.map (PathPiece.map f hf)
      PairwiseEdgeDisj M ∧
      (∀ P ∈ M, w ∉ P.walk.support) ∧
      edgeUnion M = B.edgeSet \ {s(a, b), s(a, w), s(b, w)} ∧
      endCount M w = 0 ∧
      (∀ u : S, endCount M u.val = endCount L'' u) := by
    intro L'' hD M
    have hnotw : ∀ P ∈ M, w ∉ P.walk.support := by
      intro P hP hwm
      rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
      rw [PathPiece.map_support, List.mem_map] at hwm
      rcases hwm with ⟨u, _, huw⟩; exact u.property huw
    have hunion : edgeUnion M = B.edgeSet \ {s(a, b), s(a, w), s(b, w)} := by
      rw [edgeUnion_map, hD.2]
      ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_image, Set.mem_sdiff, SimpleGraph.mem_edgeSet, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨e0, he0, heq⟩
        induction e0 using Sym2.ind with | _ r s =>
        rcases he0 with ⟨he0, hne_ab⟩
        simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        have hpq : B.Adj p q := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he0; exact he0.symm
        have hpw : p ≠ w := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact r.property; exact s.property
        have hqw : q ≠ w := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact s.property; exact r.property
        refine ⟨hpq, ?_, ?_, ?_⟩
        · intro h; apply hne_ab
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h2, Subtype.ext h1⟩)
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h2, Subtype.ext h1⟩)
        · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hqw h2; exact hpw h1
        · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hqw h2; exact hpw h1
      · rintro ⟨hpq, hne1, hne2, hne3⟩
        have hpw : p ≠ w := fun h => by
          subst h; rcases hNw q hpq with rfl | rfl
          · exact hne2 Sym2.eq_swap
          · exact hne3 Sym2.eq_swap
        have hqw : q ≠ w := fun h => by
          subst h; rcases hNw p hpq.symm with rfl | rfl
          · exact hne2 rfl
          · exact hne3 rfl
        refine ⟨s(⟨p, hpw⟩, ⟨q, hqw⟩), ⟨hpq, ?_⟩, rfl⟩
        intro heq; apply hne1
        simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
    exact ⟨hD.1.map f hf, hnotw, hunion,
      endCount_map_of_notMem_range f hf L'' (by rintro ⟨u, hu⟩; exact u.property hu),
      fun u => endCount_map_apply f hf L'' u⟩
  -- Step 3: Lift `L₁''` (`e₁''(a') = e₁''(b') = 0`) to `L₁` of `B` with `S₁ = S₁'' ∪ {w}` via `S1`!
  let M₁ := L₁''.map (PathPiece.map f hf)
  obtain ⟨hM₁_pd, hM₁_notw, hM₁_u, hM₁_w, hM₁_end⟩ := hmap_B'' L₁'' hc₁''.1
  -- Some path `Q ∈ M₁` contains `a` (since `s(a, x₁) ∈ edgeUnion M₁`)!
  have hax₁_in_M₁ : s(a, x₁) ∈ edgeUnion M₁ := by
    rw [hM₁_u]; refine ⟨hax₁, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hx₁b h2; exact hab.ne h1
    · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hx₁w h2; exact hwa.ne.symm h1
    · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hwa.ne.symm h1
  have hpos_Q : 0 < M₁.countP (fun P => decide (a ∈ P.walk.support)) := by
    rcases Set.mem_iUnion₂.mp hax₁_in_M₁ with ⟨Q, hQ, heQ⟩
    rw [List.countP_pos_iff]
    exact ⟨Q, hQ, decide_eq_true (Walk.fst_mem_support_of_mem_edges Q.walk ((Walk.mem_edges_toSubgraph Q.walk).mp heQ))⟩
  obtain ⟨Q, M₁_rest, hQa_d, hM₁r_sub, hQ_M₁, hpd₁_fn, hu₁, _, hend₁⟩ := extract_piece M₁ _ hpos_Q
  obtain ⟨hpd_M₁r, hdisj_Q⟩ := hpd₁_fn hM₁_pd
  have hQa : a ∈ Q.walk.support := of_decide_eq_true hQa_d
  have hQw : w ∉ Q.walk.support := hM₁_notw Q hQ_M₁
  -- Triangle cycle `T = [a — b — w — a]`
  let T_cyc : B.Walk a a := Walk.cons hab (Walk.cons hwb.symm (Walk.cons hwa Walk.nil))
  have hT_cyc : T_cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨by rw [Walk.isPath_def]; simp [hwb.ne.symm, hwa.ne, hab.ne.symm], ?_⟩
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hwa.ne.symm h1
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hwa.ne.symm h1; exact hwb.ne.symm h2
  have hT_e : T_cyc.toSubgraph.edgeSet = {s(a, b), s(a, w), s(b, w)} := by
    ext e; simp only [T_cyc, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_swap (a := w) (b := a)]
    constructor
    · rintro (rfl | rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)
  have hT_supp : ∀ u, u ∈ T_cyc.support ↔ u = a ∨ u = b ∨ u = w := fun u => by
    simp [T_cyc, or_comm, or_left_comm]
  have hQ_disj_T : Disjoint Q.walk.toSubgraph.edgeSet T_cyc.toSubgraph.edgeSet := by
    have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion M₁ := by rw [hu₁]; exact Set.subset_union_left
    refine Disjoint.mono_left hQsub ?_
    rw [hM₁_u, hT_e]; exact disjoint_sdiff_self_left
  obtain ⟨x, hx, hxT, hfirst⟩ := exists_first_hit Q.walk {u | u ∈ T_cyc.support} ⟨a, hQa, by simp [T_cyc]⟩
  have hxw_e : s(x, w) ∈ T_cyc.edges := by
    rcases (hT_supp x).mp hxT with hxa | hxb | hxw
    · rw [hxa]; simp [T_cyc, Sym2.eq_swap (a := w) (b := a)]
    · rw [hxb]; simp [T_cyc]
    · exact absurd (hxw ▸ hx) hQw
  have hw_not_drop : w ∉ (Q.walk.dropUntil x hx).support := fun hm =>
    hQw (Walk.support_dropUntil_subset_support Q.walk hx hm)
  obtain ⟨Q₁, Q₂, hQ₁₂_disj, hQ₁₂_u, hQ₁₂_end⟩ :=
    cycle_path_first_hit_split Q T_cyc hT_cyc hQ_disj_T hx hfirst hxw_e hw_not_drop
  let L₁ : List (PathPiece B) := Q₁ :: Q₂ :: M₁_rest
  have hL₁_pd : PairwiseEdgeDisj L₁ := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hpd_M₁r⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPm
      · exact hQ₁₂_disj
      · have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₁_rest :=
          fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
        have hQ₁sub : Q₁.walk.toSubgraph.edgeSet ⊆ Q.walk.toSubgraph.edgeSet ∪ T_cyc.toSubgraph.edgeSet := by
          rw [← hQ₁₂_u]; exact Set.subset_union_left
        refine Disjoint.mono hQ₁sub hPsub ?_
        rw [Set.disjoint_union_left]
        refine ⟨hdisj_Q, ?_⟩
        have hMr_sub : edgeUnion M₁_rest ⊆ edgeUnion M₁ := by rw [hu₁]; exact Set.subset_union_right
        exact Disjoint.mono_right hMr_sub (by rw [hM₁_u, hT_e]; exact disjoint_sdiff_self_right)
    · intro P hPm
      have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₁_rest :=
        fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
      have hQ₂sub : Q₂.walk.toSubgraph.edgeSet ⊆ Q.walk.toSubgraph.edgeSet ∪ T_cyc.toSubgraph.edgeSet := by
        rw [← hQ₁₂_u]; exact Set.subset_union_right
      refine Disjoint.mono hQ₂sub hPsub ?_
      rw [Set.disjoint_union_left]
      refine ⟨hdisj_Q, ?_⟩
      have hMr_sub : edgeUnion M₁_rest ⊆ edgeUnion M₁ := by rw [hu₁]; exact Set.subset_union_right
      exact Disjoint.mono_right hMr_sub (by rw [hM₁_u, hT_e]; exact disjoint_sdiff_self_right)
  have hL₁_u : edgeUnion L₁ = B.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hQ₁₂_u]
    have hre : Q.walk.toSubgraph.edgeSet ∪ T_cyc.toSubgraph.edgeSet ∪ edgeUnion M₁_rest =
        T_cyc.toSubgraph.edgeSet ∪ (Q.walk.toSubgraph.edgeSet ∪ edgeUnion M₁_rest) := by
      ext e; simp only [Set.mem_union]; tauto
    rw [hre, ← hu₁, hM₁_u, hT_e, Set.union_sdiff_cancel]
    intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl; exact hab; exact hwa.symm; exact hwb.symm
  have hL₁_end : ∀ v : V, endCount L₁ v = endCount M₁ v + (if v = w then 2 else 0) := by
    intro v
    have h1 := hend₁ v
    have h2 := hQ₁₂_end v
    simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq] at h2
    simp only [L₁, endCount_cons]
    omega
  have hc₁ : IsCleanDecomp B L₁ := by
    refine ⟨⟨hL₁_pd, hL₁_u⟩, ?_, ?_⟩
    · intro v hodd
      have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
      have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hodd; exact absurd hodd (by decide)
      have hvb : v ≠ b := fun h => by rw [h, hb_deg4] at hodd; exact absurd hodd (by decide)
      rw [hL₁_end v, if_neg hvw, add_zero, hM₁_end ⟨v, hvw⟩]
      have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
        have h := hdeg_B'' ⟨v, hvw⟩
        rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
        exact h
      exact hc₁''.2.1 ⟨v, hvw⟩ (by rw [hd]; exact hodd)
    · intro v hev
      by_cases hvw : v = w
      · right; rw [hL₁_end v, hvw, hM₁_w, if_pos rfl]
      · rw [hL₁_end v, if_neg hvw, add_zero, hM₁_end ⟨v, hvw⟩]
        have hd : Even (B''.degree ⟨v, hvw⟩) := by
          have h := hdeg_B'' ⟨v, hvw⟩
          dsimp only at h
          rcases hev with ⟨m, hm⟩
          split_ifs at h
          · exact ⟨m - 1, by omega⟩
          · exact ⟨m, by omega⟩
        exact hc₁''.2.2 ⟨v, hvw⟩ hd
  -- Step 4: Lift `L₂''` (`e₂''(a') = 0`, `e₂''(b') ∈ {0, 2}`) to `L₂` of `B` with `e₂(w) = 0`, `S₂ ⊆ S₂'' ∪ {a, b}`!
  let M₂ := L₂''.map (PathPiece.map f hf)
  obtain ⟨hM₂_pd, hM₂_notw, hM₂_u, hM₂_w, hM₂_end⟩ := hmap_B'' L₂'' hc₂''.1
  have hL₂_exists : ∃ L₂ : List (PathPiece B),
      IsCleanDecomp B L₂ ∧ endCount L₂ w = 0 ∧
      ∀ u : S, u ≠ a' → u ≠ b' → endCount L₂ u.val = endCount L₂'' u := by
    rcases hc₂''.2.2 b' hb'_ev with hb0 | hb2
    · -- Subcase A (`e₂''(b') = 0`): add `[a — b]` and `[a — w — b]`!
      let Qab : PathPiece B := ⟨a, b, Walk.cons hab Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), hab.ne⟩
      let Qawb : PathPiece B := ⟨a, b, Walk.cons hwa.symm (Walk.cons hwb Walk.nil),
        by rw [Walk.isPath_def]; simp [hwa.ne.symm, hab.ne, hwb.ne], hab.ne⟩
      have hQab_e : Qab.walk.toSubgraph.edgeSet = {s(a, b)} := by
        ext e; simp [Qab]
      have hQawb_e : Qawb.walk.toSubgraph.edgeSet = {s(a, w), s(b, w)} := by
        ext e; simp only [Qawb, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_swap (a := w) (b := b)]
      have hne_ab_aw : s(a, b) ≠ s(a, w) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hwb.ne.symm h2; exact hwa.ne.symm h1
      have hne_ab_bw : s(a, b) ≠ s(b, w) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hwa.ne.symm h1
      have hpd : PairwiseEdgeDisj (Qab :: Qawb :: M₂) := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hM₂_pd⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPm
          · rw [hQab_e, hQawb_e, Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hne_ab_aw, hne_ab_bw⟩
          · have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₂ :=
              fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
            refine Disjoint.mono_right hPsub ?_
            rw [hQab_e, hM₂_u, Set.disjoint_singleton_left]; simp
        · intro P hPm
          have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₂ :=
            fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
          refine Disjoint.mono_right hPsub ?_
          rw [hQawb_e, hM₂_u, Set.disjoint_insert_left, Set.disjoint_singleton_left]; simp
      have hu : edgeUnion (Qab :: Qawb :: M₂) = B.edgeSet := by
        rw [edgeUnion_cons, edgeUnion_cons, hQab_e, hQawb_e, hM₂_u]
        have hre : ({s(a, b)} : Set (Sym2 V)) ∪ ({s(a, w), s(b, w)} ∪ (B.edgeSet \ {s(a, b), s(a, w), s(b, w)})) =
            {s(a, b), s(a, w), s(b, w)} ∪ (B.edgeSet \ {s(a, b), s(a, w), s(b, w)}) := by
          ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | (rfl | rfl) | h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inr h
          · rintro ((rfl | rfl | rfl) | h)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr rfl))
            · exact Or.inr (Or.inr h)
        rw [hre, Set.union_sdiff_cancel]
        intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl; exact hab; exact hwa.symm; exact hwb.symm
      have hend : ∀ v : V, endCount (Qab :: Qawb :: M₂) v =
          endCount M₂ v + (if v = a ∨ v = b then 2 else 0) := by
        intro v; rw [endCount_cons, endCount_cons]; simp [Qab, Qawb]; split_ifs <;> omega
      refine ⟨Qab :: Qawb :: M₂, ⟨⟨hpd, hu⟩, ?_, ?_⟩, ?_, ?_⟩
      · intro v hodd
        have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
        have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hodd; exact absurd hodd (by decide)
        have hvb : v ≠ b := fun h => by rw [h, hb_deg4] at hodd; exact absurd hodd (by decide)
        rw [hend v, if_neg (by tauto), add_zero, hM₂_end ⟨v, hvw⟩]
        have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
          have h := hdeg_B'' ⟨v, hvw⟩
          rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
          exact h
        exact hc₂''.2.1 ⟨v, hvw⟩ (by rw [hd]; exact hodd)
      · intro v hev
        by_cases hvw : v = w
        · left; rw [hend v, hvw, hM₂_w, if_neg (by simp [hwa.ne, hwb.ne])]
        · by_cases hva : v = a
          · right; rw [hend v, hva, hM₂_end a', hL₂a', if_pos (Or.inl rfl)]
          · by_cases hvb : v = b
            · right; rw [hend v, hvb, hM₂_end b', hb0, if_pos (Or.inr rfl)]
            · rw [hend v, if_neg (by tauto), add_zero, hM₂_end ⟨v, hvw⟩]
              have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
                have h := hdeg_B'' ⟨v, hvw⟩
                rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
                exact h
              exact hc₂''.2.2 ⟨v, hvw⟩ (by rw [hd]; exact hev)
      · rw [hend w, hM₂_w, if_neg (by simp [hwa.ne, hwb.ne])]
      · intro u hua hub
        have hua' : u.val ≠ a := fun h => hua (Subtype.ext h)
        have hub' : u.val ≠ b := fun h => hub (Subtype.ext h)
        rw [hend u.val, hM₂_end u, if_neg (by tauto), add_zero]
    · -- Subcase B (`e₂''(b') = 2`): two distinct pieces `R₁'', R₂'' ∈ L₂''` end at `b'`, and at most
      -- ONE piece of `L₂''` contains `a'` (since `deg_{B''}(a') = 2` and `e₂''(a') = 0`), so WLOG
      -- `a' ∉ R''`, map `R''` to `R ∈ M₂` (avoiding `a` and `w`!), extend `R` by `b — w — a`, + `[a — b]`!
      obtain ⟨R₁'', R₂'', hR₁_L, hR₂_L, hR₁₂_ne, hR₁_b, hR₂_b⟩ :=
        exists_two_pieces_ending_at hc₂''.1.1 hb2
      have hex_good : ∃ R'' ∈ L₂'', (b' = R''.fst ∨ b' = R''.snd) ∧ a' ∉ R''.walk.support := by
        by_cases ha1 : a' ∉ R₁''.walk.support
        · exact ⟨R₁'', hR₁_L, hR₁_b, ha1⟩
        · push Not at ha1
          exact ⟨R₂'', hR₂_L, hR₂_b,
            at_most_one_piece_contains_deg2 hc₂''.1.1 hdeg_a'' hL₂a' hR₁_L hR₂_L hR₁₂_ne ha1⟩
      obtain ⟨R'', hR''_L, hR''_b, hR''_nota⟩ := hex_good
      have hpos_R : 0 < M₂.countP (fun P => decide ((b = P.fst ∨ b = P.snd) ∧ a ∉ P.walk.support)) := by
        rw [List.countP_pos_iff]
        refine ⟨PathPiece.map f hf R'', List.mem_map_of_mem hR''_L, decide_eq_true ⟨?_, ?_⟩⟩
        · rcases hR''_b with h | h
          · left; exact congrArg Subtype.val h
          · right; exact congrArg Subtype.val h
        · rw [PathPiece.map_support, List.mem_map]; rintro ⟨u, hu, hua⟩
          exact hR''_nota ((Subtype.ext hua : u = a') ▸ hu)
      obtain ⟨R, M₂_rest, hR_pred, hM₂r_sub, hR_M₂, hpd₂_fn, hu₂, _, hend₂⟩ := extract_piece M₂ _ hpos_R
      obtain ⟨hpd_M₂r, hdisj_R⟩ := hpd₂_fn hM₂_pd
      have hR_b : b = R.fst ∨ b = R.snd := (of_decide_eq_true hR_pred).1
      have hR_nota : a ∉ R.walk.support := (of_decide_eq_true hR_pred).2
      have hR_notw : w ∉ R.walk.support := hM₂_notw R hR_M₂
      obtain ⟨R', hR'_e, hR'_end⟩ :=
        extend_piece_two_edges R hR_b hwb.symm hwa hab.ne hR_notw hR_nota
      let Qab : PathPiece B := ⟨a, b, Walk.cons hab Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), hab.ne⟩
      have hQab_e : Qab.walk.toSubgraph.edgeSet = {s(a, b)} := by ext e; simp [Qab]
      have hne_ab_bw : s(a, b) ≠ s(b, w) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab.ne h1; exact hwa.ne.symm h1
      have hne_ab_wa : s(a, b) ≠ s(w, a) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hwa.ne.symm h1; exact hwb.ne.symm h2
      have hpd : PairwiseEdgeDisj (Qab :: R' :: M₂_rest) := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hpd_M₂r⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPm
          · rw [hQab_e, hR'_e, Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_insert_iff,
              not_or, not_or]
            refine ⟨hne_ab_bw, hne_ab_wa, fun hm => ?_⟩
            have : s(a, b) ∈ edgeUnion M₂ := by rw [hu₂]; exact Or.inl hm
            rw [hM₂_u] at this; simp at this
          · have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₂_rest :=
              fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
            have hMr : edgeUnion M₂_rest ⊆ edgeUnion M₂ := by rw [hu₂]; exact Set.subset_union_right
            refine Disjoint.mono_right (hPsub.trans hMr) ?_
            rw [hQab_e, hM₂_u, Set.disjoint_singleton_left]; simp
        · intro P hPm
          have hPsub : P.walk.toSubgraph.edgeSet ⊆ edgeUnion M₂_rest :=
            fun e he => Set.mem_iUnion₂.mpr ⟨P, hPm, he⟩
          have hMr : edgeUnion M₂_rest ⊆ edgeUnion M₂ := by rw [hu₂]; exact Set.subset_union_right
          refine Disjoint.mono_right hPsub ?_
          rw [hR'_e, Set.disjoint_insert_left, Set.disjoint_insert_left]
          refine ⟨fun hm => ?_, fun hm => ?_, hdisj_R⟩
          · have := hMr hm; rw [hM₂_u] at this; simp at this
          · have := hMr hm; rw [hM₂_u] at this; simp [Sym2.eq_swap (a := w) (b := a)] at this
      have hu : edgeUnion (Qab :: R' :: M₂_rest) = B.edgeSet := by
        rw [edgeUnion_cons, edgeUnion_cons, hQab_e, hR'_e]
        ext e
        have h1 : edgeUnion M₂ = B.edgeSet \ {s(a, b), s(a, w), s(b, w)} := hM₂_u
        rw [hu₂] at h1
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_swap (a := w) (b := a)]
        constructor
        · rintro (rfl | (rfl | rfl | hR) | hMr)
          · exact hab
          · exact hwb.symm
          · exact hwa.symm
          · exact (h1.subset (Or.inl hR)).1
          · exact (h1.subset (Or.inr hMr)).1
        · intro he
          by_cases he1 : e = s(a, b)
          · exact Or.inl he1
          · by_cases he2 : e = s(b, w)
            · exact Or.inr (Or.inl (Or.inl he2))
            · by_cases he3 : e = s(a, w)
              · exact Or.inr (Or.inl (Or.inr (Or.inl he3)))
              · have hm : e ∈ B.edgeSet \ {s(a, b), s(a, w), s(b, w)} := by
                  refine ⟨he, ?_⟩
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  exact ⟨he1, he3, he2⟩
                rw [← h1] at hm
                rcases hm with hR | hMr
                · exact Or.inr (Or.inl (Or.inr (Or.inr hR)))
                · exact Or.inr (Or.inr hMr)
      have hend : ∀ v : V, endCount (Qab :: R' :: M₂_rest) v =
          endCount M₂ v + (if v = a then 2 else 0) := by
        intro v
        rw [endCount_cons, endCount_cons]
        have h1 := hend₂ v
        have h2 := hR'_end v
        have hQab_v : (if v = Qab.fst ∨ v = Qab.snd then (1 : ℕ) else 0) =
            (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
          by_cases hva : v = a
          · subst hva; simp [Qab, hab.ne]
          · by_cases hvb : v = b
            · subst hvb; simp [Qab, hva]
            · simp [Qab, hva, hvb]
        rw [hQab_v]
        by_cases hva : v = a
        · rw [hva] at h1 h2 ⊢; simp only [↓reduceIte, hab.ne] at h1 h2 ⊢; omega
        · by_cases hvb : v = b
          · rw [hvb] at h1 h2 ⊢; simp only [↓reduceIte, hab.ne.symm] at h1 h2 ⊢; omega
          · simp only [hva, hvb, ↓reduceIte] at h1 h2 ⊢; omega
      refine ⟨Qab :: R' :: M₂_rest, ⟨⟨hpd, hu⟩, ?_, ?_⟩, ?_, ?_⟩
      · intro v hodd
        have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
        have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hodd; exact absurd hodd (by decide)
        have hvb : v ≠ b := fun h => by rw [h, hb_deg4] at hodd; exact absurd hodd (by decide)
        rw [hend v, if_neg hva, add_zero, hM₂_end ⟨v, hvw⟩]
        have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
          have h := hdeg_B'' ⟨v, hvw⟩
          rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
          exact h
        exact hc₂''.2.1 ⟨v, hvw⟩ (by rw [hd]; exact hodd)
      · intro v hev
        by_cases hvw : v = w
        · left; rw [hend v, hvw, hM₂_w, if_neg hwa.ne]
        · by_cases hva : v = a
          · right; rw [hend v, hva, hM₂_end a', hL₂a', if_pos rfl]
          · by_cases hvb : v = b
            · right; rw [hend v, hvb, hM₂_end b', hb2, if_neg hab.ne.symm]
            · rw [hend v, if_neg hva, add_zero, hM₂_end ⟨v, hvw⟩]
              have hd : B''.degree ⟨v, hvw⟩ = B.degree v := by
                have h := hdeg_B'' ⟨v, hvw⟩
                rw [if_neg (by rintro (h1 | h1); exact hva (congrArg Subtype.val h1); exact hvb (congrArg Subtype.val h1)), add_zero] at h
                exact h
              exact hc₂''.2.2 ⟨v, hvw⟩ (by rw [hd]; exact hev)
      · rw [hend w, hM₂_w, if_neg hwa.ne]
      · intro u hua hub
        have hua' : u.val ≠ a := fun h => hua (Subtype.ext h)
        rw [hend u.val, hM₂_end u, if_neg hua', add_zero]
  obtain ⟨L₂, hc₂, hL₂w, hL₂oth⟩ := hL₂_exists
  -- Step 5: Verify `Disjoint (evenSupport B L₁) (evenSupport B L₂)`!
  refine ⟨L₁, L₂, hc₁, hc₂, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_evenSupport] at hv1 hv2
  have hvw : v ≠ w := fun h => by rw [h, hL₂w] at hv2; omega
  have hva : v ≠ a := fun h => by
    rw [h, hL₁_end a, if_neg hwa.ne.symm, add_zero, hM₁_end a', hL₁a'] at hv1; omega
  have hvb : v ≠ b := fun h => by
    rw [h, hL₁_end b, if_neg hwb.ne.symm, add_zero, hM₁_end b', hL₁b'] at hv1; omega
  let v' : S := ⟨v, hvw⟩
  have hva' : v' ≠ a' := fun h => hva (congrArg Subtype.val h)
  have hvb' : v' ≠ b' := fun h => hvb (congrArg Subtype.val h)
  have hv'_ev : Even (B''.degree v') := by
    have h := hdeg_B'' v'
    rw [if_neg (by rintro (h1 | h1); exact hva' h1; exact hvb' h1), add_zero] at h
    rw [h]; exact hv1.1
  have h1' : v' ∈ evenSupport B'' L₁'' :=
    mem_evenSupport.mpr ⟨hv'_ev, by
      have := hv1.2; rw [hL₁_end v, if_neg hvw, add_zero, hM₁_end v'] at this; exact this⟩
  have h2' : v' ∈ evenSupport B'' L₂'' :=
    mem_evenSupport.mpr ⟨hv'_ev, by rw [← hL₂oth v' hva' hvb']; exact hv2.2⟩
  exact Finset.disjoint_left.mp hdisj'' h1' h2'

end Erdos583.C2FourRegTri244
