import C2H1Subcubic
import C5CleanPair

/-!
# Erdős Problem 583 — General `HasCleanPair` Structural Closures (Arbitrary `Δ`) (Coworker 2)

Proves (0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **`hasCleanPair_tri233_reduction` (ARBITRARY `Δ`):**
   Contracting ANY `{deg 2, deg 3, deg 3}` triangle `{w, a, b}` (`x ≠ y`) unconditionally lifts
   `HasCleanPair (contractTri233 B w a b x y) → HasCleanPair B`.
2. **`hasCleanPair_deg2_odd_even` (ARBITRARY `Δ` — kills ALL `{2, 3, 4}` triangles & ALL `{2, odd, even}`
   degree-2 vertices!):**
   For ANY degree-2 vertex `w` with one odd-degree neighbor `a` and one even-degree neighbor `b`
   (whether or not `B.Adj a b`!), **`HasCleanPair (B - w) → HasCleanPair B`** unconditionally!
3. **`hasCleanPair_cutVertex` (ARBITRARY `Δ`):**
   Complete cut-vertex gluing closure: if `G` is glued from `G₁ = G.induce S₁` and `G₂ = G.induce S₂`
   at a cut-vertex `c` (`S₁ ∩ S₂ = {c}`, `S₁ ∪ S₂ = univ`, no cross-edges), then
   **`HasCleanPair G₁ → HasCleanPair G₂ → HasCleanPair G`**!
4. **`hasCleanPair_of_two_connected_max_deg_le_three`:**
   Every 2-connected subcubic graph (`Δ(B) ≤ 3`) on `k ≥ 4` vertices satisfies **`HasCleanPair B`**
   (and hence **`PTreeStrong B`** — strengthening `C2H1Subcubic` by 1 full unit of `Ψ` slack!).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C1SeriesInline Erdos583.C3Deg2Inline Erdos583.C6AllOdd
open Erdos583.C2H1Subcubic Erdos583.C5CleanPair

namespace Erdos583.C2CleanLifts

/-! ## 1. General `{2, 3, 3}`-Triangle `HasCleanPair` Closure (Arbitrary `Δ`) -/

/-- **Unconditional `HasCleanPair` closure for ANY `{deg 2, deg 3, deg 3}`-triangle (arbitrary `Δ`):**
`HasCleanPair (contractTri233 B w a b x y) → HasCleanPair B`! -/
theorem hasCleanPair_tri233_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    {w a b x y : V} (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : B.Adj a b)
    (hax : B.Adj a x) (hby : B.Adj b y)
    (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hNw : ∀ z, B.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, B.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, B.Adj b z → z = w ∨ z = a ∨ z = y)
    [DecidableRel (contractTri233 B w a b x y hxw hyw).Adj]
    (hcp' : HasCleanPair (contractTri233 B w a b x y hxw hyw)) :
    HasCleanPair B := by
  classical
  let B' := contractTri233 B w a b x y hxw hyw
  let w' : TriVert a b := ⟨w, hwa.ne, hwb.ne⟩
  have hdeg_eq : ∀ u : TriVert a b, B'.degree u = B.degree u.val := by
    intro u
    convert degree_contractTri233 hwa hwb hab.ne hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb u
  have hdeg_w : B.degree w = 2 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hN : B.neighborFinset w = {a, b} := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNw z, fun h => h.elim (fun h => h ▸ hwa) (fun h => h ▸ hwb)⟩
    rw [hN, Finset.card_pair hab.ne]
  have hdeg_a : B.degree a = 3 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hN : B.neighborFinset a = {w, b, x} := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNa z, fun h => by
        rcases h with rfl | rfl | rfl; exact hwa.symm; exact hab; exact hax⟩
    rw [hN, Finset.card_insert_of_notMem (by simp [hwb.ne, hxw.symm]), Finset.card_pair hxb.symm]
  have hdeg_b : B.degree b = 3 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hN : B.neighborFinset b = {w, a, y} := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNb z, fun h => by
        rcases h with rfl | rfl | rfl; exact hwb.symm; exact hab.symm; exact hby⟩
    rw [hN, Finset.card_insert_of_notMem (by simp [hwa.ne, hyw.symm]), Finset.card_pair hya.symm]
  -- Lift any clean decomposition `L'` of `B'` preserving `endCount` on `TriVert a b` (including `w'`)!
  have hlift : ∀ L' : List (PathPiece B'), IsCleanDecomp B' L' →
      ∃ L : List (PathPiece B),
        IsCleanDecomp B L ∧
        ∀ z : TriVert a b, endCount L z.val = endCount L' z := by
    intro L' hc'
    have hstep : ∃ L : List (PathPiece B),
        IsPathListDecomp B L ∧
        endCount L a = 1 ∧ endCount L b = 1 ∧
        ∀ z : TriVert a b, endCount L z.val = endCount L' z := by
      rcases endCount_w_eq_zero_or_two hwa.ne hwb.ne hxy hxa hxb hya hyb hc'.1 with hew0 | hew2
      · obtain ⟨L, hDec, _, hea, heb, hew, hoth⟩ :=
          liftTri233_A hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hc'.1
        refine ⟨L, hDec, hea, heb, fun z => ?_⟩
        by_cases hzw : z = w'
        · subst hzw; rw [hew, hew0]
        · exact hoth z hzw
      · obtain ⟨L, hDec, hea, heb, hew, hoth⟩ :=
          liftTri233_B hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hc'.1
        refine ⟨L, hDec, hea, heb, fun z => ?_⟩
        by_cases hzw : z = w'
        · subst hzw; rw [hew, hew2]
        · exact hoth z hzw
    obtain ⟨L, hDec, hea, heb, hall⟩ := hstep
    refine ⟨L, ⟨hDec, ?_, ?_⟩, hall⟩
    · intro v hodd
      by_cases hva : v = a
      · rwa [hva]
      · by_cases hvb : v = b
        · rwa [hvb]
        · rw [hall ⟨v, hva, hvb⟩]
          exact hc'.2.1 ⟨v, hva, hvb⟩ (by rwa [hdeg_eq])
    · intro v hev
      have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hev; exact absurd hev (by decide)
      have hvb : v ≠ b := fun h => by rw [h, hdeg_b] at hev; exact absurd hev (by decide)
      rw [hall ⟨v, hva, hvb⟩]
      exact hc'.2.2 ⟨v, hva, hvb⟩ (by rwa [hdeg_eq])
  obtain ⟨L₁', L₂', hc₁', hc₂', hdisj'⟩ := hcp'
  obtain ⟨L₁, hc₁, hall₁⟩ := hlift L₁' hc₁'
  obtain ⟨L₂, hc₂, hall₂⟩ := hlift L₂' hc₂'
  refine ⟨L₁, L₂, hc₁, hc₂, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_evenSupport] at hv₁ hv₂
  have hva : v ≠ a := fun h => by rw [h, hdeg_a] at hv₁; exact absurd hv₁.1 (by decide)
  have hvb : v ≠ b := fun h => by rw [h, hdeg_b] at hv₁; exact absurd hv₁.1 (by decide)
  let v' : TriVert a b := ⟨v, hva, hvb⟩
  have h1 : v' ∈ evenSupport B' L₁' := mem_evenSupport.mpr ⟨by rw [hdeg_eq]; exact hv₁.1, by rw [← hall₁ v']; exact hv₁.2⟩
  have h2 : v' ∈ evenSupport B' L₂' := mem_evenSupport.mpr ⟨by rw [hdeg_eq]; exact hv₂.1, by rw [← hall₂ v']; exact hv₂.2⟩
  exact Finset.disjoint_left.mp hdisj' h1 h2

/-! ## 2. General `{2, odd, even}` Degree-2 Vertex `HasCleanPair` Closure (Arbitrary `Δ`) -/

/-- Helper: extend a `PathPiece G` at endpoint `a` by an edge `(a, w)` where `w ∉ Q.walk.support`,
tracking exact endpoints and edge set! -/
private lemma extend_piece_at_fresh {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {a w : V} (ha : a = Q.fst ∨ a = Q.snd)
    (haw : G.Adj a w) (hw_not : w ∉ Q.walk.support) :
    ∃ Q' : PathPiece G,
      Q'.walk.toSubgraph.edgeSet = insert s(a, w) Q.walk.toSubgraph.edgeSet ∧
      ∀ v : V, (if v = Q'.fst ∨ v = Q'.snd then (1 : ℕ) else 0) + (if v = a then 1 else 0) =
        (if v = Q.fst ∨ v = Q.snd then 1 else 0) + (if v = w then 1 else 0) := by
  obtain ⟨Q₁, hQ₁_snd, hQ₁_edge, hQ₁_supp⟩ := orient_snd Q a ha
  have hw_not1 : w ∉ Q₁.walk.support := by rwa [hQ₁_supp.1]
  have hQ₁_path : (Q₁.walk.concat (hQ₁_snd.symm ▸ haw)).IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_concat, List.nodup_append]
    refine ⟨Q₁.isPath.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact hw_not1 hx
  have hne : Q₁.fst ≠ w := fun h => hw_not1 (h ▸ Walk.start_mem_support Q₁.walk)
  have hQ₁_ne_a : Q₁.fst ≠ a := hQ₁_snd ▸ Q₁.ne_ends
  let Q' : PathPiece G := ⟨Q₁.fst, w, Q₁.walk.concat (hQ₁_snd.symm ▸ haw), hQ₁_path, hne⟩
  refine ⟨Q', ?_, ?_⟩
  · ext e
    simp only [Q', Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    rw [← Walk.mem_edges_toSubgraph Q₁.walk, hQ₁_edge, Walk.mem_edges_toSubgraph, hQ₁_snd]
    tauto
  · intro v
    have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = Q₁.fst ∨ v = a) := by
      rw [← hQ₁_supp.2 v, hQ₁_snd]
    simp only [Q', hiff]
    by_cases hvf : v = Q₁.fst
    · subst hvf; simp [hne, hQ₁_ne_a]
    · by_cases hva : v = a
      · subst hva; simp [hvf, haw.ne]
      · by_cases hvw : v = w
        · subst hvw; simp [hvf, hva]
        · simp [hvf, hva, hvw]

/-- Degree relation between `G.induce {x | x ≠ w}` and `G`. -/
private lemma degree_delVert_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    [DecidableRel (G.induce ({x : V | x ≠ w})).Adj]
    (u : {x : V // x ≠ w}) :
    (G.induce ({x : V | x ≠ w})).degree u + (if G.Adj w u.val then 1 else 0) = G.degree u.val := by
  let G' := G.induce ({x : V | x ≠ w})
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have himg : ((G'.neighborFinset u).image Subtype.val).card = (G'.neighborFinset u).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  rw [← himg]
  by_cases hwu : G.Adj w u.val
  · simp only [hwu, ↓reduceIte]
    have hnot : w ∉ (G'.neighborFinset u).image Subtype.val := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro z _ hzw; exact z.property hzw
    rw [← Finset.card_insert_of_notMem hnot]
    congr 1; ext z
    simp only [Finset.mem_insert, Finset.mem_image, mem_neighborFinset]
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩); exact hwu.symm; exact hv
    · intro huz
      by_cases hzw : z = w
      · exact Or.inl hzw
      · exact Or.inr ⟨⟨z, hzw⟩, huz, rfl⟩
  · simp only [hwu, ↓reduceIte, add_zero]
    congr 1; ext z
    simp only [Finset.mem_image, mem_neighborFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro huz
      have hzw : z ≠ w := fun h => hwu (h ▸ huz.symm)
      exact ⟨⟨z, hzw⟩, huz, rfl⟩

/-- **Unconditional `HasCleanPair` Closure for ANY `{2, odd, even}` Degree-2 Vertex (Arbitrary `Δ`!):**
If `w` has degree 2 in `B` with neighbors `a, b` where `Odd (B.degree a)` and `Even (B.degree b)`
(whether or not `B.Adj a b` — in particular killing ALL `{2, 3, 4}` triangles in `Δ ≤ 4` and ALL
`{2, odd, even}` vertices in ANY `Δ`!), then:
**`HasCleanPair (B - w) → HasCleanPair B`**! -/
theorem hasCleanPair_deg2_odd_even {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    {w a b : V} (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : a ≠ b)
    (hNw : ∀ z, B.Adj w z → z = a ∨ z = b)
    (ha_odd : Odd (B.degree a)) (hb_even : Even (B.degree b))
    [DecidableRel (B.induce ({x : V | x ≠ w})).Adj]
    (hcp' : HasCleanPair (B.induce ({x : V | x ≠ w}))) :
    HasCleanPair B := by
  classical
  let S : Set V := {x : V | x ≠ w}
  let B' := B.induce S
  let f : B' →g B := indHom B S
  have hf : Function.Injective f := indHom_injective B S
  let a' : S := ⟨a, hwa.ne.symm⟩
  let b' : S := ⟨b, hwb.ne.symm⟩
  have hdeg_w : B.degree w = 2 := by
    rw [← B.card_neighborFinset_eq_degree]
    have hN : B.neighborFinset w = {a, b} := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hNw z, fun h => h.elim (fun h => h ▸ hwa) (fun h => h ▸ hwb)⟩
    rw [hN, Finset.card_pair hab]
  have hdeg_a' : B'.degree a' + 1 = B.degree a := by
    have h := degree_delVert_eq B w a'
    simpa [a', hwa] using h
  have hdeg_b' : B'.degree b' + 1 = B.degree b := by
    have h := degree_delVert_eq B w b'
    simpa [b', hwb] using h
  have hdeg_other : ∀ u : S, u ≠ a' → u ≠ b' → B'.degree u = B.degree u.val := by
    intro u hua hub
    have hnot : ¬B.Adj w u.val := by
      intro hadj
      rcases hNw u.val hadj with h | h
      · exact hua (Subtype.ext h)
      · exact hub (Subtype.ext h)
    have h := degree_delVert_eq B w u
    simpa [hnot] using h
  have ha'_even : Even (B'.degree a') := by
    rcases ha_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hb'_odd : Odd (B'.degree b') := by
    rcases hb_even with ⟨m, hm⟩
    have hpos : 1 ≤ B.degree b := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset B b w).mpr hwb.symm⟩
    exact ⟨m - 1, by omega⟩
  -- Helper: map a decomposition `L'` of `B'` into `B` (covering `B.edgeSet \ {s(w,a), s(w,b)}`, avoiding `w`)
  have hmap_props : ∀ L' : List (PathPiece B'), IsPathListDecomp B' L' →
      let M : List (PathPiece B) := L'.map (PathPiece.map f hf)
      PairwiseEdgeDisj M ∧
      (∀ P ∈ M, w ∉ P.walk.support) ∧
      edgeUnion M = B.edgeSet \ {s(w, a), s(w, b)} ∧
      endCount M w = 0 ∧
      (∀ u : S, endCount M u.val = endCount L' u) := by
    intro L' hDec' M
    have hnotw : ∀ P ∈ M, w ∉ P.walk.support := by
      intro P hP hwm
      rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
      rw [PathPiece.map_support, List.mem_map] at hwm
      rcases hwm with ⟨u, _, huw⟩
      exact u.property huw
    have hunion : edgeUnion M = B.edgeSet \ {s(w, a), s(w, b)} := by
      rw [edgeUnion_map, hDec'.2]
      ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_image, Set.mem_sdiff, SimpleGraph.mem_edgeSet, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨e0, he0, heq⟩
        induction e0 using Sym2.ind with | _ r s =>
        simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        have hpq : B.Adj p q := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he0; exact he0.symm
        have hpw : p ≠ w := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact r.property; exact s.property
        have hqw : q ≠ w := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact s.property; exact r.property
        refine ⟨hpq, ?_, ?_⟩
        · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hpw h1; exact hqw h2
        · intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hpw h1; exact hqw h2
      · rintro ⟨hpq, hne1, hne2⟩
        have hpw : p ≠ w := by
          intro h; subst h
          rcases hNw q hpq with rfl | rfl
          · exact hne1 rfl
          · exact hne2 rfl
        have hqw : q ≠ w := by
          intro h; subst h
          rcases hNw p hpq.symm with rfl | rfl
          · exact hne1 Sym2.eq_swap
          · exact hne2 Sym2.eq_swap
        exact ⟨s(⟨p, hpw⟩, ⟨q, hqw⟩), hpq, rfl⟩
    have hmw0 : endCount M w = 0 :=
      endCount_map_of_notMem_range f hf L' (by rintro ⟨u, hu⟩; exact u.property hu)
    have hmu : ∀ u : S, endCount M u.val = endCount L' u :=
      fun u => endCount_map_apply f hf L' u
    exact ⟨hDec'.1.map f hf, hnotw, hunion, hmw0, hmu⟩
  -- Helper: Lift 1 (from `L'` clean with `endCount L' a' = 0`): add `[a — w — b]`!
  -- Result: `e_a = 1, e_b = 2, e_w = 0`, all other `endCount`s unchanged!
  have hlift1 : ∀ L' : List (PathPiece B'), IsCleanDecomp B' L' → endCount L' a' = 0 →
      ∃ L : List (PathPiece B),
        IsCleanDecomp B L ∧
        endCount L a = 1 ∧ endCount L b = 2 ∧ endCount L w = 0 ∧
        ∀ u : S, u ≠ a' → u ≠ b' → endCount L u.val = endCount L' u := by
    intro L' hc' hea0
    have heb1 : endCount L' b' = 1 := hc'.2.1 b' hb'_odd
    let M : List (PathPiece B) := L'.map (PathPiece.map f hf)
    obtain ⟨hM_pd, _, hM_u, hM_w, hM_end⟩ := hmap_props L' hc'.1
    let Qawb : PathPiece B := ⟨a, b, Walk.cons hwa.symm (Walk.cons hwb Walk.nil),
      by rw [Walk.isPath_def]; simp [hwa.ne.symm, hab, hwb.ne], hab⟩
    have hQ_e : Qawb.walk.toSubgraph.edgeSet = {s(w, a), s(w, b)} := by
      ext e
      simp only [Qawb, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := a) (b := w)]
    have hpd : PairwiseEdgeDisj (Qawb :: M) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, hM_pd⟩
      have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion M := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
      refine Disjoint.mono_right hQsub ?_
      rw [hQ_e, hM_u]
      exact disjoint_sdiff_self_right
    have hu : edgeUnion (Qawb :: M) = B.edgeSet := by
      rw [edgeUnion_cons, hQ_e, hM_u, Set.union_sdiff_cancel]
      intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl; exact hwa; exact hwb
    have hea : endCount (Qawb :: M) a = 1 := by
      rw [endCount_cons, hM_end a', hea0]; simp [Qawb]
    have heb : endCount (Qawb :: M) b = 2 := by
      rw [endCount_cons, hM_end b', heb1]; simp [Qawb]
    have hew : endCount (Qawb :: M) w = 0 := by
      rw [endCount_cons, hM_w]; simp [Qawb, hwa.ne, hwb.ne]
    have hoth : ∀ u : S, u ≠ a' → u ≠ b' → endCount (Qawb :: M) u.val = endCount L' u := by
      intro u hua hub
      have hua' : u.val ≠ a := fun h => hua (Subtype.ext h)
      have hub' : u.val ≠ b := fun h => hub (Subtype.ext h)
      rw [endCount_cons, hM_end u]; simp [Qawb, hua', hub']
    refine ⟨Qawb :: M, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hea, heb, hew, hoth⟩
    · intro v hodd
      have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
      by_cases hva : v = a
      · rwa [hva]
      · have hvb : v ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd) hb_even
        rw [hoth ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]
        exact hc'.2.1 ⟨v, hvw⟩ (by rw [hdeg_other ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]; exact hodd)
    · intro v hev
      by_cases hvw : v = w
      · left; rwa [hvw]
      · by_cases hvb : v = b
        · right; rwa [hvb]
        · have hva : v ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr ha_odd) hev
          rw [hoth ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]
          exact hc'.2.2 ⟨v, hvw⟩ (by rw [hdeg_other ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]; exact hev)
  -- Helper: Lift 2 (from ANY `L'` clean, regardless of `endCount L' a' ∈ {0, 2}`!):
  -- Result: `e_a = 1, e_b = 0, e_w = 2`, all other `endCount`s unchanged!
  have hlift2 : ∀ L' : List (PathPiece B'), IsCleanDecomp B' L' →
      ∃ L : List (PathPiece B),
        IsCleanDecomp B L ∧
        endCount L a = 1 ∧ endCount L b = 0 ∧ endCount L w = 2 ∧
        ∀ u : S, u ≠ a' → u ≠ b' → endCount L u.val = endCount L' u := by
    intro L' hc'
    have heb1 : endCount L' b' = 1 := hc'.2.1 b' hb'_odd
    let M : List (PathPiece B) := L'.map (PathPiece.map f hf)
    obtain ⟨hM_pd, hM_notw, hM_u, hM_w, hM_end⟩ := hmap_props L' hc'.1
    -- Extract the unique path `Qb ∈ M` ending at `b`
    have hpos_b : 0 < M.countP (fun P => decide (b = P.fst ∨ b = P.snd)) := by
      have : endCount M b = 1 := by rw [hM_end b', heb1]
      unfold endCount at this; omega
    obtain ⟨Qb, M1, hQb_b, hM1_sub, hQb_M, hpd1_fn, hu1, _, hend1⟩ := extract_piece M _ hpos_b
    obtain ⟨hpd_M1, hdisj_Qb⟩ := hpd1_fn hM_pd
    obtain ⟨Qb', hQb'_e, hQb'_end⟩ :=
      extend_piece_at_fresh Qb (of_decide_eq_true hQb_b) hwb.symm (hM_notw Qb hQb_M)
    rcases hc'.2.2 a' ha'_even with hea0 | hea2
    · -- Subcase 2a (`e'(a') = 0`): extend `Qb` by `b — w` AND add 1-edge path `[a — w]`!
      let Qaw : PathPiece B := ⟨a, w, Walk.cons hwa.symm Walk.nil,
        by rw [Walk.isPath_def]; simp [hwa.ne.symm], hwa.ne.symm⟩
      have hQaw_e : Qaw.walk.toSubgraph.edgeSet = {s(w, a)} := by
        ext e; simp [Qaw, Sym2.eq_swap (a := a) (b := w)]
      have hwa_not_M : s(w, a) ∉ edgeUnion M := by rw [hM_u]; simp
      have hwb_not_M : s(w, b) ∉ edgeUnion M := by rw [hM_u]; simp
      have hne_wab : s(w, a) ≠ s(w, b) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hab h2; exact hwb.ne h1
      have hpd : PairwiseEdgeDisj (Qaw :: Qb' :: M1) := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hpd_M1⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQM1
          · rw [hQaw_e, hQb'_e, Set.disjoint_singleton_left, Set.mem_insert_iff, not_or]
            refine ⟨by rw [Sym2.eq_swap (a := b) (b := w)]; exact hne_wab, ?_⟩
            intro hm; exact hwa_not_M (by rw [hu1]; exact Or.inl hm)
          · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion M1 := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQM1, he⟩
            refine Disjoint.mono_right hQsub ?_
            rw [hQaw_e, Set.disjoint_singleton_left]
            intro hm; exact hwa_not_M (by rw [hu1]; exact Or.inr hm)
        · intro Q hQM1
          have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion M1 := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQM1, he⟩
          refine Disjoint.mono_right hQsub ?_
          rw [hQb'_e, Set.disjoint_insert_left]
          refine ⟨fun hm => hwb_not_M (by rw [hu1, Sym2.eq_swap]; exact Or.inr hm), hdisj_Qb⟩
      have hu : edgeUnion (Qaw :: Qb' :: M1) = B.edgeSet := by
        rw [edgeUnion_cons, edgeUnion_cons, hQaw_e, hQb'_e]
        ext e
        have h1 : edgeUnion M = B.edgeSet \ {s(w, a), s(w, b)} := hM_u
        rw [hu1] at h1
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | (rfl | hQb) | hM1)
          · exact hwa
          · exact hwb.symm
          · exact (h1.subset (Or.inl hQb)).1
          · exact (h1.subset (Or.inr hM1)).1
        · intro he
          by_cases he1 : e = s(w, a)
          · exact Or.inl he1
          · by_cases he2 : e = s(b, w)
            · exact Or.inr (Or.inl (Or.inl he2))
            · have hm : e ∈ B.edgeSet \ {s(w, a), s(w, b)} := by
                refine ⟨he, ?_⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨he1, fun h => he2 (h.trans Sym2.eq_swap)⟩
              rw [← h1] at hm
              rcases hm with hQb | hM1
              · exact Or.inr (Or.inl (Or.inr hQb))
              · exact Or.inr (Or.inr hM1)
      have hend_all : ∀ v : V,
          endCount (Qaw :: Qb' :: M1) v + (if v = b then 1 else 0) =
            endCount M v + (if v = a then 1 else 0) + (if v = w then 2 else 0) := by
        intro v
        rw [endCount_cons, endCount_cons]
        have h1 := hend1 v
        have h2 := hQb'_end v
        have hQaw : (if v = Qaw.fst ∨ v = Qaw.snd then (1 : ℕ) else 0) =
            (if v = a then 1 else 0) + (if v = w then 1 else 0) := by
          by_cases hva : v = a
          · subst hva; simp [Qaw, hwa.ne.symm]
          · by_cases hvw : v = w
            · subst hvw; simp [Qaw, hva]
            · simp [Qaw, hva, hvw]
        rw [hQaw]
        split_ifs at h1 h2 ⊢ <;> omega
      have hea : endCount (Qaw :: Qb' :: M1) a = 1 := by
        have := hend_all a; rw [hM_end a', hea0] at this; simp [hab, hwa.ne.symm] at this; omega
      have heb : endCount (Qaw :: Qb' :: M1) b = 0 := by
        have := hend_all b; rw [hM_end b', heb1] at this; simp [hab.symm, hwb.ne.symm] at this; omega
      have hew : endCount (Qaw :: Qb' :: M1) w = 2 := by
        have := hend_all w; rw [hM_w] at this; simp [hwa.ne, hwb.ne] at this; omega
      have hoth : ∀ u : S, u ≠ a' → u ≠ b' → endCount (Qaw :: Qb' :: M1) u.val = endCount L' u := by
        intro u hua hub
        have hua' : u.val ≠ a := fun h => hua (Subtype.ext h)
        have hub' : u.val ≠ b := fun h => hub (Subtype.ext h)
        have huw : u.val ≠ w := u.property
        have := hend_all u.val; rw [hM_end u] at this; simp [hua', hub', huw] at this; exact this
      refine ⟨Qaw :: Qb' :: M1, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hea, heb, hew, hoth⟩
      · intro v hodd
        have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
        by_cases hva : v = a
        · rwa [hva]
        · have hvb : v ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd) hb_even
          rw [hoth ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]
          exact hc'.2.1 ⟨v, hvw⟩ (by rw [hdeg_other ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]; exact hodd)
      · intro v hev
        by_cases hvw : v = w
        · right; rwa [hvw]
        · by_cases hvb : v = b
          · left; rwa [hvb]
          · have hva : v ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr ha_odd) hev
            rw [hoth ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]
            exact hc'.2.2 ⟨v, hvw⟩ (by rw [hdeg_other ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]; exact hev)
    · -- Subcase 2b (`e'(a') = 2`): since `endCount M a = 2`, `endCount M1 a ≥ 1`!
      -- Extract `Qa ∈ M1` ending at `a` (guaranteed distinct from `Qb`!), extend BOTH `Qa` and `Qb` to `w`!
      have hpos_a : 0 < M1.countP (fun P => decide (a = P.fst ∨ a = P.snd)) := by
        have h1 := hend1 a
        rw [hM_end a', hea2] at h1
        change 0 < endCount M1 a
        split_ifs at h1 <;> omega
      obtain ⟨Qa, M2, hQa_a, hM2_sub, hQa_M1, hpd2_fn, hu2, _, hend2⟩ := extract_piece M1 _ hpos_a
      obtain ⟨hpd_M2, hdisj_Qa⟩ := hpd2_fn hpd_M1
      obtain ⟨Qa', hQa'_e, hQa'_end⟩ :=
        extend_piece_at_fresh Qa (of_decide_eq_true hQa_a) hwa.symm (hM_notw Qa (hM1_sub Qa hQa_M1))
      have hwa_not_M : s(w, a) ∉ edgeUnion M := by rw [hM_u]; simp
      have hwb_not_M : s(w, b) ∉ edgeUnion M := by rw [hM_u]; simp
      have hne_wab : s(a, w) ≠ s(b, w) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab h1; exact hwa.ne h1.symm
      have hdisj_Qa_Qb : Disjoint Qa.walk.toSubgraph.edgeSet Qb.walk.toSubgraph.edgeSet :=
        (hdisj_Qb.mono_right (by rw [hu2]; exact Set.subset_union_left)).symm
      have hdisj_Qb_M2 : Disjoint Qb.walk.toSubgraph.edgeSet (edgeUnion M2) :=
        hdisj_Qb.mono_right (by rw [hu2]; exact Set.subset_union_right)
      have hpd : PairwiseEdgeDisj (Qa' :: Qb' :: M2) := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hpd_M2⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQM2
          · rw [hQa'_e, hQb'_e, Set.disjoint_insert_left, Set.disjoint_insert_right]
            refine ⟨?_, ?_, hdisj_Qa_Qb⟩
            · rw [Set.mem_insert_iff, not_or]
              exact ⟨hne_wab, fun hm => hwa_not_M (by rw [hu1, Sym2.eq_swap]; exact Or.inl hm)⟩
            · exact fun hm => hwb_not_M (by rw [hu1, hu2, Sym2.eq_swap]; exact Or.inr (Or.inl hm))
          · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion M2 := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQM2, he⟩
            refine Disjoint.mono_right hQsub ?_
            rw [hQa'_e, Set.disjoint_insert_left]
            exact ⟨fun hm => hwa_not_M (by rw [hu1, hu2, Sym2.eq_swap]; exact Or.inr (Or.inr hm)), hdisj_Qa⟩
        · intro Q hQM2
          have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion M2 := fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQM2, he⟩
          refine Disjoint.mono_right hQsub ?_
          rw [hQb'_e, Set.disjoint_insert_left]
          exact ⟨fun hm => hwb_not_M (by rw [hu1, hu2, Sym2.eq_swap]; exact Or.inr (Or.inr hm)), hdisj_Qb_M2⟩
      have hu : edgeUnion (Qa' :: Qb' :: M2) = B.edgeSet := by
        rw [edgeUnion_cons, edgeUnion_cons, hQa'_e, hQb'_e]
        ext e
        have h1 : edgeUnion M = B.edgeSet \ {s(w, a), s(w, b)} := hM_u
        rw [hu1, hu2] at h1
        simp only [Set.mem_union, Set.mem_insert_iff]
        constructor
        · rintro ((rfl | hQa) | (rfl | hQb) | hM2)
          · exact hwa.symm
          · exact (h1.subset (Or.inr (Or.inl hQa))).1
          · exact hwb.symm
          · exact (h1.subset (Or.inl hQb)).1
          · exact (h1.subset (Or.inr (Or.inr hM2))).1
        · intro he
          by_cases he1 : e = s(a, w)
          · exact Or.inl (Or.inl he1)
          · by_cases he2 : e = s(b, w)
            · exact Or.inr (Or.inl (Or.inl he2))
            · have hm : e ∈ B.edgeSet \ {s(w, a), s(w, b)} := by
                refine ⟨he, ?_⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨fun h => he1 (h.trans Sym2.eq_swap), fun h => he2 (h.trans Sym2.eq_swap)⟩
              rw [← h1] at hm
              rcases hm with hQb | hQa | hM2
              · exact Or.inr (Or.inl (Or.inr hQb))
              · exact Or.inl (Or.inr hQa)
              · exact Or.inr (Or.inr hM2)
      have hend_all : ∀ v : V,
          endCount (Qa' :: Qb' :: M2) v + (if v = a then 1 else 0) + (if v = b then 1 else 0) =
            endCount M v + (if v = w then 2 else 0) := by
        intro v
        rw [endCount_cons, endCount_cons]
        have h1 := hend1 v
        have h2 := hend2 v
        have h3 := hQa'_end v
        have h4 := hQb'_end v
        split_ifs at h1 h2 h3 h4 ⊢ <;> omega
      have hea : endCount (Qa' :: Qb' :: M2) a = 1 := by
        have := hend_all a; rw [hM_end a', hea2] at this; simp [hab, hwa.ne.symm] at this; omega
      have heb : endCount (Qa' :: Qb' :: M2) b = 0 := by
        have := hend_all b; rw [hM_end b', heb1] at this; simp [hab.symm, hwb.ne.symm] at this; omega
      have hew : endCount (Qa' :: Qb' :: M2) w = 2 := by
        have := hend_all w; rw [hM_w] at this; simp [hwa.ne, hwb.ne] at this; omega
      have hoth : ∀ u : S, u ≠ a' → u ≠ b' → endCount (Qa' :: Qb' :: M2) u.val = endCount L' u := by
        intro u hua hub
        have hua' : u.val ≠ a := fun h => hua (Subtype.ext h)
        have hub' : u.val ≠ b := fun h => hub (Subtype.ext h)
        have huw : u.val ≠ w := u.property
        have := hend_all u.val; rw [hM_end u] at this; simp [hua', hub', huw] at this; exact this
      refine ⟨Qa' :: Qb' :: M2, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hea, heb, hew, hoth⟩
      · intro v hodd
        have hvw : v ≠ w := fun h => by rw [h, hdeg_w] at hodd; exact absurd hodd (by decide)
        by_cases hva : v = a
        · rwa [hva]
        · have hvb : v ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd) hb_even
          rw [hoth ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]
          exact hc'.2.1 ⟨v, hvw⟩ (by rw [hdeg_other ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]; exact hodd)
      · intro v hev
        by_cases hvw : v = w
        · right; rwa [hvw]
        · by_cases hvb : v = b
          · left; rwa [hvb]
          · have hva : v ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr ha_odd) hev
            rw [hoth ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]
            exact hc'.2.2 ⟨v, hvw⟩ (by rw [hdeg_other ⟨v, hvw⟩ (fun h => hva (congrArg Subtype.val h)) (fun h => hvb (congrArg Subtype.val h))]; exact hev)
  -- Assemble the clean pair `(L₁, L₂)` for `B` from `(L₁', L₂')` of `B'`!
  obtain ⟨L₁', L₂', hc₁', hc₂', hdisj'⟩ := hcp'
  -- Since `evenSupport B' L₁'` and `evenSupport B' L₂'` are disjoint, WLOG `endCount L₁' a' = 0`!
  have hwlog : ∃ M₁' M₂' : List (PathPiece B'),
      IsCleanDecomp B' M₁' ∧ IsCleanDecomp B' M₂' ∧
      Disjoint (evenSupport B' M₁') (evenSupport B' M₂') ∧
      endCount M₁' a' = 0 := by
    rcases hc₁'.2.2 a' ha'_even with h0 | h2
    · exact ⟨L₁', L₂', hc₁', hc₂', hdisj', h0⟩
    · rcases hc₂'.2.2 a' ha'_even with h0' | h2'
      · exact ⟨L₂', L₁', hc₂', hc₁', hdisj'.symm, h0'⟩
      · exfalso
        exact Finset.disjoint_left.mp hdisj'
          (mem_evenSupport.mpr ⟨ha'_even, h2⟩) (mem_evenSupport.mpr ⟨ha'_even, h2'⟩)
  obtain ⟨M₁', M₂', hM₁', hM₂', hdisjM, ha'0⟩ := hwlog
  obtain ⟨L₁, hc₁, _, _, hew₁, hoth₁⟩ := hlift1 M₁' hM₁' ha'0
  obtain ⟨L₂, hc₂, _, heb₂, _, hoth₂⟩ := hlift2 M₂' hM₂'
  refine ⟨L₁, L₂, hc₁, hc₂, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_evenSupport] at hv₁ hv₂
  have hvw : v ≠ w := fun h => by rw [h, hew₁] at hv₁; omega
  have hvb : v ≠ b := fun h => by rw [h, heb₂] at hv₂; omega
  have hva : v ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr ha_odd) hv₁.1
  let v' : S := ⟨v, hvw⟩
  have hva' : v' ≠ a' := fun h => hva (congrArg Subtype.val h)
  have hvb' : v' ≠ b' := fun h => hvb (congrArg Subtype.val h)
  have hv'_ev : Even (B'.degree v') := by rw [hdeg_other v' hva' hvb']; exact hv₁.1
  have h1 : v' ∈ evenSupport B' M₁' := mem_evenSupport.mpr ⟨hv'_ev, by rw [← hoth₁ v' hva' hvb']; exact hv₁.2⟩
  have h2 : v' ∈ evenSupport B' M₂' := mem_evenSupport.mpr ⟨hv'_ev, by rw [← hoth₂ v' hva' hvb']; exact hv₂.2⟩
  exact Finset.disjoint_left.mp hdisjM h1 h2

/-! ## 3. Complete Cut-Vertex Closure of `HasCleanPair` (Arbitrary `Δ`) -/

/-- **Complete Cut-Vertex Gluing Closure of `HasCleanPair` (Arbitrary `Δ`!):**
If `G` is glued from `G₁ = G.induce S₁` and `G₂ = G.induce S₂` at a cut-vertex `c`
(`S₁ ∪ S₂ = Set.univ`, `S₁ ∩ S₂ = {c}`, and no edges between `S₁ \ {c}` and `S₂ \ {c}`), then
**`HasCleanPair G₁ → HasCleanPair G₂ → HasCleanPair G`**! -/
theorem hasCleanPair_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S₁ S₂ : Set V) [Fintype S₁] [Fintype S₂] (c : V)
    (hc₁ : c ∈ S₁) (hc₂ : c ∈ S₂)
    (hcov : ∀ v : V, v ∈ S₁ ∨ v ∈ S₂)
    (hinter : ∀ v : V, v ∈ S₁ → v ∈ S₂ → v = c)
    (hno_cross : ∀ u v : V, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    [DecidableRel (G.induce S₁).Adj] [DecidableRel (G.induce S₂).Adj]
    (hcp₁ : HasCleanPair (G.induce S₁)) (hcp₂ : HasCleanPair (G.induce S₂)) :
    HasCleanPair G := by
  classical
  let G₁ := G.induce S₁
  let G₂ := G.induce S₂
  let f₁ : G₁ →g G := indHom G S₁
  let f₂ : G₂ →g G := indHom G S₂
  have hf₁ : Function.Injective f₁ := indHom_injective G S₁
  have hf₂ : Function.Injective f₂ := indHom_injective G S₂
  let c₁ : S₁ := ⟨c, hc₁⟩
  let c₂ : S₂ := ⟨c, hc₂⟩
  -- Degree relations at `c` and non-`c` vertices
  have hdeg_c : G.degree c = G₁.degree c₁ + G₂.degree c₂ := by
    rw [← G.card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree,
      ← G₂.card_neighborFinset_eq_degree]
    have hdisj : Disjoint ((G₁.neighborFinset c₁).image Subtype.val)
        ((G₂.neighborFinset c₂).image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨u1, hu1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨u2, hu2, heq⟩
      have huc : u1.val = c := hinter u1.val u1.property (heq ▸ u2.property)
      exact ((mem_neighborFinset G₁ c₁ u1).mp hu1).ne (Subtype.ext huc.symm)
    have hunion : G.neighborFinset c =
        ((G₁.neighborFinset c₁).image Subtype.val) ∪ ((G₂.neighborFinset c₂).image Subtype.val) := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hcx
        rcases hno_cross c x hcx with ⟨_, hx1⟩ | ⟨_, hx2⟩
        · exact Or.inl ⟨⟨x, hx1⟩, hcx, rfl⟩
        · exact Or.inr ⟨⟨x, hx2⟩, hcx, rfl⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩); exact hu; exact hu
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hdeg_S₁ : ∀ u : S₁, u.val ≠ c → G.degree u.val = G₁.degree u := by
    intro u huc
    rw [← G.card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun (w : S₁) _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_).symm
    · intro w hw; exact (mem_neighborFinset G u.val w.val).mpr ((mem_neighborFinset G₁ u w).mp hw)
    · intro z hz
      have huz : G.Adj u.val z := (mem_neighborFinset G u.val z).mp hz
      rcases hno_cross u.val z huz with ⟨_, hz1⟩ | ⟨hu2, _⟩
      · exact ⟨⟨z, hz1⟩, (mem_neighborFinset G₁ u ⟨z, hz1⟩).mpr huz, rfl⟩
      · exact absurd (hinter u.val u.property hu2) huc
  have hdeg_S₂ : ∀ u : S₂, u.val ≠ c → G.degree u.val = G₂.degree u := by
    intro u huc
    rw [← G.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun (w : S₂) _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_).symm
    · intro w hw; exact (mem_neighborFinset G u.val w.val).mpr ((mem_neighborFinset G₂ u w).mp hw)
    · intro z hz
      have huz : G.Adj u.val z := (mem_neighborFinset G u.val z).mp hz
      rcases hno_cross u.val z huz with ⟨hu1, _⟩ | ⟨_, hz2⟩
      · exact absurd (hinter u.val hu1 u.property) huc
      · exact ⟨⟨z, hz2⟩, (mem_neighborFinset G₂ u ⟨z, hz2⟩).mpr huz, rfl⟩
  -- Helper: glue `(L₁, L₂)` merging `m` pairs at `c`!
  have hglue : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂)),
      IsPathListDecomp G₁ L₁ → IsPathListDecomp G₂ L₂ →
      ∀ (m : ℕ), m ≤ endCount L₁ c₁ → m ≤ endCount L₂ c₂ →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        endCount L c + 2 * m = endCount L₁ c₁ + endCount L₂ c₂ ∧
        (∀ u : S₁, u.val ≠ c → endCount L u.val = endCount L₁ u) ∧
        (∀ u : S₂, u.val ≠ c → endCount L u.val = endCount L₂ u) := by
    intro L₁ L₂ hD₁ hD₂ m hm₁ hm₂
    let M₁ : List (PathPiece G) := L₁.map (PathPiece.map f₁ hf₁)
    let M₂ : List (PathPiece G) := L₂.map (PathPiece.map f₂ hf₂)
    have hM₁_end : ∀ u : S₁, endCount M₁ u.val = endCount L₁ u := fun u => endCount_map_apply f₁ hf₁ L₁ u
    have hM₂_end : ∀ u : S₂, endCount M₂ u.val = endCount L₂ u := fun u => endCount_map_apply f₂ hf₂ L₂ u
    have hM₁_out : ∀ v : V, v ∉ S₁ → endCount M₁ v = 0 := fun v hv =>
      endCount_map_of_notMem_range f₁ hf₁ L₁ (by rintro ⟨u, hu⟩; exact hv (hu ▸ u.property))
    have hM₂_out : ∀ v : V, v ∉ S₂ → endCount M₂ v = 0 := fun v hv =>
      endCount_map_of_notMem_range f₂ hf₂ L₂ (by rintro ⟨u, hu⟩; exact hv (hu ▸ u.property))
    have hsupp₁ : ∀ P ∈ M₁, ∀ v ∈ P.walk.support, v ∈ S₁ := by
      intro P hP v hv
      rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
      rw [PathPiece.map_support, List.mem_map] at hv
      rcases hv with ⟨u, _, rfl⟩; exact u.property
    have hsupp₂ : ∀ P ∈ M₂, ∀ v ∈ P.walk.support, v ∈ S₂ := by
      intro P hP v hv
      rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
      rw [PathPiece.map_support, List.mem_map] at hv
      rcases hv with ⟨u, _, rfl⟩; exact u.property
    have hdisj₁₂ : Disjoint (edgeUnion M₁) (edgeUnion M₂) := by
      rw [edgeUnion_map, edgeUnion_map, hD₁.2, hD₂.2, Set.disjoint_left]
      intro e he1 he2
      rcases he1 with ⟨e1, h1, rfl⟩
      rcases he2 with ⟨e2, h2, heq⟩
      induction e1 using Sym2.ind with | _ r1 s1 =>
      induction e2 using Sym2.ind with | _ r2 s2 =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨hr, hs⟩ | ⟨hr, hs⟩
      · change r2.val = r1.val at hr; change s2.val = s1.val at hs
        have hrc : r1.val = c := hinter r1.val r1.property (hr ▸ r2.property)
        have hsc : s1.val = c := hinter s1.val s1.property (hs ▸ s2.property)
        exact h1.ne (hrc.trans hsc.symm)
      · change r2.val = s1.val at hr; change s2.val = r1.val at hs
        have hrc : r1.val = c := hinter r1.val r1.property (hs ▸ s2.property)
        have hsc : s1.val = c := hinter s1.val s1.property (hr ▸ r2.property)
        exact h1.ne (hrc.trans hsc.symm)
    have hunion₁₂ : edgeUnion M₁ ∪ edgeUnion M₂ = G.edgeSet := by
      rw [edgeUnion_map, edgeUnion_map, hD₁.2, hD₂.2]
      ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨e0, he0, heq⟩ | ⟨e0, he0, heq⟩)
        all_goals (
          induction e0 using Sym2.ind with | _ r s =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he0; exact he0.symm)
      · intro hpq
        rcases hno_cross p q hpq with ⟨hp1, hq1⟩ | ⟨hp2, hq2⟩
        · exact Or.inl ⟨s(⟨p, hp1⟩, ⟨q, hq1⟩), hpq, rfl⟩
        · exact Or.inr ⟨s(⟨p, hp2⟩, ⟨q, hq2⟩), hpq, rfl⟩
    obtain ⟨L, hpd, hu, _, _, hec, hoth⟩ :=
      exists_merge_at c S₁ S₂ hinter M₁ M₂ (hD₁.1.map f₁ hf₁) (hD₂.1.map f₂ hf₂)
        hdisj₁₂ hsupp₁ hsupp₂ m (by rwa [hM₁_end c₁]) (by rwa [hM₂_end c₂])
    refine ⟨L, ⟨hpd, hu.trans hunion₁₂⟩, ?_, ?_, ?_⟩
    · rw [hM₁_end c₁, hM₂_end c₂] at hec; exact hec
    · intro u huc
      have hu_not2 : u.val ∉ S₂ := fun h => huc (hinter u.val u.property h)
      rw [hoth u.val huc, hM₁_end u, hM₂_out u.val hu_not2, add_zero]
    · intro u huc
      have hu_not1 : u.val ∉ S₁ := fun h => huc (hinter u.val h u.property)
      rw [hoth u.val huc, hM₁_out u.val hu_not1, hM₂_end u, zero_add]
  -- Helper: checking `IsCleanDecomp G L` from `hglue` + the parity condition at `c`!
  have hclean_of_glue : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂)) (L : List (PathPiece G)),
      IsCleanDecomp G₁ L₁ → IsCleanDecomp G₂ L₂ → IsPathListDecomp G L →
      (∀ u : S₁, u.val ≠ c → endCount L u.val = endCount L₁ u) →
      (∀ u : S₂, u.val ≠ c → endCount L u.val = endCount L₂ u) →
      (Odd (G.degree c) → endCount L c = 1) →
      (Even (G.degree c) → endCount L c = 0 ∨ endCount L c = 2) →
      IsCleanDecomp G L := by
    intro L₁ L₂ L hc₁' hc₂' hDL h1 h2 hc_odd hc_even
    refine ⟨hDL, ?_, ?_⟩
    · intro v hodd
      by_cases hvc : v = c
      · subst hvc; exact hc_odd hodd
      · rcases hcov v with hv1 | hv2
        · rw [h1 ⟨v, hv1⟩ hvc]; exact hc₁'.2.1 ⟨v, hv1⟩ (by rwa [← hdeg_S₁ ⟨v, hv1⟩ hvc])
        · rw [h2 ⟨v, hv2⟩ hvc]; exact hc₂'.2.1 ⟨v, hv2⟩ (by rwa [← hdeg_S₂ ⟨v, hv2⟩ hvc])
    · intro v hev
      by_cases hvc : v = c
      · subst hvc; exact hc_even hev
      · rcases hcov v with hv1 | hv2
        · rw [h1 ⟨v, hv1⟩ hvc]; exact hc₁'.2.2 ⟨v, hv1⟩ (by rwa [← hdeg_S₁ ⟨v, hv1⟩ hvc])
        · rw [h2 ⟨v, hv2⟩ hvc]; exact hc₂'.2.2 ⟨v, hv2⟩ (by rwa [← hdeg_S₂ ⟨v, hv2⟩ hvc])
  obtain ⟨L₁, M₁, hL₁, hM₁, hdisj₁⟩ := hcp₁
  obtain ⟨L₂, M₂, hL₂, hM₂, hdisj₂⟩ := hcp₂
  -- Helper: given disjoint `(A₁, B₁)` on `G₁` and `(A₂, B₂)` on `G₂`, check disjointness of glued `L, M`!
  have hdisj_of_glue : ∀ (A₁ B₁ : List (PathPiece G₁)) (A₂ B₂ : List (PathPiece G₂))
      (L M : List (PathPiece G)),
      Disjoint (evenSupport G₁ A₁) (evenSupport G₁ B₁) →
      Disjoint (evenSupport G₂ A₂) (evenSupport G₂ B₂) →
      (∀ u : S₁, u.val ≠ c → endCount L u.val = endCount A₁ u) →
      (∀ u : S₂, u.val ≠ c → endCount L u.val = endCount A₂ u) →
      (∀ u : S₁, u.val ≠ c → endCount M u.val = endCount B₁ u) →
      (∀ u : S₂, u.val ≠ c → endCount M u.val = endCount B₂ u) →
      ¬ (Even (G.degree c) ∧ endCount L c = 2 ∧ endCount M c = 2) →
      Disjoint (evenSupport G L) (evenSupport G M) := by
    intro A₁ B₁ A₂ B₂ L M hd1 hd2 hL1 hL2 hM1 hM2 hnc
    rw [Finset.disjoint_left]
    intro v hvL hvM
    rw [mem_evenSupport] at hvL hvM
    by_cases hvc : v = c
    · subst hvc; exact hnc ⟨hvL.1, hvL.2, hvM.2⟩
    · rcases hcov v with hv1 | hv2
      · have hev1 : Even (G₁.degree ⟨v, hv1⟩) := by rw [← hdeg_S₁ ⟨v, hv1⟩ hvc]; exact hvL.1
        exact Finset.disjoint_left.mp hd1
          (mem_evenSupport.mpr ⟨hev1, by rw [← hL1 ⟨v, hv1⟩ hvc]; exact hvL.2⟩)
          (mem_evenSupport.mpr ⟨hev1, by rw [← hM1 ⟨v, hv1⟩ hvc]; exact hvM.2⟩)
      · have hev2 : Even (G₂.degree ⟨v, hv2⟩) := by rw [← hdeg_S₂ ⟨v, hv2⟩ hvc]; exact hvL.1
        exact Finset.disjoint_left.mp hd2
          (mem_evenSupport.mpr ⟨hev2, by rw [← hL2 ⟨v, hv2⟩ hvc]; exact hvL.2⟩)
          (mem_evenSupport.mpr ⟨hev2, by rw [← hM2 ⟨v, hv2⟩ hvc]; exact hvM.2⟩)
  -- Split into the 4 parity cases of `(G₁.degree c₁, G₂.degree c₂)`!
  rcases Nat.even_or_odd (G₁.degree c₁) with h1_ev | h1_odd <;>
    rcases Nat.even_or_odd (G₂.degree c₂) with h2_ev | h2_odd
  · -- Case 1: Both EVEN ⇒ `G.degree c` EVEN! Swap so `endCount A₁ c₁ = 0` AND `endCount A₂ c₂ = 0`!
    have hc_ev : Even (G.degree c) := by
      rw [hdeg_c]; exact h1_ev.add h2_ev
    have hw1 : ∃ A₁ B₁ : List (PathPiece G₁), IsCleanDecomp G₁ A₁ ∧ IsCleanDecomp G₁ B₁ ∧
        Disjoint (evenSupport G₁ A₁) (evenSupport G₁ B₁) ∧ endCount A₁ c₁ = 0 := by
      rcases hL₁.2.2 c₁ h1_ev with h0 | h2
      · exact ⟨L₁, M₁, hL₁, hM₁, hdisj₁, h0⟩
      · rcases hM₁.2.2 c₁ h1_ev with h0' | h2'
        · exact ⟨M₁, L₁, hM₁, hL₁, hdisj₁.symm, h0'⟩
        · exact absurd (mem_evenSupport.mpr ⟨h1_ev, h2'⟩)
            (Finset.disjoint_left.mp hdisj₁ (mem_evenSupport.mpr ⟨h1_ev, h2⟩))
    have hw2 : ∃ A₂ B₂ : List (PathPiece G₂), IsCleanDecomp G₂ A₂ ∧ IsCleanDecomp G₂ B₂ ∧
        Disjoint (evenSupport G₂ A₂) (evenSupport G₂ B₂) ∧ endCount A₂ c₂ = 0 := by
      rcases hL₂.2.2 c₂ h2_ev with h0 | h2
      · exact ⟨L₂, M₂, hL₂, hM₂, hdisj₂, h0⟩
      · rcases hM₂.2.2 c₂ h2_ev with h0' | h2'
        · exact ⟨M₂, L₂, hM₂, hL₂, hdisj₂.symm, h0'⟩
        · exact absurd (mem_evenSupport.mpr ⟨h2_ev, h2'⟩)
            (Finset.disjoint_left.mp hdisj₂ (mem_evenSupport.mpr ⟨h2_ev, h2⟩))
    obtain ⟨A₁, B₁, hA₁, hB₁, hd1, hA₁0⟩ := hw1
    obtain ⟨A₂, B₂, hA₂, hB₂, hd2, hA₂0⟩ := hw2
    obtain ⟨L, hDL, heLc, hL1, hL2⟩ := hglue A₁ A₂ hA₁.1 hA₂.1 0 (Nat.zero_le _) (Nat.zero_le _)
    have heLc0 : endCount L c = 0 := by omega
    -- For `(B₁, B₂)`: merge 1 pair if BOTH are 2, else 0 pairs!
    have hm_ex : ∃ m : ℕ, m ≤ endCount B₁ c₁ ∧ m ≤ endCount B₂ c₂ ∧
        (endCount B₁ c₁ + endCount B₂ c₂ - 2 * m = 0 ∨ endCount B₁ c₁ + endCount B₂ c₂ - 2 * m = 2) := by
      rcases hB₁.2.2 c₁ h1_ev with h1 | h1 <;> rcases hB₂.2.2 c₂ h2_ev with h2 | h2
      · exact ⟨0, by omega, by omega, Or.inl (by omega)⟩
      · exact ⟨0, by omega, by omega, Or.inr (by omega)⟩
      · exact ⟨0, by omega, by omega, Or.inr (by omega)⟩
      · exact ⟨1, by omega, by omega, Or.inr (by omega)⟩
    obtain ⟨m, hm1, hm2, hm_val⟩ := hm_ex
    obtain ⟨M, hDM, heMc, hM1, hM2⟩ := hglue B₁ B₂ hB₁.1 hB₂.1 m hm1 hm2
    refine ⟨L, M,
      hclean_of_glue A₁ A₂ L hA₁ hA₂ hDL hL1 hL2 (fun h => absurd hc_ev (Nat.not_even_iff_odd.mpr h))
        (fun _ => Or.inl heLc0),
      hclean_of_glue B₁ B₂ M hB₁ hB₂ hDM hM1 hM2 (fun h => absurd hc_ev (Nat.not_even_iff_odd.mpr h))
        (fun _ => by omega),
      hdisj_of_glue A₁ B₁ A₂ B₂ L M hd1 hd2 hL1 hL2 hM1 hM2 (by intro h; omega)⟩
  · -- Case 2: `G₁` EVEN, `G₂` ODD ⇒ `G.degree c` ODD!
    have hc_odd : Odd (G.degree c) := by
      rw [hdeg_c]; exact h1_ev.add_odd h2_odd
    have hw1 : ∃ A₁ B₁ : List (PathPiece G₁), IsCleanDecomp G₁ A₁ ∧ IsCleanDecomp G₁ B₁ ∧
        Disjoint (evenSupport G₁ A₁) (evenSupport G₁ B₁) ∧ endCount A₁ c₁ = 0 := by
      rcases hL₁.2.2 c₁ h1_ev with h0 | h2
      · exact ⟨L₁, M₁, hL₁, hM₁, hdisj₁, h0⟩
      · rcases hM₁.2.2 c₁ h1_ev with h0' | h2'
        · exact ⟨M₁, L₁, hM₁, hL₁, hdisj₁.symm, h0'⟩
        · exact absurd (mem_evenSupport.mpr ⟨h1_ev, h2'⟩)
            (Finset.disjoint_left.mp hdisj₁ (mem_evenSupport.mpr ⟨h1_ev, h2⟩))
    obtain ⟨A₁, B₁, hA₁, hB₁, hd1, hA₁0⟩ := hw1
    have hL₂1 : endCount L₂ c₂ = 1 := hL₂.2.1 c₂ h2_odd
    have hM₂1 : endCount M₂ c₂ = 1 := hM₂.2.1 c₂ h2_odd
    obtain ⟨L, hDL, heLc, hL1, hL2⟩ := hglue A₁ L₂ hA₁.1 hL₂.1 0 (Nat.zero_le _) (Nat.zero_le _)
    have hm_ex : ∃ m : ℕ, m ≤ endCount B₁ c₁ ∧ m ≤ endCount M₂ c₂ ∧
        endCount B₁ c₁ + endCount M₂ c₂ = 1 + 2 * m := by
      rcases hB₁.2.2 c₁ h1_ev with h0 | h2
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    obtain ⟨m, hm1, hm2, hm_eq⟩ := hm_ex
    obtain ⟨M, hDM, heMc, hM1, hM2⟩ := hglue B₁ M₂ hB₁.1 hM₂.1 m hm1 hm2
    refine ⟨L, M,
      hclean_of_glue A₁ L₂ L hA₁ hL₂ hDL hL1 hL2 (fun _ => by omega)
        (fun h => absurd h (Nat.not_even_iff_odd.mpr hc_odd)),
      hclean_of_glue B₁ M₂ M hB₁ hM₂ hDM hM1 hM2 (fun _ => by omega)
        (fun h => absurd h (Nat.not_even_iff_odd.mpr hc_odd)),
      hdisj_of_glue A₁ B₁ L₂ M₂ L M hd1 hdisj₂ hL1 hL2 hM1 hM2
        (fun h => absurd h.1 (Nat.not_even_iff_odd.mpr hc_odd))⟩
  · -- Case 3: `G₁` ODD, `G₂` EVEN ⇒ `G.degree c` ODD!
    have hc_odd : Odd (G.degree c) := by
      rw [hdeg_c]; exact h1_odd.add_even h2_ev
    have hw2 : ∃ A₂ B₂ : List (PathPiece G₂), IsCleanDecomp G₂ A₂ ∧ IsCleanDecomp G₂ B₂ ∧
        Disjoint (evenSupport G₂ A₂) (evenSupport G₂ B₂) ∧ endCount A₂ c₂ = 0 := by
      rcases hL₂.2.2 c₂ h2_ev with h0 | h2
      · exact ⟨L₂, M₂, hL₂, hM₂, hdisj₂, h0⟩
      · rcases hM₂.2.2 c₂ h2_ev with h0' | h2'
        · exact ⟨M₂, L₂, hM₂, hL₂, hdisj₂.symm, h0'⟩
        · exact absurd (mem_evenSupport.mpr ⟨h2_ev, h2'⟩)
            (Finset.disjoint_left.mp hdisj₂ (mem_evenSupport.mpr ⟨h2_ev, h2⟩))
    obtain ⟨A₂, B₂, hA₂, hB₂, hd2, hA₂0⟩ := hw2
    have hL₁1 : endCount L₁ c₁ = 1 := hL₁.2.1 c₁ h1_odd
    have hM₁1 : endCount M₁ c₁ = 1 := hM₁.2.1 c₁ h1_odd
    obtain ⟨L, hDL, heLc, hL1, hL2⟩ := hglue L₁ A₂ hL₁.1 hA₂.1 0 (Nat.zero_le _) (Nat.zero_le _)
    have hm_ex : ∃ m : ℕ, m ≤ endCount M₁ c₁ ∧ m ≤ endCount B₂ c₂ ∧
        endCount M₁ c₁ + endCount B₂ c₂ = 1 + 2 * m := by
      rcases hB₂.2.2 c₂ h2_ev with h0 | h2
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    obtain ⟨m, hm1, hm2, hm_eq⟩ := hm_ex
    obtain ⟨M, hDM, heMc, hM1, hM2⟩ := hglue M₁ B₂ hM₁.1 hB₂.1 m hm1 hm2
    refine ⟨L, M,
      hclean_of_glue L₁ A₂ L hL₁ hA₂ hDL hL1 hL2 (fun _ => by omega)
        (fun h => absurd h (Nat.not_even_iff_odd.mpr hc_odd)),
      hclean_of_glue M₁ B₂ M hM₁ hB₂ hDM hM1 hM2 (fun _ => by omega)
        (fun h => absurd h (Nat.not_even_iff_odd.mpr hc_odd)),
      hdisj_of_glue L₁ M₁ A₂ B₂ L M hdisj₁ hd2 hL1 hL2 hM1 hM2
        (fun h => absurd h.1 (Nat.not_even_iff_odd.mpr hc_odd))⟩
  · -- Case 4: Both ODD ⇒ `G.degree c` EVEN! `L` merges 0 (`e_c = 2`), `M` merges 1 (`e_c = 0`)!
    have hc_ev : Even (G.degree c) := by
      rw [hdeg_c]; exact h1_odd.add_odd h2_odd
    have hL₁1 : endCount L₁ c₁ = 1 := hL₁.2.1 c₁ h1_odd
    have hL₂1 : endCount L₂ c₂ = 1 := hL₂.2.1 c₂ h2_odd
    have hM₁1 : endCount M₁ c₁ = 1 := hM₁.2.1 c₁ h1_odd
    have hM₂1 : endCount M₂ c₂ = 1 := hM₂.2.1 c₂ h2_odd
    obtain ⟨L, hDL, heLc, hL1, hL2⟩ := hglue L₁ L₂ hL₁.1 hL₂.1 0 (Nat.zero_le _) (Nat.zero_le _)
    obtain ⟨M, hDM, heMc, hM1, hM2⟩ := hglue M₁ M₂ hM₁.1 hM₂.1 1 (by omega) (by omega)
    refine ⟨L, M,
      hclean_of_glue L₁ L₂ L hL₁ hL₂ hDL hL1 hL2 (fun h => absurd hc_ev (Nat.not_even_iff_odd.mpr h))
        (fun _ => Or.inr (by omega)),
      hclean_of_glue M₁ M₂ M hM₁ hM₂ hDM hM1 hM2 (fun h => absurd hc_ev (Nat.not_even_iff_odd.mpr h))
        (fun _ => Or.inl (by omega)),
      hdisj_of_glue L₁ M₁ L₂ M₂ L M hdisj₁ hdisj₂ hL1 hL2 hM1 hM2 (by intro h; omega)⟩

/-! ## 4. Upgraded Rung 1: `HasCleanPair` & `PTreeStrong` for ALL 2-Connected `Δ ≤ 3` Blocks (`k ≥ 4`)! -/

/-- **Upgraded Rung 1 (`hasCleanPair_of_two_connected_max_deg_le_three`):**
EVERY 2-connected subcubic graph (`Δ(B) ≤ 3`) on `k ≥ 4` vertices satisfies **`HasCleanPair B`**! -/
theorem hasCleanPair_of_two_connected_max_deg_le_three :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (B : SimpleGraph V) [DecidableRel B.Adj],
      Fintype.card V = k → 4 ≤ k → IsTwoConnected B → (∀ v : V, B.degree v ≤ 3) →
      HasCleanPair B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ B _ hcard hk4 h2c hMax
    let E := Finset.univ.filter (fun v : V => Even (B.degree v))
    by_cases hE0 : E.card = 0
    · have hodd : ∀ v : V, Odd (B.degree v) := by
        intro v
        have hnot : v ∉ E := by rw [Finset.card_eq_zero.mp hE0]; exact Finset.notMem_empty v
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Nat.not_even_iff_odd.mp hnot
      exact hasCleanPair_of_all_odd B hodd
    by_cases hE1 : E.card = 1
    · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hE1
      have hz_mem : z ∈ E := by rw [hz_eq]; exact Finset.mem_singleton_self z
      have hz : Even (B.degree z) := (Finset.mem_filter.mp hz_mem).2
      have hodd : ∀ v : V, v ≠ z → Odd (B.degree v) := by
        intro v hvz
        have hnot : v ∉ E := by rw [hz_eq, Finset.mem_singleton]; exact hvz
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Nat.not_even_iff_odd.mp hnot
      exact hasCleanPair_of_one_even B hz hodd
    by_cases hE2 : E.card = 2
    · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hE2
      have ha_mem : a ∈ E := by rw [hab_eq]; simp
      have hb_mem : b ∈ E := by rw [hab_eq]; simp
      have ha : Even (B.degree a) := (Finset.mem_filter.mp ha_mem).2
      have hb : Even (B.degree b) := (Finset.mem_filter.mp hb_mem).2
      have hodd : ∀ v : V, v ≠ a → v ≠ b → Odd (B.degree v) := by
        intro v hva hvb
        have hnot : v ∉ E := by rw [hab_eq]; simp [hva, hvb]
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Nat.not_even_iff_odd.mp hnot
      exact hasCleanPair_of_two_even B h2c.2.1 hab ha hb hodd
    -- Now `E.card ≥ 3`, 2-connected (`δ ≥ 2`), `Δ ≤ 3`:
    by_cases h2reg : ∀ v : V, B.degree v = 2
    · exact hasCleanPair_of_cycle_ge_four B
        (isCycleGraph_of_connected_two_regular B h2c.2.1 h2reg) (by omega)
    -- Since `B` is NOT 2-regular and `k ≥ 4` and `E.card ≥ 3`: `k ≥ 5`!
    -- (Because on `k = 4`, if `E.card ≥ 3` then since `n_odd` is even, `E.card = 4`, so 2-regular!)
    have hk5 : 5 ≤ k := by
      by_contra hlt
      have hk4_eq : k = 4 := by omega
      have hodd_ev : Even (Erdos583.C6Lovasz.oddVerts B).card := Erdos583.C6Lovasz.even_card_oddVerts B
      have hpart : E.card + (Erdos583.C6Lovasz.oddVerts B).card = 4 := by
        have hun : E ∪ Erdos583.C6Lovasz.oddVerts B = Finset.univ := by
          ext v; simp only [E, Erdos583.C6Lovasz.oddVerts, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          exact Nat.even_or_odd (B.degree v)
        have hdj : Disjoint E (Erdos583.C6Lovasz.oddVerts B) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          simp only [E, Erdos583.C6Lovasz.oddVerts, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact (Nat.not_even_iff_odd.mpr h2) h1
        have := Finset.card_union_of_disjoint hdj
        rw [hun, Finset.card_univ, hcard, hk4_eq] at this
        omega
      rcases hodd_ev with ⟨m, hm⟩
      have hE4 : E.card = 4 := by omega
      apply h2reg
      intro v
      have hvE : v ∈ E := by
        have hEq : E = Finset.univ := Finset.eq_univ_of_card E (by rw [hE4, hcard, hk4_eq])
        rw [hEq]; exact Finset.mem_univ v
      have hev := (Finset.mem_filter.mp hvE).2
      have hge := C5K4.two_le_degree_of_isTwoConnected h2c v
      have hle := hMax v
      rcases hev with ⟨r, hr⟩; omega
    -- Pick any `w ∈ E` (`B.degree w = 2`)!
    obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    have hdeg_ge2 : ∀ v : V, 2 ≤ B.degree v := fun v => C5K4.two_le_degree_of_isTwoConnected h2c v
    have hw_deg2 : B.degree w = 2 := by
      have hev := (Finset.mem_filter.mp hwE).2
      have h1 := hdeg_ge2 w; have h2 := hMax w
      rcases hev with ⟨r, hr⟩; omega
    rw [← B.card_neighborFinset_eq_degree] at hw_deg2
    obtain ⟨a, b, hab, hNw_eq⟩ := Finset.card_eq_two.mp hw_deg2
    have hwa : B.Adj w a := (mem_neighborFinset B w a).mp (by rw [hNw_eq]; simp)
    have hwb : B.Adj w b := (mem_neighborFinset B w b).mp (by rw [hNw_eq]; simp)
    have hNw : ∀ z, B.Adj w z → z = a ∨ z = b := fun z hz => by
      have hm : z ∈ ({a, b} : Finset V) := hNw_eq ▸ (mem_neighborFinset B w z).mpr hz
      simpa using hm
    by_cases hnab : ¬B.Adj a b
    · -- Non-triangle degree-2 vertex `w`: `C5CleanPair.hasCleanPair_series_lift`!
      let B' := contractDeg2 B w a b hwa.ne.symm hwb.ne.symm hab
      classical
      have hcard' : Fintype.card {x : V // x ≠ w} = k - 1 := by rw [card_subtype_ne w, hcard]
      have h2c' : IsTwoConnected B' :=
        isTwoConnected_contractDeg2 B h2c (by omega) w a b hwa.ne.symm hwb.ne.symm hab hNw
      have hMax' : ∀ u : {x : V // x ≠ w}, B'.degree u ≤ 3 := fun u => by
        rw [C2H1Subcubic.degree_contractDeg2 hwa hwb hab hnab hNw u]; exact hMax u.val
      have hcp' : HasCleanPair B' := ih (k - 1) (by omega) B' hcard' (by omega) h2c' hMax'
      exact hasCleanPair_series_lift hwa hwb hnab hNw hcp'
    · -- Triangle `{w, a, b}` in 2-connected `Δ ≤ 3` on `k ≥ 5` ⇒ `{2, 3, 3}` with `x ≠ y`!
      push Not at hnab
      have ha3 : B.degree a = 3 := by
        by_contra ha_ne3
        have ha2 : B.degree a = 2 := by have := hdeg_ge2 a; have := hMax a; omega
        have hNa2 : ∀ z, B.Adj a z → z = w ∨ z = b := by
          have hsub : ({w, b} : Finset V) ⊆ B.neighborFinset a := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact (mem_neighborFinset B a w).mpr hwa.symm
            · exact (mem_neighborFinset B a b).mpr hnab
          have heq : ({w, b} : Finset V) = B.neighborFinset a := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hwb.ne, card_neighborFinset_eq_degree, ha2])
          intro z hz; have hm : z ∈ ({w, b} : Finset V) := heq ▸ (mem_neighborFinset B a z).mpr hz
          simpa using hm
        have hne_u : ({w, a, b} : Finset V) ≠ Finset.univ := by
          intro h; have hc := congrArg Finset.card h
          have h3 : ({w, a, b} : Finset V).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_pair hab])
          rw [Finset.card_univ, hcard] at hc; omega
        obtain ⟨u, hu_not⟩ : ∃ u : V, u ∉ ({w, a, b} : Finset V) := by
          by_contra h; push Not at h; exact hne_u (Finset.eq_univ_iff_forall.mpr h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        obtain ⟨p⟩ := h2c.2.2 b ⟨w, hwb.ne⟩ ⟨u, hu_not.2.2⟩
        have hstay : ∀ {s t : ({b}ᶜ : Set V)} (q : (B.induce ({b}ᶜ : Set V)).Walk s t),
            (s.val = w ∨ s.val = a) → (t.val = w ∨ t.val = a) := by
          intro s t q; induction q with
          | nil => exact id
          | @cons s r t hadj _ ih =>
            intro hs; apply ih
            rcases hs with hsw | hsa
            · rcases hNw r.val (hsw ▸ hadj) with hr | hr; exact Or.inr hr; exact absurd hr r.property
            · rcases hNa2 r.val (hsa ▸ hadj) with hr | hr; exact Or.inl hr; exact absurd hr r.property
        rcases hstay p (Or.inl rfl) with h | h; exact hu_not.1 h; exact hu_not.2.1 h
      have hb3 : B.degree b = 3 := by
        by_contra hb_ne3
        have hb2 : B.degree b = 2 := by have := hdeg_ge2 b; have := hMax b; omega
        have hNb2 : ∀ z, B.Adj b z → z = w ∨ z = a := by
          have hsub : ({w, a} : Finset V) ⊆ B.neighborFinset b := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact (mem_neighborFinset B b w).mpr hwb.symm
            · exact (mem_neighborFinset B b a).mpr hnab.symm
          have heq : ({w, a} : Finset V) = B.neighborFinset b := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hwa.ne, card_neighborFinset_eq_degree, hb2])
          intro z hz; have hm : z ∈ ({w, a} : Finset V) := heq ▸ (mem_neighborFinset B b z).mpr hz
          simpa using hm
        have hne_u : ({w, a, b} : Finset V) ≠ Finset.univ := by
          intro h; have hc := congrArg Finset.card h
          have h3 : ({w, a, b} : Finset V).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_pair hab])
          rw [Finset.card_univ, hcard] at hc; omega
        obtain ⟨u, hu_not⟩ : ∃ u : V, u ∉ ({w, a, b} : Finset V) := by
          by_contra h; push Not at h; exact hne_u (Finset.eq_univ_iff_forall.mpr h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        obtain ⟨p⟩ := h2c.2.2 a ⟨w, hwa.ne⟩ ⟨u, hu_not.2.1⟩
        have hstay : ∀ {s t : ({a}ᶜ : Set V)} (q : (B.induce ({a}ᶜ : Set V)).Walk s t),
            (s.val = w ∨ s.val = b) → (t.val = w ∨ t.val = b) := by
          intro s t q; induction q with
          | nil => exact id
          | @cons s r t hadj _ ih =>
            intro hs; apply ih
            rcases hs with hsw | hsb
            · rcases hNw r.val (hsw ▸ hadj) with hr | hr; exact absurd hr r.property; exact Or.inr hr
            · rcases hNb2 r.val (hsb ▸ hadj) with hr | hr; exact Or.inl hr; exact absurd hr r.property
        rcases hstay p (Or.inl rfl) with h | h; exact hu_not.1 h; exact hu_not.2.2 h
      -- Extract 3rd neighbors `x` of `a` and `y` of `b`
      have hex3 : ∀ {u₀ p₁ p₂ : V}, B.degree u₀ = 3 → B.Adj u₀ p₁ → B.Adj u₀ p₂ → p₁ ≠ p₂ →
          ∃ r : V, B.Adj u₀ r ∧ r ≠ p₁ ∧ r ≠ p₂ ∧ ∀ z, B.Adj u₀ z → z = p₁ ∨ z = p₂ ∨ z = r := by
        intro u₀ p₁ p₂ hd h1 h2 h12
        rw [← B.card_neighborFinset_eq_degree] at hd
        have hsub : ({p₁, p₂} : Finset V) ⊆ B.neighborFinset u₀ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz]
          · exact (mem_neighborFinset B u₀ p₁).mpr h1
          · exact (mem_neighborFinset B u₀ p₂).mpr h2
        have hsc : (B.neighborFinset u₀ \ {p₁, p₂}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair h12, hd]
        obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hsc
        have hr_m : r ∈ B.neighborFinset u₀ \ {p₁, p₂} := by rw [hr_eq]; exact Finset.mem_singleton_self r
        rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hr_m
        refine ⟨r, hr_m.1, hr_m.2.1, hr_m.2.2, fun z hz => ?_⟩
        by_cases hz1 : z = p₁
        · exact Or.inl hz1
        · by_cases hz2 : z = p₂
          · exact Or.inr (Or.inl hz2)
          · right; right
            have hzs : z ∈ B.neighborFinset u₀ \ {p₁, p₂} :=
              Finset.mem_sdiff.mpr ⟨(mem_neighborFinset B u₀ z).mpr hz, by simp [hz1, hz2]⟩
            rwa [hr_eq, Finset.mem_singleton] at hzs
      obtain ⟨x, hax, hxw, hxb, hNa⟩ := hex3 ha3 hwa.symm hnab hwb.ne
      obtain ⟨y, hby, hyw, hya, hNb⟩ := hex3 hb3 hwb.symm hnab.symm hwa.ne
      have hxy : x ≠ y := by
        intro hxy_eq; subst hxy_eq
        have hne_u : ({w, a, b, x} : Finset V) ≠ Finset.univ := by
          intro h; have hc := congrArg Finset.card h
          have h4 : ({w, a, b, x} : Finset V).card ≤ 4 := by
            have h1 := Finset.card_insert_le w ({a, b, x} : Finset V)
            have h2 := Finset.card_insert_le a ({b, x} : Finset V)
            have h3 := Finset.card_insert_le b ({x} : Finset V)
            simp at h3; omega
          rw [Finset.card_univ, hcard] at hc; omega
        obtain ⟨u, hu_not⟩ : ∃ u : V, u ∉ ({w, a, b, x} : Finset V) := by
          by_contra h; push Not at h; exact hne_u (Finset.eq_univ_iff_forall.mpr h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        obtain ⟨p⟩ := h2c.2.2 x ⟨w, hxw.symm⟩ ⟨u, hu_not.2.2.2⟩
        have hstay : ∀ {s t : ({x}ᶜ : Set V)} (q : (B.induce ({x}ᶜ : Set V)).Walk s t),
            (s.val = w ∨ s.val = a ∨ s.val = b) → (t.val = w ∨ t.val = a ∨ t.val = b) := by
          intro s t q; induction q with
          | nil => exact id
          | @cons s r t hadj _ ih =>
            intro hs; apply ih
            rcases hs with hsw | hsa | hsb
            · rcases hNw r.val (hsw ▸ hadj) with hr | hr; exact Or.inr (Or.inl hr); exact Or.inr (Or.inr hr)
            · rcases hNa r.val (hsa ▸ hadj) with hr | hr | hr; exact Or.inl hr; exact Or.inr (Or.inr hr); exact absurd hr r.property
            · rcases hNb r.val (hsb ▸ hadj) with hr | hr | hr; exact Or.inl hr; exact Or.inr (Or.inl hr); exact absurd hr r.property
        rcases hstay p (Or.inl rfl) with h | h | h; exact hu_not.1 h; exact hu_not.2.1 h; exact hu_not.2.2.1 h
      -- Note: if `k = 5`, `Bstar` has 3 vertices (`K_3`!), which doesn't have `HasCleanPair` —
      -- handle `k = 5` directly (on `k = 5`, `B` is the 5-vertex prism with `V = {w, a, b, x, y}`
      -- where `deg(x) = deg(y) = 2`, so `x` is a non-triangle deg-2 vertex? Wait: `x` has neighbors `a, y`
      -- and `¬B.Adj a y`, so `x` IS a non-triangle deg-2 vertex! Let's check!)
      by_cases hk5_eq : k = 5
      · -- `k = 5`, `V = {w, a, b, x, y}`: `x` has `deg = 2`, neighbors `a, y`, and `¬B.Adj a y`!
        have hall5 : ∀ z : V, z = w ∨ z = a ∨ z = b ∨ z = x ∨ z = y := by
          have h5 : ({w, a, b, x, y} : Finset V) = Finset.univ := by
            refine Finset.eq_univ_of_card _ ?_
            rw [Finset.card_insert_of_notMem (by simp [hwa.ne, hwb.ne, hxw.symm, hyw.symm]),
              Finset.card_insert_of_notMem (by simp [hab, hax.ne, hya.symm]),
              Finset.card_insert_of_notMem (by simp [hxb.symm, hby.ne]),
              Finset.card_pair hxy, hcard, hk5_eq]
          intro z; have hz : z ∈ ({w, a, b, x, y} : Finset V) := h5 ▸ Finset.mem_univ z
          simpa using hz
        have hnay : ¬B.Adj a y := fun h => by
          rcases hNa y h with h1 | h1 | h1; exact hyw h1; exact hby.ne h1.symm; exact hxy h1.symm
        have hNx : ∀ z, B.Adj x z → z = a ∨ z = y := by
          intro z hz
          rcases hall5 z with h | h | h | h | h <;> rw [h] at hz ⊢
          · rcases hNw x hz.symm with h1 | h1; exact absurd h1 hax.ne.symm; exact absurd h1 hxb
          · exact Or.inl rfl
          · rcases hNb x hz.symm with h1 | h1 | h1; exact absurd h1 hxw; exact absurd h1 hax.ne.symm; exact absurd h1 hxy
          · exact absurd rfl hz.ne
          · exact Or.inr rfl
        have hxy_adj : B.Adj x y := by
          have hge := hdeg_ge2 x
          rw [← B.card_neighborFinset_eq_degree] at hge
          have hsub : B.neighborFinset x ⊆ {a, y} := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hNx z ((mem_neighborFinset B x z).mp hz)
          have heq : B.neighborFinset x = {a, y} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hya.symm]; exact hge)
          exact (mem_neighborFinset B x y).mp (by rw [heq]; simp)
        let B' := contractDeg2 B x a y hax.ne hxy_adj.ne.symm hya.symm
        classical
        have hcard' : Fintype.card {z : V // z ≠ x} = 4 := by rw [card_subtype_ne x, hcard, hk5_eq]
        have h2c' : IsTwoConnected B' :=
          isTwoConnected_contractDeg2 B h2c (by omega) x a y hax.ne hxy_adj.ne.symm hya.symm hNx
        have hMax' : ∀ u : {z : V // z ≠ x}, B'.degree u ≤ 3 := fun u => by
          rw [C2H1Subcubic.degree_contractDeg2 hax.symm hxy_adj hya.symm hnay hNx u]; exact hMax u.val
        have hcp' : HasCleanPair B' := ih 4 (by omega) B' hcard' (by omega) h2c' hMax'
        exact hasCleanPair_series_lift hax.symm hxy_adj hnay hNx hcp'
      · -- `k ≥ 6`: `Bstar` has `k - 2 ≥ 4` vertices, 2-connected, `Δ ≤ 3`!
        let Bstar := contractTri233 B w a b x y hxw hyw
        classical
        have hcardS : Fintype.card (TriVert a b) = k - 2 := by
          have := card_triVert (V := V) hab; omega
        have h2cS : IsTwoConnected Bstar :=
          isTwoConnected_contractTri233 h2c (by omega) hwa.ne hwb.ne hab hxw hyw hNw hNa hNb
        have hMaxS : ∀ u : TriVert a b, Bstar.degree u ≤ 3 := fun u => by
          rw [degree_contractTri233 hwa hwb hab hax hby hxw hyw hxy hax.ne.symm hxb hya hby.ne.symm hNw hNa hNb u]
          exact hMax u.val
        have hcpS : HasCleanPair Bstar := ih (k - 2) (by omega) Bstar hcardS (by omega) h2cS hMaxS
        exact hasCleanPair_tri233_reduction B hwa hwb hnab hax hby hxw hyw hxy hax.ne.symm hxb hya hby.ne.symm hNw hNa hNb hcpS

/-- Immediate corollary: EVERY 2-connected subcubic graph (`Δ(B) ≤ 3`) on `k ≥ 4` vertices
satisfies **`PTreeStrong B`** (`Ψ ≤ k`, 1 full unit of slack)! -/
theorem pTreeStrong_of_two_connected_max_deg_le_three {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hk4 : 4 ≤ Fintype.card V) (h2c : IsTwoConnected B) (hMax : ∀ v : V, B.degree v ≤ 3) :
    PTreeStrong B := by
  have hcp := hasCleanPair_of_two_connected_max_deg_le_three (Fintype.card V) B rfl hk4 h2c hMax
  refine hasCleanPair_implies_pTreeStrong ?_ hcp
  intro v _
  have hpos : 0 < (B.neighborFinset v).card := by
    rw [B.card_neighborFinset_eq_degree]
    have := C5K4.two_le_degree_of_isTwoConnected h2c v; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (mem_neighborFinset B v u).mp hu⟩

end Erdos583.C2CleanLifts
